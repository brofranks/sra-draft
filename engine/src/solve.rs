//! Every query of a spec answered by the cheapest sufficient means: the forward screen and the
//! backward check first, then backward questions per group of prefix classes.
//!
//! The realizable predicate values (the signatures of [`classes`]) are grouped by the values
//! of the predicates some edge reads, and each group is asked with those fixed
//! ([`Spec::specialize`]). A query is asked only in groups some candidate fact admits, groups
//! open for the most queries first, until one gives it a witness; groups run in parallel, and
//! groups equal to one already taken are skipped. Groups with cycles or ties are asked the
//! same way (see [`crate::retained`]).

use std::collections::{HashMap, HashSet};
use std::sync::Mutex;
use std::sync::atomic::{AtomicUsize, Ordering};

use crate::bdd::stack;
use crate::retained::{Counters, Goals, Method, Times, Witness};
use crate::screen::{Backward, Candidate, WIDE, screen};
use crate::spec::{Edge, Lit, Query, Spec, classes};

/// The answers to a spec's queries and how they were reached.
#[derive(Debug, Default)]
pub struct Solution {
    pub answers: Vec<Option<bool>>,
    pub counters: Vec<Counters>,
    /// Per query, how it was decided: `f` forward screen, `b` backward check on the whole
    /// spec, and per group asked `B` backward check, `s` a small region, `e` or `E` exact
    /// questions (without or with a witness); letters with counts.
    pub how: Vec<String>,
    /// Groups, groups asked, and the largest store.
    pub groups: usize,
    pub asked: usize,
    pub peak: usize,
    /// Per satisfiable query, one admitted environment where it holds and a stable state there
    /// that satisfies it, for checking against the concrete semantics. A `no` query's state
    /// is empty, since none exists.
    pub witness: Vec<Option<Witness>>,
    /// Milliseconds per stage, in order: the forward screen, the backward check, refuting
    /// queries with it, the prefix classes, and the groups (including the screenless check
    /// groups refit, built on first use).
    pub ms: Vec<(&'static str, f64)>,
    /// Exact work summed across groups. The groups stage above measures wall time.
    pub time: Times,
}

/// A group of realizable signatures with some predicates fixed, and the queries that may hold
/// in it.
struct Job {
    fixed: Vec<Option<bool>>,
    members: Vec<usize>,
    open: Vec<usize>,
}

/// Everything the groups share.
struct Shared<'a> {
    method: Method,
    counters: Mutex<Vec<Counters>>,
    spec: &'a Spec,
    queries: &'a [Query],
    budget: Option<u32>,
    sigs: Vec<Vec<bool>>,
    /// Per signature, an environment of its class (see [`classes`]).
    envs: Vec<Vec<Lit>>,
    /// Per query, its candidate facts (`None` when the screen bounds nothing).
    facts: Vec<Option<Vec<Candidate>>>,
    hits: Mutex<Vec<Option<bool>>>,
    witness: Mutex<Vec<Option<Witness>>>,
    how: Mutex<Vec<String>>,
    taken: Mutex<HashSet<Vec<Edge>>>,
    /// The backward check of the whole spec, which groups refit.
    back: Backward,
}

/// The answers to `queries` within the admitted environments with at most `budget` failures,
/// on `threads` workers.
pub fn solve(spec: &Spec, queries: &[Query], budget: Option<u32>, threads: usize) -> Solution {
    solve_with(spec, queries, budget, threads, Method::Retained)
}

/// Answers decision queries with the same screen, class sharing, and probe schedule.
pub fn solve_with(spec: &Spec, queries: &[Query], budget: Option<u32>, threads: usize, method: Method) -> Solution {
    assert!(spec.attrs == 0, "retained selections require attrs 0");
    let mut ms = Vec::new();
    let mut clock = std::time::Instant::now();
    let mut lap = |name: &'static str, ms: &mut Vec<(&'static str, f64)>| {
        ms.push((name, clock.elapsed().as_secs_f64() * 1e3));
        // A run stopped from outside shows the stages it finished.
        eprintln!("stage={name} ms={:.0} {name}_ms={:.3}", ms.last().unwrap().1, ms.last().unwrap().1);
        clock = std::time::Instant::now();
    };
    let sc = screen(spec, WIDE);
    lap("screen", &mut ms);
    let back = Backward::new(spec, sc.as_ref(), &assumed(spec, budget), threads);
    lap("backward", &mut ms);
    let mut how = Vec::new();
    // A query the backward check refutes gets no candidate facts. Both bound one positive
    // atom only.
    let facts: Vec<Option<Vec<Candidate>>> = queries
        .iter()
        .map(|q| {
            let Some(q) = q.atom() else {
                how.push(String::new());
                return None;
            };
            let open = sc.as_ref().and_then(|s| s.open(q));
            let refuted = back.refutes(q);
            how.push(if open.as_ref().is_some_and(Vec::is_empty) { "f" } else if refuted { "b" } else { "" }.to_string());
            if refuted { Some(Vec::new()) } else { open.map(|_| sc.as_ref().unwrap().candidates(q)) }
        })
        .collect();
    lap("refute", &mut ms);
    // Coupled predicates stay in the equations together with their environment bits.
    let split = (!spec.preds.is_empty() || !spec.assume.is_empty()) && spec.independent_prefix();
    let (sigs, envs) = if split { classes(spec).into_iter().unzip() } else { (Vec::new(), Vec::new()) };
    lap("classes", &mut ms);
    let shared = Shared { method, counters: Mutex::new(vec![Counters::default(); queries.len()]), spec, queries, budget, sigs, envs, facts, hits: Mutex::new(vec![Some(false); queries.len()]), witness: Mutex::new(vec![None; queries.len()]), how: Mutex::new(how), taken: Mutex::new(HashSet::new()), back };
    // A predicate no edge reads changes no answer, so it is left free.
    let readers = spec.readers();
    let mut index: HashMap<Vec<Option<bool>>, usize> = HashMap::new();
    let mut jobs: Vec<Job> = Vec::new();
    for (i, sig) in shared.sigs.iter().enumerate() {
        let fixed: Vec<Option<bool>> = sig.iter().zip(&readers).map(|(&b, &n)| (n > 0).then_some(b)).collect();
        let g = *index.entry(fixed.clone()).or_insert_with(|| {
            jobs.push(Job { fixed, members: Vec::new(), open: Vec::new() });
            jobs.len() - 1
        });
        jobs[g].members.push(i);
    }
    if !split {
        jobs.push(Job { fixed: vec![None; spec.preds.len()], members: Vec::new(), open: Vec::new() });
    }
    for job in &mut jobs {
        job.open = (0..queries.len()).filter(|&i| shared.open(i, job)).collect();
    }
    jobs.sort_by_key(|j| std::cmp::Reverse(j.open.len()));
    let (next, asked, peak) = (AtomicUsize::new(0), AtomicUsize::new(0), AtomicUsize::new(0));
    let stats = Mutex::new(Times::default());
    std::thread::scope(|scope| {
        for _ in 0..threads.max(1) {
            std::thread::Builder::new().stack_size(stack(spec.order.len().max(spec.origin.len()))).spawn_scoped(scope, || {
                while let Some(job) = jobs.get(next.fetch_add(1, Ordering::Relaxed)) {
                    let ask: Vec<usize> = {
                        let h = shared.hits.lock().unwrap();
                        job.open.iter().copied().filter(|&i| h[i] != Some(true)).collect()
                    };
                    if let Some((p, t)) = (!ask.is_empty()).then(|| shared.group(job, &ask)).flatten() {
                        asked.fetch_add(1, Ordering::Relaxed);
                        peak.fetch_max(p, Ordering::Relaxed);
                        *stats.lock().unwrap() += t;
                    }
                }
            }).unwrap();
        }
    });
    lap("groups", &mut ms);
    let how = shared.how.into_inner().unwrap().iter().map(|h| counted(h)).collect();
    Solution {
        counters: shared.counters.into_inner().unwrap(),
        answers: shared.hits.into_inner().unwrap(),
        witness: shared.witness.into_inner().unwrap(),
        ms,
        how,
        groups: jobs.len(),
        asked: asked.into_inner(),
        peak: peak.into_inner(),
        time: stats.into_inner().unwrap(),
    }
}

/// The environment literals a failure budget makes certain: every failure bit set at 0.
fn assumed(spec: &Spec, budget: Option<u32>) -> Vec<Lit> {
    if budget == Some(0) { spec.fail.iter().map(|&i| (i, true)).collect() } else { Vec::new() }
}

/// `letters` with each letter once, followed by its count when above one, in first-seen order.
fn counted(letters: &str) -> String {
    let mut n: Vec<(char, usize)> = Vec::new();
    for c in letters.chars() {
        match n.iter_mut().find(|p| p.0 == c) {
            Some(p) => p.1 += 1,
            None => n.push((c, 1)),
        }
    }
    n.iter().map(|&(c, k)| if k == 1 { c.to_string() } else { format!("{c}{k}") }).collect()
}

impl Shared<'_> {
    fn decision(&self, i: usize, q: &Query, goals: &mut Goals<'_>, scope: &str) -> Option<Witness> {
        if self.method == Method::Retained { return goals.decide(q, scope); }
        let (_, witness, counts) = goals.project(q, self.method, true);
        self.counters.lock().unwrap()[i] += counts;
        witness
    }

    fn admits(&self, job: &Job, f: &Candidate) -> bool {
        job.members.is_empty() || job.members.iter().any(|&m|
            f.pred.iter().all(|&(k, b)| self.sigs[m][k as usize] == b))
    }

    /// Whether query `i` may hold in `job`: some candidate fact is realizable among its members.
    fn open(&self, i: usize, job: &Job) -> bool {
        self.facts[i].as_ref().is_none_or(|fs| fs.iter().any(|f| self.admits(job, f)))
    }

    /// Asks queries `ask` in `job`, recording witnesses, with the store's peak and the
    /// group's timings, or `None` when an equal group was taken.
    fn group(&self, job: &Job, ask: &[usize]) -> Option<(usize, Times)> {
        let spec = self.spec;
        let specialized;
        let special = if job.members.is_empty() { spec } else {
            specialized = spec.specialize(&job.fixed);
            // Groups with equal specialized edges have equal answers.
            if !self.taken.lock().unwrap().insert(specialized.edges.clone()) { return None; }
            &specialized
        };
        // With this group's predicates fixed, cases they guard may become sure deliveries.
        // The check runs only for queries small regions leave without a witness.
        let back = std::cell::OnceCell::new();
        let refuted = |i: usize| {
            let Some(q) = self.queries[i].atom() else { return false };
            let r = back.get_or_init(|| self.back.refit(special, &job.fixed, &assumed(spec, self.budget))).refutes(q);
            if r {
                self.how.lock().unwrap()[i].push('B');
            }
            r
        };
        let mut full = Goals::new(special, self.budget);
        if full.live == crate::bdd::FALSE { return Some((full.bdd.peak, full.time)); }
        let mut shared = HashMap::new();
        let mut spent = 0;
        let mut peak = 0;
        let mut time = Times::default();
        let ranks = full.rank_count();
        for &i in ask {
            if self.hits.lock().unwrap()[i] == Some(true) { continue; }
            let q = &self.queries[i];
            let facts = self.facts[i].as_ref().map(|fs|
                fs.iter().filter(|f| self.admits(job, f)).collect::<Vec<_>>());
            let around = facts.as_ref().and_then(|fs| fs.first()).map_or(&[][..], |f| f.env.as_slice());
            let bounded;
            let q = if let (Some(fs), Some(a)) = (&facts, q.atom()) {
                let mut a = a.clone();
                a.bad.retain(|x| fs.iter().any(|f| f.x == *x));
                bounded = Query::one(q.name.clone(), a);
                &bounded
            } else { q };
            let mut model = None;
            let own = !around.is_empty() && spent <= ranks;
            for k in 0..if own { 4 } else { 2 } {
                let up = k % 2 != 0;
                let mut local;
                let probe = if k < 2 {
                    shared.entry((up, q.no)).or_insert_with(|| full.probe(&[], up, q.no))
                } else {
                    local = full.probe(around, up, q.no);
                    &mut local
                };
                model = self.decision(i, q, probe, if up { "probe_up" } else { "probe_down" });
                peak = peak.max(probe.bdd.peak);
                time += std::mem::take(&mut probe.time);
                if k >= 2 { spent += probe.reserved(); }
                if model.is_some() { break; }
            }
            let probed = model.is_some();
            if !probed && refuted(i) { continue; }
            if !probed && (!q.no || self.method != Method::Retained) {
                model = self.decision(i, q, &mut full, "full");
            }
            let hit = model.is_some();
            if let Some((mut env, state)) = model {
                // Restore the independent prefix bits from a member of this class.
                if let Some(&m) = job.members.first() {
                    for &(bit, b) in &self.envs[m] { env[bit as usize] = b; }
                }
                self.witness.lock().unwrap()[i].get_or_insert((env, state));
                self.hits.lock().unwrap()[i] = Some(true);
            } else if q.no && self.method == Method::Retained {
                let mut hits = self.hits.lock().unwrap();
                if hits[i] != Some(true) { hits[i] = None; }
            }
            self.how.lock().unwrap()[i].push(if probed { 's' } else if q.no && self.method == Method::Retained { '?' } else if hit { 'E' } else { 'e' });
        }
        time += full.time;
        Some((peak.max(full.bdd.peak), time))
    }
}
