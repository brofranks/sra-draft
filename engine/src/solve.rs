//! Every query of a spec answered by the cheapest sufficient means: the forward screen and the
//! backward check first, then backward questions per group of prefix classes.
//!
//! The realizable predicate values (the signatures of [`classes`]) are grouped by the values
//! of the predicates some edge reads, and each group is asked with those fixed
//! ([`Spec::specialize`]). A query is asked only in groups some candidate fact admits, groups
//! open for the most queries first, until one gives it a witness; groups run in parallel, and
//! groups equal to one already taken are skipped. Groups with cycles or ties are asked the
//! same way (see [`crate::goal`]).

use std::collections::{HashMap, HashSet};
use std::sync::Mutex;
use std::sync::atomic::{AtomicUsize, Ordering};

use crate::bdd::stack;
use crate::goal::{Answer, Goals, Times};
use crate::screen::{Backward, Candidate, WIDE, screen};
use crate::spec::{Edge, Lit, Query, Spec, classes};

/// The answers to a spec's queries and how they were reached.
#[derive(Debug, Default)]
pub struct Solution {
    /// Per query, a decision or an inconclusive full-region check.
    pub answers: Vec<Option<bool>>,
    /// Per query, how it was decided: `f` forward screen, `b` backward check on the whole
    /// spec, and per group asked `B` backward check, `s` a small region, `e` or `E` exact
    /// questions (without or with a witness), and `?` an inconclusive group.
    /// Repeated letters carry counts.
    pub how: Vec<String>,
    /// Groups, groups asked, and the largest store.
    pub groups: usize,
    pub asked: usize,
    pub peak: usize,
    /// The most assumption and priority bits a group allocated, and the most one of its
    /// blocks joined.
    pub width: (u32, usize),
    /// The largest cut router and rank counts among groups reached.
    pub cut: (usize, usize),
    /// Per satisfiable query, one admitted environment where it holds and a stable state there
    /// that satisfies it, for checking against the concrete semantics. A `no` query's state
    /// is empty, since none exists.
    pub witness: Vec<Option<(Vec<bool>, Vec<(usize, Vec<bool>)>)>>,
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
    spec: &'a Spec,
    queries: &'a [Query],
    budget: Option<u32>,
    sigs: Vec<Vec<bool>>,
    /// Per signature, an environment of its class (see [`classes`]).
    envs: Vec<Vec<Lit>>,
    /// Per query, its candidate facts (`None` when the screen bounds nothing).
    facts: Vec<Option<Vec<Candidate>>>,
    hits: Mutex<Vec<Option<bool>>>,
    witness: Mutex<Vec<Option<(Vec<bool>, Vec<(usize, Vec<bool>)>)>>>,
    how: Mutex<Vec<String>>,
    taken: Mutex<HashSet<Vec<Edge>>>,
    /// The backward check of the whole spec, which groups refit.
    back: Backward,
}

/// The answers to `queries` within the admitted environments with at most `budget` failures,
/// on `threads` workers.
pub fn solve(spec: &Spec, queries: &[Query], budget: Option<u32>, threads: usize) -> Solution {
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
    let (sigs, envs) = classes(spec).into_iter().unzip();
    lap("classes", &mut ms);
    let shared = Shared { spec, queries, budget, sigs, envs, facts, hits: Mutex::new(vec![Some(false); queries.len()]), witness: Mutex::new(vec![None; queries.len()]), how: Mutex::new(how), taken: Mutex::new(HashSet::new()), back };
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
    for job in &mut jobs {
        job.open = (0..queries.len()).filter(|&i| shared.open(i, job)).collect();
    }
    jobs.sort_by_key(|j| std::cmp::Reverse(j.open.len()));
    let (next, asked, peak) = (AtomicUsize::new(0), AtomicUsize::new(0), AtomicUsize::new(0));
    let stats = Mutex::new(((0u32, 0usize), (0usize, 0usize), Times::default()));
    std::thread::scope(|scope| {
        for _ in 0..threads.max(1) {
            std::thread::Builder::new().stack_size(stack(spec.order.len())).spawn_scoped(scope, || {
                while let Some(job) = jobs.get(next.fetch_add(1, Ordering::Relaxed)) {
                    let ask: Vec<usize> = {
                        let h = shared.hits.lock().unwrap();
                        job.open.iter().copied().filter(|&i| h[i] != Some(true)).collect()
                    };
                    if let Some((p, w, c, t)) = (!ask.is_empty()).then(|| shared.group(job, &ask)).flatten() {
                        asked.fetch_add(1, Ordering::Relaxed);
                        peak.fetch_max(p, Ordering::Relaxed);
                        let (width, cut, time) = &mut *stats.lock().unwrap();
                        *width = (width.0.max(w.0), width.1.max(w.1));
                        *cut = (cut.0.max(c.0), cut.1.max(c.1));
                        *time += t;
                    }
                }
            }).unwrap();
        }
    });
    lap("groups", &mut ms);
    let how = shared.how.into_inner().unwrap().iter().map(|h| counted(h)).collect();
    let (width, cut, time) = stats.into_inner().unwrap();
    Solution {
        answers: shared.hits.into_inner().unwrap(),
        witness: shared.witness.into_inner().unwrap(),
        ms,
        how,
        groups: jobs.len(),
        asked: asked.into_inner(),
        peak: peak.into_inner(),
        width,
        cut,
        time,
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
    /// Whether query `i` may hold in `job`: some candidate fact is realizable among its members.
    fn open(&self, i: usize, job: &Job) -> bool {
        self.facts[i].as_ref().is_none_or(|fs| fs.iter().any(|f| job.members.iter().any(|&m| f.pred.iter().all(|&(k, b)| self.sigs[m][k as usize] == b))))
    }

    /// Asks queries `ask` in `job`, recording witnesses, with the store's peak and the
    /// group's width, cut counts, and timings, or `None` when an equal group was taken.
    fn group(&self, job: &Job, ask: &[usize]) -> Option<(usize, (u32, usize), (usize, usize), Times)> {
        let spec = self.spec;
        let special = spec.specialize(&job.fixed);
        // Groups with equal specialized edges have equal answers.
        if !self.taken.lock().unwrap().insert(special.edges.clone()) {
            return None;
        }
        // With this group's predicates fixed, cases they guard may become sure deliveries.
        // The check runs only for queries small regions leave without a witness.
        let back = std::cell::OnceCell::new();
        let refuted = |i: usize| {
            let Some(q) = self.queries[i].atom() else { return false };
            let r = back.get_or_init(|| self.back.refit(&special, &job.fixed, &assumed(spec, self.budget))).refutes(q);
            if r {
                self.how.lock().unwrap()[i].push('B');
            }
            r
        };
        eprintln!("phase=setup");
        let mut goals = Goals::new(&special, self.budget);
        eprintln!("setup_ms={:.3}", goals.time.setup.as_secs_f64() * 1e3);
        for &i in ask {
            if self.hits.lock().unwrap()[i] == Some(true) {
                continue;
            }
            // Candidate facts realizable in this group.
            let refs: Option<Vec<&Candidate>> = self.facts[i].as_ref().map(|fs| fs.iter().filter(|f| job.members.iter().any(|&m| f.pred.iter().all(|&(k, b)| self.sigs[m][k as usize] == b))).collect());
            let q = &self.queries[i];
            let small = goals.search_small(q, refs.as_deref());
            if small.is_none() && refuted(i) {
                continue;
            }
            let probed = small.is_some();
            let class = &self.envs[job.members[0]];
            let model = small.map(Answer::Sat).unwrap_or_else(|| goals.search_whole(q, refs.as_deref(), class));
            let path = match model {
                Answer::Sat(path) => Some(path),
                Answer::Unsat => None,
                Answer::Unknown => {
                    // A witness in another group still decides the whole query.
                    let mut hits = self.hits.lock().unwrap();
                    if hits[i] != Some(true) {
                        hits[i] = None;
                    }
                    self.how.lock().unwrap()[i].push('?');
                    continue;
                }
            };
            let hit = path.is_some();
            // A witness is recorded at once, so that no other group asks for it again.
            if let Some(mut path) = path && self.witness.lock().unwrap()[i].is_none() {
                let start = std::time::Instant::now();
                // The specialized spec reads none of the bits its predicates and assume read.
                // Supply them from the environment of the group's first member.
                path.extend(class.iter().map(|&(i, b)| (goals.eng.level(i), b)));
                eprintln!("phase=state");
                let (mut env, state) = goals.state(&path);
                env.truncate(spec.bits as usize);
                // An answer of a `no` query is environments only, with no state to show.
                let state = if q.no { Vec::new() } else { state.expect("a consistent valuation settles") };
                goals.time.witness += start.elapsed();
                self.witness.lock().unwrap()[i].get_or_insert((env, state));
            }
            if hit {
                self.hits.lock().unwrap()[i] = Some(true);
            }
            self.how.lock().unwrap()[i].push(if probed { 's' } else if hit { 'E' } else { 'e' });
        }
        Some((goals.eng.bdd.peak, goals.width(), cut_counts(&goals.eng.cut), goals.time))
    }
}

/// The numbers of routers and ranks in a cut.
pub fn cut_counts(cut: &[Vec<usize>]) -> (usize, usize) {
    (cut.iter().filter(|r| !r.is_empty()).count(), cut.iter().map(Vec::len).sum())
}
