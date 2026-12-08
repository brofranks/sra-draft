//! Search modulo routing: decisions on environment bits and on the records of cut routers,
//! propagation by three-valued simulation, and clauses learned from minimized conflicts.
//!
//! This is the routing analogue of SAT modulo monotonic theories. Selection is not monotone
//! in the environment, so instead of an under- and an over-approximating graph the theory
//! evaluates the network once in Kleene's three-valued logic: unknown environment bits stay
//! unknown, and every operation is known exactly when all completions agree.
//!
//! Given the cut routers' records, every other group is worsening (strictly increasing), so
//! iteration from "no routes" converges to its unique stable state under any fair schedule.
//! The three-valued iteration widens a bit to unknown after it changed `WIDEN` times, so it
//! terminates in a box of states mapped into itself by the concrete best response. The
//! concrete run from "no routes" along the same schedule stays inside the box, so the
//! unique stable state for every completion lies inside it: known bits are sound.
//!
//! Conflicts are a query known false, a cut router whose best offer is known to differ from
//! its record, a failed `assume` line, or the failure budget exceeded. A conflict is stated
//! over the decisions alone, minimized by deletion (drop a decision, propagate again, keep
//! it out if the conflict remains), and learned as a clause; the search backjumps to the
//! second-latest decision of the clause.

use std::time::Instant;

use crate::net::{Net, Query};
use crate::rec::{self, Plan};
use crate::route::{self, Alg, Conc, Tern};

/// Changes of one router's record before its changing bits are widened to unknown.
const WIDEN: usize = 8;

/// A three-valued record per router.
pub type State = Vec<Vec<Option<bool>>>;

/// What one search did.
#[derive(Default, Debug, Clone)]
pub struct Stats {
    pub decisions: usize,
    pub conflicts: usize,
    pub sims: usize,
    pub evals: usize,
    pub learned_lits: usize,
    pub ms_sim: f64,
}

/// Iterates every router except the cut ones from "no routes" under `env`, with the cut
/// routers' records taken from `guess`, and returns the state and the number of router
/// evaluations. In `Tern`, bits that keep changing are widened to unknown.
pub fn simulate<A: Alg>(a: &mut A, net: &Net, cut: &[bool], guess: &[Vec<A::T>], widen: Option<A::T>) -> (Vec<Vec<A::T>>, usize) {
    let s = &net.schema;
    let mut state: Vec<Vec<A::T>> = (0..net.routers).map(|v| if cut[v] { guess[v].clone() } else { route::none(a, s) }).collect();
    let mut changes = vec![0usize; net.routers];
    let mut queued: Vec<bool> = cut.iter().map(|c| !c).collect();
    let mut work: std::collections::VecDeque<usize> = (0..net.routers).filter(|&v| !cut[v]).collect();
    let mut evals = 0;
    while let Some(v) = work.pop_front() {
        queued[v] = false;
        evals += 1;
        let o = route::offers(a, net, v, &state);
        let mut r = route::select(a, s, &o);
        if r == state[v] {
            continue;
        }
        changes[v] += 1;
        if let Some(u) = widen.filter(|_| changes[v] > WIDEN) {
            r.iter_mut().zip(&state[v]).filter(|(x, y)| x != y).for_each(|(x, _)| *x = u);
            if r == state[v] {
                continue;
            }
        } else {
            assert!(changes[v] <= 64 * net.routers + 64, "no fixpoint in a worsening group");
        }
        state[v] = r;
        for &k in &net.out[v] {
            let d = net.edges[k].dst;
            if !cut[d] && !queued[d] {
                queued[d] = true;
                work.push_back(d);
            }
        }
    }
    (state, evals)
}

/// Whether every stable route is monotone in the environment: records hold only key
/// fields, every environment bit is a failure bit, origins do not read the environment,
/// and every edge is isotone (a preferred sender route gives a preferred or equal offer,
/// no route being the least preferred) and monotone in each environment bit (setting it
/// gives a preferred or equal offer). The unique stable state is then monotone in the set
/// of true environment bits, so the states with unknown bits all true and all false bound
/// it from both sides.
pub fn monotone(net: &Net) -> bool {
    use crate::bdd::{Bdd, FALSE};
    use crate::route::Bdds;
    let s = &net.schema;
    let keyed: u32 = s.key.iter().map(|&(f, _)| s.widths[f]).sum();
    if keyed + 1 != s.width || net.fail.len() != net.env as usize || !net.assume.is_empty() {
        return false;
    }
    if net.origins.iter().any(|o| o.bits.iter().any(|b| matches!(b, crate::net::Val::Env(..)))) {
        return false;
    }
    let mut bdd = Bdd::default();
    // An origin stays offered when a link comes up.
    let born = net.origins.iter().all(|o| {
        let g = route::origin(&mut Bdds(&mut bdd), s, o)[0];
        bdd.support(g).into_iter().all(|v| {
            let (lo, hi) = (bdd.restrict(g, v, false), bdd.restrict(g, v, true));
            bdd.diff(lo, hi) == FALSE
        })
    });
    if !born {
        return false;
    }
    let x = route::vars(&mut bdd, s, 0);
    let y = route::vars(&mut bdd, s, 1);
    let reach = rec::reach(&mut bdd, net);
    let reach_y = bdd.relabel(reach, &|v| if v >= route::ROUTE { v + 1 } else { v });
    // At least as preferred: `x` is a route, and `y` is no route or not preferred to `x`.
    let geq = |a: &mut Bdds, p: &[crate::bdd::Node], q: &[crate::bdd::Node]| {
        let b = route::better(a, s, q, p);
        let nb = a.not(b);
        let nq = a.not(q[0]);
        let ok = a.or(nq, nb);
        let any = a.and(p[0], ok);
        a.or(any, nq)
    };
    net.edges.iter().all(|e| {
        let mut a = Bdds(&mut bdd);
        let ox = route::transfer(&mut a, s, &x, &e.cases);
        let oy = route::transfer(&mut a, s, &y, &e.cases);
        let pre = geq(&mut a, &x, &y);
        let post = geq(&mut a, &ox, &oy);
        let both = a.and(reach, reach_y);
        let cond = a.and(pre, both);
        let np = a.not(post);
        let iso = a.and(cond, np) == FALSE;
        let mut vars: Vec<u32> = ox.iter().flat_map(|&b| a.0.support(b)).filter(|&v| v < net.env).collect();
        vars.sort_unstable();
        vars.dedup();
        let up = vars.into_iter().all(|v| {
            let hi: Vec<_> = ox.iter().map(|&b| a.0.restrict(b, v, true)).collect();
            let lo: Vec<_> = ox.iter().map(|&b| a.0.restrict(b, v, false)).collect();
            let g = geq(&mut a, &hi, &lo);
            let ng = a.not(g);
            a.and(ng, reach) == FALSE
        });
        iso && up
    })
}

/// The value of route predicate `tests` (negated unless `holds`) on every record between
/// `lo` (most preferred) and `hi` (least preferred) of a key-only schema, if they agree.
fn between(net: &Net, lo: &[bool], hi: &[bool], tests: &[crate::net::Test], holds: bool) -> Option<bool> {
    let s = &net.schema;
    let at = |r: &[bool]| {
        let mut c = Conc(&[]);
        route::holds(&mut c, s, r, tests) == holds
    };
    if lo == hi {
        return Some(at(lo));
    }
    let want = at(lo);
    if !lo[0] || at(hi) != want {
        return if !lo[0] { Some(want) } else { None };
    }
    // Every record no more preferred than `lo` and no less preferred than `hi`.
    let w = s.width as usize;
    if w > 17 {
        return None;
    }
    let mut c = Conc(&[]);
    for bits in 0u32..1 << (w - 1) {
        let mut r = vec![true];
        r.extend((0..w - 1).map(|i| bits >> i & 1 == 1));
        let after_lo = !route::better(&mut c, s, &r, lo);
        let before_hi = !hi[0] || !route::better(&mut c, s, hi, &r);
        if after_lo && before_hi && at(&r) != want {
            return None;
        }
    }
    Some(want)
}

/// The outcome of propagating one assignment.
enum Prop {
    /// Assignments implied by budget, clauses, and agreement, as variable and value.
    Fine(Vec<(usize, bool)>),
    Conflict,
}

pub struct Search<'a> {
    pub net: &'a Net,
    q: &'a Query,
    budget: Option<usize>,
    cut: Vec<bool>,
    /// The variable of bit 0 of each cut router's record; environment bits are `0..env`.
    first: Vec<usize>,
    /// Per variable past the environment, its router and bit.
    bits: Vec<(usize, usize)>,
    fail: Vec<bool>,
    clauses: Vec<Vec<(usize, bool)>>,
    act: Vec<f64>,
    inc: f64,
    /// The query's value the search is after: `true` for `some`, `false` for `no`.
    want: bool,
    pub stats: Stats,
    /// Whether propagation uses two concrete completions (unknown links up, unknown links
    /// down) as bounds on every route, as SAT modulo monotonic theories does: see
    /// [`monotone`].
    pub bounds: bool,
    /// A known solution, to catch an unsound learned clause (a debugging aid).
    pub truth: Option<Vec<Option<bool>>>,
    /// The full assignment of the last witness.
    pub found: Option<Vec<Option<bool>>>,
}

impl<'a> Search<'a> {
    pub fn new(net: &'a Net, plan: &Plan, q: &'a Query, budget: Option<usize>) -> Self {
        let w = net.schema.width as usize;
        let env = net.env as usize;
        let mut first = vec![usize::MAX; net.routers];
        let mut bits = Vec::new();
        for v in (0..net.routers).filter(|&v| plan.cut[v]) {
            first[v] = env + bits.len();
            bits.extend((0..w).map(|b| (v, b)));
        }
        let mut fail = vec![false; env];
        net.fail.iter().for_each(|&e| fail[e as usize] = true);
        let n = env + bits.len();
        Search { net, q, budget, cut: plan.cut.clone(), first, bits, fail, clauses: Vec::new(), act: vec![0.0; n], inc: 1.0, want: !q.no, stats: Stats::default(), truth: None, found: None, bounds: monotone(net) && plan.cut.iter().all(|c| !c) }
    }

    fn vars(&self) -> usize {
        self.net.env as usize + self.bits.len()
    }

    /// Simulates under `val` and returns the state and the query's three-valued value.
    fn sim(&mut self, val: &[Option<bool>]) -> (State, Option<bool>) {
        if self.bounds {
            return self.bound(val);
        }
        let t = Instant::now();
        let env = self.net.env as usize;
        let w = self.net.schema.width as usize;
        let guess: State = (0..self.net.routers).map(|v| if self.cut[v] { val[self.first[v]..self.first[v] + w].to_vec() } else { Vec::new() }).collect();
        let mut a = Tern(&val[..env]);
        let (state, evals) = simulate(&mut a, self.net, &self.cut, &guess, Some(None));
        let qv = rec::query(&mut a, self.net, self.q, &state);
        self.stats.sims += 1;
        self.stats.evals += evals;
        self.stats.ms_sim += t.elapsed().as_secs_f64() * 1e3;
        (state, qv)
    }

    /// The bounds of [`monotone`] specs: the states with unknown bits all true (most
    /// preferred routes) and all false, the query read off every record between them, and
    /// a three-valued state where the bounds agree.
    fn bound(&mut self, val: &[Option<bool>]) -> (State, Option<bool>) {
        let t = Instant::now();
        let env = self.net.env as usize;
        let none: Vec<Vec<bool>> = vec![Vec::new(); self.net.routers];
        let up: Vec<bool> = val[..env].iter().map(|x| x.unwrap_or(true)).collect();
        let down: Vec<bool> = val[..env].iter().map(|x| x.unwrap_or(false)).collect();
        let (lo, e1) = simulate(&mut Conc(&up), self.net, &self.cut, &none, None);
        let (hi, e2) = simulate(&mut Conc(&down), self.net, &self.cut, &none, None);
        let mut any = Some(false);
        for term in &self.q.dnf {
            let mut all = Some(true);
            for at in term {
                let x = between(self.net, &lo[at.router], &hi[at.router], &at.tests, at.holds);
                all = Tern(&[]).and(all, x);
            }
            any = Tern(&[]).or(any, all);
        }
        let state = lo.iter().zip(&hi).map(|(l, h)| l.iter().zip(h).map(|(&a, &b)| (a == b).then_some(a)).collect()).collect();
        self.stats.sims += 1;
        self.stats.evals += e1 + e2;
        self.stats.ms_sim += t.elapsed().as_secs_f64() * 1e3;
        (state, any)
    }

    /// MonoSAT's decision heuristic for reachability, generalized: in the most preferred
    /// completion, follow the selected offers back from each atom whose value there is not
    /// the one wanted, and decide the first undecided link on that path down. A wanted atom
    /// asks for a less preferred route there, so removing a link of the best path is the
    /// step toward it. Without such a link, the activity order decides.
    fn guide(&mut self, val: &[Option<bool>]) -> Option<(usize, bool)> {
        let env = self.net.env as usize;
        let s = &self.net.schema;
        let up: Vec<bool> = val[..env].iter().map(|x| x.unwrap_or(true)).collect();
        let none: Vec<Vec<bool>> = vec![Vec::new(); self.net.routers];
        let mut c = Conc(&up);
        let (lo, _) = simulate(&mut c, self.net, &self.cut, &none, None);
        let want = self.want;
        for term in &self.q.dnf {
            for at in term {
                let ok = (route::holds(&mut c, s, &lo[at.router], &at.tests) == at.holds) == want;
                if ok {
                    continue;
                }
                let mut v = at.router;
                for _ in 0..self.net.routers {
                    if !lo[v][0] || self.net.born[v].iter().any(|&k| route::origin(&mut c, s, &self.net.origins[k]) == lo[v]) {
                        break;
                    }
                    let Some(&k) = self.net.into[v].iter().find(|&&k| route::transfer(&mut c, s, &lo[self.net.edges[k].src], &self.net.edges[k].cases) == lo[v]) else { break };
                    let e = &self.net.edges[k];
                    let read: Vec<u32> = e.cases.iter().flat_map(|cs| cs.guard.iter().flatten()).filter_map(|t| if let crate::net::Test::Env(x, _) = t { Some(*x) } else { None }).collect();
                    if let Some(&x) = read.iter().find(|&&x| val[x as usize].is_none()) {
                        return Some((x as usize, false));
                    }
                    v = e.src;
                }
            }
        }
        None
    }

    /// Propagates `val` to a fixpoint of clauses, budget, `assume` lines, the query, and
    /// agreement of cut routers, extending `val` with what is implied.
    fn propagate(&mut self, val: &mut [Option<bool>]) -> Prop {
        let mut implied = Vec::new();
        let env = self.net.env as usize;
        loop {
            // Clauses, to a fixpoint.
            let mut changed = true;
            while changed {
                changed = false;
                for c in &self.clauses {
                    let mut open = None;
                    let mut count = 0;
                    let mut sat = false;
                    for &(x, b) in c {
                        match val[x] {
                            Some(y) if y == b => {
                                sat = true;
                                break;
                            }
                            Some(_) => {}
                            None => {
                                count += 1;
                                open = Some((x, b));
                            }
                        }
                    }
                    if sat {
                        continue;
                    }
                    match (count, open) {
                        (0, _) => return Prop::Conflict,
                        (1, Some((x, b))) => {
                            val[x] = Some(b);
                            implied.push((x, b));
                            changed = true;
                        }
                        _ => {}
                    }
                }
            }
            // Budget: at most `k` failure bits false.
            if let Some(k) = self.budget {
                let down = self.net.fail.iter().filter(|&&e| val[e as usize] == Some(false)).count();
                if down > k {
                    return Prop::Conflict;
                }
                if down == k {
                    for &e in &self.net.fail {
                        if val[e as usize].is_none() {
                            val[e as usize] = Some(true);
                            implied.push((e as usize, true));
                        }
                    }
                }
            }
            let empty = vec![Some(false); self.net.schema.width as usize];
            let mut a = Tern(&val[..env]);
            if self.net.assume.iter().any(|g| route::guard(&mut a, &self.net.schema, &empty, g) == Some(false)) {
                return Prop::Conflict;
            }
            let (state, qv) = self.sim(val);
            if qv == Some(!self.want) {
                return Prop::Conflict;
            }
            // Agreement: a cut router's record equals its best offer.
            let mut more = false;
            for v in (0..self.net.routers).filter(|&v| self.cut[v]) {
                let mut a = Tern(&val[..env]);
                let o = route::offers(&mut a, self.net, v, &state);
                let best = route::select(&mut a, &self.net.schema, &o);
                for (b, x) in best.into_iter().enumerate() {
                    let Some(x) = x else { continue };
                    let var = self.first[v] + b;
                    match val[var] {
                        Some(y) if y != x => {
                            return Prop::Conflict;
                        }
                        Some(_) => {}
                        None => {
                            val[var] = Some(x);
                            implied.push((var, x));
                            more = true;
                        }
                    }
                }
            }
            if !more {
                return Prop::Fine(implied);
            }
        }
    }

    /// Three-valued strength at a partial environment: the fraction of non-cut routers
    /// whose valid bit is known, whose whole record is known, and the query's value.
    pub fn strength(&mut self, env: &[Option<bool>]) -> (f64, f64, Option<bool>) {
        let mut val = env.to_vec();
        val.resize(self.vars(), None);
        let (state, qv) = self.sim(&val);
        let free: Vec<usize> = (0..self.net.routers).filter(|&v| !self.cut[v]).collect();
        let n = free.len().max(1) as f64;
        let valid = free.iter().filter(|&&v| state[v][0].is_some()).count() as f64 / n;
        let whole = free.iter().filter(|&&v| state[v].iter().all(Option::is_some)).count() as f64 / n;
        (valid, whole, qv)
    }

    /// Whether the decisions `lits` alone propagate to a conflict.
    fn conflicts(&mut self, lits: &[(usize, bool)]) -> bool {
        let mut val = vec![None; self.vars()];
        lits.iter().for_each(|&(x, b)| val[x] = Some(b));
        matches!(self.propagate(&mut val), Prop::Conflict)
    }

    /// A concrete witness for a full environment, if the cut records it implies are stable
    /// and the query holds: the stable state is computed concretely from "no routes".
    fn certify(&self, val: &[Option<bool>]) -> Option<Vec<bool>> {
        let env: Vec<bool> = val[..self.net.env as usize].iter().map(|x| x.expect("a full environment")).collect();
        let w = self.net.schema.width as usize;
        let guess: Vec<Vec<bool>> = (0..self.net.routers).map(|v| if self.cut[v] { val[self.first[v]..self.first[v] + w].iter().map(|x| x.unwrap_or(false)).collect() } else { Vec::new() }).collect();
        let mut a = Conc(&env);
        let (state, _) = simulate(&mut a, self.net, &self.cut, &guess, None);
        let all: Vec<usize> = (0..self.net.routers).collect();
        let ok = route::stable(self.net, &env, &state, &all) && rec::query(&mut a, self.net, self.q, &state) == self.want;
        let mut b = crate::bdd::Bdd::default();
        let h = route::admitted(&mut b, self.net, self.budget);
        (ok && b.eval(h, |x| env[x as usize])).then_some(env)
    }

    /// Searches for an admitted environment (with records for the cut routers) where the
    /// query holds (`some`) or fails (`no`, exact only without cut routers).
    pub fn run(&mut self) -> Option<Vec<bool>> {
        self.run_from(&[])
    }

    /// As [`Search::run`], with `fixed` assigned before any decision.
    pub fn run_from(&mut self, fixed: &[(usize, bool)]) -> Option<Vec<bool>> {
        let n = self.vars();
        let mut val: Vec<Option<bool>> = vec![None; n];
        fixed.iter().for_each(|&(x, b)| {
            val[x] = Some(b);
            self.clauses.push(vec![(x, b)]);
        });
        // The trail: variable, value, and whether it was a decision.
        let mut trail: Vec<(usize, bool, bool)> = Vec::new();
        loop {
            match self.propagate(&mut val) {
                Prop::Fine(imp) => {
                    trail.extend(imp.into_iter().map(|(x, b)| (x, b, false)));
                    // Complete by default phases once the query is settled.
                    let (_, qv) = self.sim(&val);
                    if qv == Some(self.want) || val.iter().all(Option::is_some) {
                        let mut full = val.clone();
                        for x in 0..self.net.env as usize {
                            full[x] = full[x].or(Some(self.fail[x]));
                        }
                        if let Some(w) = self.certify(&full) {
                            self.found = Some(full);
                            return Some(w);
                        }
                    }
                    let guided = if self.bounds { self.guide(&val) } else { None };
                    if let Some((x, b)) = guided {
                        self.stats.decisions += 1;
                        val[x] = Some(b);
                        trail.push((x, b, true));
                        continue;
                    }
                    let Some(x) = (0..n).filter(|&x| val[x].is_none()).max_by(|&p, &q| self.act[p].total_cmp(&self.act[q]).then(q.cmp(&p))) else {
                        // Full but uncertified: block the decisions.
                        let d: Vec<(usize, bool)> = trail.iter().filter(|t| t.2).map(|t| (t.0, t.1)).collect();
                        if !self.learn(d, &mut val, &mut trail) {
                            return None;
                        }
                        continue;
                    };
                    let b = if x < self.net.env as usize { self.fail[x] } else { false };
                    self.stats.decisions += 1;
                    val[x] = Some(b);
                    trail.push((x, b, true));
                }
                Prop::Conflict => {
                    self.stats.conflicts += 1;
                    // What the failed propagation implied is on no trail entry; drop it.
                    val.iter_mut().for_each(|x| *x = None);
                    trail.iter().for_each(|t| val[t.0] = Some(t.1));
                    let mut keep: Vec<(usize, bool)> = trail.iter().filter(|t| t.2).map(|t| (t.0, t.1)).collect();
                    let mut i = keep.len();
                    while i > 0 {
                        i -= 1;
                        let mut fewer = keep.clone();
                        fewer.remove(i);
                        if self.conflicts(&fewer) {
                            keep = fewer;
                        }
                    }
                    if !self.learn(keep, &mut val, &mut trail) {
                        return None;
                    }
                }
            }
        }
    }

    /// Learns the clause excluding decisions `keep` (in trail order), backjumps to before
    /// its last decision, and asserts that decision's negation; `false` if `keep` is empty.
    fn learn(&mut self, keep: Vec<(usize, bool)>, val: &mut [Option<bool>], trail: &mut Vec<(usize, bool, bool)>) -> bool {
        let Some(&(last, b)) = keep.last() else { return false };
        self.stats.learned_lits += keep.len();
        for &(x, _) in &keep {
            self.act[x] += self.inc;
        }
        self.inc *= 1.05;
        let clause: Vec<(usize, bool)> = keep.iter().map(|&(x, b)| (x, !b)).collect();
        if let Some(w) = &self.truth {
            assert!(!keep.iter().all(|&(x, b)| w[x] == Some(b)), "a learned clause excludes a known solution: {keep:?}");
        }
        self.clauses.push(clause);
        // Backjump: undo everything from the decision of `last`.
        let at = trail.iter().position(|t| t.0 == last && t.2).expect("the clause's decisions are on the trail");
        for t in trail.drain(at..) {
            val[t.0] = None;
        }
        // The rest of `keep` is still assigned, so the clause asserts the negation.
        val[last] = Some(!b);
        trail.push((last, !b, false));
        true
    }
}
