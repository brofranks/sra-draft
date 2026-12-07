//! Rank-free solving: a BDD core that projects whole environment sets, and a circuit core
//! that hands cyclic residues to SAT.
//!
//! Both cores share one plan. An edge *worsens* when every route it offers is strictly less
//! preferred than the sender's route, checked symbolically over a generic sender record. A
//! strongly connected group of routers joined only by worsening edges has exactly one stable
//! state per input, reached by iterating from "no routes"; the cores iterate there. Any cycle
//! through a non-worsening edge passes a *cut* router, whose record is a guess constrained to
//! agree with its computed best offer.
//!
//! Demand: a query evaluates the routers it reads and their upstream cone, plus every router
//! in a group that can lack a stable state (one with a non-worsening cycle) and its cone,
//! since such a group can remove environments from the answer without being read. Groups of
//! worsening edges outside the cone always have a stable state and are skipped.

use std::time::Instant;

use crate::bdd::{Bdd, FALSE, Node, TRUE};
use crate::expr::{Expr, Store};
use crate::net::{Net, Query};
use crate::route::{self, Alg, Bdds, Conc, Exprs};
use crate::sat::{Cnf, SatTime};

/// Variable level where the worsening check places its generic sender record.
const SCRATCH: u32 = 1 << 24;

/// The strongly connected components of `adj` restricted to `alive`, sinks first.
fn sccs(adj: &[Vec<usize>], alive: &[bool]) -> Vec<Vec<usize>> {
    const NONE: usize = usize::MAX;
    let n = adj.len();
    let (mut index, mut low, mut on) = (vec![NONE; n], vec![0; n], vec![false; n]);
    let (mut stack, mut comps, mut next) = (Vec::new(), Vec::new(), 0);
    for root in (0..n).filter(|&v| alive[v]) {
        if index[root] != NONE {
            continue;
        }
        let mut frames = vec![(root, 0)];
        index[root] = next;
        low[root] = next;
        next += 1;
        stack.push(root);
        on[root] = true;
        while let Some(&mut (v, ref mut k)) = frames.last_mut() {
            if let Some(&w) = adj[v].get(*k) {
                *k += 1;
                if !alive[w] {
                    continue;
                }
                if index[w] == NONE {
                    index[w] = next;
                    low[w] = next;
                    next += 1;
                    stack.push(w);
                    on[w] = true;
                    frames.push((w, 0));
                } else if on[w] {
                    low[v] = low[v].min(index[w]);
                }
                continue;
            }
            frames.pop();
            if let Some(&(p, _)) = frames.last() {
                low[p] = low[p].min(low[v]);
            }
            if low[v] == index[v] {
                let mut comp = Vec::new();
                while let Some(w) = stack.pop() {
                    on[w] = false;
                    comp.push(w);
                    if w == v {
                        break;
                    }
                }
                comps.push(comp);
            }
        }
    }
    comps
}

/// The routers a query reads, the routers that can lack a stable state, and the cut.
pub struct Plan {
    /// Per edge, whether it strictly worsens every route it offers.
    pub worse: Vec<bool>,
    pub cut: Vec<bool>,
    /// Routers in a group with a cycle through a non-worsening edge.
    pub unsure: Vec<bool>,
}

impl Plan {
    pub fn new(net: &Net) -> Self {
        let s = &net.schema;
        let mut bdd = Bdd::default();
        let generic: Vec<Node> = (0..s.width).map(|i| bdd.lit(SCRATCH + i, true)).collect();
        let worse = net
            .edges
            .iter()
            .map(|e| {
                let mut a = Bdds(&mut bdd);
                let out = route::transfer(&mut a, s, &generic, &e.cases);
                let worse = route::better(&mut a, s, &generic, &out);
                a.0.diff(out[0], worse) == FALSE
            })
            .collect::<Vec<_>>();
        let n = net.routers;
        let mut adj = vec![Vec::new(); n];
        for e in &net.edges {
            adj[e.src].push(e.dst);
        }
        let inner = |alive: &[bool], comp: &[usize]| {
            let mut mine = vec![false; n];
            comp.iter().for_each(|&v| mine[v] = true);
            net.edges
                .iter()
                .zip(&worse)
                .filter(|(e, w)| !**w && mine[e.src] && mine[e.dst] && alive[e.src] && alive[e.dst])
                .map(|(e, _)| (e.src, e.dst))
                .collect::<Vec<_>>()
        };
        let mut unsure = vec![false; n];
        let all = vec![true; n];
        for comp in sccs(&adj, &all) {
            if !inner(&all, &comp).is_empty() {
                comp.iter().for_each(|&v| unsure[v] = true);
            }
        }
        let mut cut = vec![false; n];
        loop {
            let alive: Vec<bool> = cut.iter().map(|c| !c).collect();
            let mut changed = false;
            for comp in sccs(&adj, &alive) {
                let bad = inner(&alive, &comp);
                if bad.is_empty() {
                    continue;
                }
                let mut score = vec![0usize; n];
                for (u, v) in bad {
                    score[u] += 1;
                    score[v] += 1;
                }
                let w = comp.iter().copied().max_by_key(|&v| (score[v], std::cmp::Reverse(v))).unwrap();
                cut[w] = true;
                changed = true;
            }
            if !changed {
                break;
            }
        }
        Plan { worse, cut, unsure }
    }

    /// The routers query `q` needs: what it reads, every router that can lack a stable
    /// state, and everything upstream of both.
    pub fn relevant(&self, net: &Net, q: &Query) -> Vec<bool> {
        let mut need = self.unsure.clone();
        q.dnf.iter().flatten().for_each(|a| need[a.router] = true);
        let mut pred = vec![Vec::new(); net.routers];
        for e in &net.edges {
            pred[e.dst].push(e.src);
        }
        let mut stack: Vec<usize> = (0..net.routers).filter(|&v| need[v]).collect();
        while let Some(v) = stack.pop() {
            for &u in &pred[v] {
                if !need[u] {
                    need[u] = true;
                    stack.push(u);
                }
            }
        }
        need
    }

    /// The groups of relevant routers, sources first, with cut routers' records treated as
    /// inputs when `cuts` is set.
    fn groups(&self, net: &Net, need: &[bool], cuts: bool) -> Vec<Vec<usize>> {
        let n = net.routers;
        let alive: Vec<bool> = (0..n).map(|v| need[v] && !(cuts && self.cut[v])).collect();
        let mut adj = vec![Vec::new(); n];
        for e in &net.edges {
            adj[e.src].push(e.dst);
        }
        let mut comps = sccs(&adj, &alive);
        comps.reverse();
        comps
    }
}

fn cyclic(net: &Net, comp: &[usize]) -> bool {
    comp.len() > 1 || net.edges.iter().any(|e| e.src == comp[0] && e.dst == comp[0])
}

fn query<A: Alg>(a: &mut A, net: &Net, q: &Query, state: &[Vec<A::T>]) -> A::T {
    let mut any = a.konst(false);
    for term in &q.dnf {
        let mut all = a.konst(true);
        for at in term {
            let x = route::holds(a, &net.schema, &state[at.router], &at.tests);
            let x = if at.holds { x } else { a.not(x) };
            all = a.and(all, x);
        }
        any = a.or(any, all);
    }
    any
}

/// What one evaluation did.
#[derive(Default, Debug)]
pub struct Stats {
    pub relevant: usize,
    pub cut: usize,
    pub guess_bits: usize,
    pub rounds: usize,
    /// Largest number of guessed routers joined in one elimination step.
    pub join: usize,
    pub peak: usize,
    pub sat: SatTime,
}

pub struct Answer {
    /// The environments answering the query (for `no` queries, those without a satisfying
    /// stable state), over variables `0..env`.
    pub set: Node,
    pub bdd: Bdd,
    pub stats: Stats,
}

/// The BDD core: the exact environment set of one query.
pub fn project(net: &Net, plan: &Plan, q: &Query, budget: Option<usize>) -> Answer {
    let s = &net.schema;
    let width = s.width;
    let need = plan.relevant(net, q);
    let mut bdd = Bdd::default();
    let mut stats = Stats { relevant: need.iter().filter(|&&b| b).count(), ..Stats::default() };
    let guessed: Vec<usize> = (0..net.routers).filter(|&v| need[v] && plan.cut[v]).collect();
    let mut owner = Vec::new();
    let mut state: Vec<Vec<Node>> = vec![Vec::new(); net.routers];
    for (k, &c) in guessed.iter().enumerate() {
        let base = net.env + k as u32 * width;
        state[c] = (0..width).map(|i| bdd.lit(base + i, true)).collect();
        owner.push(c);
    }
    stats.cut = guessed.len();
    stats.guess_bits = guessed.len() * width as usize;
    for comp in plan.groups(net, &need, true) {
        let mut a = Bdds(&mut bdd);
        if !cyclic(net, &comp) {
            let o = route::offers(&mut a, net, comp[0], &state);
            state[comp[0]] = route::select(&mut a, s, &o);
            continue;
        }
        for &v in &comp {
            state[v] = route::none(&mut a, s);
        }
        let cap = 64 + 4 * comp.len();
        let mut round = 0;
        loop {
            round += 1;
            assert!(round <= cap, "no fixpoint after {cap} rounds in a worsening group");
            let next: Vec<Vec<Node>> = comp
                .iter()
                .map(|&v| {
                    let o = route::offers(&mut a, net, v, &state);
                    route::select(&mut a, s, &o)
                })
                .collect();
            let same = comp.iter().zip(&next).all(|(&v, r)| state[v] == *r);
            for (&v, r) in comp.iter().zip(next) {
                state[v] = r;
            }
            if same {
                break;
            }
        }
        stats.rounds = stats.rounds.max(round);
    }
    let mut factors = Vec::new();
    for &c in &guessed {
        let mut a = Bdds(&mut bdd);
        let o = route::offers(&mut a, net, c, &state);
        let best = route::select(&mut a, s, &o);
        factors.push(route::eq(&mut a, &state[c], &best));
    }
    let qf = query(&mut Bdds(&mut bdd), net, q, &state);
    let late: Vec<bool> = {
        let sup = bdd.support(qf);
        (0..guessed.len()).map(|k| sup.iter().any(|&x| x >= net.env && (x - net.env) / width == k as u32)).collect()
    };
    factors.push(qf);
    let routers_of = |bdd: &Bdd, f: Node| -> Vec<usize> {
        let mut r: Vec<usize> = bdd.support(f).into_iter().filter(|&x| x >= net.env).map(|x| ((x - net.env) / width) as usize).collect();
        r.dedup();
        r
    };
    let mut left: Vec<usize> = (0..guessed.len()).collect();
    while !left.is_empty() {
        let sups: Vec<Vec<usize>> = factors.iter().map(|&f| routers_of(&bdd, f)).collect();
        let (pick, _) = left
            .iter()
            .enumerate()
            .map(|(i, &k)| {
                let mut union: Vec<usize> = sups.iter().filter(|r| r.contains(&k)).flatten().copied().collect();
                union.sort_unstable();
                union.dedup();
                (i, (late[k], union.len()))
            })
            .min_by_key(|&(_, key)| key)
            .unwrap();
        let k = left.swap_remove(pick);
        let (mine, rest): (Vec<_>, Vec<_>) = factors.iter().zip(&sups).partition(|(_, r)| r.contains(&k));
        let mut join: Vec<usize> = mine.iter().flat_map(|(_, r)| r.iter().copied()).collect();
        join.sort_unstable();
        join.dedup();
        stats.join = stats.join.max(join.len());
        let mut f = TRUE;
        for &(&g, _) in &mine {
            f = bdd.and(f, g);
        }
        let base = net.env + k as u32 * width;
        let cube = bdd.cube(&(0..width).map(|i| (base + i, true)).collect::<Vec<_>>());
        let e = bdd.exists(f, cube);
        factors = rest.into_iter().map(|(&g, _)| g).collect();
        factors.push(e);
    }
    let h = route::admitted(&mut bdd, net, budget);
    let mut r = h;
    for f in factors {
        r = bdd.and(r, f);
    }
    let set = if q.no { bdd.diff(h, r) } else { r };
    stats.peak = bdd.peak;
    let _ = owner;
    Answer { set, bdd, stats }
}

/// Number and FNV-1a hash of the environments in `f` (hash only up to 22 bits).
pub fn summary(bdd: &Bdd, f: Node, env: u32) -> (f64, Option<u64>) {
    let count = bdd.density(f) * (env as f64).exp2();
    if env > 22 {
        return (count, None);
    }
    let mut h: u64 = 0xcbf29ce484222325;
    for x in 0u64..1 << env {
        if bdd.eval(f, |v| x >> v & 1 == 1) {
            for b in x.to_le_bytes() {
                h ^= b as u64;
                h = h.wrapping_mul(0x100000001b3);
            }
        }
    }
    (count, Some(h))
}

/// A checked witness: an environment and every relevant router's record.
pub struct Witness {
    pub env: Vec<bool>,
    pub state: Vec<Vec<bool>>,
}

/// The circuit core: one environment with a stable state satisfying `q` (`some` only), each
/// group of cyclic routers kept as equations and sent to SAT, the rest substituted.
pub fn decide(net: &Net, plan: &Plan, q: &Query, budget: Option<usize>) -> (Option<Witness>, Stats) {
    assert!(!q.no, "the circuit core decides `some` queries only");
    let s = &net.schema;
    let need = plan.relevant(net, q);
    let mut bdd = Bdd::default();
    let mut store = Store::default();
    let mut stats = Stats { relevant: need.iter().filter(|&&b| b).count(), ..Stats::default() };
    let mut state: Vec<Vec<Expr>> = vec![Vec::new(); net.routers];
    let start = Instant::now();
    for comp in plan.groups(net, &need, false) {
        let mut a = Exprs { bdd: &mut bdd, store: &mut store };
        if !cyclic(net, &comp) {
            let o = route::offers(&mut a, net, comp[0], &state);
            state[comp[0]] = route::select(&mut a, s, &o);
            continue;
        }
        let mut ids = Vec::new();
        for &v in &comp {
            let w: Vec<i32> = (0..s.width).map(|_| a.store.reserve()).collect();
            state[v] = w.iter().map(|&id| Expr::Wire(id)).collect();
            ids.push(w);
        }
        stats.guess_bits += comp.len() * s.width as usize;
        for (&v, w) in comp.iter().zip(&ids) {
            let o = route::offers(&mut a, net, v, &state);
            let best = route::select(&mut a, s, &o);
            for (&id, &b) in w.iter().zip(&best) {
                a.store.define(id, b);
            }
        }
    }
    let h = route::admitted(&mut bdd, net, budget);
    let qe = query(&mut Exprs { bdd: &mut bdd, store: &mut store }, net, q, &state);
    let mut cnf = Cnf::new(net.env);
    let routers: Vec<usize> = (0..net.routers).filter(|&v| need[v]).collect();
    for &v in &routers {
        for &b in &state[v] {
            cnf.lit(&store, &mut bdd, b);
        }
    }
    let hl = cnf.lit(&store, &mut bdd, Expr::Env(h));
    cnf.assert(hl);
    let ql = cnf.lit(&store, &mut bdd, qe);
    cnf.assert(ql);
    let _ = start;
    let model = cnf.solve(&store, &q.name, "full", &mut stats.sat);
    stats.peak = bdd.peak;
    let Some(model) = model else { return (None, stats) };
    let env: Vec<bool> = (0..net.env as usize).map(|v| model[v + 1]).collect();
    let mut full = vec![vec![false; s.width as usize]; net.routers];
    for &v in &routers {
        full[v] = state[v]
            .iter()
            .map(|&b| match store.resolve(&mut bdd, b) {
                Expr::Env(f) => bdd.eval(f, |x| env[x as usize]),
                Expr::Wire(x) => cnf.value(x, &model),
            })
            .collect();
    }
    assert!(bdd.eval(h, |x| env[x as usize]), "the witness environment must be admitted");
    assert!(route::stable(net, &env, &full, &routers), "the witness state must be stable");
    assert!(query(&mut Conc(&env), net, q, &full), "the witness state must satisfy the query");
    (Some(Witness { env, state: full }), stats)
}
