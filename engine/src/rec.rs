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
//! Goals: a query is answered from the routes it asks about, found backward by preimage.
//! Each router gets a set of routes `up`, closed upward under preference: the query's atoms
//! at their routers, and at each sender the routes whose offer lands in the receiver's `up`
//! (substitution of the edge's transfer into the predicate), to a fixpoint. If any offer of
//! a router lies in its `up`, its best offer does, and the best among those is its true best,
//! so evaluation keeps only offers inside `up`: a router's record is its true route where
//! that route lies in `up`, and no route elsewhere. A group that can lack a stable state (one
//! with a non-worsening cycle) can remove environments from the answer without being read, so
//! its cut routers want every route. Given their guesses, the rest of the group is worsening
//! and has one record per router, so its other routers get goals by preimage like any router. Groups of worsening edges outside
//! the goals always have a stable state and are skipped.

use std::time::Instant;

use crate::bdd::{Bdd, FALSE, Node, TRUE};
use crate::expr::{Expr, Store};
use crate::net::{Case, Cmp, Net, Origin, Query, Schema, Test, Upd, Val};
use crate::route::{self, Alg, BLOCKS, Bdds, Conc, Exprs, ROUTE};
use crate::sat::{Cnf, SatTime};

/// The strongly connected components of `adj` restricted to `alive`, sinks first.
pub fn sccs(adj: &[Vec<usize>], alive: &[bool]) -> Vec<Vec<usize>> {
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
    /// The field values the worsening checks range over ([`values`]), and each router's
    /// strongly connected group.
    pub vals: Vec<Option<Vec<u64>>>,
    pub group: Vec<usize>,
}

/// Per field, the values it can hold in any route, when they are few: every route takes
/// each field from an origin, a set constant, or the sender, so a field that is never added
/// to, bit-updated, or bound to an environment bit only holds those constants.
pub fn values(net: &Net) -> Vec<Option<Vec<u64>>> {
    let s = &net.schema;
    let mut vals: Vec<Option<Vec<u64>>> = vec![Some(Vec::new()); s.names.len()];
    for o in &net.origins {
        for (f, v) in vals.iter_mut().enumerate() {
            *v = v.take().zip(born(s, o, f)).map(|(mut v, c)| {
                v.push(c);
                v
            });
        }
    }
    for u in net.edges.iter().flat_map(|e| &e.cases).flat_map(|c| c.action.iter().flatten()) {
        match *u {
            Upd::Set(f, c) => vals[f].iter_mut().for_each(|v| v.push(c)),
            Upd::Add(f, _) | Upd::Bit(f, ..) => vals[f] = None,
        }
    }
    for v in vals.iter_mut().flatten() {
        v.sort_unstable();
        v.dedup();
    }
    vals
}

/// The constant origin `o` gives field `f`, if it is one.
fn born(s: &Schema, o: &Origin, f: usize) -> Option<u64> {
    let bits = &o.bits[s.offs[f] as usize - 1..][..s.widths[f] as usize];
    bits.iter().enumerate().map(|(i, b)| if let Val::Const(c) = b { Some((*c as u64) << i) } else { None }).sum()
}

/// The routes whose fields hold `vals`, as a predicate over route block 0.
pub fn within(bdd: &mut Bdd, s: &Schema, vals: &[Option<Vec<u64>>]) -> Node {
    let generic = route::vars(bdd, s, 0);
    let mut reach = TRUE;
    for (f, v) in vals.iter().enumerate() {
        let Some(v) = v else { continue };
        let mut a = Bdds(bdd);
        let mut any = a.konst(false);
        for &c in v {
            let t = route::test(&mut a, s, &generic, &Test::Cmp(f, Cmp::Eq, c));
            any = a.or(any, t);
        }
        reach = bdd.and(reach, any);
    }
    reach
}

/// The routes any router can hold, as a predicate over route block 0.
pub fn reach(bdd: &mut Bdd, net: &Net) -> Node {
    within(bdd, &net.schema, &values(net))
}

/// Whether an edge with `cases` strictly worsens every route within `reach` it offers.
fn worsens(bdd: &mut Bdd, s: &Schema, generic: &[Node], reach: Node, cases: &[Case]) -> bool {
    let mut a = Bdds(bdd);
    let out = route::transfer(&mut a, s, generic, cases);
    let worse = route::better(&mut a, s, generic, &out);
    let bad = a.0.diff(out[0], worse);
    a.0.and(bad, reach) == FALSE
}

impl Plan {
    pub fn new(net: &Net) -> Self {
        let s = &net.schema;
        let mut bdd = Bdd::default();
        let generic = route::vars(&mut bdd, s, 0);
        // The check ranges over senders within the routes any router can hold.
        let vals = values(net);
        let reach = within(&mut bdd, s, &vals);
        let worse = net.edges.iter().map(|e| worsens(&mut bdd, s, &generic, reach, &e.cases)).collect::<Vec<_>>();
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
        // A router of a group that can lack a stable state, feeding another group, is also
        // guessed: downstream functions then read its guess instead of every guess upstream,
        // which keeps elimination local along chains of such groups.
        let mut group = vec![usize::MAX; n];
        for (k, comp) in sccs(&adj, &all).iter().enumerate() {
            comp.iter().for_each(|&v| group[v] = k);
        }
        for e in &net.edges {
            if unsure[e.src] && group[e.src] != group[e.dst] {
                cut[e.src] = true;
            }
        }
        Plan { worse, cut, unsure, vals, group }
    }

    /// Whether the plan stands when the cases of `edges` and the `origins` of `net` are
    /// replaced (each with its index), checked from the replacements alone: `kept` (the
    /// worsening flags are updated), `routes` when a field can hold a value it could not,
    /// which every worsening check ranged over, or `cut` when an edge inside a group stops
    /// worsening. An edge that starts worsening leaves a cut too many, which stays exact.
    pub fn patch(&mut self, net: &Net, edges: &[(usize, Vec<Case>)], origins: &[(usize, Origin)]) -> &'static str {
        let s = &net.schema;
        let known = |f: usize, c: Option<u64>| self.vals[f].as_ref().is_none_or(|v| c.is_some_and(|c| v.contains(&c)));
        let born = origins.iter().all(|(_, o)| (0..s.names.len()).all(|f| known(f, born(s, o, f))));
        let sets = edges.iter().flat_map(|(_, cases)| cases).flat_map(|c| c.action.iter().flatten()).all(|u| match *u {
            Upd::Set(f, c) => known(f, Some(c)),
            Upd::Add(f, _) | Upd::Bit(f, ..) => known(f, None),
        });
        if !born || !sets {
            return "routes";
        }
        let mut bdd = Bdd::default();
        let generic = route::vars(&mut bdd, s, 0);
        let reach = within(&mut bdd, s, &self.vals);
        let worse: Vec<bool> = edges.iter().map(|(_, cases)| worsens(&mut bdd, s, &generic, reach, cases)).collect();
        let inside = |k: usize| self.group[net.edges[k].src] == self.group[net.edges[k].dst];
        if edges.iter().zip(&worse).any(|(&(k, _), &w)| self.worse[k] && !w && inside(k)) {
            return "cut";
        }
        edges.iter().zip(worse).for_each(|(&(k, _), w)| self.worse[k] = w);
        "kept"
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

    /// Per router, the record bits the query depends on: what its atoms test, then for
    /// every offer the bits selection and the receiver's goal read and what each edge's
    /// guards, additions, and copied bits need from the sender, to a fixpoint. Cut routers
    /// need their valid and key bits for agreement.
    ///
    /// The other bits are exact to drop: a bit no guard, key, query, or addition reads is
    /// only ever copied or set to a constant, so any assignment of the needed bits that
    /// satisfies their equations extends to a whole stable state.
    pub fn needed(&self, net: &Net, q: &Query, goals: &Goals) -> Vec<Vec<bool>> {
        let s = &net.schema;
        let w = s.width as usize;
        let field = |f: usize| s.offs[f] as usize..(s.offs[f] + s.widths[f]) as usize;
        let tested = |t: &Test, out: &mut Vec<bool>| match *t {
            Test::Env(..) => {}
            Test::Bit(f, i, _) => out[s.bit(f, i)] = true,
            Test::Cmp(f, ..) => field(f).for_each(|b| out[b] = true),
        };
        let mut select = vec![false; w];
        select[0] = true;
        s.key.iter().for_each(|&(f, _)| field(f).for_each(|b| select[b] = true));
        let mut n = vec![vec![false; w]; net.routers];
        for at in q.dnf.iter().flatten() {
            n[at.router][0] = true;
            at.tests.iter().for_each(|t| tested(t, &mut n[at.router]));
        }
        for v in 0..net.routers {
            if self.cut[v] {
                n[v].iter_mut().zip(&select).for_each(|(x, &y)| *x |= y);
            }
        }
        loop {
            let mut changed = false;
            for (k, e) in net.edges.iter().enumerate() {
                if !goals.live[k] || !n[e.dst].iter().any(|&b| b) {
                    continue;
                }
                let out: Vec<bool> = (0..w).map(|b| n[e.dst][b] || select[b] || goals.reads[e.dst][b]).collect();
                let mut want = vec![false; w];
                want[0] = true;
                for c in &e.cases {
                    c.guard.iter().flatten().for_each(|t| tested(t, &mut want));
                    let Some(upds) = &c.action else { continue };
                    let mut set = vec![false; w];
                    for u in upds {
                        match *u {
                            Upd::Set(f, _) => field(f).for_each(|b| set[b] = true),
                            Upd::Bit(f, i, _) => set[s.bit(f, i)] = true,
                            Upd::Add(f, _) => field(f).for_each(|b| want[b] = true),
                        }
                    }
                    for b in 1..w {
                        if out[b] && !set[b] {
                            want[b] = true;
                        }
                    }
                }
                for b in 0..w {
                    if want[b] && !n[e.src][b] {
                        n[e.src][b] = true;
                        changed = true;
                    }
                }
            }
            if !changed {
                return n;
            }
        }
    }

    /// The groups of routers with goals, joined by live edges, sources first, with cut
    /// routers' records treated as inputs when `cuts` is set.
    fn groups(&self, net: &Net, goals: &Goals, cuts: bool) -> Vec<Vec<usize>> {
        let n = net.routers;
        let alive: Vec<bool> = (0..n).map(|v| goals.up[v] != FALSE && !(cuts && self.cut[v])).collect();
        let mut adj = vec![Vec::new(); n];
        for (e, _) in net.edges.iter().zip(&goals.live).filter(|(_, l)| **l) {
            adj[e.src].push(e.dst);
        }
        let mut comps = sccs(&adj, &alive);
        comps.reverse();
        comps
    }
}

/// What one query asks of each router, found backward by preimage from its atoms.
pub struct Goals {
    /// Per router, the routes the query depends on, closed upward under preference: a
    /// predicate over route block 0 (see [`ROUTE`]), `FALSE` where nothing is asked.
    pub up: Vec<Node>,
    /// The decision nodes of each `up`, for [`route::apply`].
    pub graph: Vec<Vec<(Node, u32, Node, Node)>>,
    /// Per router, whether `up` is every route, so offers need no test.
    pub all: Vec<bool>,
    /// Per router, the route bits `up` reads.
    pub reads: Vec<Vec<bool>>,
    /// Per edge, whether some sender route makes an offer inside the receiver's `up`.
    pub live: Vec<bool>,
}

/// How much of each router a query evaluates.
#[derive(Clone, Copy, PartialEq, Debug)]
pub enum Need {
    /// Every route of every router in the query's cone: the forward evaluation, kept as the
    /// baseline for comparisons.
    All,
    /// The goals found by preimage from the query's atoms.
    Goals,
    /// Goals, and under a failure budget first only routes at least as preferred as the ones
    /// held without failures (see [`project`]).
    Floor,
}

/// The goals of query `q`, in `bdd`. With `floor`, the routers the query reads only want
/// routes at least as preferred as their record in `floor`, per environment. With `inv`
/// (per router, a predicate every route it can hold satisfies, see [`bounds`]), goals keep
/// only routes inside it, so an edge no such route can use is dropped.
pub fn goals(net: &Net, plan: &Plan, q: &Query, bdd: &mut Bdd, need: Need, floor: Option<&[Vec<Node>]>, inv: Option<&[Node]>) -> Goals {
    let s = &net.schema;
    let x = route::vars(bdd, s, 0);
    let y = route::vars(bdd, s, 1);
    let valid = x[0];
    let envs = bdd.cube(&(0..net.env).map(|v| (v, true)).collect::<Vec<_>>());
    let xs = bdd.cube(&(0..s.width).map(|i| (ROUTE + BLOCKS * i, true)).collect::<Vec<_>>());
    let mut want = vec![FALSE; net.routers];
    if need != Need::All {
        for at in q.dnf.iter().flatten() {
            let c = route::holds(&mut Bdds(bdd), s, &x, &at.tests);
            let mut c = bdd.exists(c, envs);
            if let Some(floor) = floor {
                // Any route as preferred as the floor settles the atom either way, so the
                // atom's own tests do not narrow the goal.
                let f = &floor[at.router];
                let mut a = Bdds(bdd);
                let lose = route::better(&mut a, s, f, &x);
                let keep = a.not(lose);
                let keep = a.and(keep, f[0]);
                c = a.and(x[0], keep);
            }
            if let Some(inv) = inv {
                c = bdd.and(c, inv[at.router]);
            }
            want[at.router] = bdd.or(want[at.router], c);
        }
        // Given the guesses at cut routers, every other router has one record (the rest of
        // its group is worsening), so the only obligations a group adds are the cut
        // routers' agreement, which reads their whole best offer.
        (0..net.routers).filter(|&v| plan.cut[v]).for_each(|v| want[v] = valid);
    } else {
        let cone = plan.relevant(net, q);
        (0..net.routers).filter(|&v| cone[v]).for_each(|v| want[v] = valid);
    }
    let mut up = vec![FALSE; net.routers];
    let mut pre = vec![FALSE; net.edges.len()];
    let mut work: Vec<usize> = (0..net.routers).filter(|&v| want[v] != FALSE).collect();
    while let Some(v) = work.pop() {
        // Routes at least as preferred as some wanted route: pair each candidate (block 1)
        // with a wanted route (block 0) it does not lose to, drop the wanted one, and
        // rename block 1 to block 0.
        let u = if want[v] == valid {
            valid
        } else {
            let mut a = Bdds(bdd);
            let lose = route::better(&mut a, s, &x, &y);
            let keep = a.not(lose);
            let pair = a.and(want[v], keep);
            let pair = a.and(pair, y[0]);
            let e = bdd.exists(pair, xs);
            let g = route::graph(bdd, e);
            route::apply(&mut Bdds(bdd), &g, e, &x)
        };
        if u == up[v] {
            continue;
        }
        up[v] = u;
        let g = route::graph(bdd, u);
        for &k in &net.into[v] {
            let e = &net.edges[k];
            // The offer adds only the environment bits its guards test, so only those are
            // quantified (a cube over every bit costs its length on each call). Environment
            // bits of a floor stay: the goal then holds per environment.
            let bits: Vec<(u32, bool)> = e.cases.iter().flat_map(|c| c.guard.iter().flatten()).filter_map(|t| match *t {
                Test::Env(v, _) => Some((v, true)),
                _ => None,
            }).collect();
            let cube = bdd.cube(&bits);
            let mut a = Bdds(bdd);
            let out = route::transfer(&mut a, s, &x, &e.cases);
            let inside = route::apply(&mut a, &g, u, &out);
            pre[k] = bdd.exists(inside, cube);
            if let Some(inv) = inv {
                pre[k] = bdd.and(pre[k], inv[e.src]);
            }
            let w = bdd.or(want[e.src], pre[k]);
            if w != want[e.src] {
                want[e.src] = w;
                work.push(e.src);
            }
        }
    }
    let reads = up
        .iter()
        .map(|&u| {
            let mut r = vec![false; s.width as usize];
            bdd.support(u).into_iter().filter(|&v| route::env_at(v).is_none()).for_each(|v| r[((v - ROUTE) / BLOCKS) as usize] = true);
            r
        })
        .collect();
    Goals {
        graph: up.iter().map(|&u| route::graph(bdd, u)).collect(),
        all: up.iter().map(|&u| u == valid).collect(),
        live: pre.iter().map(|&p| p != FALSE).collect(),
        up,
        reads,
    }
}

/// Router `v`'s best offer inside its goal, restricted to the bits in `keep` (the rest
/// false), where offers are first cut down to what selection, the goal, and `keep` read.
///
/// Origins are restricted to the environments in `care`. Every other offer needs its
/// sender's route, so records are exact inside `care` and no route outside it.
#[allow(clippy::too_many_arguments)]
fn chosen<A: Alg>(a: &mut A, net: &Net, goals: &Goals, v: usize, state: &[Vec<A::T>], keep: &[bool], sel: &[bool], care: A::T) -> Vec<A::T> {
    let s = &net.schema;
    let f = a.konst(false);
    let mut o: Vec<Vec<A::T>> = net.born[v]
        .iter()
        .map(|&k| {
            let r = route::origin(a, s, &net.origins[k]);
            r.into_iter().map(|x| a.within(x, care)).collect()
        })
        .collect();
    for &k in net.into[v].iter().filter(|&&k| goals.live[k]) {
        let e = &net.edges[k];
        o.push(route::transfer(a, s, &state[e.src], &e.cases));
    }
    for r in &mut o {
        r.iter_mut().enumerate().filter(|(b, _)| !(keep[*b] || sel[*b] || goals.reads[v][*b])).for_each(|(_, x)| *x = f);
        if !goals.all[v] {
            let inside = route::apply(a, &goals.graph[v], goals.up[v], r);
            r.iter_mut().for_each(|x| *x = a.and(*x, inside));
        }
    }
    let best = route::select(a, s, &o);
    best.into_iter().enumerate().map(|(b, x)| if keep[b] { a.small(x, care) } else { f }).collect()
}

/// Iterates the routers of worsening group `comp` from "no routes" to their stable state,
/// and returns the number of evaluations.
///
/// Worsening policies converge under asynchronous iteration to the unique stable state, so
/// a router is re-evaluated only after one of its senders changed.
#[allow(clippy::too_many_arguments)]
fn settle<A: Alg>(a: &mut A, net: &Net, goals: &Goals, comp: &[usize], state: &mut [Vec<A::T>], n: &[Vec<bool>], sel: &[bool], care: A::T) -> usize {
    for &v in comp {
        state[v] = route::none(a, &net.schema);
    }
    let cap = (64 + 4 * comp.len()) * comp.len();
    let mut mine = vec![false; net.routers];
    comp.iter().for_each(|&v| mine[v] = true);
    let mut queued = mine.clone();
    let mut work: std::collections::VecDeque<usize> = comp.iter().copied().collect();
    let mut round = 0;
    while let Some(v) = work.pop_front() {
        round += 1;
        assert!(round <= cap, "no fixpoint after {cap} evaluations in a worsening group");
        queued[v] = false;
        let r = chosen(a, net, goals, v, state, &n[v], sel, care);
        if a.settled(&state[v], &r, care) {
            continue;
        }
        state[v] = r;
        for e in net.out[v].iter().filter(|&&k| goals.live[k]).map(|&k| &net.edges[k]).filter(|e| mine[e.dst]) {
            if !queued[e.dst] {
                queued[e.dst] = true;
                work.push_back(e.dst);
            }
        }
    }
    round
}

/// The bits selection reads: the valid bit and every key field.
fn selection_bits(net: &Net) -> Vec<bool> {
    let s = &net.schema;
    let mut sel = vec![false; s.width as usize];
    sel[0] = true;
    for &(f, _) in &s.key {
        (s.offs[f]..s.offs[f] + s.widths[f]).for_each(|b| sel[b as usize] = true);
    }
    sel
}

fn cyclic(net: &Net, comp: &[usize]) -> bool {
    comp.len() > 1 || net.edges.iter().any(|e| e.src == comp[0] && e.dst == comp[0])
}

pub fn query<A: Alg>(a: &mut A, net: &Net, q: &Query, state: &[Vec<A::T>]) -> A::T {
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
    /// Live edges and total decision nodes of the goals.
    pub live: usize,
    pub goal_nodes: usize,
    /// Milliseconds and nodes created by the phases: goals, evaluation, elimination.
    pub ms: [f64; 3],
    pub made: [usize; 3],
    /// Under a floor: the share of admitted environments left for the second evaluation,
    /// the routers whose bound was kept, and the live edges of the second evaluation.
    pub left: f64,
    pub bounds: usize,
    pub live2: usize,
}

pub struct Answer {
    /// The environments answering the query (for `no` queries, those without a satisfying
    /// stable state), over variables `0..env`.
    pub set: Node,
    pub bdd: Bdd,
    pub stats: Stats,
}

/// Every router's record inside `goals` on the environments in `care`, for goals that reach
/// no cut router. Records hold the bits the query depends on, and with `keys` also the
/// valid and key bits, which a receiver that overwrites them does not read.
#[allow(clippy::too_many_arguments)]
fn evaluate(bdd: &mut Bdd, net: &Net, plan: &Plan, q: &Query, goals: &Goals, care: Node, keys: bool, stats: &mut Stats) -> Vec<Vec<Node>> {
    let mut n = plan.needed(net, q, goals);
    let sel = selection_bits(net);
    if keys {
        n.iter_mut().for_each(|r| r.iter_mut().zip(&sel).for_each(|(x, &y)| *x |= y));
    }
    let mut a = Bdds(bdd);
    let mut state: Vec<Vec<Node>> = vec![route::none(&mut a, &net.schema); net.routers];
    for comp in plan.groups(net, goals, true) {
        if !cyclic(net, &comp) {
            state[comp[0]] = chosen(&mut a, net, goals, comp[0], &state, &n[comp[0]], &sel, care);
            continue;
        }
        let round = settle(&mut a, net, goals, &comp, &mut state, &n, &sel, care);
        stats.rounds = stats.rounds.max(round);
    }
    // Callers read records as "no route" outside `care`.
    if route::fwd_min() {
        state.iter_mut().flatten().for_each(|x| *x = a.and(*x, care));
    }
    state
}

/// Per router, a verified bound on the routes it can hold under any failures, and how many
/// candidate facts survived. The candidates say that a route inside the router's goal is no
/// more preferred than its record in `floor` (the routes held when nothing fails), with
/// none where the floor has none, and that each of its other bits equals the floor's.
///
/// A candidate is kept only if inductive: an origin must satisfy it, and across each live
/// edge a sender route inside the sender's bound must make an offer that satisfies it. A
/// failing candidate is dropped and the router's receivers are checked again. Every state
/// of the iteration from "no routes" then satisfies the surviving facts, and so does the
/// stable state it reaches. Senders range over the routes any router can hold ([`reach`]),
/// which every bound includes: without it, an edge that sets a field would turn a route no
/// router holds into an offer above the floor.
fn bounds(bdd: &mut Bdd, net: &Net, goals: &Goals, floor: &[Vec<Node>]) -> (Vec<Node>, usize) {
    let s = &net.schema;
    let x = route::vars(bdd, s, 0);
    let held = reach(bdd, net);
    let assume = route::admitted(bdd, net, None);
    let assume = bdd.and(assume, held);
    let sel = selection_bits(net);
    let mut facts: Vec<Vec<Node>> = (0..net.routers)
        .map(|v| {
            if goals.up[v] == FALSE {
                return Vec::new();
            }
            let mut a = Bdds(bdd);
            let above = route::better(&mut a, s, &x, &floor[v]);
            let below = a.not(above);
            let mut fs = vec![a.and(floor[v][0], below)];
            fs.extend((0..s.width as usize).filter(|&b| !sel[b]).map(|b| a.xnor(x[b], floor[v][b])));
            let outside = a.not(goals.up[v]);
            fs.into_iter().map(|f| a.or(outside, f)).collect()
        })
        .collect();
    let all = |bdd: &mut Bdd, fs: &[Node]| fs.iter().fold(TRUE, |acc, &f| bdd.and(acc, f));
    let mut inv: Vec<Node> = facts.iter().map(|fs| all(bdd, fs)).collect();
    let mut queued: Vec<bool> = facts.iter().map(|fs| !fs.is_empty()).collect();
    let mut work: Vec<usize> = (0..net.routers).filter(|&v| queued[v]).collect();
    while let Some(v) = work.pop() {
        queued[v] = false;
        // Every offer `v` can receive from a sender inside its bound, as (valid, record).
        let mut a = Bdds(bdd);
        let mut offers = Vec::new();
        for &k in &net.born[v] {
            let o = route::origin(&mut a, s, &net.origins[k]);
            offers.push((a.and(o[0], assume), o));
        }
        for &k in net.into[v].iter().filter(|&&k| goals.live[k]) {
            let e = &net.edges[k];
            let out = route::transfer(&mut a, s, &x, &e.cases);
            let from = a.and(inv[e.src], assume);
            offers.push((a.and(out[0], from), out));
        }
        let before = facts[v].len();
        let fs = std::mem::take(&mut facts[v]);
        for f in fs {
            let g = route::graph(a.0, f);
            let holds = offers.iter().all(|(valid, o)| {
                let inside = route::apply(&mut a, &g, f, o);
                a.0.diff(*valid, inside) == FALSE
            });
            if holds {
                facts[v].push(f);
            }
        }
        if facts[v].len() == before {
            continue;
        }
        inv[v] = all(bdd, &facts[v]);
        for &k in net.out[v].iter().filter(|&&k| goals.live[k]) {
            let w = net.edges[k].dst;
            if !queued[w] && !facts[w].is_empty() {
                queued[w] = true;
                work.push(w);
            }
        }
    }
    let kept = facts.iter().map(Vec::len).sum();
    (inv.into_iter().map(|i| bdd.and(i, held)).collect(), kept)
}

/// The BDD core: the exact environment set of one query.
///
/// Under a failure budget and [`Need::Floor`], with no cut router in the goals, evaluation
/// is layered. The records held when nothing fails are a floor: the first pass under the
/// budget asks the routers the query reads only for routes at least as preferred as their
/// floor. Together with the verified bounds of [`bounds`] (no route more preferred than
/// the floor), that keeps just the edges that can deliver a route as preferred as the
/// floor. Where every such router still holds one, that route is its true best and the
/// query is settled. The remaining environments are evaluated again with the plain goals
/// inside the bounds, so the result is exact whether or not a failure can improve a route.
pub fn project(net: &Net, plan: &Plan, q: &Query, budget: Option<usize>, mode: Need) -> Answer {
    let s = &net.schema;
    let width = s.width;
    let mut bdd = Bdd::default();
    let mut clock = (Instant::now(), 0);
    let mut lap = |bdd: &Bdd, stats: &mut Stats, i: usize| {
        stats.ms[i] += clock.0.elapsed().as_secs_f64() * 1e3;
        stats.made[i] += bdd.size() - clock.1;
        clock = (Instant::now(), bdd.size());
    };
    let goals = goals(net, plan, q, &mut bdd, mode, None, None);
    let need: Vec<bool> = goals.up.iter().map(|&u| u != FALSE).collect();
    let mut stats = Stats {
        relevant: need.iter().filter(|&&b| b).count(),
        live: goals.live.iter().filter(|&&l| l).count(),
        goal_nodes: goals.graph.iter().map(Vec::len).sum(),
        ..Stats::default()
    };
    lap(&bdd, &mut stats, 0);
    let h = route::admitted(&mut bdd, net, budget);
    if mode == Need::Floor && budget.is_some() && !net.fail.is_empty() && !(0..net.routers).any(|v| need[v] && plan.cut[v]) {
        let h0 = route::admitted(&mut bdd, net, Some(0));
        let s0 = evaluate(&mut bdd, net, plan, q, &goals, h0, true, &mut stats);
        // Records under no failure are zero unless every failure bit is true, so dropping
        // those bits leaves the floor as a function of the other inputs.
        let fails = bdd.cube(&net.fail.iter().map(|&v| (v, true)).collect::<Vec<_>>());
        let floor: Vec<Vec<Node>> = (0..net.routers)
            .map(|v| if need[v] { s0[v].iter().map(|&x| bdd.exists(x, fails)).collect() } else { Vec::new() })
            .collect();
        lap(&bdd, &mut stats, 1);
        let (inv, kept) = bounds(&mut bdd, net, &goals, &floor);
        stats.bounds = kept;
        let tight = self::goals(net, plan, q, &mut bdd, mode, Some(&floor), Some(&inv));
        stats.relevant = tight.up.iter().filter(|&&u| u != FALSE).count();
        stats.live = tight.live.iter().filter(|&&l| l).count();
        stats.goal_nodes = tight.graph.iter().map(Vec::len).sum();
        lap(&bdd, &mut stats, 0);
        let s1 = evaluate(&mut bdd, net, plan, q, &tight, h, false, &mut stats);
        lap(&bdd, &mut stats, 1);
        let mut settled = TRUE;
        for at in q.dnf.iter().flatten() {
            settled = bdd.and(settled, s1[at.router][0]);
        }
        let q1 = query(&mut Bdds(&mut bdd), net, q, &s1);
        let a1 = bdd.and(settled, q1);
        let rest = bdd.diff(h, settled);
        stats.left = bdd.density(rest) / bdd.density(h);
        let loose = self::goals(net, plan, q, &mut bdd, mode, None, Some(&inv));
        stats.live2 = loose.live.iter().filter(|&&l| l).count();
        lap(&bdd, &mut stats, 0);
        let s2 = evaluate(&mut bdd, net, plan, q, &loose, rest, false, &mut stats);
        let q2 = query(&mut Bdds(&mut bdd), net, q, &s2);
        let a2 = bdd.and(rest, q2);
        let r = bdd.or(a1, a2);
        let r = bdd.and(r, h);
        lap(&bdd, &mut stats, 1);
        let set = if q.no { bdd.diff(h, r) } else { r };
        stats.peak = bdd.peak;
        return Answer { set, bdd, stats };
    }
    let n = plan.needed(net, q, &goals);
    let sel = selection_bits(net);
    let guessed: Vec<usize> = (0..net.routers).filter(|&v| need[v] && plan.cut[v]).collect();
    let mut state: Vec<Vec<Node>> = vec![route::none(&mut Bdds(&mut bdd), s); net.routers];
    // Guess variables interleave by bit position across routers, so relations between
    // the same field of different routers (equality, addition) stay small.
    let g = guessed.len() as u32;
    for (k, &c) in guessed.iter().enumerate() {
        state[c] = (0..width).map(|i| if n[c][i as usize] { bdd.lit(net.env + i * g + k as u32, true) } else { FALSE }).collect();
        stats.guess_bits += n[c].iter().filter(|&&b| b).count();
    }
    stats.cut = guessed.len();
    // A guess outside the routes any router can hold never agrees with a computed best
    // offer, so such guesses join the environments outside the care set of evaluation.
    // Agreement implies the restriction, so the answer itself uses `h`.
    let mut care = h;
    let held = reach(&mut bdd, net);
    for &c in &guessed {
        // Only the needed bits are guessed (the rest are false), so the other bits of the
        // held routes are projected away first.
        let other = bdd.cube(&(0..width).filter(|&i| !n[c][i as usize]).map(|i| (ROUTE + BLOCKS * i, true)).collect::<Vec<_>>());
        let mine = bdd.exists(held, other);
        let g = route::graph(&bdd, mine);
        let mut a = Bdds(&mut bdd);
        let inside = route::apply(&mut a, &g, mine, &state[c]);
        let none = a.not(state[c][0]);
        let ok = a.or(inside, none);
        care = bdd.and(care, ok);
    }
    for comp in plan.groups(net, &goals, true) {
        let mut a = Bdds(&mut bdd);
        if !cyclic(net, &comp) {
            state[comp[0]] = chosen(&mut a, net, &goals, comp[0], &state, &n[comp[0]], &sel, care);
            continue;
        }
        let round = settle(&mut a, net, &goals, &comp, &mut state, &n, &sel, care);
        stats.rounds = stats.rounds.max(round);
    }
    let mut factors = Vec::new();
    for &c in &guessed {
        let mut a = Bdds(&mut bdd);
        let best = chosen(&mut a, net, &goals, c, &state, &n[c], &sel, care);
        factors.push(route::eq(&mut a, &state[c], &best));
    }
    let qf = query(&mut Bdds(&mut bdd), net, q, &state);
    lap(&bdd, &mut stats, 1);
    let late: Vec<bool> = {
        let sup = bdd.support(qf);
        (0..guessed.len()).map(|k| sup.iter().any(|&x| x >= net.env && (x - net.env) % g == k as u32)).collect()
    };
    factors.push(qf);
    if route::fwd_min() {
        factors.push(care);
    }
    let routers_of = |bdd: &Bdd, f: Node| -> Vec<usize> {
        let mut r: Vec<usize> = bdd.support(f).into_iter().filter(|&x| x >= net.env).map(|x| ((x - net.env) % g) as usize).collect();
        r.sort_unstable();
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
        let cube = bdd.cube(&(0..width).map(|i| (net.env + i * g + k as u32, true)).collect::<Vec<_>>());
        let e = bdd.exists(f, cube);
        factors = rest.into_iter().map(|(&g, _)| g).collect();
        factors.push(e);
    }
    let mut r = h;
    for f in factors {
        r = bdd.and(r, f);
    }
    let set = if q.no { bdd.diff(h, r) } else { r };
    lap(&bdd, &mut stats, 2);
    stats.peak = bdd.peak;
    Answer { set, bdd, stats }
}

/// Number and FNV-1a hash of the environments in `f` (hash only up to 22 bits).
pub fn summary(bdd: &Bdd, f: Node, env: u32) -> (f64, Option<u64>) {
    let (m, e) = bdd.scaled(f);
    let count = if m == 0.0 { 0.0 } else { m * ((e + env as i64) as f64).exp2() };
    if env > 22 {
        return (count, None);
    }
    let mut h: u64 = 0xcbf29ce484222325;
    for x in 0u64..1 << env {
        if bdd.eval(f, |v| x >> route::bit(v) & 1 == 1) {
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
pub fn decide(net: &Net, plan: &Plan, q: &Query, budget: Option<usize>, mode: Need) -> (Option<Witness>, Stats) {
    assert!(!q.no, "the circuit core decides `some` queries only");
    let s = &net.schema;
    let mut bdd = Bdd::default();
    let mut store = Store::default();
    let start = Instant::now();
    let goals = goals(net, plan, q, &mut bdd, mode, None, None);
    let need: Vec<bool> = goals.up.iter().map(|&u| u != FALSE).collect();
    let mut stats = Stats {
        relevant: need.iter().filter(|&&b| b).count(),
        live: goals.live.iter().filter(|&&l| l).count(),
        goal_nodes: goals.graph.iter().map(Vec::len).sum(),
        ..Stats::default()
    };
    stats.ms[0] = start.elapsed().as_secs_f64() * 1e3;
    let start = Instant::now();
    let n = plan.needed(net, q, &goals);
    let sel = selection_bits(net);
    let h = route::admitted(&mut bdd, net, budget);
    let care = Expr::Env(h);
    let mut state: Vec<Vec<Expr>> = vec![route::none(&mut Exprs { bdd: &mut bdd, store: &mut store }, s); net.routers];
    for comp in plan.groups(net, &goals, false) {
        let mut a = Exprs { bdd: &mut bdd, store: &mut store };
        if !cyclic(net, &comp) {
            state[comp[0]] = chosen(&mut a, net, &goals, comp[0], &state, &n[comp[0]], &sel, care);
            continue;
        }
        // A worsening group that reads no unresolved wire is a function of the environment
        // alone, and is iterated to its stable state; only groups with a non-worsening
        // cycle, and groups downstream of them, stay as equations.
        let mut mine = vec![false; net.routers];
        comp.iter().for_each(|&v| mine[v] = true);
        let inner = net.edges.iter().zip(&plan.worse).zip(&goals.live).all(|((e, w), l)| *w || !*l || !mine[e.src] || !mine[e.dst]);
        let fed = comp.iter().flat_map(|&v| &net.into[v]).filter(|&&k| goals.live[k]).map(|&k| net.edges[k].src).filter(|&u| !mine[u]);
        let pure = inner && fed.flat_map(|u| state[u].clone()).all(|x| matches!(a.store.resolve(a.bdd, x), Expr::Env(_)));
        if pure {
            let round = settle(&mut a, net, &goals, &comp, &mut state, &n, &sel, care);
            stats.rounds = stats.rounds.max(round);
            continue;
        }
        let mut ids = Vec::new();
        for &v in &comp {
            let w: Vec<Option<i32>> = (0..s.width as usize).map(|b| n[v][b].then(|| a.store.reserve())).collect();
            state[v] = w.iter().map(|id| id.map_or(Expr::Env(FALSE), Expr::Wire)).collect();
            stats.guess_bits += w.iter().flatten().count();
            ids.push(w);
        }
        for (&v, w) in comp.iter().zip(&ids) {
            let best = chosen(&mut a, net, &goals, v, &state, &n[v], &sel, care);
            for (id, &b) in w.iter().zip(&best) {
                if let Some(id) = id {
                    a.store.define(*id, b);
                }
            }
        }
    }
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
    stats.ms[1] = start.elapsed().as_secs_f64() * 1e3;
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
    // Complete the bits the query does not depend on: they only copy or set constants
    // along the selected offers, so iterating from the witness settles them.
    let mut conc = Conc(&env);
    let every = vec![true; s.width as usize];
    for _ in 0..2 * net.routers + 2 {
        let next: Vec<Vec<bool>> = (0..net.routers)
            .map(|v| {
                if !need[v] {
                    return full[v].clone();
                }
                let best = chosen(&mut conc, net, &goals, v, &full, &every, &sel, true);
                best.iter().enumerate().map(|(b, &x)| if n[v][b] { full[v][b] } else { x }).collect()
            })
            .collect();
        if next == full {
            break;
        }
        full = next;
    }
    assert!(bdd.eval(h, |x| env[x as usize]), "the witness environment must be admitted");
    assert!(
        routers.iter().all(|&v| chosen(&mut conc, net, &goals, v, &full, &every, &sel, true) == full[v]),
        "the witness state must be stable inside the goals"
    );
    assert!(query(&mut Conc(&env), net, q, &full), "the witness state must satisfy the query");
    (Some(Witness { env, state: full }), stats)
}
