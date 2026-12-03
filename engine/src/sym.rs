//! Winner-branching stable-routing search lifted to symbolic environments and route attributes.
//!
//! The explicit search (`search.rs`) keeps, per router, the set of ranks it may still select.
//! Here each rank carries a guard instead: a BDD over the environment bits and the router's own
//! attribute bits, holding the environments, together with the attributes of the router's route,
//! in which the router may still select that rank. Restricted to one environment, a state and
//! every propagator are the explicit search's, so one search decides every environment at once
//! and returns the set of environments with a stable state satisfying the query.
//!
//! Ranks stay concrete and totally ordered (smaller preferred, `top` is no route), so selection
//! is a minimum. Attribute bits are what policies match and rewrite without changing preference,
//! such as communities: an edge case is guarded by environment literals and literals over the
//! sender's attribute bits, maps the sender's rank by its table, and writes some attribute bits,
//! which may differ per sender rank.
//! Every router uses the same attribute variables for its own route; correlation between routers
//! is carried by the shared environment. At rank `top` the attribute bits are irrelevant and
//! guards are kept free of them.

use crate::bdd::{Bdd, FALSE, Node, TRUE};
use crate::scenario;

/// A variable and its required value.
pub type Lit = (u32, bool);

/// One guarded case of an edge: environment literals `env`, literals `attr` over the sender's
/// attribute bits, the rank table, and per sender rank the attribute bits it writes.
#[derive(Clone, Debug)]
pub struct Case {
    pub env: Vec<Lit>,
    pub attr: Vec<Lit>,
    pub table: Vec<usize>,
    pub write: Vec<Vec<Lit>>,
}

/// One directed edge with pairwise disjoint cases; a sender state no case matches offers `top`.
#[derive(Clone, Debug)]
pub struct Edge {
    pub src: usize,
    pub dst: usize,
    pub cases: Vec<Case>,
}

/// Router `v` selects one of `bad`, with attribute bits satisfying `attr`.
#[derive(Clone, Debug)]
pub struct Query {
    pub name: String,
    pub v: usize,
    pub bad: Vec<usize>,
    pub attr: Vec<Lit>,
}

/// A network over `bits` environment bits and `attrs` attribute bits.
#[derive(Clone, Debug)]
pub struct Spec {
    pub bits: u32,
    pub attrs: u32,
    pub top: usize,
    pub origin: Vec<usize>,
    /// Per router, pairs `(attribute bit, environment bit)`: the origin route's attribute bit
    /// equals that environment bit. Other attribute bits of an origin route are clear.
    pub inject: Vec<Vec<(u32, u32)>>,
    /// The environment bits a failure budget counts, failed when clear.
    pub fail: Vec<u32>,
    /// The BDD level of each environment bit, followed by that of each attribute bit.
    pub order: Vec<u32>,
    pub edges: Vec<Edge>,
}

impl Spec {
    /// The same network with explicit environment cubes as literal guards and no attributes.
    pub fn from_scenario(spec: &scenario::Spec) -> Spec {
        let lits = |c: scenario::Cube| (0..64).filter(|i| c.mask >> i & 1 == 1).map(|i| (i, c.bits >> i & 1 == 1)).collect();
        Spec {
            bits: spec.bits,
            attrs: 0,
            top: spec.top,
            origin: spec.origin.clone(),
            inject: vec![Vec::new(); spec.origin.len()],
            fail: (0..spec.bits).collect(),
            order: (0..spec.bits).collect(),
            edges: spec
                .edges
                .iter()
                .map(|e| Edge {
                    src: e.src,
                    dst: e.dst,
                    cases: e.cases.iter().map(|(c, t)| Case { env: lits(*c), attr: Vec::new(), table: t.clone(), write: vec![Vec::new(); t.len()] }).collect(),
                })
                .collect(),
        }
    }

    /// Parses either the explicit format of [`scenario::Spec::parse`] or the symbolic format:
    /// `sym bits B attrs K top T`, `origin o..`, `inject v a e ..` (pairs), `fail i..`,
    /// `order l..`, `edge src dst n` followed by `n` lines `case lit.. : t0..tT`, and
    /// `query name v r.. [: lit..]`. A literal is `e<i>` or `!e<i>` for an environment bit,
    /// `a<j>` or `!a<j>` for a sender attribute bit. A table entry `t` may carry the bits written
    /// for that sender rank, as `t;a<j>=0;a<k>=1`.
    pub fn parse(text: &str) -> (Spec, Vec<Query>) {
        if !text.starts_with("sym") {
            let (spec, named) = scenario::Spec::parse(text);
            let queries = named.into_iter().map(|q| Query { name: q.name, v: q.v, bad: q.bad, attr: Vec::new() }).collect();
            return (Spec::from_scenario(&spec), queries);
        }
        let mut spec = Spec { bits: 0, attrs: 0, top: 0, origin: Vec::new(), inject: Vec::new(), fail: Vec::new(), order: Vec::new(), edges: Vec::new() };
        let (mut fail, mut order) = (None, None);
        let mut queries = Vec::new();
        let lit = |w: &str| -> Lit {
            let (neg, w) = w.strip_prefix('!').map_or((false, w), |w| (true, w));
            (w[1..].parse().unwrap(), !neg)
        };
        for line in text.lines() {
            let w: Vec<&str> = line.split_whitespace().collect();
            let nums = |ws: &[&str]| -> Vec<usize> { ws.iter().map(|x| x.parse().unwrap()).collect() };
            let colon = w.iter().position(|&x| x == ":");
            match w[0] {
                "sym" => (spec.bits, spec.attrs, spec.top) = (w[2].parse().unwrap(), w[4].parse().unwrap(), w[6].parse().unwrap()),
                "origin" => {
                    spec.origin = nums(&w[1..]);
                    spec.inject = vec![Vec::new(); spec.origin.len()];
                }
                "inject" => {
                    let xs = nums(&w[1..]);
                    spec.inject[xs[0]] = xs[1..].chunks(2).map(|p| (p[0] as u32, p[1] as u32)).collect();
                }
                "fail" => fail = Some(nums(&w[1..]).into_iter().map(|i| i as u32).collect()),
                "order" => order = Some(nums(&w[1..]).into_iter().map(|i| i as u32).collect()),
                "edge" => spec.edges.push(Edge { src: w[1].parse().unwrap(), dst: w[2].parse().unwrap(), cases: Vec::new() }),
                "case" => {
                    let c = colon.unwrap();
                    let entries: Vec<Vec<&str>> = w[c + 1..].iter().map(|x| x.split(';').collect()).collect();
                    let mut case = Case {
                        env: Vec::new(),
                        attr: Vec::new(),
                        table: entries.iter().map(|e| e[0].parse().unwrap()).collect(),
                        write: entries
                            .iter()
                            .map(|e| e[1..].iter().map(|x| x.split_once('=').map(|(a, b)| (a[1..].parse().unwrap(), b == "1")).unwrap()).collect())
                            .collect(),
                    };
                    for &x in &w[1..c] {
                        if x.trim_start_matches('!').starts_with('e') {
                            case.env.push(lit(x));
                        } else {
                            case.attr.push(lit(x));
                        }
                    }
                    spec.edges.last_mut().unwrap().cases.push(case);
                }
                "query" => {
                    let end = colon.unwrap_or(w.len());
                    let attr = colon.map_or(Vec::new(), |c| w[c + 1..].iter().map(|x| lit(x)).collect());
                    queries.push(Query { name: w[1].to_string(), v: w[2].parse().unwrap(), bad: nums(&w[3..end]), attr });
                }
                k => panic!("unknown spec line {k}"),
            }
        }
        spec.fail = fail.unwrap_or_else(|| (0..spec.bits).collect());
        spec.order = order.unwrap_or_else(|| (0..spec.bits + spec.attrs).collect());
        (spec, queries)
    }

    /// The spec and queries in the symbolic format of [`Spec::parse`].
    pub fn text(&self, queries: &[Query]) -> String {
        let join = |xs: &mut dyn Iterator<Item = String>| xs.collect::<Vec<_>>().join(" ");
        let lit = |p: &str, &(v, b): &Lit| format!("{}{p}{v}", if b { "" } else { "!" });
        let mut out = format!("sym bits {} attrs {} top {}\n", self.bits, self.attrs, self.top);
        out += &format!("origin {}\n", join(&mut self.origin.iter().map(usize::to_string)));
        for (v, pairs) in self.inject.iter().enumerate().filter(|(_, p)| !p.is_empty()) {
            out += &format!("inject {v} {}\n", join(&mut pairs.iter().map(|(a, e)| format!("{a} {e}"))));
        }
        out += &format!("fail {}\n", join(&mut self.fail.iter().map(u32::to_string)));
        out += &format!("order {}\n", join(&mut self.order.iter().map(u32::to_string)));
        for e in &self.edges {
            out += &format!("edge {} {} {}\n", e.src, e.dst, e.cases.len());
            for c in &e.cases {
                let mut lits = c.env.iter().map(|l| lit("e", l)).chain(c.attr.iter().map(|l| lit("a", l)));
                let entries = c.table.iter().zip(&c.write).map(|(t, w)| w.iter().fold(t.to_string(), |s, &(a, b)| format!("{s};a{a}={}", b as u8)));
                out += &format!("case {} : {}\n", join(&mut lits), join(&mut entries.into_iter()));
            }
        }
        for q in queries {
            let attr = if q.attr.is_empty() { String::new() } else { format!(" : {}", join(&mut q.attr.iter().map(|l| lit("a", l)))) };
            out += &format!("query {} {} {}{attr}\n", q.name, q.v, join(&mut q.bad.iter().map(usize::to_string)));
        }
        out
    }

    /// Whether every case strictly worsens every route, so each environment has one stable
    /// state in rank.
    pub fn increasing(&self) -> bool {
        self.edges.iter().all(|e| e.cases.iter().all(|c| (0..self.top).all(|x| c.table[x] > x)))
    }

    /// Whether `state` (a rank and attribute bits per router; attributes are ignored at `top`)
    /// is stable in `env`: every router selects a best offer among its origin and its edges.
    pub fn stable(&self, env: &[bool], state: &[(usize, Vec<bool>)]) -> bool {
        let n = self.origin.len();
        let mut offers: Vec<Vec<(usize, Vec<bool>)>> = (0..n)
            .map(|v| {
                let mut a = vec![false; self.attrs as usize];
                for &(j, e) in &self.inject[v] {
                    a[j as usize] = env[e as usize];
                }
                vec![(self.origin[v], a)]
            })
            .collect();
        for e in &self.edges {
            let (x, a) = &state[e.src];
            let case = (*x < self.top).then(|| {
                e.cases.iter().find(|c| c.env.iter().all(|&(i, b)| env[i as usize] == b) && c.attr.iter().all(|&(j, b)| a[j as usize] == b))
            });
            offers[e.dst].push(match case.flatten() {
                Some(c) => {
                    let mut b = a.clone();
                    for &(j, val) in &c.write[*x] {
                        b[j as usize] = val;
                    }
                    (c.table[*x], b)
                }
                None => (self.top, a.clone()),
            });
        }
        (0..n).all(|v| {
            let best = offers[v].iter().map(|o| o.0).min().unwrap();
            let (x, a) = &state[v];
            *x == best && (best == self.top || offers[v].iter().any(|o| o.0 == best && o.1 == *a))
        })
    }
}

/// The result of synchronous forward rounds: the state reached, the environments still changing
/// in the last round, and the environments where the last round selected among tied offers.
pub struct Forward {
    pub state: State,
    pub changing: Node,
    pub tied: Node,
}

/// Search work counted independently of elapsed time.
#[derive(Clone, Debug, Default)]
pub struct Stats {
    pub winner_branches: usize,
    pub rank_splits: usize,
    pub attr_splits: usize,
    pub rounds: usize,
    pub leaves: usize,
}

/// A search state: per router and rank, the guard under which the router may select that rank,
/// the live environments, and each router's winner candidate once branched (0 is the origin,
/// `i + 1` the router's `i`-th incoming edge).
#[derive(Clone)]
pub struct State {
    pub g: Vec<Vec<Node>>,
    pub live: Node,
    winner: Vec<Option<usize>>,
}

/// One case compiled to BDDs: its guard and, per sender rank, the positive cube of the levels it
/// writes, the written values, and the written literals.
struct Compiled {
    guard: Node,
    write: Vec<(Node, Node, Vec<Lit>)>,
}

/// A spec compiled into one BDD store, with the search over it.
pub struct Engine<'a> {
    pub spec: &'a Spec,
    pub bdd: Bdd,
    pub stats: Stats,
    /// The positive cube of every attribute level.
    attrs: Node,
    cases: Vec<Vec<Compiled>>,
    /// Per edge, the sender states no case matches.
    none: Vec<Node>,
    /// Per router, its origin route's attribute bits.
    origin: Vec<Node>,
    incoming: Vec<Vec<usize>>,
}

impl<'a> Engine<'a> {
    pub fn new(spec: &'a Spec) -> Self {
        let mut bdd = Bdd::default();
        let env = |i: u32| spec.order[i as usize];
        let attr = |j: u32| spec.order[(spec.bits + j) as usize];
        let attrs = bdd.cube(&(0..spec.attrs).map(|j| (attr(j), true)).collect::<Vec<_>>());
        let mut cases = Vec::new();
        let mut none = Vec::new();
        for e in &spec.edges {
            assert!(e.cases.iter().all(|c| c.table[spec.top] == spec.top), "a case maps top to a route");
            let compiled: Vec<Compiled> = e
                .cases
                .iter()
                .map(|c| {
                    let lits: Vec<Lit> = c.env.iter().map(|&(i, b)| (env(i), b)).chain(c.attr.iter().map(|&(j, b)| (attr(j), b))).collect();
                    let write = c
                        .write
                        .iter()
                        .map(|w| {
                            let lits: Vec<Lit> = w.iter().map(|&(j, b)| (attr(j), b)).collect();
                            let written = bdd.cube(&lits.iter().map(|&(v, _)| (v, true)).collect::<Vec<_>>());
                            (written, bdd.cube(&lits), lits)
                        })
                        .collect();
                    Compiled { guard: bdd.cube(&lits), write }
                })
                .collect();
            let any = compiled.iter().fold(FALSE, |f, c| bdd.or(f, c.guard));
            none.push(bdd.not(any));
            cases.push(compiled);
        }
        let origin = spec
            .inject
            .iter()
            .map(|pairs| {
                (0..spec.attrs).fold(TRUE, |f, j| {
                    let a = bdd.lit(attr(j), true);
                    let bit = match pairs.iter().find(|p| p.0 == j) {
                        Some(&(_, i)) => {
                            let e = bdd.lit(env(i), true);
                            let both = bdd.and(a, e);
                            let na = bdd.not(a);
                            let ne = bdd.not(e);
                            let neither = bdd.and(na, ne);
                            bdd.or(both, neither)
                        }
                        None => bdd.not(a),
                    };
                    bdd.and(f, bit)
                })
            })
            .collect();
        let mut incoming = vec![Vec::new(); spec.origin.len()];
        for (i, e) in spec.edges.iter().enumerate() {
            incoming[e.dst].push(i);
        }
        Engine { spec, bdd, stats: Stats::default(), attrs, cases, none, origin, incoming }
    }

    /// The environment level of environment bit `i`.
    pub fn level(&self, i: u32) -> u32 {
        self.spec.order[i as usize]
    }

    /// The state admitting everything within `live`.
    pub fn start(&mut self, live: Node) -> State {
        let r = self.spec.top + 1;
        State { g: vec![vec![live; r]; self.spec.origin.len()], live, winner: vec![None; self.spec.origin.len()] }
    }

    /// The environments with at most `k` clear failure bits.
    pub fn budget(&mut self, k: Option<u32>) -> Node {
        let fail: Vec<u32> = self.spec.fail.iter().map(|&i| self.level(i)).collect();
        k.map_or(TRUE, |k| self.bdd.at_most_false(&fail, k as usize))
    }

    /// Restricts router `q.v` to the query's bad ranks and attributes.
    pub fn restrict(&mut self, st: &mut State, q: &Query) {
        let lits: Vec<Lit> = q.attr.iter().map(|&(j, b)| (self.spec.order[(self.spec.bits + j) as usize], b)).collect();
        let cube = self.bdd.cube(&lits);
        for x in 0..=self.spec.top {
            st.g[q.v][x] = if !q.bad.contains(&x) {
                FALSE
            } else if x < self.spec.top {
                self.bdd.and(st.g[q.v][x], cube)
            } else {
                st.g[q.v][x]
            };
        }
    }

    fn free(&mut self, f: Node) -> Node {
        self.bdd.exists(f, self.attrs)
    }

    /// The offer of edge `e` at each rank: the receiver's possible route given the sender's
    /// guards, with attributes rewritten by each case.
    fn offer(&mut self, st: &State, e: usize) -> Vec<Node> {
        let (src, top) = (self.spec.edges[e].src, self.spec.top);
        let mut o = vec![FALSE; top + 1];
        o[top] = st.g[src][top];
        for x in 0..top {
            let h = st.g[src][x];
            if h == FALSE {
                continue;
            }
            for c in 0..self.cases[e].len() {
                let t = self.spec.edges[e].cases[c].table[x];
                let gh = self.bdd.and(h, self.cases[e][c].guard);
                let img = if t == top {
                    self.free(gh)
                } else {
                    let (written, values, _) = self.cases[e][c].write[x];
                    let q = self.bdd.exists(gh, written);
                    self.bdd.and(q, values)
                };
                o[t] = self.bdd.or(o[t], img);
            }
            let nh = self.bdd.and(h, self.none[e]);
            let nh = self.free(nh);
            o[top] = self.bdd.or(o[top], nh);
        }
        o
    }

    /// The offer of candidate `c` of router `v`.
    fn candidate(&mut self, st: &State, offers: &[Vec<Node>], v: usize, c: usize) -> Vec<Node> {
        if c > 0 {
            return offers[self.incoming[v][c - 1]].clone();
        }
        let mut o = vec![FALSE; self.spec.top + 1];
        let x = self.spec.origin[v];
        o[x] = if x == self.spec.top { st.live } else { self.origin[v] };
        o
    }

    /// Revises every guard to a fixpoint; `None` when no environment stays live.
    pub fn propagate(&mut self, mut st: State) -> Option<State> {
        let (n, top) = (self.spec.origin.len(), self.spec.top);
        loop {
            self.stats.rounds += 1;
            let before = (st.g.clone(), st.live);
            let offers: Vec<Vec<Node>> = (0..self.spec.edges.len()).map(|e| self.offer(&st, e)).collect();
            for v in 0..n {
                let mut keep = vec![FALSE; top + 1];
                let mut bound = vec![st.live; top + 1];
                let mut won = None;
                for c in 0..=self.incoming[v].len() {
                    let o = self.candidate(&st, &offers, v, c);
                    // Selection: some candidate offers the rank. Bound: the selection is no
                    // worse than each candidate's offer.
                    let mut suffix = FALSE;
                    for x in (0..=top).rev() {
                        keep[x] = self.bdd.or(keep[x], o[x]);
                        let f = self.free(o[x]);
                        suffix = self.bdd.or(suffix, f);
                        bound[x] = self.bdd.and(bound[x], suffix);
                    }
                    // A branched router selects exactly its winner's offer.
                    if st.winner[v] == Some(c) {
                        won = Some(o);
                    }
                }
                if let Some(o) = won {
                    keep = o;
                }
                for x in 0..=top {
                    let k = self.bdd.and(keep[x], bound[x]);
                    let k = if x == top { self.free(k) } else { k };
                    st.g[v][x] = self.bdd.and(st.g[v][x], k);
                }
            }
            for e in 0..self.spec.edges.len() {
                let (src, dst) = (self.spec.edges[e].src, self.spec.edges[e].dst);
                let won = st.winner[dst].is_some_and(|c| c > 0 && self.incoming[dst][c - 1] == e);
                // Backward bound: a sender route whose offer undercuts every selection the
                // receiver can still make is not part of a stable state.
                let mut prefix = vec![FALSE; top + 1];
                let mut acc = FALSE;
                for d in 0..=top {
                    let f = self.free(st.g[dst][d]);
                    acc = self.bdd.or(acc, f);
                    prefix[d] = acc;
                }
                for x in 0..top {
                    let mut cons = TRUE;
                    for c in 0..self.cases[e].len() {
                        let t = self.spec.edges[e].cases[c].table[x];
                        let mut ok = prefix[t];
                        if won {
                            let mut h = st.g[dst][t];
                            if t < top {
                                for &(a, b) in &self.cases[e][c].write[x].2.clone() {
                                    h = self.bdd.restrict(h, a, b);
                                }
                            }
                            ok = self.bdd.and(ok, h);
                        }
                        let ng = self.bdd.not(self.cases[e][c].guard);
                        let imp = self.bdd.or(ng, ok);
                        cons = self.bdd.and(cons, imp);
                    }
                    if won {
                        let matched = self.bdd.not(self.none[e]);
                        let imp = self.bdd.or(matched, st.g[dst][top]);
                        cons = self.bdd.and(cons, imp);
                    }
                    st.g[src][x] = self.bdd.and(st.g[src][x], cons);
                }
                if won {
                    st.g[src][top] = self.bdd.and(st.g[src][top], st.g[dst][top]);
                }
            }
            for v in 0..n {
                let mut any = FALSE;
                for x in 0..=top {
                    let f = self.free(st.g[v][x]);
                    any = self.bdd.or(any, f);
                }
                st.live = self.bdd.and(st.live, any);
            }
            if st.live == FALSE {
                return None;
            }
            for v in 0..n {
                for x in 0..=top {
                    st.g[v][x] = self.bdd.and(st.g[v][x], st.live);
                }
            }
            if (st.g.clone(), st.live) == before {
                return Some(st);
            }
        }
    }

    /// The live environments with a stable state below `st`: all of them, or once `first`
    /// finds a nonempty leaf, that leaf's.
    pub fn search(&mut self, st: State, first: bool) -> Node {
        let Some(st) = self.propagate(st) else { return FALSE };
        let (n, top) = (self.spec.origin.len(), self.spec.top);
        // Branch on the unbranched router with the fewest candidates that can still win.
        let offers: Vec<Vec<Node>> = (0..self.spec.edges.len()).map(|e| self.offer(&st, e)).collect();
        let mut pick: Option<(usize, Vec<usize>)> = None;
        for v in (0..n).filter(|&v| st.winner[v].is_none()) {
            let mut live = Vec::new();
            for c in 0..=self.incoming[v].len() {
                let o = self.candidate(&st, &offers, v, c);
                if (0..=top).any(|x| self.bdd.and(o[x], st.g[v][x]) != FALSE) {
                    live.push(c);
                }
            }
            if pick.as_ref().is_none_or(|p| live.len() < p.1.len()) {
                pick = Some((v, live));
            }
        }
        if let Some((v, live)) = pick {
            let mut acc = FALSE;
            for c in live {
                self.stats.winner_branches += 1;
                let mut child = st.clone();
                child.winner[v] = Some(c);
                let found = self.search(child, first);
                acc = self.bdd.or(acc, found);
                if first && acc != FALSE {
                    break;
                }
            }
            return acc;
        }
        // Every router has a winner: split a rank that overlaps another in some environment,
        // then an attribute bit that takes both values in some environment.
        for v in 0..n {
            let mut seen = FALSE;
            for x in 0..=top {
                let f = self.free(st.g[v][x]);
                if self.bdd.and(f, seen) != FALSE {
                    self.stats.rank_splits += 1;
                    let mut only = st.clone();
                    for y in (0..=top).filter(|&y| y != x) {
                        only.g[v][y] = FALSE;
                    }
                    let mut without = st.clone();
                    without.g[v][x] = FALSE;
                    return self.both(only, without, first);
                }
                seen = self.bdd.or(seen, f);
            }
        }
        for v in 0..n {
            for x in 0..top {
                for j in 0..self.spec.attrs {
                    let a = self.spec.order[(self.spec.bits + j) as usize];
                    let hi = self.bdd.restrict(st.g[v][x], a, true);
                    let lo = self.bdd.restrict(st.g[v][x], a, false);
                    let (hi, lo) = (self.free(hi), self.free(lo));
                    if self.bdd.and(hi, lo) != FALSE {
                        self.stats.attr_splits += 1;
                        let (pos, neg) = (self.bdd.lit(a, true), self.bdd.lit(a, false));
                        let mut set = st.clone();
                        set.g[v][x] = self.bdd.and(st.g[v][x], pos);
                        let mut clear = st.clone();
                        clear.g[v][x] = self.bdd.and(st.g[v][x], neg);
                        return self.both(set, clear, first);
                    }
                }
            }
        }
        self.stats.leaves += 1;
        st.live
    }

    fn both(&mut self, a: State, b: State, first: bool) -> Node {
        let found = self.search(a, first);
        if first && found != FALSE {
            return found;
        }
        let rest = self.search(b, first);
        self.bdd.or(found, rest)
    }

    /// Synchronous rounds from every router at `top` within `live`, for at most `rounds` rounds.
    pub fn forward(&mut self, live: Node, rounds: usize) -> Forward {
        let (n, top) = (self.spec.origin.len(), self.spec.top);
        let mut st = self.start(live);
        for v in 0..n {
            for x in 0..top {
                st.g[v][x] = FALSE;
            }
        }
        let (mut changing, mut tied) = (live, FALSE);
        for _ in 0..rounds {
            self.stats.rounds += 1;
            let offers: Vec<Vec<Node>> = (0..self.spec.edges.len()).map(|e| self.offer(&st, e)).collect();
            let mut next = st.g.clone();
            let mut round_tied = FALSE;
            for v in 0..n {
                let mut any = vec![FALSE; top + 1];
                // Environments where two candidates offer the same rank; with attribute bits
                // the selection there may stand for several routes.
                let mut tie = vec![FALSE; top + 1];
                for c in 0..=self.incoming[v].len() {
                    let o = self.candidate(&st, &offers, v, c);
                    for x in 0..=top {
                        if self.spec.attrs > 0 && x < top {
                            let (f, seen) = (self.free(o[x]), self.free(any[x]));
                            let both = self.bdd.and(f, seen);
                            tie[x] = self.bdd.or(tie[x], both);
                        }
                        any[x] = self.bdd.or(any[x], o[x]);
                    }
                }
                let mut less = FALSE;
                for x in 0..=top {
                    let keep = self.bdd.diff(any[x], less);
                    next[v][x] = self.bdd.and(keep, live);
                    let (f, chosen) = (self.free(any[x]), self.free(next[v][x]));
                    let t = self.bdd.and(tie[x], chosen);
                    round_tied = self.bdd.or(round_tied, t);
                    less = self.bdd.or(less, f);
                }
            }
            tied = round_tied;
            changing = FALSE;
            for v in 0..n {
                for x in 0..=top {
                    if next[v][x] != st.g[v][x] {
                        let d1 = self.bdd.diff(next[v][x], st.g[v][x]);
                        let d2 = self.bdd.diff(st.g[v][x], next[v][x]);
                        let d = self.bdd.or(d1, d2);
                        let d = self.free(d);
                        changing = self.bdd.or(changing, d);
                    }
                }
            }
            st.g = next;
            if changing == FALSE {
                break;
            }
        }
        Forward { state: st, changing, tied }
    }

    /// The environments where some stable state satisfies `q`: all of them, or with `first` a
    /// nonempty subset when one exists. Converged forward rounds without ties reach a stable
    /// state, so their hits are answers; the query-free root `root` contains every stable
    /// state, so environments outside its hits are not. The search decides only the
    /// environments between the two, and none on an increasing spec without attribute bits,
    /// where forward rounds reach the one stable state of every environment.
    /// Without `fwd`, the search decides every environment the root leaves open.
    pub fn answer(&mut self, root: Option<&State>, fwd: Option<&Forward>, q: &Query, first: bool) -> Node {
        let Some(root) = root else { return FALSE };
        let over = self.hits(root, q);
        let mut sure = FALSE;
        if let Some(fwd) = fwd {
            let hit = self.hits(&fwd.state, q);
            let unsure = self.bdd.or(fwd.changing, fwd.tied);
            sure = self.bdd.diff(hit, unsure);
            if self.spec.attrs == 0 && fwd.changing == FALSE && self.spec.increasing() {
                return sure;
            }
        }
        let gap = self.bdd.diff(over, sure);
        if gap == FALSE || first && sure != FALSE {
            return sure;
        }
        let mut st = root.clone();
        st.live = self.bdd.and(st.live, gap);
        for v in 0..st.g.len() {
            for x in 0..st.g[v].len() {
                st.g[v][x] = self.bdd.and(st.g[v][x], st.live);
            }
        }
        self.restrict(&mut st, q);
        let found = self.search(st, first);
        self.bdd.or(sure, found)
    }

    /// The environments where state `st` satisfies query `q`.
    pub fn hits(&mut self, st: &State, q: &Query) -> Node {
        let mut restricted = st.clone();
        self.restrict(&mut restricted, q);
        let mut hit = FALSE;
        for x in 0..=self.spec.top {
            let f = self.free(restricted.g[q.v][x]);
            hit = self.bdd.or(hit, f);
        }
        hit
    }
}
