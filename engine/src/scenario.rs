//! Guarded-case network scenarios over Boolean environment bits, their generators, and the
//! independent oracles.
//!
//! The model follows `forward-simulation/src/spec.rs`: ranks are totally ordered with smaller
//! preferred, `top` means no route, and each edge has cases with pairwise disjoint guards. An
//! environment where no case applies offers nothing on that edge. Transfers are rank tables so
//! generators can build them from data.

use std::rc::Rc;

use crate::search::{Candidate, Factor, Order, Problem, Router};
use crate::table;

/// A conjunction of environment-bit literals: bits in `mask` must equal the same bits of `bits`.
#[derive(Clone, Copy, Debug, Default)]
pub struct Cube {
    pub mask: u64,
    pub bits: u64,
}

impl Cube {
    pub fn set(i: u32) -> Self {
        assert!(i < 64, "environments have at most 64 bits");
        Cube { mask: 1 << i, bits: 1 << i }
    }

    pub fn holds(self, env: u64) -> bool {
        env & self.mask == self.bits
    }
}

/// One directed edge with disjoint guarded rank tables.
#[derive(Clone, Debug)]
pub struct Edge {
    pub src: usize,
    pub dst: usize,
    pub cases: Vec<(Cube, Vec<usize>)>,
}

/// A network over `bits` environment bits.
#[derive(Clone, Debug)]
pub struct Spec {
    pub bits: u32,
    pub top: usize,
    pub origin: Vec<usize>,
    pub edges: Vec<Edge>,
}

/// A conjunction of relations over routers, restricted to environments with at most `budget`
/// clear bits when given.
#[derive(Clone, Debug, Default)]
pub struct Query {
    pub rels: Vec<(Vec<usize>, Vec<Vec<usize>>)>,
    pub budget: Option<u32>,
}

impl Query {
    pub fn admits(&self, bits: u32, env: u64) -> bool {
        self.budget.is_none_or(|k| bits - env.count_ones() <= k)
    }

    /// The number of admitted environments over `bits` bits, saturating.
    pub fn count(&self, bits: u32) -> u64 {
        let all = 1u64.checked_shl(bits).unwrap_or(u64::MAX);
        let Some(k) = self.budget else { return all };
        let mut c = 1u64;
        let mut total = 1u64;
        for i in 1..=k.min(bits) as u64 {
            c = c.saturating_mul(bits as u64 - i + 1) / i;
            total = total.saturating_add(c);
        }
        total.min(all)
    }

    /// Every admitted environment over `bits` bits: by clear-bit subsets under a budget,
    /// otherwise all of them.
    pub fn envs(&self, bits: u32) -> Vec<u64> {
        let full = if bits == 64 { u64::MAX } else { (1u64 << bits) - 1 };
        let Some(k) = self.budget else { return (0..=full).collect() };
        fn clear(from: u32, bits: u32, left: u32, env: u64, out: &mut Vec<u64>) {
            out.push(env);
            if left > 0 {
                for i in from..bits {
                    clear(i + 1, bits, left - 1, env & !(1 << i), out);
                }
            }
        }
        let mut out = Vec::new();
        clear(0, bits, k, full, &mut out);
        out
    }

    pub fn holds(&self, routes: &[usize]) -> bool {
        self.rels.iter().all(|(vars, rows)| {
            rows.iter().any(|row| vars.iter().zip(row).all(|(&v, &r)| routes[v] == r))
        })
    }
}

impl Spec {
    pub fn transfer(&self, e: &Edge, env: u64, r: usize) -> usize {
        e.cases.iter().find(|(g, _)| g.holds(env)).map_or(self.top, |(_, f)| f[r])
    }

    /// One synchronous round on a concrete assignment.
    pub fn round(&self, env: u64, state: &[usize]) -> Vec<usize> {
        let mut next = self.origin.clone();
        for e in &self.edges {
            next[e.dst] = next[e.dst].min(self.transfer(e, env, state[e.src]));
        }
        next
    }

    pub fn stable(&self, env: u64, state: &[usize]) -> bool {
        self.round(env, state) == state
    }

    /// Whether every transfer strictly increases every rank below `top` and keeps `top`.
    /// Then each environment has exactly one stable state, the synchronous fixpoint.
    pub fn increasing(&self) -> bool {
        self.edges.iter().flat_map(|e| &e.cases).all(|(_, f)| {
            f[self.top] == self.top && (0..self.top).all(|r| f[r] > r)
        })
    }

    /// The table-engine form: the environment becomes variable 0 ranging over all `2^bits`
    /// assignments, and the query budget becomes a unary factor on it.
    pub fn to_table(&self, query: &Query) -> (table::Network, Vec<table::Factor>) {
        let envs = 1u64 << self.bits;
        let network = table::Network {
            routes: self.top + 1,
            origins: self.origin.iter().map(|&o| vec![o; envs as usize]).collect(),
            edges: self
                .edges
                .iter()
                .map(|e| table::Edge {
                    src: e.src,
                    dst: e.dst,
                    transfer: (0..envs)
                        .map(|env| (0..=self.top).map(|r| self.transfer(e, env, r)).collect())
                        .collect(),
                })
                .collect(),
        };
        let mut factors: Vec<_> = query
            .rels
            .iter()
            .map(|(vars, rows)| table::Factor {
                vars: vars.iter().map(|v| v + 1).collect(),
                rows: rows.clone(),
            })
            .collect();
        if query.budget.is_some() {
            factors.push(table::Factor {
                vars: vec![0],
                rows: (0..envs)
                    .filter(|&env| query.admits(self.bits, env))
                    .map(|env| vec![env as usize])
                    .collect(),
            });
        }
        (network, factors)
    }
}

/// How a search problem represents the environment.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Env {
    /// One variable over all `2^bits` environments, as in the table engine.
    Enumerated,
    /// One {0, 1} variable per bit; an edge relation ranges only over the bits its guards read,
    /// and a failure budget becomes a chain of running-count variables.
    Bits,
}

impl Spec {
    fn env_vars(&self, env: Env) -> usize {
        match env {
            Env::Enumerated => 1,
            Env::Bits => self.bits as usize,
        }
    }

    /// The search problem for `query`. Router `v` is variable `env_vars + v`.
    pub fn problem(&self, query: &Query, env: Env) -> Problem {
        let base = self.env_vars(env);
        let n = self.origin.len();
        let r = self.top + 1;
        let mut sizes = match env {
            Env::Enumerated => vec![1 << self.bits],
            Env::Bits => vec![2; self.bits as usize],
        };
        sizes.extend(std::iter::repeat_n(r, n));
        let mut routers: Vec<Router> = (0..n)
            .map(|v| Router {
                var: base + v,
                candidates: vec![Candidate { support: Rc::new(Factor { vars: vec![base + v], rows: vec![vec![self.origin[v]]] }) }],
            })
            .collect();
        for e in &self.edges {
            assert_ne!(e.src, e.dst, "self-loops are unsupported");
            // The environment variables this edge reads, and each assignment to them as an
            // environment value plus the row prefix.
            let (vars, envs): (Vec<usize>, Vec<(u64, Vec<usize>)>) = match env {
                Env::Enumerated => (vec![0], (0..1u64 << self.bits).map(|x| (x, vec![x as usize])).collect()),
                Env::Bits => {
                    let mask = e.cases.iter().fold(0, |m, (g, _)| m | g.mask);
                    let read: Vec<usize> = (0..64).filter(|i| mask >> i & 1 == 1).collect();
                    let envs = (0..1u64 << read.len())
                        .map(|a| {
                            let prefix: Vec<usize> = (0..read.len()).map(|j| (a >> j & 1) as usize).collect();
                            (read.iter().zip(&prefix).map(|(&i, &b)| (b as u64) << i).sum(), prefix)
                        })
                        .collect();
                    (read, envs)
                }
            };
            let mut scope = vars;
            scope.extend([base + e.src, base + e.dst]);
            let mut support = Vec::new();
            for (x, prefix) in &envs {
                for a in 0..r {
                    let mut row = prefix.clone();
                    row.extend([a, self.transfer(e, *x, a)]);
                    support.push(row);
                }
            }
            routers[e.dst].candidates.push(Candidate { support: Rc::new(Factor { vars: scope, rows: support }) });
        }
        let mut factors: Vec<Rc<Factor>> = query
            .rels
            .iter()
            .map(|(vars, rows)| Rc::new(Factor { vars: vars.iter().map(|v| base + v).collect(), rows: rows.clone() }))
            .collect();
        if let Some(k) = query.budget {
            let k = k as usize;
            match env {
                Env::Enumerated => factors.push(Rc::new(Factor {
                    vars: vec![0],
                    rows: (0..1u64 << self.bits).filter(|&x| query.admits(self.bits, x)).map(|x| vec![x as usize]).collect(),
                })),
                Env::Bits => {
                    // Count variable i holds the number of clear bits among bits 0..=i.
                    let count = sizes.len();
                    sizes.extend(std::iter::repeat_n(k + 1, self.bits as usize));
                    for i in 0..self.bits as usize {
                        let rows = if i == 0 {
                            (0..2).filter(|&b| 1 - b <= k).map(|b| vec![b, 1 - b]).collect()
                        } else {
                            (0..=k)
                                .flat_map(|c| (0..2).map(move |b| (c, b)))
                                .filter(|&(c, b)| c + 1 - b <= k)
                                .map(|(c, b)| vec![c, b, c + 1 - b])
                                .collect()
                        };
                        let vars = if i == 0 { vec![0, count] } else { vec![count + i - 1, i, count + i] };
                        factors.push(Rc::new(Factor { vars, rows }));
                    }
                }
            }
        }
        Problem { sizes, routers, factors, env: base, order: Order::Free, select: true, bounds: true }
    }

    /// The environment and routes of a complete assignment of [`Spec::problem`].
    pub fn decode(&self, env: Env, assignment: &[usize]) -> (u64, Vec<usize>) {
        let base = self.env_vars(env);
        let x = match env {
            Env::Enumerated => assignment[0] as u64,
            Env::Bits => (0..base).map(|i| (assignment[i] as u64) << i).sum(),
        };
        (x, assignment[base..base + self.origin.len()].to_vec())
    }
}

/// Synchronous rounds from the origin: the fixpoint, or `None` if still changing after `bound`.
pub fn sync_oracle(spec: &Spec, env: u64, bound: usize) -> Option<Vec<usize>> {
    let mut state = spec.origin.clone();
    for _ in 0..bound {
        let next = spec.round(env, &state);
        if next == state {
            return Some(state);
        }
        state = next;
    }
    None
}

/// The first admitted environment whose unique stable state satisfies the query. Valid only
/// for increasing specs.
pub fn increasing_oracle(spec: &Spec, query: &Query) -> Option<(u64, Vec<usize>)> {
    assert!(spec.increasing(), "the synchronous oracle needs strictly increasing transfers");
    let bound = spec.origin.len() * (spec.top + 1) + 1;
    query.envs(spec.bits).into_iter().find_map(|env| {
        let state = sync_oracle(spec, env, bound).expect("increasing specs converge");
        query.holds(&state).then_some((env, state))
    })
}

/// Every admitted environment crossed with every route assignment: exact for any spec, but
/// exponential in routers.
pub fn brute_oracle(spec: &Spec, query: &Query) -> Option<(u64, Vec<usize>)> {
    let n = spec.origin.len();
    let r = spec.top + 1;
    let total = r.checked_pow(n as u32).expect("assignment count overflows");
    for env in query.envs(spec.bits) {
        for code in 0..total {
            let state: Vec<_> = (0..n).map(|v| code / r.pow(v as u32) % r).collect();
            if query.holds(&state) && spec.stable(env, &state) {
                return Some((env, state));
            }
        }
    }
    None
}

// ---------------------------------------------------------------------------------------------
// Generators.
// ---------------------------------------------------------------------------------------------

/// A small deterministic generator (xorshift64*), so scenarios need no dependency.
pub struct Rng(pub u64);

impl Rng {
    pub fn next(&mut self) -> u64 {
        self.0 ^= self.0 >> 12;
        self.0 ^= self.0 << 25;
        self.0 ^= self.0 >> 27;
        self.0.wrapping_mul(0x2545_f491_4f6c_dd1d)
    }

    pub fn below(&mut self, n: usize) -> usize {
        (self.next() % n as u64) as usize
    }
}

/// A connected undirected graph: a random spanning tree plus `extra` distinct chords.
pub fn random_graph(n: usize, extra: usize, rng: &mut Rng) -> Vec<(usize, usize)> {
    let mut links: Vec<_> = (1..n).map(|v| (rng.below(v), v)).collect();
    let mut tries = 0;
    while links.len() < n - 1 + extra && tries < 100 * (extra + 1) {
        tries += 1;
        let (a, b) = (rng.below(n), rng.below(n));
        let link = (a.min(b), a.max(b));
        if a != b && !links.contains(&link) {
            links.push(link);
        }
    }
    links
}

/// The rank table adding one hop, saturating at `top`.
fn hop(top: usize) -> Vec<usize> {
    (0..=top).map(|r| (r + 1).min(top)).collect()
}

/// Hop count to router 0 over `links`; the first `failable` links are guarded by environment
/// bits (up when set) and the rest are always up.
pub fn hop_count(n: usize, links: &[(usize, usize)], failable: usize, top: usize) -> Spec {
    let mut origin = vec![top; n];
    origin[0] = 0;
    let edges = links
        .iter()
        .enumerate()
        .flat_map(|(i, &(a, b))| {
            let guard = if i < failable { Cube::set(i as u32) } else { Cube::default() };
            [(a, b), (b, a)].map(|(src, dst)| Edge { src, dst, cases: vec![(guard, hop(top))] })
        })
        .collect();
    Spec { bits: failable as u32, top, origin, edges }
}

/// The links of a `k`-ary fat tree, ordered by breadth-first distance from edge switch 0, so a
/// prefix of them is the neighborhood of that destination. Returns the switch count too.
pub fn fat_tree(k: usize) -> (usize, Vec<(usize, usize)>) {
    let h = k / 2;
    let edge = |pod: usize, i: usize| pod * h + i;
    let agg = |pod: usize, i: usize| k * h + pod * h + i;
    let core = |i: usize, j: usize| 2 * k * h + i * h + j;
    let n = 2 * k * h + h * h;
    let mut links = Vec::new();
    for pod in 0..k {
        for i in 0..h {
            for j in 0..h {
                links.push((edge(pod, i), agg(pod, j)));
                links.push((agg(pod, i), core(i, j)));
            }
        }
    }
    let mut dist = vec![usize::MAX; n];
    dist[0] = 0;
    let mut queue = std::collections::VecDeque::from([0]);
    while let Some(v) = queue.pop_front() {
        for &(a, b) in &links {
            let w = if a == v { b } else if b == v { a } else { continue };
            if dist[w] == usize::MAX {
                dist[w] = dist[v] + 1;
                queue.push_back(w);
            }
        }
    }
    links.sort_by_key(|&(a, b)| dist[a].min(dist[b]));
    (n, links)
}

/// Rank `class * (len_max + 1) + len` for Gao-Rexford classes customer, peer, provider.
pub struct Gr {
    pub len_max: usize,
}

impl Gr {
    pub fn top(&self) -> usize {
        3 * (self.len_max + 1)
    }

    pub fn class(&self, r: usize) -> usize {
        r / (self.len_max + 1)
    }

    /// The rank table for a session where the receiver learns from a neighbor of class `rel`
    /// (0 customer, 1 peer, 2 provider). The sender exports customer routes to everyone and
    /// every route to its customers, unless `leak` exports everything regardless.
    pub fn import(&self, rel: usize, leak: bool) -> Vec<usize> {
        let top = self.top();
        (0..=top)
            .map(|r| {
                let len = r % (self.len_max + 1) + 1;
                let exported = r < top && (leak || rel == 2 || self.class(r) == 0);
                if exported && len <= self.len_max { rel * (self.len_max + 1) + len } else { top }
            })
            .collect()
    }
}

/// A random AS hierarchy. AS 0..tier1 form a peer clique; every later AS buys transit from one
/// or two earlier ASes and occasionally peers with a near neighbor. `externals` origin
/// pseudo-routers announce the destination as customers of random ASes, each
/// present when its environment bit is set. The last router is a sink that receives what AS
/// `watch` exports to a provider; `leak` makes `watch` export every route upward and sideways.
/// Returns the spec and the query "`watch` exports a non-customer route to a provider".
pub fn gao_rexford(
    n: usize,
    externals: usize,
    gr: &Gr,
    leak: bool,
    rng: &mut Rng,
) -> (Spec, Query, usize) {
    let top = gr.top();
    let tier1 = (n / 8).max(2);
    // (customer, provider) and (peer, peer) sessions.
    let mut transit = Vec::new();
    let mut peering: Vec<(usize, usize)> = Vec::new();
    for a in 0..tier1 {
        for b in a + 1..tier1 {
            peering.push((a, b));
        }
    }
    for v in tier1..n {
        let p = rng.below(v);
        transit.push((v, p));
        if rng.below(2) == 0 {
            let q = rng.below(v);
            if q != p {
                transit.push((v, q));
            }
        }
        if v > tier1 && rng.below(3) == 0 {
            let q = v - 1;
            if !transit.contains(&(v, q)) {
                peering.push((q, v));
            }
        }
    }
    // The watched AS: the last one with two sessions above it, else the last AS.
    let watch = (tier1..n)
        .rev()
        .find(|&v| transit.iter().filter(|&&(c, _)| c == v).count() >= 2)
        .unwrap_or(n - 1);
    let sink = n + externals;
    let mut origin = vec![top; sink + 1];
    let mut edges = Vec::new();
    let mut session = |src: usize, dst: usize, rel: usize, guard: Cube| {
        edges.push(Edge { src, dst, cases: vec![(guard, gr.import(rel, leak && src == watch && rel != 2))] });
    };
    for &(c, p) in &transit {
        session(c, p, 0, Cube::default());
        session(p, c, 2, Cube::default());
    }
    for &(a, b) in &peering {
        session(a, b, 1, Cube::default());
        session(b, a, 1, Cube::default());
    }
    for i in 0..externals {
        let x = n + i;
        origin[x] = 0;
        session(x, rng.below(n), 0, Cube::set(i as u32));
    }
    session(watch, sink, 0, Cube::default());
    let rows = (0..top)
        .filter(|&w| gr.class(w) != 0)
        .flat_map(|w| (0..top).map(move |s| vec![w, s]))
        .collect();
    let query = Query { rels: vec![(vec![watch, sink], rows)], budget: None };
    (Spec { bits: externals as u32, top, origin, edges }, query, watch)
}

/// The ring gadget of `Routing/Examples/Ring.lean`: each node has a direct route of rank 1 and
/// prefers its successor's direct route (rank 0); two nodes give DISAGREE (two stable states)
/// and three give BAD GADGET (none). Import edge `i` is enabled by environment bit `i`.
pub fn ring_gadget(n: usize) -> Spec {
    let import = vec![2, 0, 2];
    Spec {
        bits: n as u32,
        top: 2,
        origin: vec![1; n],
        edges: (0..n)
            .map(|i| Edge {
                src: (i + 1) % n,
                dst: i,
                cases: vec![(Cube::set(i as u32), import.clone())],
            })
            .collect(),
    }
}

/// Ring gadgets ([`ring_gadget`]) of `sizes` side by side, each with environment bits of its
/// own. With `chain`, the first router of each gadget also offers the next gadget's first
/// router its direct route at rank 0, through an import edge with a bit of its own, so the
/// cycles of every gadget interact.
pub fn ring_gadgets(sizes: &[usize], chain: bool) -> Spec {
    let mut spec = Spec { bits: 0, top: 2, origin: Vec::new(), edges: Vec::new() };
    let mut firsts = Vec::new();
    for &n in sizes {
        let (v, b) = (spec.origin.len(), spec.bits);
        let ring = ring_gadget(n);
        firsts.push(v);
        spec.origin.extend(ring.origin);
        spec.edges.extend(ring.edges.into_iter().map(|e| Edge {
            src: e.src + v,
            dst: e.dst + v,
            cases: e.cases.into_iter().map(|(c, t)| (Cube { mask: c.mask << b, bits: c.bits << b }, t)).collect(),
        }));
        spec.bits += ring.bits;
    }
    for w in firsts.windows(2).filter(|_| chain) {
        spec.edges.push(Edge { src: w[0], dst: w[1], cases: vec![(Cube::set(spec.bits), vec![2, 0, 2])] });
        spec.bits += 1;
    }
    spec
}

/// A named query from a spec file: router `v` selects one of `bad`.
pub struct Named {
    pub name: String,
    pub v: usize,
    pub bad: Vec<usize>,
}

impl Spec {
    /// Parses the line format written by `translate/internet2.py`: `bits B top T`,
    /// `origin o..`, `edge src dst n` followed by `n` lines `case mask bits t0..tT`, and
    /// `query name v r..`.
    pub fn parse(text: &str) -> (Spec, Vec<Named>) {
        let mut spec = Spec { bits: 0, top: 0, origin: Vec::new(), edges: Vec::new() };
        let mut queries = Vec::new();
        for line in text.lines() {
            let w: Vec<&str> = line.split_whitespace().collect();
            let num = |i: usize| -> usize { w[i].parse().unwrap() };
            let nums = |from: usize| -> Vec<usize> { w[from..].iter().map(|x| x.parse().unwrap()).collect() };
            match w[0] {
                "bits" => (spec.bits, spec.top) = (num(1) as u32, num(3)),
                "origin" => spec.origin = nums(1),
                "edge" => spec.edges.push(Edge { src: num(1), dst: num(2), cases: Vec::new() }),
                "case" => {
                    let cube = Cube { mask: w[1].parse().unwrap(), bits: w[2].parse().unwrap() };
                    spec.edges.last_mut().unwrap().cases.push((cube, nums(3)));
                }
                "query" => queries.push(Named { name: w[1].to_string(), v: num(2), bad: nums(3) }),
                k => panic!("unknown spec line {k}"),
            }
        }
        (spec, queries)
    }

    /// The spec in the format of [`Spec::parse`], followed by `query` as `budget k`, then one
    /// `rel v..` line per relation with its allowed rows as `row r..` lines.
    pub fn text(&self, query: &Query) -> String {
        let join = |xs: &[usize]| xs.iter().map(usize::to_string).collect::<Vec<_>>().join(" ");
        let mut out = format!("bits {} top {}\norigin {}\n", self.bits, self.top, join(&self.origin));
        for e in &self.edges {
            out += &format!("edge {} {} {}\n", e.src, e.dst, e.cases.len());
            for (g, f) in &e.cases {
                out += &format!("case {} {} {}\n", g.mask, g.bits, join(f));
            }
        }
        if let Some(k) = query.budget {
            out += &format!("budget {k}\n");
        }
        for (vars, rows) in &query.rels {
            out += &format!("rel {}\n", join(vars));
            for row in rows {
                out += &format!("row {}\n", join(row));
            }
        }
        out
    }
}
