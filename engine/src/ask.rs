//! Backward evaluation: the environments in which a router's selected route satisfies a
//! predicate, computed by preimage through transfers and through best-route selection.
//!
//! `ask(v, P)` takes a predicate `P` over the environment, the route variables of block 0
//! (the selected route of `v`), and parameter blocks, and returns the set of environments
//! and parameter values in which `v` selects a route satisfying `P`. No record of a selected
//! route is ever computed. Selection is pulled back with a symbolic key `k`:
//!
//! ```text
//! ask(v, P) = exists k. OR_i [ offer_i(P and key = k)
//!                              and no earlier offer has a key at least k
//!                              and no later offer has a key above k ]
//! offer_i(P) = ask(src_i, P o T_i)      for an edge with transfer T_i
//!            = P(origin record)         for an origin
//! ```
//!
//! Offers are the router's origins and then its incoming edges, earlier offers winning equal
//! keys, as in [`route::select`]. A cut router's selected route is a block of residual
//! variables: a predicate about it is the predicate on those variables, and the router's own
//! selection equation, pulled back the same way, relates the block to the environment.
//! Residual variables are projected only after the query and every such equation are joined.
//!
//! Goals are tabled. Around a cycle of worsening edges a goal depends on itself: whether a
//! router holds a key above `k` depends on whether its neighbors do at better keys. That
//! recursion is well-founded in the key and not in the goal, so a goal met again while it is
//! being answered reads its current answer (initially nowhere), and answers are recomputed
//! until none changes. That is iteration from "no routes", restricted to the goals the
//! query reaches.

use std::collections::{HashMap, HashSet};
use std::time::Instant;

use crate::bdd::{Bdd, FALSE, Node, TRUE};
use crate::net::{Net, Query};
use crate::rec::Plan;
use crate::route::{self, Alg, BLOCKS, Bdds, ROUTE};

/// Optional steps, each off in the literal algorithm.
#[derive(Clone, Copy, Default, Debug)]
pub struct Opts {
    /// A predicate closed upward under preference holds of the best offer exactly when it
    /// holds of some offer, so it needs no key.
    pub up: bool,
    /// Challengers are asked only of offers ordered against an offer that can deliver a
    /// candidate.
    pub lazy: bool,
    /// A key block that the rest of a predicate determines is split off as a relation
    /// between parameters, and the goal is asked without it.
    pub factor: bool,
    /// Key blocks of a goal are renamed to the lowest ones, so goals that differ only in
    /// the names of their keys share an answer.
    pub canon: bool,
    /// A candidate, whose key is the local key, is split by the cases of the other route
    /// bits it reads into route predicates over the local key alone, each joined with a
    /// relation between parameters and environment. Asking is a Boolean homomorphism in
    /// the predicate, so the cases are asked separately.
    pub split: bool,
}

#[derive(Default, Debug, Clone)]
pub struct Stats {
    /// Calls, memo hits, and distinct goals.
    pub asks: usize,
    pub hits: usize,
    pub goals: usize,
    /// Goals answered without a key, and keys introduced.
    pub up: usize,
    pub keys: usize,
    /// Largest number of key blocks in one predicate, and deepest recursion.
    pub live: usize,
    pub depth: usize,
    /// Largest predicate asked, in decision nodes.
    pub pred: usize,
    pub cut: usize,
    pub peak: usize,
    /// Recomputed goals after an answer they read changed, and key blocks split off.
    pub redo: usize,
    pub split: usize,
    /// Most cases one candidate was split into.
    pub terms: usize,
    /// Milliseconds in preimages, in key elimination, and in the final join.
    pub ms: [f64; 3],
}

pub struct Ask<'a> {
    pub bdd: Bdd,
    net: &'a Net,
    opts: Opts,
    /// Block 0 as a record, and the record positions of the key bits.
    x: Vec<Node>,
    key: Vec<usize>,
    /// Per edge, the offer made from the route in block 0.
    out: Vec<Vec<Node>>,
    born: Vec<Vec<Node>>,
    /// Per cut router, its residual record; and the ones a goal has read.
    guess: Vec<Option<Vec<Node>>>,
    read: Vec<usize>,
    /// The first block free for keys.
    base: u32,
    /// Tabled goals, their current answers, the goals that read each, and those to redo.
    index: HashMap<(usize, Node), usize>,
    goals: Vec<(usize, Node)>,
    value: Vec<Node>,
    readers: Vec<Vec<usize>>,
    dirty: Vec<usize>,
    queued: HashSet<usize>,
    /// The goals being answered, innermost last.
    stack: Vec<usize>,
    closed: HashMap<Node, bool>,
    trace: bool,
    pub stats: Stats,
}

impl<'a> Ask<'a> {
    pub fn new(net: &'a Net, plan: &Plan, opts: Opts) -> Self {
        let s = &net.schema;
        let mut bdd = Bdd::default();
        let x = route::vars(&mut bdd, s, 0);
        let key = s.key.iter().flat_map(|&(f, _)| (0..s.widths[f]).map(move |i| s.bit(f, i))).collect();
        let out = net.edges.iter().map(|e| route::transfer(&mut Bdds(&mut bdd), s, &x, &e.cases)).collect();
        let born = net.origins.iter().map(|o| route::origin(&mut Bdds(&mut bdd), s, o)).collect();
        let mut base = 1;
        let guess = (0..net.routers)
            .map(|v| {
                plan.cut[v].then(|| {
                    base += 1;
                    route::vars(&mut bdd, s, base - 1)
                })
            })
            .collect();
        Ask { bdd, net, opts, x, key, out, born, guess, read: Vec::new(), base, index: HashMap::new(), goals: Vec::new(), value: Vec::new(), readers: Vec::new(), dirty: Vec::new(), queued: HashSet::new(), stack: Vec::new(), closed: HashMap::new(), trace: std::env::var("HYBRID_TRACE").is_ok(), stats: Stats::default() }
    }

    /// Predicate `p` with the route of `block` replaced by record `r`.
    fn subst(&mut self, p: Node, block: u32, r: &[Node]) -> Node {
        let t = Instant::now();
        let g = route::graph(&self.bdd, p);
        let mut a = Bdds(&mut self.bdd);
        let mut val = HashMap::<Node, Node>::new();
        for &(f, v, lo, hi) in &g {
            let x = if v >= ROUTE && (v - ROUTE) % BLOCKS == block { r[((v - ROUTE) / BLOCKS) as usize] } else { a.0.lit(v, true) };
            let [l, h] = [lo, hi].map(|c| if c <= TRUE { c } else { val[&c] });
            let y = a.ite(x, h, l);
            val.insert(f, y);
        }
        self.stats.ms[0] += t.elapsed().as_secs_f64() * 1e3;
        if p <= TRUE { p } else { val[&p] }
    }

    fn cube(&mut self, block: u32, bits: impl Iterator<Item = usize>) -> Node {
        self.bdd.cube(&bits.map(|i| (ROUTE + BLOCKS * i as u32 + block, true)).collect::<Vec<_>>())
    }

    /// Whether `p` is closed upward under preference at every environment and parameter.
    fn closed(&mut self, p: Node) -> bool {
        if let Some(&c) = self.closed.get(&p) {
            return c;
        }
        let s = &self.net.schema;
        let y = route::vars(&mut self.bdd, s, BLOCKS - 1);
        let mut a = Bdds(&mut self.bdd);
        let worse = route::better(&mut a, s, &self.x, &y);
        let fine = a.not(worse);
        let rel = a.all([p, y[0], fine]);
        let xs = self.cube(0, 0..s.width as usize);
        let up = self.bdd.exists(rel, xs);
        let x = self.x.clone();
        let up = self.subst(up, BLOCKS - 1, &x);
        self.closed.insert(p, up == p);
        up == p
    }

    /// Where offer `i` of router `v` satisfies `p`.
    fn offer(&mut self, v: usize, i: usize, p: Node) -> Node {
        let born = &self.net.born[v];
        if i < born.len() {
            let r = self.born[born[i]].clone();
            return self.subst(p, 0, &r);
        }
        let k = self.net.into[v][i - born.len()];
        let r = self.out[k].clone();
        let pre = self.subst(p, 0, &r);
        self.ask(self.net.edges[k].src, pre)
    }

    /// The key blocks `p` mentions, ascending.
    fn blocks(&self, p: Node) -> Vec<u32> {
        let mut used: Vec<u32> = self.bdd.support(p).into_iter().filter(|&x| x >= ROUTE).map(|x| (x - ROUTE) % BLOCKS).filter(|&b| b >= self.base).collect();
        used.sort_unstable();
        used.dedup();
        used
    }

    /// Predicate `p` with key block `from[i]` renamed to `to[i]`.
    fn rename(&mut self, p: Node, from: &[u32], to: &[u32]) -> Node {
        if from == to {
            return p;
        }
        let g = route::graph(&self.bdd, p);
        let mut a = Bdds(&mut self.bdd);
        let mut val = HashMap::<Node, Node>::new();
        for &(f, v, lo, hi) in &g {
            let w = match from.iter().position(|&b| v >= ROUTE && (v - ROUTE) % BLOCKS == b) {
                Some(i) => v - from[i] + to[i],
                None => v,
            };
            let x = a.0.lit(w, true);
            let [l, h] = [lo, hi].map(|c| if c <= TRUE { c } else { val[&c] });
            let y = a.ite(x, h, l);
            val.insert(f, y);
        }
        if p <= TRUE { p } else { val[&p] }
    }

    /// Where router `v` selects a route satisfying `p`.
    pub fn ask(&mut self, v: usize, p: Node) -> Node {
        let mut p = self.bdd.and(p, self.x[0]);
        if p == FALSE {
            return FALSE;
        }
        self.stats.asks += 1;
        if let Some(g) = self.guess[v].clone() {
            if !self.read.contains(&v) {
                self.read.push(v);
            }
            return self.subst(p, 0, &g);
        }
        // `p` implies its projection `rel` onto environment and parameters. A key block is
        // dropped when `p` is its projection without the block, joined with `rel`.
        let mut rel = TRUE;
        if self.opts.factor {
            let xs = self.cube(0, 0..self.net.schema.width as usize);
            let r = self.bdd.exists(p, xs);
            for b in self.blocks(p) {
                let ks = self.cube(b, self.key.clone().into_iter());
                let q = self.bdd.exists(p, ks);
                if self.bdd.and(q, r) == p {
                    p = q;
                    rel = r;
                    self.stats.split += 1;
                }
            }
        }
        let used = self.blocks(p);
        let names: Vec<u32> = if self.opts.canon { (self.base..).take(used.len()).collect() } else { used.clone() };
        let p = self.rename(p, &used, &names);
        let g = match self.index.get(&(v, p)) {
            Some(&g) => {
                self.stats.hits += 1;
                g
            }
            None => {
                let g = self.goals.len();
                self.index.insert((v, p), g);
                self.goals.push((v, p));
                self.value.push(FALSE);
                self.readers.push(Vec::new());
                self.redo(g);
                g
            }
        };
        if let Some(&top) = self.stack.last() {
            if !self.readers[g].contains(&top) {
                self.readers[g].push(top);
            }
        }
        let r = self.rename(self.value[g], &names, &used);
        self.bdd.and(r, rel)
    }

    /// Answers goal `g` from the current answers of the goals it reads, and queues its
    /// readers when its answer changed.
    fn redo(&mut self, g: usize) {
        let (v, p) = self.goals[g];
        if self.trace && (self.stats.redo + self.goals.len()) % 500 == 0 {
            eprintln!("trace goals={} redo={} asks={} depth={} nodes={} router={v} pred={} blocks={:?}", self.goals.len(), self.stats.redo, self.stats.asks, self.stack.len(), self.bdd.size(), route::graph(&self.bdd, p).len(), self.blocks(p));
        }
        self.stack.push(g);
        self.stats.depth = self.stats.depth.max(self.stack.len());
        let r = self.body(v, p);
        self.stack.pop();
        if r != self.value[g] {
            self.value[g] = r;
            for i in 0..self.readers[g].len() {
                let reader = self.readers[g][i];
                if self.queued.insert(reader) {
                    self.dirty.push(reader);
                }
            }
        }
    }

    /// Recomputes goals until no answer changes; returns how many were recomputed.
    fn settle(&mut self) -> usize {
        let mut n = 0;
        while let Some(g) = self.dirty.pop() {
            self.queued.remove(&g);
            self.redo(g);
            n += 1;
            self.stats.redo += 1;
        }
        n
    }

    /// Predicate `p` on routes with key `k` (`same` says the route's key is `k`), as cases
    /// `(route predicate over k, relation)` whose conjunctions partition it: one case per
    /// distinct relation left by fixing the other route bits `p` reads.
    fn split(&mut self, p: Node, same: Node, k: &[Node]) -> Vec<(Node, Node)> {
        let mut r = self.x.clone();
        for &i in &self.key {
            r[i] = k[i];
        }
        let q = self.subst(p, 0, &r);
        let bits: Vec<u32> = self.bdd.support(q).into_iter().filter(|&x| x >= ROUTE && (x - ROUTE) % BLOCKS == 0).collect();
        if bits.len() > 16 {
            let cand = self.bdd.and(p, same);
            return vec![(cand, TRUE)];
        }
        let mut cases = vec![(q, same)];
        for &b in &bits {
            let mut next: Vec<(Node, Node)> = Vec::new();
            for &(f, a) in &cases {
                for value in [false, true] {
                    let g = self.bdd.restrict(f, b, value);
                    if g == FALSE {
                        continue;
                    }
                    let l = self.bdd.lit(b, value);
                    let a = self.bdd.and(a, l);
                    match next.iter_mut().find(|(h, _)| *h == g) {
                        Some((_, c)) => *c = self.bdd.or(*c, a),
                        None => next.push((g, a)),
                    }
                }
            }
            cases = next;
        }
        cases.into_iter().map(|(rel, a)| (a, rel)).collect()
    }

    /// The selection equation of `v` pulled back from `p`, which implies validity.
    fn body(&mut self, v: usize, p: Node) -> Node {
        self.stats.pred = self.stats.pred.max(route::graph(&self.bdd, p).len());
        let n = self.net.born[v].len() + self.net.into[v].len();
        if self.opts.up && self.closed(p) {
            self.stats.up += 1;
            let mut any = FALSE;
            for i in 0..n {
                let o = self.offer(v, i, p);
                any = self.bdd.or(any, o);
            }
            return any;
        }
        let s = &self.net.schema;
        let used = self.blocks(p);
        let block = (self.base..BLOCKS - 1).find(|b| !used.contains(b)).expect("a free key block");
        self.stats.keys += 1;
        self.stats.live = self.stats.live.max(used.len() + 1);
        let mut k = vec![FALSE; s.width as usize];
        for &i in &self.key {
            k[i] = self.bdd.lit(ROUTE + BLOCKS * i as u32 + block, true);
        }
        let mut a = Bdds(&mut self.bdd);
        let mut same = TRUE;
        for &i in &self.key {
            let e = a.xnor(self.x[i], k[i]);
            same = a.and(same, e);
        }
        let cand = a.and(p, same);
        let above = route::better(&mut a, s, &self.x, &k);
        let gt = a.and(self.x[0], above);
        let below = route::better(&mut a, s, &k, &self.x);
        let nb = a.not(below);
        let ge = a.and(self.x[0], nb);
        let terms = if self.opts.split { self.split(p, same, &k) } else { vec![(cand, TRUE)] };
        self.stats.terms = self.stats.terms.max(terms.len());
        let d: Vec<Node> = (0..n)
            .map(|i| {
                let mut any = FALSE;
                for &(c, rel) in &terms {
                    let o = self.offer(v, i, c);
                    let o = self.bdd.and(o, rel);
                    any = self.bdd.or(any, o);
                }
                any
            })
            .collect();
        // Offers before the last that can deliver a candidate are compared from above
        // (ties lose to them), offers after the first from below.
        let first = d.iter().position(|&x| x != FALSE).unwrap_or(n);
        let last = d.iter().rposition(|&x| x != FALSE).map_or(0, |i| i + 1);
        let lazy = self.opts.lazy;
        let (mut before, mut acc) = (Vec::with_capacity(n), FALSE);
        for i in 0..n {
            before.push(acc);
            if !lazy || i + 1 < last {
                let o = self.offer(v, i, ge);
                acc = self.bdd.or(acc, o);
            }
        }
        let (mut after, mut acc) = (vec![FALSE; n], FALSE);
        for i in (0..n).rev() {
            after[i] = acc;
            if !lazy || i > first {
                let o = self.offer(v, i, gt);
                acc = self.bdd.or(acc, o);
            }
        }
        let mut any = FALSE;
        for i in 0..n {
            let beaten = self.bdd.or(before[i], after[i]);
            let wins = self.bdd.diff(d[i], beaten);
            any = self.bdd.or(any, wins);
        }
        let t = Instant::now();
        let ks = self.cube(block, self.key.clone().into_iter());
        let r = self.bdd.exists(any, ks);
        self.stats.ms[1] += t.elapsed().as_secs_f64() * 1e3;
        r
    }

    /// The admitted environments with a stable state satisfying `q` (for `no` queries, those
    /// without one).
    pub fn query(&mut self, q: &Query, budget: Option<usize>) -> Node {
        // The join is rebuilt until a pass leaves every answer it read unchanged.
        let mut any = self.join(q);
        while self.settle() > 0 {
            any = self.join(q);
        }
        let t = Instant::now();
        let s = &self.net.schema;
        for c in self.read.clone() {
            let b = self.guess.iter().take(c + 1).filter(|g| g.is_some()).count() as u32;
            let gs = self.cube(b, 0..s.width as usize);
            any = self.bdd.exists(any, gs);
        }
        let h = route::admitted(&mut self.bdd, self.net, budget);
        let r = self.bdd.and(any, h);
        self.stats.ms[2] += t.elapsed().as_secs_f64() * 1e3;
        self.stats.cut = self.read.len();
        self.stats.goals = self.goals.len();
        self.stats.peak = self.bdd.peak;
        if q.no { self.bdd.diff(h, r) } else { r }
    }
}

impl Ask<'_> {
    /// The query over the current answers, joined with the selection equation of every
    /// residual record read.
    fn join(&mut self, q: &Query) -> Node {
        let s = &self.net.schema;
        let mut any = FALSE;
        for term in &q.dnf {
            let mut all = TRUE;
            for at in term {
                let p = route::holds(&mut Bdds(&mut self.bdd), s, &self.x, &at.tests);
                let r = self.ask(at.router, p);
                let r = if at.holds { r } else { self.bdd.not(r) };
                all = self.bdd.and(all, r);
            }
            any = self.bdd.or(any, all);
        }
        // Each residual record read so far must be its router's selected route, which may
        // read further residual records.
        let mut done = 0;
        while done < self.read.len() {
            let c = self.read[done];
            done += 1;
            let g = self.guess[c].clone().unwrap();
            let mut a = Bdds(&mut self.bdd);
            let eq = route::eq(&mut a, &self.x, &g);
            let none = g.iter().fold(TRUE, |acc, &b| {
                let nb = a.not(b);
                a.and(acc, nb)
            });
            let held = self.body(c, eq);
            let route = self.body(c, self.x[0]);
            let empty = self.bdd.diff(none, route);
            let agree = self.bdd.or(held, empty);
            any = self.bdd.and(any, agree);
        }
        any
    }
}

/// `f` of store `from` rebuilt in `to`.
pub fn copy(from: &Bdd, f: Node, to: &mut Bdd) -> Node {
    let mut val = HashMap::<Node, Node>::new();
    for (g, v, lo, hi) in route::graph(from, f) {
        let [l, h] = [lo, hi].map(|c| if c <= TRUE { c } else { val[&c] });
        let x = to.lit(v, true);
        let y = Bdds(to).ite(x, h, l);
        val.insert(g, y);
    }
    if f <= TRUE { f } else { val[&f] }
}
