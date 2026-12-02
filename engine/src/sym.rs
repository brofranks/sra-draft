//! A spec compiled into one BDD store over symbolic environments and route attributes.
//!
//! The store holds each edge case's guard (a BDD over the environment bits and the sender's
//! attribute bits), the attribute bits it writes, the predicates, and each router's origin
//! route, which the backward questions of [`crate::goal`] read. A route is a rank together
//! with a function over the attribute bits of the rank's group.
//!
//! Ranks stay concrete and totally ordered (smaller preferred, `top` is no route), so selection
//! is a minimum. Attribute bits are what policies match and rewrite without changing preference,
//! such as communities: an edge case is guarded by environment literals and literals over the
//! sender's attribute bits, maps the sender's rank by its table, and writes some attribute bits,
//! which may differ per sender rank.
//! Every router uses the same attribute variables for its own route; correlation between routers
//! is carried by the shared environment. At rank `top` the attribute bits are irrelevant and
//! guards are kept free of them.

use std::collections::HashMap;

use crate::bdd::{Bdd, FALSE, Node, TRUE};
use crate::spec::{Lit, Spec, Term};

/// One case compiled to BDDs: per entry, the positive cube of the levels it writes, the written
/// values, and the written literals (in the levels of the sender rank's group). Guards are
/// compiled per group on demand.
pub struct Compiled {
    pub write: Vec<(Node, Node, Vec<Lit>)>,
}

/// A spec compiled into one BDD store.
pub struct Engine<'a> {
    pub spec: &'a Spec,
    pub bdd: Bdd,
    /// Per group, the positive cube of its attribute levels.
    attrs: Vec<Node>,
    preds: Vec<Node>,
    pub cases: Vec<Vec<Compiled>>,
    /// Compiled guards by (edge, case, group). Guards without attribute literals are kept
    /// under group 0.
    guards: HashMap<(usize, usize, u32), Node>,
    /// Per router, its origin route's attribute bits once built (see [`Engine::origin`]).
    pub origin: Vec<Option<Node>>,
    /// Per router, the ranks below `top` that two of its candidates can offer, which a tie
    /// needs, in order. Lists keep this linear in the spec where ranks grow with routers.
    pub shared: Vec<Vec<usize>>,
    /// Per router, the ranks its candidates can offer, `top` included, in order. It selects no
    /// other rank.
    pub ranks: Vec<Vec<usize>>,
    /// The ranks of [`Spec::cut`], computed once since the exact questions and every query's
    /// answer read them. The spec is [increasing](Spec::increasing) when all are empty.
    pub cut: Vec<Vec<usize>>,
}

impl<'a> Engine<'a> {
    pub fn new(spec: &'a Spec) -> Self {
        let mut bdd = Bdd::default();
        let env = |i: u32| spec.order[i as usize];
        let attr = |g: u32, j: u32| spec.order[(spec.bits + g * spec.attrs + j) as usize];
        let attrs: Vec<Node> = (0..spec.groups).map(|g| bdd.cube(&(0..spec.attrs).map(|j| (attr(g, j), true)).collect::<Vec<_>>())).collect();
        let preds: Vec<Node> = spec
            .preds
            .iter()
            .map(|p| {
                p.iter().fold(FALSE, |f, t| {
                    let cube = bdd.cube(&t.iter().map(|&(i, b)| (env(i), b)).collect::<Vec<_>>());
                    bdd.or(f, cube)
                })
            })
            .collect();
        let mut cases = Vec::new();
        for e in &spec.edges {
            let compiled: Vec<Compiled> = e
                .cases
                .iter()
                .map(|c| {
                    let write = c
                        .entries
                        .iter()
                        .map(|(x, t, w)| {
                            assert!(spec.group[*x] == spec.group[*t], "a case moves a route to another attribute group");
                            let lits: Vec<Lit> = w.iter().map(|&(j, b)| (attr(spec.group[*x], j), b)).collect();
                            let written = bdd.cube(&lits.iter().map(|&(v, _)| (v, true)).collect::<Vec<_>>());
                            (written, bdd.cube(&lits), lits)
                        })
                        .collect();
                    Compiled { write }
                })
                .collect();
            cases.push(compiled);
        }
        let mut incoming = vec![Vec::new(); spec.origin.len()];
        for (i, e) in spec.edges.iter().enumerate() {
            incoming[e.dst].push(i);
        }
        let mut shared = vec![Vec::new(); spec.origin.len()];
        let mut ranks = vec![vec![spec.top]; spec.origin.len()];
        for (v, edges) in incoming.iter().enumerate() {
            ranks[v].push(spec.origin[v]);
            ranks[v].extend(edges.iter().flat_map(|&e| spec.edges[e].cases.iter().flat_map(|c| c.entries.iter().map(|x| x.1))));
            ranks[v].sort_unstable();
            ranks[v].dedup();
            // Each candidate's ranks once, so a rank listed twice is offered by two.
            let mut all: Vec<usize> = (spec.origin[v] < spec.top).then_some(spec.origin[v]).into_iter().collect();
            for &e in edges {
                let mut mine: Vec<usize> = spec.edges[e].cases.iter().flat_map(|c| c.entries.iter().map(|x| x.1)).collect();
                mine.sort_unstable();
                mine.dedup();
                all.extend(mine);
            }
            all.sort_unstable();
            shared[v] = all.windows(2).filter(|w| w[0] == w[1]).map(|w| w[0]).collect();
            shared[v].dedup();
        }
        Engine { spec, bdd, attrs, preds, cases, guards: HashMap::new(), origin: vec![None; spec.origin.len()], shared, ranks, cut: spec.cut() }
    }

    /// The attribute bits of router `v`'s origin route: every bit clear except the injected
    /// ones, which equal their environment bits. Built on first use, since with many injected
    /// bits far from the attribute bits in the variable order the routes of all routers are
    /// large, and a small region needs few of them.
    pub fn origin(&mut self, v: usize) -> Node {
        if let Some(n) = self.origin[v] {
            return n;
        }
        let spec = self.spec;
        let pairs = &spec.inject[v];
        let g = if spec.origin[v] < spec.top { spec.group[spec.origin[v]] } else { 0 };
        let f = (0..spec.attrs).fold(TRUE, |f, j| {
            let a = self.bdd.lit(self.attr(g, j), true);
            let bit = match pairs.iter().find(|p| p.0 == j) {
                Some(&(_, i)) => {
                    let e = self.bdd.lit(self.level(i), true);
                    let both = self.bdd.and(a, e);
                    let na = self.bdd.not(a);
                    let ne = self.bdd.not(e);
                    let neither = self.bdd.and(na, ne);
                    self.bdd.or(both, neither)
                }
                None => self.bdd.not(a),
            };
            self.bdd.and(f, bit)
        });
        self.origin[v] = Some(f);
        f
    }

    /// The level of attribute bit `j` of group `g`.
    pub fn attr(&self, g: u32, j: u32) -> u32 {
        self.spec.order[(self.spec.bits + g * self.spec.attrs + j) as usize]
    }

    /// The guard of case `c` of edge `e` for a sender route of group `g`, from the terms
    /// that read no selection atom: the others depend on the region asked ([`Engine::term`]).
    pub fn guard(&mut self, e: usize, c: usize, g: u32) -> Node {
        let case = &self.spec.edges[e].cases[c];
        let g = if case.guard.iter().all(|t| t.attr.is_empty()) { 0 } else { g };
        if let Some(&n) = self.guards.get(&(e, c, g)) {
            return n;
        }
        let mut f = FALSE;
        for t in case.guard.iter().filter(|t| t.sel.is_empty()) {
            let term = self.term(t, g);
            f = self.bdd.or(f, term);
        }
        self.guards.insert((e, c, g), f);
        f
    }

    /// Guard term `t` for a sender route of group `g`, without its selection literals.
    pub fn term(&mut self, t: &Term, g: u32) -> Node {
        let lits: Vec<Lit> = t.env.iter().map(|&(i, b)| (self.level(i), b)).chain(t.attr.iter().map(|&(j, b)| (self.attr(g, j), b))).collect();
        let mut term = self.bdd.cube(&lits);
        for &(k, b) in &t.pred {
            let p = if b { self.preds[k as usize] } else { self.bdd.not(self.preds[k as usize]) };
            term = self.bdd.and(term, p);
        }
        term
    }

    /// The environment level of environment bit `i`.
    pub fn level(&self, i: u32) -> u32 {
        self.spec.order[i as usize]
    }

    /// Compacts the BDD store, keeping what the engine itself and `nodes` hold and remapping
    /// all of them. Every other node the caller holds becomes invalid.
    pub fn compact(&mut self, nodes: &mut [&mut Node]) {
        // Compiled guards and origin routes are rebuilt on demand afterward.
        self.guards.clear();
        self.origin.fill(None);
        let mut roots = self.attrs.clone();
        roots.extend(&self.preds);
        for c in self.cases.iter().flatten() {
            roots.extend(c.write.iter().flat_map(|w| [w.0, w.1]));
        }
        roots.extend(nodes.iter().map(|n| **n));
        let map = self.bdd.compact(&roots);
        let m = |n: &mut Node| *n = map[*n as usize];
        self.attrs.iter_mut().for_each(m);
        self.preds.iter_mut().for_each(m);
        for c in self.cases.iter_mut().flatten() {
            for w in &mut c.write {
                m(&mut w.0);
                m(&mut w.1);
            }
        }
        nodes.iter_mut().for_each(|n| m(n));
    }

    /// The admitted environments: those satisfying `assume` with at most `k` clear failure bits.
    pub fn budget(&mut self, k: Option<u32>) -> Node {
        let fail: Vec<u32> = self.spec.fail.iter().map(|&i| self.level(i)).collect();
        let within = k.map_or(TRUE, |k| self.bdd.at_most_false(&fail, k as usize));
        let assume = if self.spec.assume.is_empty() {
            TRUE
        } else {
            self.spec.assume.clone().iter().fold(FALSE, |f, t| {
                let lits: Vec<Lit> = t.iter().map(|&(i, b)| (self.level(i), b)).collect();
                let cube = self.bdd.cube(&lits);
                self.bdd.or(f, cube)
            })
        };
        self.bdd.and(within, assume)
    }

    /// `f`, a guard at rank `x`, with the attribute bits of `x`'s group quantified out. Guards
    /// at `top` carry no attribute bits.
    pub fn free(&mut self, f: Node, x: usize) -> Node {
        if x == self.spec.top {
            return f;
        }
        self.bdd.exists(f, self.attrs[self.spec.group[x] as usize])
    }
}
