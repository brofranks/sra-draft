//! Demand-driven rank equations over a shared environment and one routing state.

use std::rc::Rc;

use crate::bdd::{Bdd, FALSE, Mixed, Node, TRUE};
use crate::expr::{Expr, Store};
use crate::spec::{Atom, Lit, Query, Spec};

#[derive(Default)]
struct Rank {
    rank: usize,
    offers: Vec<(usize, usize, usize)>,
}

struct Inputs {
    ranks: Vec<Vec<Rank>>,
    read: Vec<u32>,
}

impl Inputs {
    fn new(spec: &Spec) -> Self {
        let mut offers = vec![Mixed::<usize, Vec<_>>::default(); spec.origin.len()];
        let mut read = spec.fail.clone();
        for (e, edge) in spec.edges.iter().enumerate() {
            for (c, case) in edge.cases.iter().enumerate() {
                read.extend(case.guard.iter().flat_map(|term| term.env.iter().map(|l| l.0)));
                for &(from, to, _) in &case.entries {
                    offers[edge.dst].entry(to).or_default().push((e, c, from));
                }
            }
        }
        read.sort_unstable();
        read.dedup();
        let ranks = offers.into_iter().zip(&spec.origin).map(|(mut by_rank, &origin)| {
            by_rank.entry(origin).or_default();
            by_rank.entry(spec.top).or_default();
            let mut ranks: Vec<_> = by_rank.into_iter().map(|(rank, offers)| Rank { rank, offers }).collect();
            ranks.sort_unstable_by_key(|r| r.rank);
            ranks
        }).collect();
        Self { ranks, read }
    }
}

#[derive(Clone, Default)]
struct Memo {
    selection: Option<Expr>,
    delivery: Option<Expr>,
    better: Option<Expr>,
}

/// The equations and their environment BDDs within a fixed probe or the full domain.
pub struct Goals<'a> {
    pub spec: &'a Spec,
    inputs: Rc<Inputs>,
    pub bdd: Bdd,
    pub live: Node,
    pub store: Store,
    pub budget: Option<u32>,
    fixed: Vec<Option<bool>>,
    preds: Vec<Node>,
    guards: Mixed<(usize, usize), Expr>,
    memo: Vec<Vec<Memo>>,
    closed: bool,
}

impl<'a> Goals<'a> {
    pub fn new(spec: &'a Spec, budget: Option<u32>) -> Self {
        assert!(spec.attrs == 0, "retained selections require attrs 0");
        Self::region(spec, budget, Rc::new(Inputs::new(spec)), vec![None; spec.bits as usize])
    }

    fn region(spec: &'a Spec, budget: Option<u32>, inputs: Rc<Inputs>, fixed: Vec<Option<bool>>) -> Self {
        let memo = inputs.ranks.iter().map(|rs| vec![Memo::default(); rs.len()]).collect();
        let mut g = Self { spec, inputs, budget, fixed, memo, bdd: Bdd::default(), live: TRUE,
            store: Store::default(), preds: Vec::new(), guards: Mixed::default(), closed: false };
        let point: Vec<_> = g.fixed.iter().enumerate().filter_map(|(i, &v)| Some((spec.order[i], v?))).collect();
        g.live = g.bdd.cube(&point);
        if let Some(k) = budget {
            let vars: Vec<_> = spec.fail.iter().map(|&i| spec.order[i as usize]).collect();
            let within = g.bdd.at_most_false(&vars, k as usize);
            g.live = g.bdd.and(g.live, within);
        }
        if !spec.assume.is_empty() {
            let allowed = g.dnf(&spec.assume);
            g.live = g.bdd.and(g.live, allowed);
        }
        g.preds = spec.preds.iter().map(|p| g.dnf(p)).collect();
        g
    }

    fn cube(&mut self, lits: &[Lit]) -> Node {
        let mut free = Vec::new();
        for &(i, b) in lits {
            match self.fixed[i as usize] {
                Some(value) if value != b => return FALSE,
                Some(_) => (),
                None => free.push((self.spec.order[i as usize], b)),
            }
        }
        self.bdd.cube(&free)
    }

    fn dnf(&mut self, terms: &[Vec<Lit>]) -> Node {
        terms.iter().fold(FALSE, |acc, term| {
            let f = self.cube(term);
            self.bdd.or(acc, f)
        })
    }

    /// The parent's all-failed and all-read-up probes, optionally around a candidate cube.
    pub fn probe(&self, cube: &[Lit], up: bool, point: bool) -> Self {
        let mut fixed = vec![None; self.spec.bits as usize];
        let bits = if up { &self.inputs.read } else { &self.spec.fail };
        for &i in bits { fixed[i as usize] = Some(up); }
        for &(i, b) in cube { fixed[i as usize] = Some(b); }
        let g = Self::region(self.spec, self.budget, self.inputs.clone(), fixed);
        if point && g.live != FALSE && g.fixed.contains(&None) {
            let env = g.environment(g.live).expect("a nonempty probe has an environment");
            return Self::region(self.spec, self.budget, self.inputs.clone(), env.into_iter().map(Some).collect());
        }
        g
    }

    pub fn environment(&self, root: Node) -> Option<Vec<bool>> {
        let mut levels = vec![false; self.spec.bits as usize];
        for (i, b) in self.bdd.witness(root)? { levels[i as usize] = b; }
        Some(self.spec.order.iter().map(|&l| levels[l as usize]).collect())
    }

    fn guard(&mut self, edge: usize, case: usize) -> Expr {
        if let Some(&f) = self.guards.get(&(edge, case)) { return f; }
        let spec = self.spec;
        let mut terms = Vec::new();
        for t in &spec.edges[edge].cases[case].guard {
            let mut env = self.cube(&t.env);
            for &(i, positive) in &t.pred {
                let p = self.preds[i as usize];
                let lit = if positive { p } else { self.bdd.not(p) };
                env = self.bdd.and(env, lit);
            }
            if env == FALSE { continue; }
            let mut lits = vec![Expr::Env(env)];
            for &(k, positive) in &t.sel {
                let atom = self.atom(&spec.sels[k as usize]);
                lits.push(if positive { atom } else { atom.not(&mut self.bdd) });
            }
            terms.push(self.store.and(&mut self.bdd, lits));
        }
        let f = self.store.or(&mut self.bdd, terms);
        self.guards.insert((edge, case), f);
        f
    }

    fn delivery(&mut self, v: usize, i: usize) -> Expr {
        if let Some(d) = self.memo[v][i].delivery { return d; }
        let inputs = self.inputs.clone();
        let rank = &inputs.ranks[v][i];
        if self.spec.origin[v] == rank.rank { return Expr::Env(TRUE); }
        let mut terms = Vec::new();
        for &(e, c, from) in &rank.offers {
            // Read environment conditions first, so a disabled edge creates no demand.
            let guard = self.guard(e, c);
            if guard == Expr::Env(FALSE) { continue; }
            let source = self.rank(self.spec.edges[e].src, from);
            terms.push(self.store.and(&mut self.bdd, [guard, source]));
        }
        let d = self.store.or(&mut self.bdd, terms);
        self.memo[v][i].delivery = Some(d);
        d
    }

    fn better(&mut self, v: usize, i: usize) -> Expr {
        if i == 0 { return Expr::Env(FALSE); }
        if let Some(b) = self.memo[v][i].better { return b; }
        let prior = self.better(v, i - 1);
        if prior == Expr::Env(TRUE) { return prior; }
        let d = self.delivery(v, i - 1);
        let b = self.store.or(&mut self.bdd, vec![prior, d]);
        self.memo[v][i].better = Some(b);
        b
    }

    fn select(&mut self, v: usize, i: usize) -> Expr {
        if let Some(s) = self.memo[v][i].selection { return s; }
        let id = self.store.reserve();
        self.memo[v][i].selection = Some(Expr::Wire(id));
        let rank = self.inputs.ranks[v][i].rank;
        let rhs = if rank > self.spec.origin[v] {
            Expr::Env(FALSE)
        } else {
            let better = self.better(v, i).not(&mut self.bdd);
            if rank == self.spec.top || better == Expr::Env(FALSE) { better } else {
                let d = self.delivery(v, i);
                self.store.and(&mut self.bdd, [better, d])
            }
        };
        self.store.define(id, rhs);
        self.memo[v][i].selection = Some(rhs);
        rhs
    }

    fn rank(&mut self, v: usize, r: usize) -> Expr {
        match self.inputs.ranks[v].binary_search_by_key(&r, |x| x.rank) {
            Ok(i) => self.select(v, i),
            Err(_) => Expr::Env(FALSE),
        }
    }

    fn atom(&mut self, atom: &Atom) -> Expr {
        let ranks = atom.bad.iter().map(|&r| self.rank(atom.v, r)).collect();
        self.store.or(&mut self.bdd, ranks)
    }

    /// Builds the query on one state, then closes every router's stability obligation.
    pub fn formula(&mut self, q: &Query) -> Expr {
        let mut terms = Vec::new();
        for term in &q.terms {
            let mut atoms = Vec::new();
            for (a, positive) in term {
                let x = self.atom(a);
                atoms.push(if *positive { x } else { x.not(&mut self.bdd) });
            }
            terms.push(self.store.and(&mut self.bdd, atoms));
        }
        let query = self.store.or(&mut self.bdd, terms);
        if !self.closed {
            for v in 0..self.memo.len() {
                for i in 0..self.memo[v].len() { self.select(v, i); }
            }
            self.store.settle(&mut self.bdd);
            self.closed = true;
        }
        self.store.resolve(&mut self.bdd, query)
    }
}
