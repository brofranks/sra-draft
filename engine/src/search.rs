//! Winner-branching stable-routing search over arbitrary finite variables.
//!
//! The scheme is routing-search's: every router branches on which candidate (its origin or one
//! incoming edge) supplies its selected rank, adds that candidate's support relation, and bounds
//! the selection by every candidate's offer (the selection is no worse than any offer). Generalized arc
//! consistency over all relations runs to a fixpoint after each step, and value splitting
//! completes the search once every router has a winner case, since arc consistency alone is
//! incomplete on cycles. Unlike the table engine, the environment is whatever variables the
//! caller declares, so it may be one enumerated variable or one variable per Boolean bit.

use std::rc::Rc;

/// A finite relation over distinct variables, as explicit allowed rows.
#[derive(Clone, Debug)]
pub struct Factor {
    pub vars: Vec<usize>,
    pub rows: Vec<Vec<usize>>,
}

/// One candidate for a router's selection: its support relation, whose last variable is the
/// router's selection and whose rows give the offer for each assignment to the other variables
/// (the selection equals this offer). The candidate's bound (the selection is at most this
/// offer) is enforced from the same rows.
#[derive(Clone, Debug)]
pub struct Candidate {
    pub support: Rc<Factor>,
}

/// A router variable and its candidates.
#[derive(Clone, Debug)]
pub struct Router {
    pub var: usize,
    pub candidates: Vec<Candidate>,
}

/// A search problem: initial variable domain sizes, routers, and always-present relations.
#[derive(Clone, Debug, Default)]
pub struct Problem {
    pub sizes: Vec<usize>,
    pub routers: Vec<Router>,
    pub factors: Vec<Rc<Factor>>,
    /// Environment variables are `0..env`.
    pub env: usize,
    /// When environment variables are split relative to winner branching.
    pub order: Order,
    /// Whether each router's selection propagator runs from the root.
    pub select: bool,
    /// Whether every candidate's bound holds from the root, rather than only once its router
    /// has a winner (the routing-search scheme).
    pub bounds: bool,
}

/// Environment splitting order.
#[derive(Clone, Copy, Debug, Default, PartialEq)]
pub enum Order {
    /// Environment variables compete with every other variable after winner branching.
    #[default]
    Free,
    /// Every environment variable is split before any winner branching.
    First,
    /// The environment variables a chosen winner's support reads are split before the next
    /// winner branch.
    Lazy,
}

/// Search work counted independently of elapsed time.
#[derive(Clone, Debug, Default)]
pub struct Stats {
    pub winner_branches: usize,
    pub value_branches: usize,
    pub revisions: usize,
    pub pruned: usize,
}

/// A propagator: a relation revised to generalized arc consistency; a candidate's bound (its
/// support's last variable is at most the offer of some consistent support row), revised to
/// generalized arc consistency from the support's rows; or a router's selection, which keeps
/// only values some candidate's support can still produce (constructive disjunction over the
/// winner cases, without branching on them).
#[derive(Clone)]
enum Prop {
    Rel(Rc<Factor>),
    Bound(Rc<Factor>),
    Select(usize, Rc<Vec<Candidate>>),
}

impl Prop {
    fn vars(&self) -> Vec<usize> {
        match self {
            Prop::Rel(f) | Prop::Bound(f) => f.vars.clone(),
            Prop::Select(v, cs) => {
                let mut vars: Vec<usize> = cs.iter().flat_map(|c| c.support.vars.iter().copied()).collect();
                vars.push(*v);
                vars.sort_unstable();
                vars.dedup();
                vars
            }
        }
    }
}

/// A set of decision depths, one bit per depth.
type Deps = Vec<u64>;

fn union(a: &mut Deps, b: &Deps) {
    a.iter_mut().zip(b).for_each(|(x, y)| *x |= y);
}

fn has(a: &Deps, d: usize) -> bool {
    a[d / 64] >> (d % 64) & 1 == 1
}

#[derive(Clone)]
struct State {
    domains: Vec<Vec<bool>>,
    /// For each variable, the decisions its removed values depend on.
    deps: Vec<Deps>,
    factors: Vec<Prop>,
    /// For each factor, the decision that added it (none for root factors).
    intro: Vec<Deps>,
    /// The depth of the next decision.
    depth: usize,
    incident: Vec<Vec<usize>>,
    dirty: Vec<bool>,
    remaining: Vec<usize>,
    focus: Vec<usize>,
}

impl State {
    fn add(&mut self, factor: Prop, intro: Deps) {
        let f = self.factors.len();
        self.intro.push(intro);
        for v in factor.vars() {
            self.incident[v].push(f);
        }
        self.factors.push(factor);
        self.dirty.push(true);
    }

    fn consistent(&self, vars: &[usize], row: &[usize]) -> bool {
        row.iter().zip(vars).all(|(&x, &v)| self.domains[v][x])
    }

    fn size(&self, v: usize) -> usize {
        self.domains[v].iter().filter(|&&b| b).count()
    }

    /// The empty decision set, or the set holding decision `d`.
    fn decision(&self, d: Option<usize>) -> Deps {
        let mut deps = vec![0; self.deps[0].len()];
        if let Some(d) = d {
            deps[d / 64] |= 1 << (d % 64);
        }
        deps
    }

    /// Revises dirty factors to a fixpoint, or the decisions a wipeout depends on.
    fn propagate(&mut self, stats: &mut Stats) -> Result<(), Deps> {
        let mut stack: Vec<usize> = (0..self.factors.len()).filter(|&f| self.dirty[f]).collect();
        while let Some(f) = stack.pop() {
            self.dirty[f] = false;
            stats.revisions += 1;
            let (vars, seen) = match self.factors[f].clone() {
                Prop::Rel(factor) => {
                    let mut seen: Vec<Vec<bool>> =
                        factor.vars.iter().map(|&v| vec![false; self.domains[v].len()]).collect();
                    for row in &factor.rows {
                        if self.consistent(&factor.vars, row) {
                            for (j, &x) in row.iter().enumerate() {
                                seen[j][x] = true;
                            }
                        }
                    }
                    (factor.vars.clone(), seen)
                }
                Prop::Bound(factor) => {
                    // A row (rest, t) admits every selection d <= t, so it is supported exactly
                    // when its rest is consistent and the selection's minimum is at most t.
                    let (&dst, rest) = factor.vars.split_last().unwrap();
                    let min = self.domains[dst].iter().position(|&b| b).unwrap();
                    let mut seen: Vec<Vec<bool>> =
                        factor.vars.iter().map(|&v| vec![false; self.domains[v].len()]).collect();
                    let mut max = None;
                    for row in &factor.rows {
                        let (&t, prefix) = row.split_last().unwrap();
                        if t >= min && self.consistent(rest, prefix) {
                            for (j, &x) in prefix.iter().enumerate() {
                                seen[j][x] = true;
                            }
                            max = max.max(Some(t));
                        }
                    }
                    if let Some(t) = max {
                        seen[rest.len()][..=t].fill(true);
                    }
                    (factor.vars.clone(), seen)
                }
                Prop::Select(v, cs) => {
                    let mut seen = vec![false; self.domains[v].len()];
                    for c in cs.iter() {
                        let j = c.support.vars.iter().position(|&u| u == v).unwrap();
                        for row in &c.support.rows {
                            if !seen[row[j]] && self.consistent(&c.support.vars, row) {
                                seen[row[j]] = true;
                            }
                        }
                    }
                    (vec![v], vec![seen])
                }
            };
            // A removal depends on the factor's own decision and on every removal in its scope.
            let mut dep: Option<Deps> = None;
            for (j, &v) in vars.iter().enumerate() {
                let mut changed = false;
                let mut any = false;
                for (x, d) in self.domains[v].iter_mut().enumerate() {
                    if *d && !seen[j][x] {
                        *d = false;
                        changed = true;
                    }
                    any |= *d;
                }
                if changed || !any {
                    let dep = dep.get_or_insert_with(|| {
                        let mut d = self.intro[f].clone();
                        for u in self.factors[f].vars() {
                            union(&mut d, &self.deps[u]);
                        }
                        d
                    });
                    union(&mut self.deps[v], dep);
                }
                if !any {
                    return Err(self.deps[v].clone());
                }
                if changed {
                    for &g in &self.incident[v] {
                        if g != f && !self.dirty[g] {
                            self.dirty[g] = true;
                            stack.push(g);
                        }
                    }
                }
            }
        }
        Ok(())
    }
}

impl Problem {
    /// The first complete stable assignment satisfying every relation, or exhaustive rejection.
    pub fn solve(&self) -> (Option<Vec<usize>>, Stats) {
        let mut stats = Stats::default();
        let found = self.visit(self.start(), &mut stats).ok();
        (found, stats)
    }

    /// The variable domains after root propagation, or `None` when it wipes out a domain.
    /// Every stable state satisfying the relations lies within them.
    pub fn root(&self) -> Option<Vec<Vec<bool>>> {
        let mut state = self.start();
        state.propagate(&mut Stats::default()).ok().map(|()| state.domains)
    }

    fn start(&self) -> State {
        // Each router is branched at most once and each variable split at most once.
        let words = (self.routers.len() + self.sizes.len()).div_ceil(64);
        let mut state = State {
            domains: self.sizes.iter().map(|&n| vec![true; n]).collect(),
            deps: vec![vec![0; words]; self.sizes.len()],
            factors: Vec::new(),
            intro: Vec::new(),
            depth: 0,
            incident: vec![Vec::new(); self.sizes.len()],
            dirty: Vec::new(),
            remaining: (0..self.routers.len()).collect(),
            focus: if self.order == Order::First { (0..self.env).collect() } else { Vec::new() },
        };
        for f in &self.factors {
            state.add(Prop::Rel(f.clone()), state.decision(None));
        }
        // Every stable state selects no worse than each offer, whichever candidate wins, so
        // all bounds hold from the root rather than only after branching on their router.
        for r in self.routers.iter().filter(|_| self.bounds) {
            for c in &r.candidates {
                state.add(Prop::Bound(c.support.clone()), state.decision(None));
            }
        }
        for r in &self.routers {
            if self.select {
                state.add(Prop::Select(r.var, Rc::new(r.candidates.clone())), state.decision(None));
            }
        }
        state
    }

    /// The first complete stable assignment below `state`, or the decisions its failure
    /// depends on. A branch whose failure is independent of the branching decision fails
    /// the whole node with the same set (conflict-directed backjumping).
    fn visit(&self, mut state: State, stats: &mut Stats) -> Result<Vec<usize>, Deps> {
        if let Err(conflict) = state.propagate(stats) {
            stats.pruned += 1;
            return Err(conflict);
        }
        let d = state.depth;
        state.depth += 1;
        let first = state.focus.iter().copied().find(|&v| state.size(v) > 1);
        if let Some(k) = (0..state.remaining.len())
            .filter(|_| first.is_none())
            .min_by_key(|&k| state.size(self.routers[state.remaining[k]].var))
        {
            // Some candidate supplies the selection of every stable state, so the branch is
            // exhaustive and its failure depends only on its children's failures.
            let router = &self.routers[state.remaining.remove(k)];
            let mut conflict = state.decision(None);
            for c in &router.candidates {
                stats.winner_branches += 1;
                let mut next = state.clone();
                if self.order == Order::Lazy {
                    next.focus = c.support.vars.iter().copied().filter(|&v| v < self.env).collect();
                }
                next.add(Prop::Rel(c.support.clone()), state.decision(Some(d)));
                for b in router.candidates.iter().filter(|_| !self.bounds) {
                    next.add(Prop::Bound(b.support.clone()), state.decision(Some(d)));
                }
                match self.visit(next, stats) {
                    Ok(found) => return Ok(found),
                    Err(k) if !has(&k, d) => return Err(k),
                    Err(k) => union(&mut conflict, &k),
                }
            }
            conflict[d / 64] &= !(1 << (d % 64));
            return Err(conflict);
        }
        let split = first.or_else(|| {
            (0..state.domains.len()).filter(|&v| state.size(v) > 1).min_by_key(|&v| state.size(v))
        });
        let Some(v) = split else {
            return Ok(state.domains.iter().map(|d| d.iter().position(|&b| b).unwrap()).collect());
        };
        // The split covers the values left in the domain, so its failure also depends on
        // whatever removed the others.
        let mut conflict = state.deps[v].clone();
        for x in 0..state.domains[v].len() {
            if !state.domains[v][x] {
                continue;
            }
            stats.value_branches += 1;
            let mut next = state.clone();
            next.domains[v] = (0..next.domains[v].len()).map(|y| y == x).collect();
            union(&mut next.deps[v], &state.decision(Some(d)));
            for &g in &next.incident[v] {
                next.dirty[g] = true;
            }
            match self.visit(next, stats) {
                Ok(found) => return Ok(found),
                Err(k) if !has(&k, d) => return Err(k),
                Err(k) => union(&mut conflict, &k),
            }
        }
        conflict[d / 64] &= !(1 << (d % 64));
        Err(conflict)
    }
}
