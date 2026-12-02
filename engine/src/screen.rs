//! Cheap bounds on every stable state of a symbolic spec, computed before any exact engine.
//!
//! A stable state has every router select the best route it is offered. Two relaxations of
//! that equation are iterated to a fixpoint, each a necessary condition of any stable state.
//!
//! - A router selects only a route it is offered, so every selected route is derived from an
//!   origin through edge cases. Each derivation is a [`Fact`]: a rank at a router with cubes
//!   over the attribute, predicate, and environment literals its guards required and its
//!   cases wrote.
//! - A rank some candidate offers in every environment bounds the router's selection, so
//!   facts at worse ranks are never selected and are never extended. A router's origin rank
//!   is such a rank. So is the sure delivery of a sender that always selects one rank: the
//!   least target whose cases, over all edges from the sender to the receiver, with targets
//!   up to it cover every fact of that rank.
//!
//! A network with many paths has as many derivations of one rank at one router. Beyond
//! [`WIDE`] facts for a router and rank, further ones are joined into a single fact keeping
//! the literals they share, which covers them all.
//!
//! A query no fact matches holds in no stable state. The facts matching an open query are its
//! candidate witnesses, and their predicate cubes name the predicate classes worth solving
//! exactly.


use crate::bdd::{Bdd, FALSE, Mix, Mixed as HashMap, Node, stack};
use std::cmp::Ordering;
use std::hash::{BuildHasher, BuildHasherDefault};
use crate::spec::{Atom, Lit, Spec};

/// A route a router may select: rank `x` with cubes over attribute bits, named predicates,
/// and environment bits, stored in the screen's [`Cubes`]. Variables absent from a cube are
/// unconstrained.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct Fact {
    pub x: usize,
    pub attr: Cube,
    pub pred: Cube,
    pub env: Cube,
}

/// A [`Fact`] with its cubes as sorted literals, as handed to the exact questions.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Candidate {
    pub x: usize,
    pub attr: Vec<Lit>,
    pub pred: Vec<Lit>,
    pub env: Vec<Lit>,
}

/// A cube of literals, one per variable: 0 for the empty cube, else a node of [`Cubes`].
pub type Cube = u32;

/// Cubes stored once each, as lists by descending variable: a node is a literal and the cube
/// of the literals on lower variables. A cube extended by later variables, as a route along a
/// path gains the failure bits of its links, shares the cube it extends.
#[derive(Default)]
pub struct Cubes {
    nodes: Vec<(Lit, Cube)>,
    ids: HashMap<(Lit, Cube), Cube>,
    /// Merges already computed, by operands and whether the second overrides the first. A
    /// merge copies the nodes above its lowest change, and the screen repeats most merges:
    /// facts share few attribute and predicate cubes, and each round derives the facts of
    /// the last.
    merged: HashMap<(Cube, Cube, bool), Option<Cube>>,
}

impl Cubes {
    /// The cube of `l` above the literals of `rest`, all on lower variables.
    fn cons(&mut self, l: Lit, rest: Cube) -> Cube {
        let next = self.nodes.len() as Cube + 1;
        *self.ids.entry((l, rest)).or_insert_with(|| {
            self.nodes.push((l, rest));
            next
        })
    }

    /// The cube of `lits`, sorted with one literal per variable.
    pub fn of(&mut self, lits: &[Lit]) -> Cube {
        lits.iter().fold(0, |c, &l| self.cons(l, c))
    }

    /// The literals of `c`, by descending variable.
    pub fn lits(&self, mut c: Cube) -> impl Iterator<Item = Lit> + '_ {
        std::iter::from_fn(move || {
            (c > 0).then(|| {
                let (l, rest) = self.nodes[c as usize - 1];
                c = rest;
                l
            })
        })
    }

    /// The literals of `c`, sorted.
    pub fn sorted(&self, c: Cube) -> Vec<Lit> {
        let mut lits: Vec<Lit> = self.lits(c).collect();
        lits.reverse();
        lits
    }

    /// Walks `a` and `b` down from their highest variables until they are one cube or one
    /// ends, passing `f` each literal of their merge above that point. The rest below it, or
    /// `None` when they contradict and `b` does not `over`ride `a`.
    fn walk(&self, mut a: Cube, mut b: Cube, over: bool, mut f: impl FnMut(Lit)) -> Option<Cube> {
        while a != b && a != 0 && b != 0 {
            let ((l, r), (m, s)) = (self.nodes[a as usize - 1], self.nodes[b as usize - 1]);
            match l.0.cmp(&m.0) {
                Ordering::Greater => {
                    f(l);
                    a = r;
                }
                Ordering::Less => {
                    f(m);
                    b = s;
                }
                Ordering::Equal if l.1 != m.1 && !over => return None,
                Ordering::Equal => {
                    f(m);
                    (a, b) = (r, s);
                }
            }
        }
        Some(if a == 0 { b } else { a })
    }

    /// `a` with the literals of `b` added, or `None` when they contradict.
    fn meet(&mut self, a: Cube, b: Cube) -> Option<Cube> {
        self.merge(a, b, false)
    }

    /// `a` with the literals of `b` added, replacing those of `a` on the same variables.
    fn over(&mut self, a: Cube, b: Cube) -> Cube {
        self.merge(a, b, true).unwrap()
    }

    /// `a` with the literals of `b` added, `b` replacing `a` on a variable both bind when it
    /// may `over`ride, else `None` when they contradict.
    fn merge(&mut self, a: Cube, b: Cube, over: bool) -> Option<Cube> {
        if let Some(&c) = self.merged.get(&(a, b, over)) {
            return c;
        }
        // Most meets of predicate cubes contradict, so contradictions are found before anything
        // is allocated.
        let c = self.walk(a, b, over, |_| ()).map(|_| {
            let mut head = Vec::new();
            let rest = self.walk(a, b, over, |l| head.push(l)).unwrap();
            head.into_iter().rev().fold(rest, |c, l| self.cons(l, c))
        });
        self.merged.insert((a, b, over), c);
        c
    }

    /// The literals `a` and `b` share: the smallest cube covering both.
    fn join(&mut self, mut a: Cube, mut b: Cube) -> Cube {
        let mut head = Vec::new();
        while a != b && a != 0 && b != 0 {
            let ((l, r), (m, s)) = (self.nodes[a as usize - 1], self.nodes[b as usize - 1]);
            match l.cmp(&m) {
                Ordering::Greater => a = r,
                Ordering::Less => b = s,
                Ordering::Equal => {
                    head.push(l);
                    (a, b) = (r, s);
                }
            }
        }
        let rest = if a == b { a } else { 0 };
        head.into_iter().rev().fold(rest, |c, l| self.cons(l, c))
    }

    /// Whether every literal of `a` is one of `b`.
    fn within(&self, mut a: Cube, mut b: Cube) -> bool {
        while a != b && a != 0 {
            if b == 0 {
                return false;
            }
            let ((l, r), (m, s)) = (self.nodes[a as usize - 1], self.nodes[b as usize - 1]);
            match l.cmp(&m) {
                Ordering::Greater => return false,
                Ordering::Less => b = s,
                Ordering::Equal => (a, b) = (r, s),
            }
        }
        true
    }

    /// `f` with its cubes as sorted literals.
    pub fn candidate(&self, f: &Fact) -> Candidate {
        Candidate { x: f.x, attr: self.sorted(f.attr), pred: self.sorted(f.pred), env: self.sorted(f.env) }
    }
}

/// The bounds of a spec: per router, the facts covering every route it selects in any stable
/// state, and the best rank it is offered in every environment.
pub struct Screen {
    pub may: Vec<Vec<Fact>>,
    /// Per router and fact, the sender, its fact, and the edge that derived it; `None` for an
    /// origin route.
    pub from: Vec<Vec<Option<(usize, usize, usize)>>>,
    pub best: Vec<Option<usize>>,
    pub cubes: Cubes,
    top: usize,
}

/// The number of facts kept apart per router and rank before further ones are joined.
pub const WIDE: usize = 256;

/// `lits` sorted with one literal per variable, or `None` when two contradict.
fn sorted(lits: &[Lit]) -> Option<Vec<Lit>> {
    let mut v = lits.to_vec();
    v.sort_unstable();
    v.dedup();
    v.windows(2).all(|w| w[0].0 != w[1].0).then_some(v)
}

/// Whether every selected route has a well-founded derivation: the transfer arcs, from a
/// sender's router and rank to the receiver's, have no cycle.
fn grounded(spec: &Spec) -> bool {
    let mut id: HashMap<(usize, usize), usize> = HashMap::default();
    let mut arcs: Vec<Vec<usize>> = Vec::new();
    let mut node = |arcs: &mut Vec<Vec<usize>>, key| {
        *id.entry(key).or_insert_with(|| {
            arcs.push(Vec::new());
            arcs.len() - 1
        })
    };
    for e in &spec.edges {
        for &(x, t, _) in e.cases.iter().flat_map(|c| &c.entries) {
            let (a, b) = (node(&mut arcs, (e.src, x)), node(&mut arcs, (e.dst, t)));
            arcs[a].push(b);
        }
    }
    let mut indegree = vec![0usize; arcs.len()];
    arcs.iter().flatten().for_each(|&b| indegree[b] += 1);
    let mut ready: Vec<usize> = (0..arcs.len()).filter(|&a| indegree[a] == 0).collect();
    let mut placed = 0;
    while let Some(a) = ready.pop() {
        placed += 1;
        for &b in &arcs[a] {
            indegree[b] -= 1;
            if indegree[b] == 0 {
                ready.push(b);
            }
        }
    }
    placed == arcs.len()
}

/// The bounds of `spec`, keeping at most `wide` facts apart per router and rank, or `None`
/// when some route could support itself around a cycle of transfers, which derivations from
/// the origins would miss.
pub fn screen(spec: &Spec, wide: usize) -> Option<Screen> {
    if !grounded(spec) {
        return None;
    }
    let (n, top) = (spec.origin.len(), spec.top);
    let mut out = vec![Vec::new(); n];
    for (i, e) in spec.edges.iter().enumerate() {
        out[e.src].push(i);
    }
    let pairs = pairs(spec);
    // Each case's terms as cubes (contradictory terms dropped), and each entry's writes.
    let mut cubes = Cubes::default();
    let terms: Vec<Vec<Vec<(Cube, Cube, Cube)>>> = spec.edges.iter().map(|e| e.cases.iter().map(|c| c.guard.iter().filter_map(|t| Some((cubes.of(&sorted(&t.pred)?), cubes.of(&sorted(&t.attr)?), cubes.of(&sorted(&t.env)?)))).collect()).collect()).collect();
    let writes: Vec<Vec<Vec<Cube>>> = spec.edges.iter().map(|e| e.cases.iter().map(|c| c.entries.iter().map(|x| cubes.of(&sorted(&x.2).expect("an entry writes each attribute bit once"))).collect()).collect()).collect();
    // A router's origin is offered in every environment, so it bounds the router from the
    // first round on.
    let mut best: Vec<Option<usize>> = (0..n).map(|v| (spec.origin[v] < top).then_some(spec.origin[v])).collect();
    loop {
        let mut may: Vec<Vec<Fact>> = vec![Vec::new(); n];
        let mut from: Vec<Vec<Option<(usize, usize, usize)>>> = vec![Vec::new(); n];
        // Facts kept apart are never rewritten, so each router's are found by hash among its
        // own facts instead of kept twice.
        let mut seen: Vec<HashMap<u64, Vec<usize>>> = vec![HashMap::default(); n];
        // Per router and rank, the number of facts kept apart and the fact joining the rest.
        let mut apart: Vec<HashMap<usize, (usize, Option<usize>)>> = vec![HashMap::default(); n];
        let mut work = Vec::new();
        for v in (0..n).filter(|&v| spec.origin[v] < top) {
            // An injected attribute bit follows an environment bit and stays unconstrained.
            let attr: Vec<Lit> = (0..spec.attrs).filter(|j| spec.inject[v].iter().all(|p| p.0 != *j)).map(|j| (j, false)).collect();
            may[v].push(Fact { x: spec.origin[v], attr: cubes.of(&attr), pred: 0, env: 0 });
            from[v].push(None);
            work.push((v, 0));
        }
        while let Some((v, i)) = work.pop() {
            let fact = may[v][i];
            if best[v].is_some_and(|b| fact.x > b) {
                continue;
            }
            for &e in &out[v] {
                let dst = spec.edges[e].dst;
                for (c, case) in spec.edges[e].cases.iter().enumerate() {
                    let Some(k) = case.find(fact.x) else { continue };
                    let (t, write) = (&case.entries[k].1, writes[e][c][k]);
                    for &(tp, ta, te) in &terms[e][c] {
                        // Predicate literals reject most pairs, so they are met first.
                        let Some(pred) = cubes.meet(fact.pred, tp) else { continue };
                        let Some(attr) = cubes.meet(fact.attr, ta) else { continue };
                        let Some(env) = cubes.meet(fact.env, te) else { continue };
                        let derived = Fact { x: *t, attr: cubes.over(attr, write), pred, env };
                        let h = BuildHasherDefault::<Mix>::default().hash_one(&derived);
                        if seen[dst].get(&h).is_some_and(|is| is.iter().any(|&i| may[dst][i] == derived)) {
                            continue;
                        }
                        let slot = apart[dst].entry(*t).or_default();
                        if let (true, Some(w)) = (slot.0 == wide, slot.1) {
                            // Joined facts only lose literals, so this settles. The join changes
                            // the joined fact only when the derived one lacks some of its literals.
                            let old = may[dst][w];
                            if !(cubes.within(old.attr, derived.attr) && cubes.within(old.pred, derived.pred) && cubes.within(old.env, derived.env)) {
                                let joined = Fact { x: *t, attr: cubes.join(old.attr, derived.attr), pred: cubes.join(old.pred, derived.pred), env: cubes.join(old.env, derived.env) };
                                may[dst][w] = joined;
                                work.push((dst, w));
                            }
                            continue;
                        }
                        if slot.0 == wide {
                            slot.1 = Some(may[dst].len());
                        } else {
                            slot.0 += 1;
                            seen[dst].entry(h).or_default().push(may[dst].len());
                        }
                        work.push((dst, may[dst].len()));
                        may[dst].push(derived);
                        from[dst].push(Some((v, i, e)));
                    }
                }
            }
        }
        // Bounds only tighten, so each round keeps the better of the old and the new rank.
        let mut next = best.clone();
        let mut offer = |v: usize, x: usize| next[v] = Some(next[v].map_or(x, |b: usize| b.min(x)));
        (0..n).filter(|&v| spec.origin[v] < top).for_each(|v| offer(v, spec.origin[v]));
        for (src, dst, edges) in &pairs {
            // The sender always selects `x` when `x` is always offered and nothing better may be.
            let Some(x) = best[*src].filter(|&x| may[*src].iter().all(|f| f.x >= x)) else { continue };
            let mine: Vec<Fact> = may[*src].iter().filter(|f| f.x == x).copied().collect();
            if let Some(&t) = sure_of(spec, edges, Some((&mine, &mut cubes)), &HashMap::default()).get(&x) {
                offer(*dst, t);
            }
        }
        if next == best {
            return Some(Screen { may, from, best, cubes, top });
        }
        best = next;
    }
}

impl Screen {
    /// The facts that could make `q` hold, as indices into its router's facts: empty when `q`
    /// holds in no stable state. `None` when `q` allows the no-route rank and the router has
    /// no rank it is always offered, which bounds nothing.
    pub fn open(&self, q: &Atom) -> Option<Vec<usize>> {
        let best = self.best[q.v];
        if q.bad.contains(&self.top) && best.is_none() {
            return None;
        }
        let hit = |f: &Fact| q.bad.contains(&f.x) && best.is_none_or(|b| f.x <= b) && q.attr.iter().all(|l| self.cubes.lits(f.attr).all(|m| m.0 != l.0 || m.1 == l.1));
        Some((0..self.may[q.v].len()).filter(|&i| hit(&self.may[q.v][i])).collect())
    }

    /// The facts [`Screen::open`] names for `q`, none when it bounds nothing.
    pub fn candidates(&self, q: &Atom) -> Vec<Candidate> {
        self.open(q).unwrap_or_default().into_iter().map(|i| self.cubes.candidate(&self.may[q.v][i])).collect()
    }

    /// The edges that derive fact `i` of router `v`, from its origin on.
    pub fn chain(&self, mut v: usize, mut i: usize) -> Vec<usize> {
        let mut edges = Vec::new();
        while let Some((src, k, e)) = self.from[v][i] {
            edges.push(e);
            (v, i) = (src, k);
        }
        edges.reverse();
        edges
    }
}

/// A backward check of single queries over the environments satisfying some assumed
/// literals: the query's bad event is assumed, and the routes each router could still be
/// selecting are narrowed until one router has none left, which refutes the query in every
/// such environment.
///
/// Each router starts with every rank it could select (its facts' ranks up to its must bound
/// when a forward [`Screen`] is given, else every rank it can be offered, and no route only
/// when nothing is always offered). The screen bounds every environment, so it narrows only
/// these starting sets, and sure deliveries are computed over every sender state. Two rules,
/// each a necessary condition of any stable state, narrow the sets to a fixpoint:
///
/// - support: a route other than the router's origin is delivered by some live case, one with
///   a guard term the assumed literals allow, from a route still possible at the sender;
/// - sure delivery: when, in every state of a sender route and every environment satisfying
///   the assumed literals, some case of the edges from the sender to a receiver takes it to a
///   route no worse than `t`, the receiver selects `t` or a better route. A sender route whose
///   sure bound beats everything left at the receiver is impossible, and when every route left
///   at the sender has a sure bound, the receiver selects no route worse than the worst of
///   them. Cases differ in their targets, for example by community, so the bound is the least
///   `t` whose cases with targets up to it cover the sender's states. The receiver is offered
///   the best route of all its edges from the sender, so their cases are covered together.
///
/// The fixpoint without a query is computed once per check, and each query's narrowing starts
/// from it. It only removes routes, so unlike the forward screen it needs no well-founded
/// derivations and applies to every spec.
#[derive(Clone)]
pub struct Backward {
    top: usize,
    /// Per router, the routes it could select before any query is assumed.
    start: std::sync::Arc<Vec<Vec<usize>>>,
    /// Per router and route other than its origin, the sender routes that may deliver it.
    support: std::sync::Arc<Vec<HashMap<usize, Vec<(usize, usize)>>>>,
    /// Per pair of routers joined by edges, the sender, the receiver, and the edges.
    pairs: std::sync::Arc<Vec<(usize, usize, Vec<usize>)>>,
    /// Per pair and sender route, the worst route the receiver is surely offered, where there
    /// is one.
    sure: Vec<std::sync::Arc<HashMap<usize, usize>>>,
    origin: std::sync::Arc<Vec<usize>>,
    /// Per router, the pairs it sends on and receives on, and the routers whose routes may
    /// narrow with its own: the receivers of its edges and the senders into it.
    out: std::sync::Arc<Vec<Vec<usize>>>,
    into: std::sync::Arc<Vec<Vec<usize>>>,
    near: std::sync::Arc<Vec<Vec<usize>>>,
    /// Per pair, the predicates its guards read.
    reads: std::sync::Arc<Vec<Vec<u32>>>,
    /// Per pair and values of the predicates it reads, the sure deliveries [`Backward::refit`]
    /// computed, shared by the checks refitted from one check, since groups fixing different
    /// predicates often fix a pair's few predicates alike.
    refits: std::sync::Arc<std::sync::Mutex<HashMap<(usize, Vec<Option<bool>>), std::sync::Arc<HashMap<usize, usize>>>>>,
}

/// The store size beyond which an edge's coverage checks stop; the remaining sender routes of
/// the edge are then not counted as sure, which only loses refutations.
const COVER: usize = 1 << 20;

/// The number of facts of one route beyond which coverage checks their join instead of each
/// of them, which bounds the checks per route.
const SPREAD: usize = 64;

/// Per pair of routers joined by edges of `spec`, the sender, the receiver, and the edges.
fn pairs(spec: &Spec) -> Vec<(usize, usize, Vec<usize>)> {
    let mut pairs: Vec<(usize, usize, Vec<usize>)> = Vec::new();
    let mut at = HashMap::default();
    for (e, edge) in spec.edges.iter().enumerate() {
        let p = *at.entry((edge.src, edge.dst)).or_insert_with(|| {
            pairs.push((edge.src, edge.dst, Vec::new()));
            pairs.len() - 1
        });
        pairs[p].2.push(e);
    }
    pairs
}

/// Per sender route of `edges`, parallel edges of `spec`, the least bound `t` such that their
/// cases with targets up to `t` cover the route's states: the routes of its `facts` when
/// given, else every route, within the `assumed` values of environment bits. Attribute bits,
/// predicates, and environment bits are independent variables, so the check covers more
/// states than occur, which only loses sure deliveries. Each pair's checks use a store of
/// their own, bounded by [`COVER`].
fn sure_of(spec: &Spec, edges: &[usize], mut facts: Option<(&[Fact], &mut Cubes)>, assumed: &HashMap<u32, bool>) -> HashMap<usize, usize> {
    let cases: Vec<&crate::spec::Case> = edges.iter().flat_map(|&e| &spec.edges[e].cases).collect();
    let mut bdd = Bdd::default();
    let bdd = &mut bdd;
    // Only the assumed bits the guards or facts read can change a check below: the others
    // form a cube over variables nothing else mentions. A budget of 0 assumes a bit per
    // failable link, so the whole cube per pair would be quadratic in the links.
    let mut read: Vec<u32> = cases.iter().flat_map(|c| &c.guard).flat_map(|t| &t.env).map(|l| l.0).collect();
    if let Some((fs, cubes)) = &facts {
        read.extend(fs.iter().flat_map(|f| cubes.lits(f.env)).map(|l| l.0));
    }
    read.sort_unstable();
    read.dedup();
    let lits: Vec<Lit> = read.iter().filter_map(|&i| assumed.get(&i).map(|&b| (3 * i + 2, b))).collect();
    let assume = bdd.cube(&lits);
    fn cube(bdd: &mut Bdd, attr: impl Iterator<Item = Lit>, pred: impl Iterator<Item = Lit>, env: impl Iterator<Item = Lit>) -> Node {
        let var = |kind: u32, i: u32| 3 * i + kind;
        let lits: Vec<Lit> = attr.map(|l| (var(0, l.0), l.1)).chain(pred.map(|l| (var(1, l.0), l.1))).chain(env.map(|l| (var(2, l.0), l.1))).collect();
        bdd.cube(&lits)
    }
    let of = |bdd: &mut Bdd, cubes: &Cubes, f: &Fact| cube(bdd, cubes.lits(f.attr), cubes.lits(f.pred), cubes.lits(f.env));
    let mut sure = HashMap::default();
    let mut from: Vec<usize> = match &facts {
        Some((fs, _)) => fs.iter().map(|f| f.x).collect(),
        None => cases.iter().flat_map(|c| c.entries.iter().map(|x| x.0)).collect(),
    };
    from.sort_unstable();
    from.dedup();
    for x in from {
        if bdd.size() > COVER {
            break;
        }
        // A union is covered exactly when each of its cubes is, so the cubes are checked one
        // at a time against the growing guard and their union, which can be far larger than
        // all of them together, is never built.
        let mut held: Vec<Node> = match &mut facts {
            // Many facts are covered by their join, the literals they all share, which
            // contains each of them.
            Some((fs, cubes)) if fs.iter().filter(|f| f.x == x).nth(SPREAD).is_some() => {
                let mut mine = fs.iter().filter(|f| f.x == x);
                let first = *mine.next().unwrap();
                let joined = mine.fold(first, |a, f| Fact { x, attr: cubes.join(a.attr, f.attr), pred: cubes.join(a.pred, f.pred), env: cubes.join(a.env, f.env) });
                vec![of(bdd, cubes, &joined)]
            }
            Some((fs, cubes)) => fs.iter().filter(|f| f.x == x).map(|f| of(bdd, cubes, f)).collect(),
            None => vec![crate::bdd::TRUE],
        };
        for h in &mut held {
            *h = bdd.and(*h, assume);
        }
        held.retain(|&h| h != FALSE);
        let mut targets: Vec<usize> = cases.iter().filter_map(|c| c.find(x).map(|k| c.entries[k].1)).collect();
        targets.sort_unstable();
        targets.dedup();
        let mut guard = FALSE;
        for t in targets {
            for case in cases.iter().filter(|c| c.find(x).is_some_and(|k| c.entries[k].1 == t)) {
                // A term reading a selection atom may fail where its other literals hold.
                for term in case.guard.iter().filter(|t| t.sel.is_empty()) {
                    let c = cube(bdd, term.attr.iter().copied(), term.pred.iter().copied(), term.env.iter().copied());
                    guard = bdd.or(guard, c);
                }
            }
            held.retain(|&h| bdd.diff(h, guard) != FALSE);
            if held.is_empty() {
                sure.insert(x, t);
                break;
            }
        }
    }
    sure
}

/// Per router and route, the sender routes of `spec` that may deliver it by a live case, one
/// with a guard term the `assumed` values of environment bits allow.
fn support_of(spec: &Spec, assumed: &HashMap<u32, bool>) -> Vec<HashMap<usize, Vec<(usize, usize)>>> {
    let live = |c: &&crate::spec::Case| c.guard.iter().any(|t| t.env.iter().all(|l| assumed.get(&l.0) != Some(&!l.1)));
    let mut support: Vec<HashMap<usize, Vec<(usize, usize)>>> = vec![HashMap::default(); spec.origin.len()];
    for e in &spec.edges {
        for &(x, t, _) in e.cases.iter().filter(live).flat_map(|c| &c.entries) {
            support[e.dst].entry(t).or_default().push((e.src, x));
        }
    }
    support
}

impl Backward {
    /// The backward check of `spec`, starting from the facts of `screen` when given, in the
    /// environments satisfying the `assumed` environment literals (all of them when empty),
    /// such as every failure bit set under a failure budget of 0. Each pair's coverage checks
    /// use a store of their own, so they run on `threads` workers.
    pub fn new(spec: &Spec, screen: Option<&Screen>, assumed: &[Lit], threads: usize) -> Backward {
        let (n, top) = (spec.origin.len(), spec.top);
        let assumed: HashMap<u32, bool> = assumed.iter().copied().collect();
        let support = support_of(spec, &assumed);
        let pairs = pairs(spec);
        let start = (0..n)
            .map(|v| {
                let mut ranks: Vec<usize> = match screen {
                    Some(s) => s.may[v].iter().map(|f| f.x).filter(|&x| s.best[v].is_none_or(|b| x <= b)).chain(s.best[v].is_none().then_some(top)).collect(),
                    None => support[v].keys().copied().chain([spec.origin[v]]).filter(|&x| x <= spec.origin[v]).chain((spec.origin[v] == top).then_some(top)).collect(),
                };
                ranks.sort_unstable();
                ranks.dedup();
                ranks
            })
            .collect();
        let next = std::sync::atomic::AtomicUsize::new(0);
        let mut sure = vec![std::sync::Arc::default(); pairs.len()];
        std::thread::scope(|scope| {
            let workers: Vec<_> = (0..threads.max(1))
                .map(|_| {
                    std::thread::Builder::new().stack_size(stack(spec.order.len())).spawn_scoped(scope, || {
                        let mut done = Vec::new();
                        loop {
                            let p = next.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
                            let Some((_, _, edges)) = pairs.get(p) else { break done };
                            done.push((p, sure_of(spec, edges, None, &assumed)));
                        }
                    }).unwrap()
                })
                .collect();
            for w in workers {
                for (p, s) in w.join().unwrap() {
                    sure[p] = std::sync::Arc::new(s);
                }
            }
        });
        let reads = (pairs.iter())
            .map(|(_, _, edges)| {
                let mut ks: Vec<u32> = edges.iter().flat_map(|&e| &spec.edges[e].cases).flat_map(|c| &c.guard).flat_map(|t| &t.pred).map(|l| l.0).collect();
                ks.sort_unstable();
                ks.dedup();
                ks
            })
            .collect();
        let (mut out, mut into, mut near) = (vec![Vec::new(); n], vec![Vec::new(); n], vec![Vec::new(); n]);
        for (p, &(src, dst, _)) in pairs.iter().enumerate() {
            out[src].push(p);
            into[dst].push(p);
            near[src].push(dst);
            near[dst].push(src);
        }
        for v in &mut near {
            v.sort_unstable();
            v.dedup();
        }
        let check = Backward {
            top,
            start: std::sync::Arc::new(start),
            support: std::sync::Arc::new(support),
            pairs: std::sync::Arc::new(pairs),
            sure,
            origin: std::sync::Arc::new(spec.origin.clone()),
            out: std::sync::Arc::new(out),
            into: std::sync::Arc::new(into),
            near: std::sync::Arc::new(near),
            reads: std::sync::Arc::new(reads),
            refits: Default::default(),
        };
        Backward { start: std::sync::Arc::new(check.narrow((*check.start).clone(), (0..n).collect())), ..check }
    }

    /// The backward check of `spec`, the spec this check was built from with predicates fixed
    /// to `fixed` (see [`Spec::fix`] and [`Spec::specialize`]): sure deliveries are recomputed
    /// only for the pairs reading a fixed predicate, under `assumed`, which must be the
    /// literals this check was built with, support only from the cases still live, and the
    /// fixpoint from this check's, which holds in every environment of the fixed spec too. A
    /// pair reading no fixed predicate is unchanged by fixing and keeps its deliveries. So the
    /// rules first change only at the routers of the pairs reading a fixed predicate, and
    /// narrowing starts there.
    pub fn refit(&self, spec: &Spec, fixed: &[Option<bool>], assumed: &[Lit]) -> Backward {
        let assumed: HashMap<u32, bool> = assumed.iter().copied().collect();
        let sure = (self.sure.iter().enumerate())
            .map(|(p, sure)| {
                let key = (p, self.reads[p].iter().map(|&k| fixed[k as usize]).collect::<Vec<_>>());
                if key.1.iter().all(Option::is_none) {
                    return sure.clone();
                }
                if let Some(s) = self.refits.lock().unwrap().get(&key) {
                    return s.clone();
                }
                let s = std::sync::Arc::new(sure_of(spec, &self.pairs[p].2, None, &assumed));
                self.refits.lock().unwrap().insert(key, s.clone());
                s
            })
            .collect();
        let check = Backward { sure, support: std::sync::Arc::new(support_of(spec, &assumed)), ..self.clone() };
        let mut work: Vec<usize> = (self.pairs.iter().zip(self.reads.iter()))
            .filter(|(_, ks)| ks.iter().any(|&k| fixed[k as usize].is_some()))
            .flat_map(|((src, dst, _), _)| [*src, *dst])
            .collect();
        work.sort_unstable();
        work.dedup();
        Backward { start: std::sync::Arc::new(check.narrow((*self.start).clone(), work)), ..check }
    }

    /// Whether `q` holds in no stable state of any environment, by the two rules from `q`'s
    /// router restricted to its bad routes.
    pub fn refutes(&self, q: &Atom) -> bool {
        let top = self.top;
        // Attribute literals that contradict leave only the no-route rank.
        let clash = q.attr.iter().any(|a| q.attr.iter().any(|b| a.0 == b.0 && a.1 != b.1));
        let mut d: Vec<Vec<usize>> = (*self.start).clone();
        d[q.v].retain(|x| q.bad.contains(x) && (*x == top || !clash));
        let work = [q.v].into_iter().chain(self.near[q.v].iter().copied()).collect();
        self.narrow(d, work).iter().any(Vec::is_empty)
    }

    /// The routes `d` narrowed by the two rules to their fixpoint, from the routers in `work`,
    /// or up to the first router left with none.
    fn narrow(&self, mut d: Vec<Vec<usize>>, mut work: Vec<usize>) -> Vec<Vec<usize>> {
        let top = self.top;
        // A router is revisited when a neighbor's routes shrank: its support may be gone, or
        // a receiver's best route may have worsened past a sure delivery, or a sender's worst
        // route may have improved.
        let mut dirty = vec![false; d.len()];
        for &v in &work {
            dirty[v] = true;
        }
        while let Some(v) = work.pop() {
            dirty[v] = false;
            if d[v].is_empty() {
                break;
            }
            let (origin, support) = (self.origin[v], &self.support[v]);
            let before = d[v].len();
            // The rules read every router's routes as they were before this update, so a
            // self-edge reads this router's own as both sender and receiver.
            let mut keep = d[v].clone();
            keep.retain(|&x| x == top || x == origin || support.get(&x).is_some_and(|s| s.iter().any(|&(u, y)| d[u].binary_search(&y).is_ok())));
            for &p in &self.out[v] {
                let best = d[self.pairs[p].1].first().copied();
                keep.retain(|x| self.sure[p].get(x).is_none_or(|&t| best.is_some_and(|b| b <= t)));
            }
            for &p in &self.into[v] {
                let worst = d[self.pairs[p].0].iter().try_fold(0, |w, x| self.sure[p].get(x).map(|&t| w.max(t)));
                if let Some(w) = worst {
                    keep.retain(|&x| x <= w);
                }
            }
            let changed = keep.len() != before;
            d[v] = keep;
            if d[v].is_empty() {
                break;
            }
            if changed {
                for &u in &self.near[v] {
                    if !dirty[u] {
                        dirty[u] = true;
                        work.push(u);
                    }
                }
            }
        }
        d
    }
}
