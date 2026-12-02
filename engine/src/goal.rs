//! Stable routing answered backward from a question, computing only what the question reaches.
//!
//! The one question is in which environments a router selects a route. A router selects a
//! route only where a link delivers it, so the question is pulled back over each link: the
//! sender routes the link turns into the route are found, and the sender is asked about them
//! in the same environments. Where the route is delivered, the router's better routes are
//! asked about in the same way, and the environments where one of them is delivered are
//! removed. A question keeps its environments unchanged all the way back, so the same few
//! regions recur and remembered answers are reused. The answer is remembered per router and route with the environments it was asked
//! for, so a later question within them costs nothing.
//!
//! "Selects a route where it is delivered and nothing better is" is a rule with negation. When
//! the spec is [increasing](Spec::increasing), a question only ever asks about routes earlier
//! in that order, so the recursion ends and its answers are the stable state of each
//! environment, restricted to what was asked. That state is unique unless two links deliver
//! one rank with different attribute bits, the case of the priority bits below. Otherwise
//! the selections of [`Spec::cut`] are read as assumptions, bits of their own naming a
//! router's cut rank and its attributes, and the recursion ends again. Its answers are then
//! functions of the environment and the assumptions, and a valuation of the assumptions is
//! a stable state exactly where the selections it cuts agree with it
//! ([`Goals::consistent`]). An answer holds where some consistent valuation satisfies the
//! query, so environments with several stable states or none are answered as the concrete
//! semantics answers them.
//!
//! The agreement of each cut selection reads the bits of the cycles it lies on. Agreements
//! sharing no bit are kept apart in blocks, and each block's bits are quantified on their
//! own, so independent cycles cost the sum of their sizes rather than the product. Within a
//! block the agreements stay separate factors, and a bit is quantified as soon as the
//! factors that read it are joined ([`Goals::eliminate`]). Cycles linked in a chain then
//! cost the bits that link each to the rest, rather than the product of the cycles.
//!
//! Where two links deliver the same rank with attribute bits, a router may hold either route.
//! A priority bit per link then chooses between them, so that every valuation of the priority
//! bits gives each router one route, and every route a stable state may hold is chosen by
//! some valuation. Answers quantify the priority bits with the assumptions.
//!
//! A query combines its atoms over the valuations before they are quantified, so one stable
//! state satisfies all of a term's atoms together. Quantifying each atom alone would let
//! different stable states of one environment satisfy different atoms.


use std::ops::AddAssign;
use std::time::{Duration, Instant};

use crate::bdd::{FALSE, Mixed as HashMap, Node, TRUE};
use crate::sat;
use crate::screen::Candidate;
use crate::spec::{Atom, Lit, Query, Spec};
use crate::sym::Engine;

/// The number of assumption and priority bits beyond which a spec is refused: quantifying one
/// bit of a block joins the agreements that read it into one function of all their bits.
pub const CUT: usize = 32;

/// The outcome of one search region.
#[derive(Debug)]
pub enum Answer {
    Sat(Vec<Lit>),
    Unsat,
    Unknown,
}

/// Cumulative time spent by the exact questions in a group.
#[derive(Debug, Default)]
pub struct Times {
    pub setup: Duration,
    pub factors: Duration,
    pub elimination: Duration,
    pub witness: Duration,
    pub cnf: Duration,
    pub sat_wall: Duration,
    pub smt_export: Duration,
    pub forall_wall: Duration,
    pub confirm: Duration,
    /// DIMACS header counts summed over solver calls.
    pub cnf_vars: usize,
    pub cnf_clauses: usize,
}

impl AddAssign for Times {
    fn add_assign(&mut self, other: Self) {
        self.setup += other.setup;
        self.factors += other.factors;
        self.elimination += other.elimination;
        self.witness += other.witness;
        self.cnf += other.cnf;
        self.sat_wall += other.sat_wall;
        self.smt_export += other.smt_export;
        self.forall_wall += other.forall_wall;
        self.confirm += other.confirm;
        self.cnf_vars += other.cnf_vars;
        self.cnf_clauses += other.cnf_clauses;
    }
}

/// Agreements of cut selections, in one region, that share no assumption or priority bit
/// with those of the region's other blocks.
#[derive(Clone)]
pub struct Block {
    /// The agreements, each the valuations of its bits, with the environments, that it holds
    /// for.
    pub factors: Vec<Node>,
    /// The levels of its bits, in increasing order.
    pub bits: Vec<u32>,
    /// The environments where some valuation of its bits agrees.
    pub some: Node,
}

/// What is known about one route at one router: within the environments `region`, the value
/// asked about.
#[derive(Clone, Copy)]
struct Known {
    region: Node,
    value: Node,
}

const UNKNOWN: Known = Known { region: FALSE, value: FALSE };

/// A selection read as an assumption (see [`Spec::cut`]): its rank, the valuations of its
/// router's index bits that name the rank, those valuations with the route's attribute bits
/// equal to the router's copies of them, and the level of the first copy.
#[derive(Clone, Copy)]
struct Cut {
    x: usize,
    code: Node,
    assume: Node,
    copy: u32,
}

/// The questions answered so far over one engine's BDD store.
pub struct Goals<'a> {
    pub eng: Engine<'a>,
    pub time: Times,
    /// The admitted environments every query is asked within.
    pub live: Node,
    /// The number of answers a small region decided.
    pub small: usize,
    /// Per router and rank, the routes links deliver and the routes the router selects.
    delivered: Vec<HashMap<usize, Known>>,
    selected: Vec<HashMap<usize, Known>>,
    /// Per router and rank, the edge, case, and entry of every transfer that produces it.
    into: Vec<HashMap<usize, Vec<(usize, usize, usize)>>>,
    /// Per router and region asked, for each leading stretch of the router's ranks, the
    /// environments of that region where one of them is delivered.
    beaten: Vec<Vec<(Node, Vec<Node>)>>,
    /// The environment bits a guard, an injection, or the failure budget reads.
    read: Vec<u32>,
    /// The two small regions every query shares, once asked: every failure bit clear, and
    /// every read bit set.
    shared: Vec<Node>,
    /// The number of times a router and rank were computed for a new region, and how many of
    /// those were for a query's own single environment.
    work: usize,
    spot: usize,
    /// Per router, its cut selections in rank order.
    cut: Vec<Vec<Cut>>,
    /// Per region asked, the blocks of valuations of the assumption and priority bits
    /// consistent there.
    agree: Vec<(Node, Vec<Block>)>,
    /// Per router, rank, and edge, the level of the bit that chooses the edge's route over
    /// those of the router's earlier candidates where both are delivered.
    prio: HashMap<(usize, usize, usize), u32>,
    /// The first level after the spec's own, and the level after the last assumption or
    /// priority bit allocated; the bits between are quantified in every answer.
    first: u32,
    next: u32,
    /// The most assumption and priority bits that quantifying one bit has joined.
    wide: usize,
}

impl<'a> Goals<'a> {
    /// The empty set of answers for `spec`, within its admitted environments with at most `k`
    /// failures.
    pub fn new(spec: &'a Spec, k: Option<u32>) -> Self {
        let start = Instant::now();
        let mut eng = Engine::new(spec);
        let live = eng.budget(k);
        let n = spec.origin.len();
        let mut into = vec![HashMap::default(); n];
        // A case without guard terms, such as one a fixed predicate emptied, never applies.
        for (e, edge) in spec.edges.iter().enumerate() {
            for (c, case) in edge.cases.iter().enumerate().filter(|c| !c.1.guard.is_empty()) {
                for (i, entry) in case.entries.iter().enumerate() {
                    into[edge.dst].entry(entry.1).or_insert_with(Vec::new).push((e, c, i));
                }
            }
        }
        let mut read: Vec<u32> = spec.fail.clone();
        read.extend(spec.inject.iter().flatten().map(|p| p.1));
        read.extend(spec.edges.iter().flat_map(|e| &e.cases).flat_map(|c| &c.guard).flat_map(|t| &t.env).map(|l| l.0));
        read.sort_unstable();
        read.dedup();
        // A cut router's bits follow the spec's levels: an index whose value `i + 1` names its
        // `i`-th cut rank and 0 any other rank, then a copy of each attribute bit.
        let first = spec.bits + spec.groups * spec.attrs;
        let mut next = first;
        let mut cut = vec![Vec::new(); n];
        for (v, ranks) in eng.cut.clone().into_iter().enumerate().filter(|r| !r.1.is_empty()) {
            let width = usize::BITS - ranks.len().leading_zeros();
            let copy = next + width;
            for (i, &x) in ranks.iter().enumerate() {
                let lits: Vec<Lit> = (0..width).map(|k| (next + k, (i + 1) >> k & 1 == 1)).collect();
                let code = eng.bdd.cube(&lits);
                let mut assume = code;
                // Selecting `top` holds no attributes.
                for j in (0..spec.attrs).filter(|_| x < spec.top) {
                    let (a, b) = (eng.bdd.lit(eng.attr(spec.group[x], j), true), eng.bdd.lit(copy + j, true));
                    let differ = eng.bdd.xor(a, b);
                    assume = eng.bdd.diff(assume, differ);
                }
                cut[v].push(Cut { x, code, assume, copy });
            }
            next = copy + spec.attrs;
        }
        let (delivered, selected) = (vec![HashMap::default(); n], vec![HashMap::default(); n]);
        let time = Times { setup: start.elapsed(), ..Times::default() };
        Goals { eng, time, live, small: 0, delivered, selected, into, beaten: vec![Vec::new(); n], read, shared: Vec::new(), work: 0, spot: 0, cut, agree: Vec::new(), prio: HashMap::default(), first, next, wide: 0 }
    }

    /// The routes of rank `x` below `top` that some link delivers to `v`, in the environments
    /// `region`.
    fn delivered(&mut self, v: usize, x: usize, region: Node) -> Node {
        let known = self.delivered[v].get(&x).copied().unwrap_or(UNKNOWN);
        // A region only partly known is computed whole: the unknown part alone, such as all
        // environments but two, is a larger function than the region.
        if self.eng.bdd.diff(region, known.region) == FALSE {
            return self.eng.bdd.and(known.value, region);
        }
        let spec = self.eng.spec;
        let mut piece = FALSE;
        if spec.origin[v] == x {
            let o = self.eng.origin(v);
            piece = self.eng.bdd.and(o, region);
        }
        // An edge's entries read different sender ranks and deliver where the sender selects
        // them, so only distinct candidates tie.
        let (mut edge, mut sum) = (usize::MAX, FALSE);
        for (e, c, i) in self.into[v].get(&x).cloned().unwrap_or_default() {
            let from = spec.edges[e].cases[c].entries[i].0;
            let sent = self.select(spec.edges[e].src, from, region);
            if sent == FALSE {
                continue;
            }
            let mut guard = self.eng.guard(e, c, spec.group[from]);
            // A selection literal reads the atom's answer in the same region, or its complement
            // there, so a router selecting a route through another protocol is asked once per
            // region as any other question.
            for t in spec.edges[e].cases[c].guard.iter().filter(|t| !t.sel.is_empty()) {
                let mut f = self.eng.term(t, spec.group[from]);
                for &(k, b) in &t.sel {
                    let a = &spec.sels[k as usize];
                    let hit = self.hits(a, &a.bad, region);
                    let hit = if b { hit } else { self.eng.bdd.diff(region, hit) };
                    f = self.eng.bdd.and(f, hit);
                }
                guard = self.eng.bdd.or(guard, f);
            }
            let passed = self.eng.bdd.and(sent, guard);
            let (written, values, _) = self.eng.cases[e][c].write[i];
            let kept = self.eng.bdd.exists(passed, written);
            let image = self.eng.bdd.and(kept, values);
            if e != edge {
                piece = self.merge(v, x, edge, piece, sum);
                (edge, sum) = (e, FALSE);
            }
            sum = self.eng.bdd.or(sum, image);
        }
        piece = self.merge(v, x, edge, piece, sum);
        let known = self.delivered[v].get(&x).copied().unwrap_or(UNKNOWN);
        let known = Known { region: self.eng.bdd.or(known.region, region), value: self.eng.bdd.or(known.value, piece) };
        self.delivered[v].insert(x, known);
        self.eng.bdd.and(known.value, region)
    }

    /// `piece`, the routes of rank `x` that `v`'s earlier candidates deliver, with `image`, the
    /// routes edge `e` delivers, added. Where both deliver routes with attribute bits, the
    /// edge's priority bit chooses which one `v` holds: set, the edge's, and clear, the earlier
    /// one.
    fn merge(&mut self, v: usize, x: usize, e: usize, piece: Node, image: Node) -> Node {
        if image == FALSE || self.eng.spec.attrs == 0 || self.eng.shared[v].binary_search(&x).is_err() {
            return self.eng.bdd.or(piece, image);
        }
        let (has, held) = (self.eng.free(image, x), self.eng.free(piece, x));
        if self.eng.bdd.and(has, held) == FALSE {
            return self.eng.bdd.or(piece, image);
        }
        let next = &mut self.next;
        let t = *self.prio.entry((v, x, e)).or_insert_with(|| {
            *next += 1;
            *next - 1
        });
        let t = self.eng.bdd.lit(t, true);
        let open = self.eng.bdd.not(held);
        let take = self.eng.bdd.or(t, open);
        let take = self.eng.bdd.and(has, take);
        let taken = self.eng.bdd.and(image, take);
        let kept = self.eng.bdd.diff(piece, take);
        self.eng.bdd.or(taken, kept)
    }

    /// The routes of rank `x` that `v` selects in the environments `region`, as [`chosen`]
    /// computes them, or as assumed when the selection is cut.
    ///
    /// [`chosen`]: Goals::chosen
    pub fn select(&mut self, v: usize, x: usize, region: Node) -> Node {
        match self.cut[v].binary_search_by_key(&x, |c| c.x) {
            Ok(i) => self.eng.bdd.and(self.cut[v][i].assume, region),
            Err(_) => self.chosen(v, x, region),
        }
    }

    /// The routes of rank `x` that `v` selects in the environments `region`: those delivered,
    /// less the environments where a better rank is delivered. At `top`, the environments
    /// where nothing is delivered.
    pub fn chosen(&mut self, v: usize, x: usize, region: Node) -> Node {
        let known = self.selected[v].get(&x).copied().unwrap_or(UNKNOWN);
        if self.eng.bdd.diff(region, known.region) == FALSE {
            return self.eng.bdd.and(known.value, region);
        }
        self.work += 1;
        let top = self.eng.spec.top;
        let mut stand = if x == top { region } else { self.delivered(v, x, region) };
        // Better ranks are asked about best first while the route stands anywhere, in the whole
        // region: narrowing the region to where it stands would make every question a
        // different one. Their union is kept per router, so each rank is subtracted once.
        let better = self.eng.ranks[v].partition_point(|&y| y < x);
        let slot = match self.beaten[v].iter().position(|b| b.0 == region) {
            Some(slot) => slot,
            None => {
                self.beaten[v].push((region, Vec::new()));
                self.beaten[v].len() - 1
            }
        };
        let mut i = self.beaten[v][slot].1.len().min(better);
        if i > 0 {
            stand = self.eng.bdd.diff(stand, self.beaten[v][slot].1[i - 1]);
        }
        while stand != FALSE && i < better {
            let y = self.eng.ranks[v][i];
            let beats = self.delivered(v, y, region);
            let beats = self.eng.free(beats, y);
            stand = self.eng.bdd.diff(stand, beats);
            // The questions above may have asked this router again and moved the union on.
            if self.beaten[v][slot].1.len() == i {
                let so_far = self.beaten[v][slot].1.last().copied().unwrap_or(FALSE);
                let so_far = self.eng.bdd.or(so_far, beats);
                self.beaten[v][slot].1.push(so_far);
            }
            i += 1;
        }
        let known = self.selected[v].get(&x).copied().unwrap_or(UNKNOWN);
        let known = Known { region: self.eng.bdd.or(known.region, region), value: self.eng.bdd.or(known.value, stand) };
        self.selected[v].insert(x, known);
        self.eng.bdd.and(known.value, region)
    }

    /// The environments of `region` where `a`'s router selects one of `ranks` with `a`'s
    /// attribute literals.
    fn hits(&mut self, a: &Atom, ranks: &[usize], region: Node) -> Node {
        let mut hit = FALSE;
        for &x in ranks {
            let mut s = self.select(a.v, x, region);
            if x < self.eng.spec.top {
                let lits: Vec<Lit> = a.attr.iter().map(|&(j, b)| (self.eng.attr(self.eng.spec.group[x], j), b)).collect();
                let cube = self.eng.bdd.cube(&lits);
                s = self.eng.bdd.and(s, cube);
            }
            let s = self.eng.free(s, x);
            hit = self.eng.bdd.or(hit, s);
        }
        hit
    }

    /// The valuations in `region` where the selections satisfy `q`'s formula. `facts`, when
    /// given, are the screen's candidate routes for `q`'s one atom ([`Query::atom`]), and only
    /// their ranks are asked about.
    fn formula(&mut self, q: &Query, facts: Option<&[&Candidate]>, region: Node) -> Node {
        eprintln!("phase=formula");
        let start = Instant::now();
        let top = self.eng.spec.top;
        let mut any = FALSE;
        for t in &q.terms {
            let mut all = region;
            for (a, b) in t {
                // The screen leaves facts only when the no-route rank is refuted or not asked.
                let mut ranks: Vec<usize> = a.bad.iter().copied().filter(|&x| facts.map_or(x <= top, |fs| fs.iter().any(|f| f.x == x))).collect();
                ranks.sort_unstable();
                ranks.dedup();
                let hit = self.hits(a, &ranks, region);
                // A valuation consistent in the region gives each router one route, so an
                // atom fails exactly where it does not hit.
                all = if *b { self.eng.bdd.and(all, hit) } else { self.eng.bdd.diff(all, hit) };
            }
            any = self.eng.bdd.or(any, all);
        }
        self.time.factors += start.elapsed();
        any
    }

    /// Agreement for one cut rank in a region, before any internal bits are joined.
    fn agreement(&mut self, v: usize, i: usize, region: Node) -> Node {
        let Cut { x, code, assume, .. } = self.cut[v][i];
        let g = self.chosen(v, x, region);
        let named = self.eng.bdd.and(g, assume);
        let named = self.eng.free(named, x);
        let held = self.eng.free(g, x);
        let either = self.eng.bdd.or(code, held);
        let neither = self.eng.bdd.not(either);
        self.eng.bdd.or(named, neither)
    }

    /// The valuations of the assumption and priority bits, in the environments `region`, that
    /// the cut selections agree with: each cut rank is selected, with the copied attribute
    /// bits, exactly where its router's index names it. Each is a stable state, and each
    /// stable state is one of them. The valuations are the conjunction of every block's
    /// factors.
    ///
    /// # Panics
    ///
    /// Panics when quantifying a bit of a block joins more than [`CUT`] bits.
    pub fn consistent(&mut self, region: Node) -> Vec<Block> {
        self.blocks(region, CUT)
    }

    fn blocks(&mut self, region: Node, limit: usize) -> Vec<Block> {
        if let Some((_, blocks)) = self.agree.iter().find(|a| a.0 == region) {
            return blocks.clone();
        }
        eprintln!("phase=factors");
        let start = Instant::now();
        let mut blocks: Vec<Block> = Vec::new();
        for v in 0..self.cut.len() {
            for i in 0..self.cut[v].len() {
                let agrees = self.agreement(v, i, region);
                // The blocks sharing a bit with the agreement join it.
                let mut b = Block { factors: vec![agrees], bits: self.bits(agrees), some: FALSE };
                let (joined, rest): (Vec<Block>, Vec<Block>) = blocks.into_iter().partition(|c| shares(&c.bits, &b.bits));
                for c in joined {
                    b.factors.extend(c.factors);
                    b.bits.extend(c.bits);
                }
                b.bits.sort_unstable();
                b.bits.dedup();
                blocks = rest;
                blocks.push(b);
            }
        }
        self.time.factors += start.elapsed();
        eprintln!("phase=elimination factor_ms={:.3}", self.time.factors.as_secs_f64() * 1e3);
        for b in &mut blocks {
            b.some = self.eliminate(b.factors.clone(), &[], limit).0;
        }
        self.agree.push((region, blocks.clone()));
        blocks
    }

    /// The number of assumption and priority bits allocated, and of those the most that
    /// quantifying one bit has joined.
    pub fn width(&self) -> (u32, usize) {
        (self.next - self.first, self.wide)
    }

    /// The conjunction of `factors` with every assumption and priority bit they read
    /// quantified, and in the order quantified, the conjunction each bit was quantified
    /// from.
    ///
    /// Each step quantifies the bit whose factors read the fewest bits together, those of
    /// `keep` last, and puts the result back as a factor. A conjunction then spans the bits
    /// that link the factors joined so far to the others, rather than every bit of a block.
    ///
    /// # Panics
    ///
    /// Panics when a step joins more than `limit` bits.
    fn eliminate(&mut self, factors: Vec<Node>, keep: &[u32], limit: usize) -> (Node, Vec<Node>) {
        let start = Instant::now();
        let mut fs: Vec<(Node, Vec<u32>)> = factors.into_iter().map(|f| (f, self.bits(f))).collect();
        let mut trail = Vec::new();
        loop {
            let joint = |l: u32| {
                let mut u: Vec<u32> = fs.iter().filter(|f| f.1.binary_search(&l).is_ok()).flat_map(|f| f.1.iter().copied()).collect();
                u.sort_unstable();
                u.dedup();
                u.len()
            };
            let mut all: Vec<u32> = fs.iter().flat_map(|f| f.1.iter().copied()).collect();
            all.sort_unstable();
            all.dedup();
            let Some((_, n, l)) = all.into_iter().map(|l| (keep.contains(&l), joint(l), l)).min() else { break };
            assert!(n <= limit, "a cycle of the spec joins {n} assumption and priority bits, more than {limit}");
            self.wide = self.wide.max(n);
            let (with, mut rest): (Vec<_>, Vec<_>) = fs.into_iter().partition(|f| f.1.binary_search(&l).is_ok());
            let mut g = TRUE;
            for w in with {
                g = self.eng.bdd.and(g, w.0);
            }
            trail.push(g);
            let g = self.exists(g, &[l]);
            rest.push((g, self.bits(g)));
            fs = rest;
        }
        let mut hit = TRUE;
        for f in fs {
            hit = self.eng.bdd.and(hit, f.0);
        }
        self.time.elimination += start.elapsed();
        (hit, trail)
    }

    /// The levels of the assumption and priority bits `f` depends on, in increasing order.
    fn bits(&self, f: Node) -> Vec<u32> {
        let mut bits = self.eng.bdd.support(f);
        bits.retain(|&l| l >= self.first);
        bits
    }

    /// `f` with the bits at `levels` quantified.
    fn exists(&mut self, f: Node, levels: &[u32]) -> Node {
        let lits: Vec<Lit> = levels.iter().map(|&l| (l, true)).collect();
        let cube = self.eng.bdd.cube(&lits);
        self.eng.bdd.exists(f, cube)
    }

    /// The environments within `region` where some stable state satisfies the formula of
    /// `q`, or with `no`, where none does.
    ///
    /// The formula is one more factor of the blocks it shares bits with, its own bits
    /// quantified last so that the steps before them depend on the query only through which
    /// bits it reads. The other blocks contribute the environments where they agree.
    fn ask(&mut self, q: &Query, facts: Option<&[&Candidate]>, region: Node, limit: usize) -> Node {
        let f = self.formula(q, facts, region);
        let own = self.bits(f);
        let mut factors = vec![f];
        let mut rest = TRUE;
        for b in self.blocks(region, limit) {
            if shares(&b.bits, &own) {
                factors.extend(b.factors);
            } else {
                rest = self.eng.bdd.and(rest, b.some);
            }
        }
        eprintln!("phase=query_elimination factor_ms={:.3} elimination_ms={:.3}",
            self.time.factors.as_secs_f64() * 1e3, self.time.elimination.as_secs_f64() * 1e3);
        let hit = self.eliminate(factors, &own, limit).0;
        let hit = self.eng.bdd.and(hit, rest);
        if q.no { self.eng.bdd.diff(region, hit) } else { hit }
    }

    /// `path`, an environment of an answer of `q` (bits it leaves open are clear), with the
    /// assumption and priority bits of a stable state there that satisfies `q`'s formula.
    ///
    /// # Panics
    ///
    /// Panics when no such stable state exists, as for an answer of a `no` query, and as
    /// [`Goals::consistent`] does.
    pub fn valuation(&mut self, q: &Query, facts: Option<&[&Candidate]>, path: &[Lit]) -> Vec<Lit> {
        let set: std::collections::HashSet<_> = path.iter().filter_map(|&(l, b)| b.then_some(l)).collect();
        let lits: Vec<Lit> = (0..self.eng.spec.bits)
            .map(|i| {
                let l = self.eng.level(i);
                (l, set.contains(&l))
            })
            .collect();
        let cube = self.eng.bdd.cube(&lits);
        let point = self.eng.bdd.and(cube, self.live);
        // As in `ask`, the formula joins the blocks it shares bits with, and each
        // other block is chosen alone, since blocks share no bits.
        let f = self.formula(q, facts, point);
        let own = self.bits(f);
        let mut groups = vec![vec![f]];
        for b in self.consistent(point) {
            if shares(&b.bits, &own) {
                groups[0].extend(b.factors);
            } else {
                groups.push(b.factors);
            }
        }
        // Each factor is read at the one environment of `point`, so that the paths
        // chosen below hold only assumption and priority bits.
        let mut out = path.to_vec();
        for factors in groups {
            let factors = factors
                .into_iter()
                .map(|f| self.eng.bdd.prefix(f, self.first, |l| set.contains(&l)))
                .collect();
            let (hit, trail) = self.eliminate(factors, &[], CUT);
            assert!(hit != FALSE, "a stable state satisfies the query");
            let mut chosen = TRUE;
            // Read backward, each conjunction has a path within those already chosen,
            // since a later one holds there and reads it with its bit quantified. The
            // whole path is taken, because a bit can drop out of the factors when another
            // is quantified, and then no step of its own chooses it.
            let mut w = Vec::new();
            for g in trail.into_iter().rev() {
                let h = self.eng.bdd.and(g, chosen);
                w = self.eng.bdd.witness(h).expect("the paths chosen leave a stable state");
                chosen = self.eng.bdd.cube(&w);
            }
            out.extend(w);
        }
        out
    }

    /// The stable state that `path`, a satisfying path of an answer, stands for, with the
    /// environment of the spec it sets (bits it leaves open are clear).
    ///
    /// Cut routers hold the routes their assumption bits name, and every other router takes
    /// its best offer, in rounds until nothing changes. A cut router whose bits name no cut
    /// rank holds no route while its best offer has a cut rank, so that the assumed selections
    /// stay fixed and the rounds follow dependencies without cycles. Among offers of one rank,
    /// the earliest candidate (origin, then links in order) holds unless a later link's
    /// priority bit is set. The state is `None` when the rounds do not settle, which no
    /// consistent valuation gives.
    pub fn state(&self, path: &[Lit]) -> (Vec<bool>, Option<Vec<(usize, Vec<bool>)>>) {
        let spec = self.eng.spec;
        let (n, top, attrs) = (spec.origin.len(), spec.top, spec.attrs);
        let mut set = vec![false; path.iter().map(|p| p.0 as usize + 1).max().unwrap_or(0)];
        for &(l, b) in path {
            set[l as usize] = b;
        }
        let val = |l: u32| set.get(l as usize) == Some(&true);
        let env: Vec<bool> = (0..spec.bits).map(|i| val(self.eng.level(i))).collect();
        let none = (top, vec![false; attrs as usize]);
        let pinned: Vec<Option<(usize, Vec<bool>)>> =
            self.cut.iter().map(|cs| cs.iter().find(|c| self.eng.bdd.eval(c.code, val)).map(|c| (c.x, (0..attrs).map(|j| c.x < top && val(c.copy + j)).collect()))).collect();
        // Per router, the links into it, in the order of its offers after the origin, and the
        // routers its links feed, and those whose links read its selection.
        let (mut ins, mut outs) = (vec![Vec::new(); n], vec![Vec::new(); n]);
        for (e, edge) in spec.edges.iter().enumerate() {
            ins[edge.dst].push(e);
            outs[edge.src].push(edge.dst);
            for &(k, _) in edge.cases.iter().flat_map(|c| &c.guard).flat_map(|t| &t.sel) {
                outs[spec.sels[k as usize].v].push(edge.dst);
            }
        }
        let preds = spec.pred_values(&env);
        let mut state = vec![none.clone(); n];
        // A router's next route reads only its offers, so each round recomputes the routers
        // fed by one that changed in the round before. The rounds are those of every router
        // at once, at a cost proportional to the changes.
        let mut dirty: Vec<usize> = (0..n).collect();
        for _ in 0..n * (top + 1) + 2 {
            let next: Vec<(usize, (usize, Vec<bool>))> = dirty
                .iter()
                .map(|&v| {
                    if let Some(p) = &pinned[v] {
                        return (v, p.clone());
                    }
                    let o: Vec<(usize, Vec<bool>)> = std::iter::once(spec.own(v, &env)).chain(ins[v].iter().map(|&e| spec.offer(&spec.edges[e], &env, &preds, &state))).collect();
                    let x = o.iter().map(|c| c.0).min().unwrap();
                    if x == top || self.cut[v].iter().any(|c| c.x == x) {
                        return (v, none.clone());
                    }
                    let mut held = (o[0].0 == x).then_some(0);
                    for (k, &e) in ins[v].iter().enumerate() {
                        if o[k + 1].0 == x && (held.is_none() || self.prio.get(&(v, x, e)).is_some_and(|&t| val(t))) {
                            held = Some(k + 1);
                        }
                    }
                    (v, o[held.unwrap()].clone())
                })
                .filter(|(v, r)| *r != state[*v])
                .collect();
            if next.is_empty() {
                return (env, Some(state));
            }
            dirty = next.iter().flat_map(|(v, _)| outs[*v].iter().copied()).collect();
            dirty.sort_unstable();
            dirty.dedup();
            for (v, r) in next {
                state[v] = r;
            }
        }
        (env, None)
    }

    /// The answer of `q` ([`Goals::ask`]) within the admitted environments: all of it, or with
    /// `first` a nonempty part when one exists.
    ///
    /// `facts`, when given, are the screen's candidate routes for `q`'s one atom, and only
    /// their ranks are asked about. With `first`, the question is asked in a few small regions
    /// before all admitted environments: every failure bit clear, every read bit set, and the same around
    /// the first fact's environment cube, while those last have not cost more than asking
    /// everywhere would. Questions use only those regions, so that queries share their
    /// answers.
    ///
    /// The store may be compacted first, so earlier answers become invalid.
    pub fn answer(&mut self, q: &Query, facts: Option<&[&Candidate]>, first: bool) -> Node {
        if first && let Some(found) = self.small(q, facts) {
            return found;
        }
        self.whole(q, facts)
    }

    /// Compacts the store when it is crowded, so earlier answers become invalid.
    fn compact(&mut self) {
        if self.eng.bdd.crowded() {
            let mut nodes: Vec<&mut Node> = vec![&mut self.live];
            nodes.extend(&mut self.shared);
            for known in self.delivered.iter_mut().chain(&mut self.selected).flat_map(HashMap::values_mut) {
                nodes.extend([&mut known.region, &mut known.value]);
            }
            for c in self.cut.iter_mut().flatten() {
                nodes.extend([&mut c.code, &mut c.assume]);
            }
            for (region, blocks) in &mut self.agree {
                nodes.push(region);
                for b in blocks {
                    nodes.extend(&mut b.factors);
                    nodes.push(&mut b.some);
                }
            }
            for (region, unions) in self.beaten.iter_mut().flatten() {
                nodes.push(region);
                nodes.extend(unions);
            }
            self.eng.compact(&mut nodes);
        }
    }

    /// A witness of `q` from the small regions of [`Goals::answer`], if they have one.
    pub fn small(&mut self, q: &Query, facts: Option<&[&Candidate]>) -> Option<Node> {
        self.probe(facts, |goals, region| {
            let hit = goals.ask(q, facts, region, CUT);
            (hit != FALSE).then_some(hit)
        })
    }

    /// Searches the shared and query-specific small regions first.
    pub fn search_small(&mut self, q: &Query, facts: Option<&[&Candidate]>) -> Option<Vec<Lit>> {
        self.probe(facts, |goals, region| {
            if q.no {
                let hit = goals.ask(q, facts, region, usize::MAX);
                return goals.eng.bdd.witness(hit);
            }
            match goals.sat(q, facts, region) {
                Answer::Sat(path) => Some(path),
                // An inconclusive small region leaves the full check open.
                Answer::Unsat | Answer::Unknown => None,
            }
        })
    }

    /// Searches all admitted environments after the probes and backward check.
    pub fn search_whole(&mut self, q: &Query, facts: Option<&[&Candidate]>, class: &[Lit]) -> Answer {
        self.compact();
        let live = self.live;
        if !q.no {
            return self.sat(q, facts, live);
        }
        let mut factors = Vec::new();
        self.factors(q, facts, live, &mut factors);
        // Class bits are disjoint from network and failure bits. Fixing one
        // representative lets the solver return the final environment.
        let class: Vec<_> = class.iter().map(|&(i, b)| (self.eng.level(i), b)).collect();
        let representative = self.eng.bdd.cube(&class);
        let admitted = self.eng.bdd.and(live, representative);
        let env = &self.eng.spec.order[..self.eng.spec.bits as usize];
        eprintln!("phase=smt_export factor_ms={:.3}", self.time.factors.as_secs_f64() * 1e3);
        let answer = sat::forall(&self.eng.bdd, admitted, &factors, env, self.first..self.next, &mut self.time);
        if let Answer::Sat(path) = &answer {
            // Recompute the exact question at the complete returned point.
            // Its nested stage times belong entirely to confirmation.
            eprintln!("phase=confirmation");
            let start = Instant::now();
            let saved = std::mem::take(&mut self.time);
            let point = self.eng.bdd.cube(path);
            let allowed = self.eng.bdd.and(point, admitted) == point;
            let confirmed = allowed && self.ask(q, None, point, usize::MAX) == point;
            self.time = saved;
            self.time.confirm += start.elapsed();
            let env: String = path.iter().map(|&(_, b)| if b { '1' } else { '0' }).collect();
            let check = if confirmed { "checked" } else { "mismatch" };
            eprintln!("phase=confirmed confirm_ms={:.3} witness_env={env} state_check={check}",
                self.time.confirm.as_secs_f64() * 1e3);
            assert!(confirmed, "quantified witness fails the exact point check");
        }
        answer
    }

    fn sat(&mut self, q: &Query, facts: Option<&[&Candidate]>, region: Node) -> Answer {
        if region == FALSE {
            return Answer::Unsat;
        }
        let mut roots = vec![self.live, region];
        self.factors(q, facts, region, &mut roots);
        eprintln!("phase=cnf_export factor_ms={:.3}", self.time.factors.as_secs_f64() * 1e3);
        sat::solve(&self.eng.bdd, &roots, self.next, &mut self.time)
    }

    /// Appends the query condition and each cut agreement in the region.
    fn factors(&mut self, q: &Query, facts: Option<&[&Candidate]>, region: Node, roots: &mut Vec<Node>) {
        roots.push(self.formula(q, facts, region));
        eprintln!("phase=factors");
        let start = Instant::now();
        for v in 0..self.cut.len() {
            for i in 0..self.cut[v].len() {
                roots.push(self.agreement(v, i, region));
            }
        }
        self.time.factors += start.elapsed();
    }

    fn probe<T>(&mut self, facts: Option<&[&Candidate]>, mut ask: impl FnMut(&mut Self, Node) -> Option<T>) -> Option<T> {
        self.compact();
        if self.shared.is_empty() {
            self.shared = vec![self.point(&[], false), self.point(&[], true)];
        }
        let around: &[Lit] = facts.and_then(|f| f.first()).map_or(&[], |f| &f.env);
        // A query's own regions are new, each costing a walk of its cone, where the two
        // above are shared by every query. Once such walks have cost a walk of the whole
        // network, asking everywhere once is cheaper.
        let whole: usize = self.eng.ranks.iter().map(Vec::len).sum();
        let own = !around.is_empty() && self.spot <= whole;
        for k in 0..if own { 4 } else { 2 } {
            let before = self.work;
            let point = if k < 2 { self.shared[k] } else { self.point(around, k == 3) };
            let hit = ask(self, point);
            self.spot += if k >= 2 { self.work - before } else { 0 };
            if hit.is_some() {
                self.small += 1;
                return hit;
            }
        }
        None
    }

    /// The admitted environments of the small region around `cube`: with `rest` every other
    /// read bit set, else every other failure bit clear.
    fn point(&mut self, cube: &[Lit], rest: bool) -> Node {
        // With everything else failed, the bits nothing failed reads do not matter and
        // stay free: every operation in a region walks the region's whole cube.
        let spec = self.eng.spec;
        let fixed: Vec<u32> = if rest { self.read.clone() } else { spec.fail.iter().copied().filter(|i| cube.iter().all(|l| l.0 != *i)).collect() };
        let mut lits: Vec<Lit> = fixed.iter().map(|&i| (self.eng.level(i), cube.iter().find(|l| l.0 == i).map_or(rest, |l| l.1))).collect();
        if !rest {
            lits.extend(cube.iter().map(|&(i, b)| (self.eng.level(i), b)));
        }
        let point = self.eng.bdd.cube(&lits);
        self.eng.bdd.and(point, self.live)
    }

    /// [`Goals::answer`] over all admitted environments only, without small regions first.
    pub fn whole(&mut self, q: &Query, facts: Option<&[&Candidate]>) -> Node {
        self.compact();
        let live = self.live;
        self.ask(q, facts, live, CUT)
    }
}

/// Whether `a` and `b`, the latter in increasing order, have a level in common.
fn shares(a: &[u32], b: &[u32]) -> bool {
    a.iter().any(|l| b.binary_search(l).is_ok())
}
