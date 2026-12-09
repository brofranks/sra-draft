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

use std::collections::{BTreeMap, HashMap, HashSet, VecDeque};
use std::time::Instant;

use crate::bdd::{Bdd, FALSE, Node, TRUE};
use crate::net::{Case, Net, Origin, Query};
use crate::rec::{self, Plan};
use crate::route::{self, Alg, BLOCKS, Bdds, ROUTE};

/// The narrowing steps taken per router before the possible routes are used as they are.
const STEPS: usize = 200;

/// The nodes the narrowing may make before the possible routes are used as they are.
const GROWTH: usize = 1 << 21;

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
    /// The key is fixed at the goal rather than inside it: every predicate is split, at a
    /// fresh key, into cases over that key alone, and the only tabled goals are those
    /// cases, "the router selects a route with key `k` in this attribute case". Implies
    /// the case split and canonical names.
    pub pin: bool,
    /// Origins offer nothing outside the admitted environments, so no answer is computed
    /// for environments the assumptions or the failure budget exclude.
    pub care: bool,
    /// A pinned goal is answered only at the keys some reader asked it about: the
    /// projection of the readers' relations onto the goal's key. The set grows as readers
    /// arrive, and the goal is answered again when it does.
    pub need: bool,
    /// The keys a goal is asked about are widened to every key at least as preferred, the
    /// set its challengers range over anyway, so the sets take few distinct values.
    pub wide: bool,
    /// One comparison per goal: the offers' exact-key relations are joined once with
    /// "above `k`", and ties are decided by the earlier offers' exact-key relations,
    /// in place of two comparisons per offer. For pinned goals.
    pub sum: bool,
    /// Joint weakest precondition, the comparison for goals: the query is one predicate
    /// over the routes of the routers it reads, and each router's route is replaced by its
    /// selection function over its offers. Every cycle is cut, worsening or not.
    pub joint: bool,
    /// A join whose key is eliminated next is one conjoin-and-quantify pass.
    pub prod: bool,
    /// The admitted environments are a care set, in place of `care`: origins and goal
    /// answers are any small function that is right inside it. Every step is pointwise in
    /// the environment, so what an answer says outside the set never reaches inside.
    pub min: bool,
    /// One key relation per router, "the router selects a route with key `k`", and its
    /// selected attribute bits as functions of the environment, in place of a goal per
    /// attribute case. Asking is a homomorphism, so a predicate at key `k` is its relation
    /// between `k` and the attribute bits it reads, with the bits replaced by those
    /// functions. A bit is the union over offers of where the offer wins and its route has
    /// the bit, which is a preimage through the offer's transfer.
    pub bits: bool,
    /// Under `min` and `bits`, the relations a router's goal builds from its offers are
    /// simplified against the care set as they are built.
    pub mid: bool,
    /// Under `min`, a residual record outside the routes any router can hold is outside
    /// the care set: it never equals a selected route.
    pub reach: bool,
    /// The query and the cut routers' equations stay separate factors, and a residual
    /// record is projected as soon as the factors that mention it are joined.
    pub bucket: bool,
    /// Residual records are confined, per environment, to the routes their routers can
    /// select: a narrowing from all routes that keeps every stable state.
    pub narrow: bool,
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
    /// Recomputed goals whose answer did not change.
    pub same: usize,
    /// Times a goal was asked about more keys.
    pub grown: usize,
    pub split: usize,
    /// Most cases one candidate was split into.
    pub terms: usize,
    /// Most keys one goal was asked about and their total over goals; largest answer of one
    /// goal in decision nodes and the total over goals.
    pub asked: f64,
    pub asked_sum: f64,
    pub answer: usize,
    pub answer_sum: usize,
    /// Milliseconds, exclusive, per phase: preimages, key elimination, the final join,
    /// renaming, splitting, combining offers, building comparisons, projecting asked keys,
    /// and everything else. `made` is the decision nodes created in each, in thousands.
    pub ms: [f64; 9],
    pub made: [usize; 9],
}

/// Restrictions of residual records that hold in every stable state of every admitted
/// environment of one network: per cut router the keys it can hold (values of the key
/// fields in order), and per two cut routers the pairs of keys they can hold together
/// (`None` for no route). They are part of a table's context: answers computed under
/// them say nothing outside them, so a network they were not proved for needs a new
/// table (`pilot/candidates.py` and `pilot/pairs.py` prove them by search).
#[derive(Clone, Debug, Default, PartialEq)]
pub struct Lists {
    pub keys: Option<BTreeMap<usize, Vec<Vec<u64>>>>,
    pub pairs: BTreeMap<(usize, usize), Vec<[Option<Vec<u64>>; 2]>>,
}

pub struct Ask<'a> {
    pub bdd: Bdd,
    /// The network the table was built from. A patch replaces offers in the table only,
    /// so the cases and origins here are those of construction.
    net: &'a Net,
    opts: Opts,
    budget: Option<usize>,
    /// The restrictions installed.
    pub lists: Lists,
    /// Block 0 as a record, and the record positions of the key bits.
    x: Vec<Node>,
    key: Vec<usize>,
    /// Per edge, the offer made from the route in block 0.
    out: Vec<Vec<Node>>,
    born: Vec<Vec<Node>>,
    /// Per cut router, its residual record; and the cut routers.
    guess: Vec<Option<Vec<Node>>>,
    read: Vec<usize>,
    /// Per router, the bits of its residual record some goal has read, and their number.
    bits: Vec<Vec<bool>>,
    marks: usize,
    /// The first block free for keys.
    base: u32,
    /// The environments answers must be right in, and the admitted environments that
    /// answers are reported within: the assumptions, the failure budget, and, with
    /// `HYBRID_CUBE` (literals `eN`, `!eN`), a cube of environments, as a part of a search
    /// or a split would ask.
    care: Node,
    admit: Node,
    /// Under `reach`, per residual record, that it is a route some router can hold, and
    /// the care set per set of residual records a function mentions.
    reached: Vec<Node>,
    cares: HashMap<Vec<u32>, Node>,
    /// Per two residual records (their blocks), the pairs of keys they can hold together.
    pairs: Vec<(u32, u32, Node)>,
    /// Under `bits`: the predicate of the one goal per router, and per goal the relation
    /// in which each offer wins, the keys it was last answered at, and the attribute bits
    /// asked of it with their answers.
    keyp: Node,
    wins: Vec<Vec<Node>>,
    upto: Vec<Node>,
    held: Vec<Vec<(usize, Node)>>,
    /// The bits being answered for the first time, and those of them read meanwhile.
    open: HashSet<(usize, usize)>,
    leaked: HashSet<(usize, usize)>,
    /// Tabled goals, their current answers, the goals that read each, and those to redo.
    index: HashMap<(usize, Node), usize>,
    goals: Vec<(usize, Node)>,
    value: Vec<Node>,
    /// Per goal, the keys (over block `base`) it is asked about.
    keys: Vec<Node>,
    readers: Vec<Vec<usize>>,
    /// Per router, its goals.
    at: Vec<Vec<usize>>,
    /// Per cut router, the equation of its residual record with its selected route, while
    /// the answers it was built from stand; and the projections of the joins made so far.
    agree: HashMap<usize, Node>,
    projected: HashMap<Vec<Node>, Node>,
    dirty: std::collections::VecDeque<usize>,
    /// Under `HYBRID_FINE`, a measurement of a finer cutoff: per goal and reader the keys
    /// the reader asked, per queued goal whether a change it was queued for met those
    /// keys, and the counts of goals answered again although no change met them, split by
    /// whether the answer stayed.
    asked: Option<HashMap<(usize, usize), Node>>,
    touch: HashMap<usize, bool>,
    pub fine: [usize; 2],
    queued: HashSet<usize>,
    /// The goals being answered, innermost last.
    stack: Vec<usize>,
    closed: HashMap<Node, bool>,
    renamed: HashMap<(Node, Vec<u32>, Vec<u32>), Node>,
    pulled: HashMap<(Node, u32, Vec<Node>), Node>,
    widened: HashMap<Node, Node>,
    trace: bool,
    /// The phase being timed, when it began, and the store's size then.
    phase: usize,
    since: Instant,
    nodes: usize,
    pub stats: Stats,
}

impl<'a> Ask<'a> {
    pub fn new(net: &'a Net, plan: &Plan, opts: Opts, budget: Option<usize>) -> Self {
        Self::over(Bdd::default(), net, plan, opts, budget)
    }

    /// An empty table over store `bdd`, whose nodes stay valid.
    fn over(mut bdd: Bdd, net: &'a Net, plan: &Plan, opts: Opts, budget: Option<usize>) -> Self {
        let s = &net.schema;
        let x = route::vars(&mut bdd, s, 0);
        let key: Vec<usize> = s.key.iter().flat_map(|&(f, _)| (0..s.widths[f]).map(move |i| s.bit(f, i))).collect();
        let out = net.edges.iter().map(|e| route::transfer(&mut Bdds(&mut bdd), s, &x, &e.cases)).collect();
        let lits: Vec<(u32, bool)> = std::env::var("HYBRID_CUBE").unwrap_or_default().split_whitespace().map(|l| l.strip_prefix('!').map_or((l, true), |r| (r, false))).map(|(l, b)| (route::level(l[1..].parse().expect("environment bit")), b)).collect();
        let cube = bdd.cube(&lits);
        let admit = route::admitted(&mut bdd, net, budget);
        let admit = bdd.and(admit, cube);
        let h = if opts.care || opts.min { admit } else { cube };
        let born = net
            .origins
            .iter()
            .map(|o| {
                let mut r = route::origin(&mut Bdds(&mut bdd), s, o);
                r.iter_mut().for_each(|b| *b = if opts.min { bdd.simplify(*b, h) } else { bdd.and(*b, h) });
                r
            })
            .collect();
        let mut cut = plan.cut.clone();
        if opts.joint {
            // Substitution needs an order, so a router of every remaining cycle is cut.
            let mut adj = vec![Vec::new(); net.routers];
            net.edges.iter().for_each(|e| adj[e.src].push(e.dst));
            loop {
                let alive: Vec<bool> = cut.iter().map(|c| !c).collect();
                let comps: Vec<Vec<usize>> = rec::sccs(&adj, &alive).into_iter().filter(|c| c.len() > 1).collect();
                if comps.is_empty() {
                    break;
                }
                for comp in comps {
                    let degree = |v: usize| adj[v].iter().filter(|w| comp.contains(w)).count() * net.into[v].iter().filter(|&&k| comp.contains(&net.edges[k].src)).count();
                    cut[comp.iter().copied().max_by_key(|&v| (degree(v), std::cmp::Reverse(v))).unwrap()] = true;
                }
            }
        }
        let mut base = 1;
        let guess: Vec<Option<Vec<Node>>> = (0..net.routers)
            .map(|v| {
                cut[v].then(|| {
                    base += 1;
                    route::vars(&mut bdd, s, base - 1)
                })
            })
            .collect();
        let mut reached = Vec::new();
        let routes = if opts.reach { rec::reach(&mut bdd, net) } else { TRUE };
        if opts.reach {
            for (b, g) in guess.iter().flatten().enumerate() {
                let there = bdd.relabel(routes, &|v| if v >= ROUTE { v + b as u32 + 1 } else { v });
                let ng = bdd.not(g[0]);
                let ok = bdd.or(ng, there);
                reached.push(ok);
            }
        }
        let mut keyp = x[0];
        for &i in &key {
            let k = bdd.lit(ROUTE + BLOCKS * i as u32 + base, true);
            let e = Bdds(&mut bdd).xnor(x[i], k);
            keyp = bdd.and(keyp, e);
        }
        let read = (0..net.routers).filter(|&v| guess[v].is_some()).collect();
        Ask { bdd, net, opts, budget, lists: Lists::default(), x, key, out, born, guess, care: h, admit, reached, cares: HashMap::new(), pairs: Vec::new(), keyp, wins: Vec::new(), upto: Vec::new(), held: Vec::new(), open: HashSet::new(), leaked: HashSet::new(), read, bits: vec![vec![false; s.width as usize]; net.routers], marks: 0, base, index: HashMap::new(), goals: Vec::new(), value: Vec::new(), keys: Vec::new(), readers: Vec::new(), at: vec![Vec::new(); net.routers], agree: HashMap::new(), projected: HashMap::new(), dirty: Default::default(), asked: std::env::var("HYBRID_FINE").is_ok().then(HashMap::new), touch: HashMap::new(), fine: [0; 2], queued: HashSet::new(), stack: Vec::new(), closed: HashMap::new(), renamed: HashMap::new(), pulled: HashMap::new(), widened: HashMap::new(), trace: std::env::var("HYBRID_TRACE").is_ok(), phase: 8, since: Instant::now(), nodes: 0, stats: Stats::default() }
    }

    /// Charges the time and nodes since the last call to the current phase and enters
    /// `phase`; returns the phase left.
    fn enter(&mut self, phase: usize) -> usize {
        let now = Instant::now();
        self.stats.ms[self.phase] += (now - self.since).as_secs_f64() * 1e3;
        self.stats.made[self.phase] += self.bdd.size() - self.nodes;
        self.since = now;
        self.nodes = self.bdd.size();
        std::mem::replace(&mut self.phase, phase)
    }

    /// Predicate `p` with the route of `block` replaced by record `r`.
    fn subst(&mut self, p: Node, block: u32, r: &[Node]) -> Node {
        if let Some(&q) = self.pulled.get(&(p, block, r.to_vec())) {
            return q;
        }
        let was = self.enter(0);
        let g = route::graph(&self.bdd, p);
        let mut a = Bdds(&mut self.bdd);
        let mut val = HashMap::<Node, Node>::new();
        for &(f, v, lo, hi) in &g {
            let x = if v >= ROUTE && (v - ROUTE) % BLOCKS == block { r[((v - ROUTE) / BLOCKS) as usize] } else { a.0.lit(v, true) };
            let [l, h] = [lo, hi].map(|c| if c <= TRUE { c } else { val[&c] });
            let y = a.ite(x, h, l);
            val.insert(f, y);
        }
        self.enter(was);
        let q = if p <= TRUE { p } else { val[&p] };
        self.pulled.insert((p, block, r.to_vec()), q);
        q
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
        if let Some(&r) = self.renamed.get(&(p, from.to_vec(), to.to_vec())) {
            return r;
        }
        let was = self.enter(3);
        // One block whose move keeps the order of the variables of `p` is relabeled in
        // place.
        if let ([a], [b]) = (from, to) {
            let (a, b) = (*a, *b);
            let moved = |v: u32| if v >= ROUTE && (v - ROUTE) % BLOCKS == a { v - a + b } else { v };
            if self.bdd.support(p).windows(2).all(|w| moved(w[0]) < moved(w[1])) {
                let r = self.bdd.relabel(p, &moved);
                self.enter(was);
                self.renamed.insert((p, from.to_vec(), to.to_vec()), r);
                return r;
            }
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
        self.enter(was);
        let r = if p <= TRUE { p } else { val[&p] };
        self.renamed.insert((p, from.to_vec(), to.to_vec()), r);
        r
    }

    /// Where router `v` selects a route satisfying `p`.
    pub fn ask(&mut self, v: usize, p: Node) -> Node {
        let mut p = self.bdd.and(p, self.x[0]);
        if p == FALSE {
            return FALSE;
        }
        self.stats.asks += 1;
        if let Some(g) = self.guess[v].clone() {
            for x in self.bdd.support(p) {
                if x >= ROUTE && (x - ROUTE) % BLOCKS == 0 {
                    let i = ((x - ROUTE) / BLOCKS) as usize;
                    if !self.bits[v][i] {
                        self.marks += 1;
                        self.bits[v][i] = true;
                        self.agree.remove(&v);
                    }
                }
            }
            return self.subst(p, 0, &g);
        }
        // Under `bits`, an upward-closed predicate is a goal of its own, the union over the
        // offers, and needs no key relation.
        if self.opts.bits && self.opts.up && self.closed(p) {
            return self.table(v, p, TRUE);
        }
        if self.opts.pin || self.opts.bits {
            return self.selects(v, p);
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
        let r = self.table(v, p, TRUE);
        let r = self.rename(r, &names, &used);
        self.bdd.and(r, rel)
    }

    /// The current answer of tabled goal `(v, p)`, answered first when new.
    fn table(&mut self, v: usize, p: Node, keys: Node) -> Node {
        let g = match self.index.get(&(v, p)) {
            Some(&g) => {
                self.stats.hits += 1;
                // A goal asked about more keys is answered again, after the goals being
                // answered now.
                let all = self.bdd.or(self.keys[g], keys);
                if all != self.keys[g] {
                    self.keys[g] = all;
                    self.stats.grown += 1;
                    if self.queued.insert(g) {
                        self.dirty.push_back(g);
                    }
                }
                g
            }
            None => {
                let g = self.goals.len();
                self.index.insert((v, p), g);
                self.goals.push((v, p));
                self.value.push(FALSE);
                self.keys.push(keys);
                self.wins.push(Vec::new());
                self.upto.push(FALSE);
                self.held.push(Vec::new());
                self.readers.push(Vec::new());
                self.at[v].push(g);
                self.redo(g);
                g
            }
        };
        if let Some(&top) = self.stack.last() {
            if !self.readers[g].contains(&top) {
                self.readers[g].push(top);
            }
            if let Some(asked) = &mut self.asked {
                let all = asked.entry((g, top)).or_insert(FALSE);
                *all = self.bdd.or(*all, keys);
            }
        }
        self.value[g]
    }

    /// The key record of `block`: its variables at the key bits.
    fn key(&mut self, block: u32) -> Vec<Node> {
        let mut k = vec![FALSE; self.net.schema.width as usize];
        for &i in &self.key {
            k[i] = self.bdd.lit(ROUTE + BLOCKS * i as u32 + block, true);
        }
        k
    }

    /// The keys (over block `base`) at least as preferred as some key in `keys`.
    fn widen(&mut self, keys: Node) -> Node {
        if let Some(&w) = self.widened.get(&keys) {
            return w;
        }
        let (k, low) = (self.key(self.base), self.key(BLOCKS - 1));
        let lows = self.rename(keys, &[self.base], &[BLOCKS - 1]);
        let worse = route::better(&mut Bdds(&mut self.bdd), &self.net.schema, &low, &k);
        let pairs = self.bdd.diff(lows, worse);
        let cube = self.cube(BLOCKS - 1, self.key.clone().into_iter());
        let w = self.bdd.exists(pairs, cube);
        self.widened.insert(keys, w);
        w
    }

    fn selects(&mut self, v: usize, p: Node) -> Node {
        if self.opts.bits { self.joined(v, p) } else { self.pinned(v, p) }
    }

    /// Where `v` selects a route satisfying `p`, from its key relation and attribute bits.
    fn joined(&mut self, v: usize, p: Node) -> Node {
        let p = self.bdd.and(p, self.x[0]);
        let used = self.blocks(p);
        let block = (self.base + 1..route::PLACED).find(|b| !used.contains(b)).expect("a free key block");
        self.stats.keys += 1;
        self.stats.live = self.stats.live.max(used.len() + 1);
        let k = self.key(block);
        let mut r = self.x.clone();
        for &i in &self.key {
            r[i] = k[i];
        }
        let q = self.subst(p, 0, &r);
        let support = self.bdd.support(q);
        let was = self.enter(7);
        let keys = if self.opts.need {
            let other: Vec<(u32, bool)> = support.iter().filter(|&&x| x < ROUTE || (x - ROUTE) % BLOCKS != block).map(|&x| (x, true)).collect();
            let other = self.bdd.cube(&other);
            let keys = self.bdd.exists(q, other);
            let keys = self.rename(keys, &[block], &[self.base]);
            self.widen(keys)
        } else {
            TRUE
        };
        self.enter(was);
        let kp = self.keyp;
        let held = self.table(v, kp, keys);
        let held = self.rename(held, &[self.base], &[block]);
        // Validity is part of the key relation. The attribute bits `q` reads split it
        // into cases: a relation over the key, and where the route's bits select it.
        let q = self.bdd.restrict(q, ROUTE, true);
        let mut cases = vec![(q, TRUE)];
        for x in support {
            if x <= ROUTE || (x - ROUTE) % BLOCKS != 0 {
                continue;
            }
            let a = self.attr(v, ((x - ROUTE) / BLOCKS) as usize);
            let was = self.enter(4);
            let na = self.bdd.not(a);
            let mut next: Vec<(Node, Node)> = Vec::new();
            for &(f, c) in &cases {
                for (value, lit) in [(false, na), (true, a)] {
                    let g = self.bdd.restrict(f, x, value);
                    let c = self.bdd.and(c, lit);
                    if g == FALSE || c == FALSE {
                        continue;
                    }
                    match next.iter_mut().find(|(h, _)| *h == g) {
                        Some((_, d)) => *d = self.bdd.or(*d, c),
                        None => next.push((g, c)),
                    }
                }
            }
            cases = next;
            self.enter(was);
        }
        self.stats.terms = self.stats.terms.max(cases.len());
        let was = self.enter(5);
        let ks = self.cube(block, self.key.clone().into_iter());
        let mut any = FALSE;
        for (rel, c) in cases {
            let r = self.bdd.and_exists(held, rel, ks);
            let r = self.bdd.and(r, c);
            any = self.bdd.or(any, r);
        }
        self.enter(was);
        any
    }

    /// Where `v` selects a route with attribute bit `j` set, in the environments in which
    /// its key relation has been answered. The bit is answered when first asked and again
    /// with every later answer of the router's goal.
    fn attr(&mut self, v: usize, j: usize) -> Node {
        let g = self.index[&(v, self.keyp)];
        if let Some(&(_, a)) = self.held[g].iter().find(|b| b.0 == j) {
            if self.open.contains(&(g, j)) {
                self.leaked.insert((g, j));
            }
            return a;
        }
        self.open.insert((g, j));
        // A bit that is asked again while it is being answered reads "nowhere", like a
        // goal; the readers of the router's goal are then answered again.
        let i = self.held[g].len();
        self.held[g].push((j, FALSE));
        self.stack.push(g);
        let a = self.carried(v, g, j);
        self.stack.pop();
        let a = self.kept(a, FALSE);
        self.held[g][i].1 = a;
        if a != FALSE && self.leaked.remove(&(g, j)) {
            for r in self.readers[g].clone() {
                if self.queued.insert(r) {
                    self.dirty.push_back(r);
                }
            }
        }
        self.open.remove(&(g, j));
        a
    }

    /// Where functions `fs` must be right: the admitted environments, and reachable values
    /// of the residual records they mention. The records' conditions are independent, so
    /// one care set over all of them would be their product.
    fn care_of(&mut self, fs: &[Node]) -> Node {
        if self.reached.is_empty() {
            return self.care;
        }
        let mut blocks: Vec<u32> = fs.iter().flat_map(|&f| self.bdd.support(f)).filter(|&x| x >= ROUTE).map(|x| (x - ROUTE) % BLOCKS).filter(|&b| b >= 1 && b < self.base).collect();
        blocks.sort_unstable();
        blocks.dedup();
        if let Some(&c) = self.cares.get(&blocks) {
            return c;
        }
        let c = blocks.iter().fold(self.care, |c, &b| self.bdd.and(c, self.reached[b as usize - 1]));
        let both = self.pairs.iter().filter(|(a, b, _)| blocks.contains(a) && blocks.contains(b)).map(|p| p.2).collect::<Vec<_>>();
        let c = both.into_iter().fold(c, |c, p| self.bdd.and(c, p));
        self.cares.insert(blocks, c);
        c
    }

    /// The answer to keep when a goal's answer `old` is recomputed as `new`: `old` if they
    /// agree where answers must be right.
    fn kept(&mut self, new: Node, old: Node) -> Node {
        if !self.opts.min || new == old {
            return new;
        }
        let care = self.care_of(&[new, old]);
        if self.bdd.agree(new, old, care) { old } else { self.bdd.simplify(new, care) }
    }

    /// Narrows, per router and environment, the routes the router can select in a stable
    /// state, and confines the residual records to them. A route stays possible while some
    /// offer can deliver it and no other offer certainly delivers a preferred one, where
    /// an offer is certain of what every possible route of its sender gives. Each step
    /// keeps every stable state, so the narrowing can stop anywhere; answers stay exact
    /// because the sets are used as care sets only.
    fn narrow(&mut self) {
        let was = self.enter(0);
        let n = self.net.routers;
        let width = self.x.len();
        let x = self.x.clone();
        let y = route::vars(&mut self.bdd, &self.net.schema, BLOCKS - 1);
        let k = self.key(BLOCKS - 2);
        let xs = self.cube(0, 0..width);
        let held = rec::reach(&mut self.bdd, self.net);
        let top = Bdds(&mut self.bdd).all([held, x[0], self.care]);
        let (mut can, mut none) = (vec![top; n], vec![self.care; n]);
        let beats = route::better(&mut Bdds(&mut self.bdd), &self.net.schema, &x, &k);
        let loses = route::better(&mut Bdds(&mut self.bdd), &self.net.schema, &k, &x);
        let mut rels: HashMap<usize, Node> = HashMap::new();
        let mut queue: VecDeque<usize> = (0..n).collect();
        let mut queued = vec![true; n];
        let (mut steps, start) = (0, self.bdd.size());
        while let Some(v) = queue.pop_front() {
            queued[v] = false;
            if steps == STEPS * n || self.bdd.size() - start > GROWTH {
                break;
            }
            steps += 1;
            if self.trace && steps % 64 == 0 {
                let sizes: usize = can.iter().map(|&c| route::graph(&self.bdd, c).len()).sum();
                eprintln!("trace narrowing steps={steps} queue={} nodes={sizes} made={} ms={}", queue.len(), self.bdd.size(), self.since.elapsed().as_millis());
            }
            let born = self.net.born[v].clone();
            let mut offers = Vec::new();
            for &o in &born {
                let r = self.born[o].clone();
                let mut a = Bdds(&mut self.bdd);
                let same = route::eq(&mut a, &x, &r);
                let has = a.and(same, r[0]);
                offers.push((self.bdd.and(has, self.care), self.bdd.diff(self.care, r[0])));
            }
            for e in self.net.into[v].clone() {
                let out = self.out[e].clone();
                let rel = *rels.entry(e).or_insert_with(|| {
                    let mut a = Bdds(&mut self.bdd);
                    let same = route::eq(&mut a, &y[1..], &out[1..]);
                    a.and(same, out[0])
                });
                let u = self.net.edges[e].src;
                let image = self.bdd.and_exists(can[u], rel, xs);
                let image = self.rename(image, &[BLOCKS - 1], &[0]);
                let image = self.bdd.and(image, x[0]);
                let dropped = self.bdd.diff(can[u], out[0]);
                let dropped = self.bdd.exists(dropped, xs);
                offers.push((image, self.bdd.or(none[u], dropped)));
            }
            // Per offer, the keys it certainly beats, and the keys it certainly matches or beats.
            let sure: Vec<(Node, Node)> = offers.iter().map(|&(o, absent)| {
                let behind = self.bdd.diff(o, beats);
                let behind = self.bdd.exists(behind, xs);
                let below = self.bdd.and_exists(o, loses, xs);
                let present = self.bdd.diff(self.care, absent);
                (self.bdd.diff(present, behind), self.bdd.diff(present, below))
            }).collect();
            let mut after = vec![FALSE; offers.len() + 1];
            for i in (0..offers.len()).rev() {
                after[i] = self.bdd.or(after[i + 1], sure[i].0);
            }
            let (mut before, mut any, mut gone) = (FALSE, FALSE, self.care);
            for (i, &(o, absent)) in offers.iter().enumerate() {
                let beaten = self.bdd.or(before, after[i + 1]);
                let beaten = self.rename(beaten, &[BLOCKS - 2], &[0]);
                let left = self.bdd.diff(o, beaten);
                any = self.bdd.or(any, left);
                gone = self.bdd.and(gone, absent);
                before = self.bdd.or(before, sure[i].1);
            }
            let (any, gone) = (self.bdd.and(any, can[v]), self.bdd.and(gone, none[v]));
            if any != can[v] || gone != none[v] {
                can[v] = any;
                none[v] = gone;
                for &e in &self.net.out[v] {
                    let w = self.net.edges[e].dst;
                    if !queued[w] {
                        queued[w] = true;
                        queue.push_back(w);
                    }
                }
            }
        }
        let cuts: Vec<usize> = (0..n).filter(|&v| self.guess[v].is_some()).collect();
        for (b, &c) in cuts.iter().enumerate() {
            let g0 = self.guess[c].as_ref().unwrap()[0];
            let there = self.rename(can[c], &[0], &[b as u32 + 1]);
            let there = self.bdd.and(there, g0);
            let absent = self.bdd.diff(none[c], g0);
            let ok = self.bdd.or(there, absent);
            if self.trace {
                eprintln!("trace narrow router={c} steps={steps} left={} nodes={}", queue.len(), route::graph(&self.bdd, ok).len());
            }
            match self.reached.get_mut(b) {
                Some(r) => *r = self.bdd.and(*r, ok),
                None => self.reached.push(ok),
            }
        }
        self.cares.clear();
        self.enter(was);
    }

    /// The key relation of `v` at the keys it is asked about: an offer wins with key `k`
    /// where it delivers `k`, no offer delivers a key above `k`, and no earlier offer
    /// delivers `k`.
    fn keyed(&mut self, v: usize) -> Node {
        let g = *self.stack.last().unwrap();
        let n = self.net.born[v].len() + self.net.into[v].len();
        let s = &self.net.schema;
        let asked = self.keys[g];
        self.upto[g] = asked;
        let exact = self.bdd.and(self.keyp, asked);
        let e: Vec<Node> = (0..n).map(|i| self.offer(v, i, exact)).collect();
        let was = self.enter(5);
        // Each offer delivers one key per environment, and so does the best of them, while
        // their union does not; so "some offer is above `k`" is joined offer by offer, and
        // ties are decided among the offers that deliver the best key.
        let (k, high) = (self.key(self.base), self.key(BLOCKS - 2));
        let over = route::better(&mut Bdds(&mut self.bdd), s, &high, &k);
        let hs = self.cube(BLOCKS - 2, self.key.clone().into_iter());
        let mut above = FALSE;
        let t0 = Instant::now();
        for &o in &e {
            let moved = self.rename(o, &[self.base], &[BLOCKS - 2]);
            let a = self.bdd.and_exists(moved, over, hs);
            above = self.bdd.or(above, a);
            // The offers' answers are arbitrary outside the care set, and their
            // combinations grow there unless they are simplified as they are built.
            if self.opts.mid {
                let care = self.care_of(&[above]);
                above = self.bdd.simplify(above, care);
            }
        }
        let t1 = Instant::now();
        let (mut any, mut wins) = (FALSE, Vec::with_capacity(n));
        for &o in &e {
            let top = self.bdd.diff(o, above);
            let mut w = self.bdd.diff(top, any);
            if self.opts.mid {
                let care = self.care_of(&[w]);
                w = self.bdd.simplify(w, care);
            }
            any = self.bdd.or(any, w);
            wins.push(w);
        }
        if self.trace && t0.elapsed().as_millis() > 100 {
            let sizes: Vec<usize> = e.iter().map(|&o| route::graph(&self.bdd, o).len()).collect();
            eprintln!("trace keyed router={v} offers={n} above_ms={} wins_ms={} above={} any={} offers={sizes:?}", (t1 - t0).as_millis(), t1.elapsed().as_millis(), route::graph(&self.bdd, above).len(), route::graph(&self.bdd, any).len());
        }
        self.enter(was);
        self.wins[g] = wins;
        any
    }

    /// Attribute bit `j` of the route `v` selects: where an offer wins, at the keys the
    /// key relation of goal `g` was answered at, and its route has the bit.
    fn carried(&mut self, v: usize, g: usize, j: usize) -> Node {
        let (wins, upto) = (self.wins[g].clone(), self.upto[g]);
        let x = self.x.clone();
        let at = self.subst(upto, self.base, &x);
        let p = Bdds(&mut self.bdd).all([x[j], x[0], at]);
        let ks = self.cube(self.base, self.key.clone().into_iter());
        let mut any = FALSE;
        for (i, &w) in wins.iter().enumerate() {
            let w = self.bdd.exists(w, ks);
            if w == FALSE {
                continue;
            }
            let o = self.offer(v, i, p);
            let was = self.enter(5);
            let o = self.bdd.and(o, w);
            any = self.bdd.or(any, o);
            self.enter(was);
        }
        any
    }

    /// Where `v` selects a route satisfying `p`, from the tabled goals over one key: at a
    /// fresh key `k`, `p` is a union of cases (route with key `k` in an attribute case)
    /// joined with relations between `k`, the parameters of `p`, and the environment.
    fn pinned(&mut self, v: usize, p: Node) -> Node {
        let p = self.bdd.and(p, self.x[0]);
        let used = self.blocks(p);
        let block = (self.base + 1..BLOCKS - 1).find(|b| !used.contains(b)).expect("a free key block");
        self.stats.keys += 1;
        self.stats.live = self.stats.live.max(used.len() + 1);
        let k = self.key(block);
        let mut same = TRUE;
        for &i in &self.key {
            let e = Bdds(&mut self.bdd).xnor(self.x[i], k[i]);
            same = self.bdd.and(same, e);
        }
        let was = self.enter(4);
        let terms = self.split(p, same, &k);
        self.enter(was);
        self.stats.terms = self.stats.terms.max(terms.len());
        let mut any = FALSE;
        let ks = self.cube(block, self.key.clone().into_iter());
        for (case, rel) in terms {
            let goal = self.rename(case, &[block], &[self.base]);
            let was = self.enter(7);
            let keys = if self.opts.need {
                let other: Vec<(u32, bool)> = self.bdd.support(rel).into_iter().filter(|&x| x < ROUTE || (x - ROUTE) % BLOCKS != block).map(|x| (x, true)).collect();
                let other = self.bdd.cube(&other);
                let keys = self.bdd.exists(rel, other);
                let keys = self.rename(keys, &[block], &[self.base]);
                if self.opts.wide { self.widen(keys) } else { keys }
            } else {
                TRUE
            };
            self.enter(was);
            let r = self.table(v, goal, keys);
            let r = self.rename(r, &[self.base], &[block]);
            let was = self.enter(5);
            let r = if self.opts.prod { self.bdd.and_exists(r, rel, ks) } else { self.bdd.and(r, rel) };
            any = self.bdd.or(any, r);
            self.enter(was);
        }
        if self.opts.prod {
            return any;
        }
        let was = self.enter(1);
        let r = self.bdd.exists(any, ks);
        self.enter(was);
        r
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
        let mut r = if self.opts.bits && p == self.keyp { self.keyed(v) } else { self.body(v, p) };
        // The attribute bits asked of the router so far follow its key relation.
        let (mut moved, mut i) = (false, 0);
        while i < self.held[g].len() {
            let (j, old) = self.held[g][i];
            let a = self.carried(v, g, j);
            let a = self.kept(a, old);
            moved |= a != old;
            self.held[g][i].1 = a;
            i += 1;
        }
        self.stack.pop();
        r = self.kept(r, self.value[g]);
        if r == self.value[g] && !moved {
            self.stats.same += 1;
        }
        if r != self.value[g] || moved {
            let delta = if self.asked.is_some() { self.bdd.xor(r, self.value[g]) } else { FALSE };
            self.value[g] = r;
            self.agree.remove(&v);
            for i in 0..self.readers[g].len() {
                let reader = self.readers[g][i];
                if let Some(asked) = &self.asked {
                    let keys = asked.get(&(g, reader)).copied().unwrap_or(TRUE);
                    let met = moved || self.bdd.and(delta, keys) != FALSE;
                    *self.touch.entry(reader).or_insert(false) |= met;
                }
                if self.queued.insert(reader) {
                    self.dirty.push_back(reader);
                }
            }
        }
    }

    /// Recomputes goals until no answer changes; returns how many were recomputed.
    fn settle(&mut self) -> usize {
        let mut n = 0;
        while let Some(g) = self.dirty.pop_front() {
            self.queued.remove(&g);
            let same = self.stats.same;
            self.redo(g);
            if self.touch.remove(&g) == Some(false) {
                self.fine[(self.stats.same == same) as usize] += 1;
            }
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
            assert!(!self.opts.pin, "a predicate reads {} attribute bits", bits.len());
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
        // A pinned goal is about its own key, block `base`; otherwise the key is fresh.
        let pin = self.opts.pin;
        let used = self.blocks(p);
        let block = if pin { self.base } else { (self.base..BLOCKS - 1).find(|b| !used.contains(b)).expect("a free key block") };
        if !pin {
            self.stats.keys += 1;
            self.stats.live = self.stats.live.max(used.len() + 1);
        }
        let k = self.key(block);
        let was = self.enter(6);
        let mut a = Bdds(&mut self.bdd);
        let mut same = TRUE;
        for &i in &self.key {
            let e = a.xnor(self.x[i], k[i]);
            same = a.and(same, e);
        }
        // The keys this goal is asked about restrict its candidates and their challengers.
        let asked = if pin { self.keys[*self.stack.last().unwrap()] } else { TRUE };
        let cand = if pin { a.and(p, asked) } else { a.and(p, same) };
        let above = route::better(&mut a, s, &self.x, &k);
        let gt = a.all([self.x[0], above, asked]);
        let below = route::better(&mut a, s, &k, &self.x);
        let nb = a.not(below);
        let ge = a.all([self.x[0], nb, asked]);
        self.enter(4);
        let terms = if self.opts.split && !pin { self.split(p, same, &k) } else { vec![(cand, TRUE)] };
        self.enter(was);
        self.stats.terms = self.stats.terms.max(terms.len());
        let d: Vec<Node> = (0..n)
            .map(|i| {
                let mut any = FALSE;
                for &(c, rel) in &terms {
                    let o = self.offer(v, i, c);
                    let was = self.enter(5);
                    let o = self.bdd.and(o, rel);
                    any = self.bdd.or(any, o);
                    self.enter(was);
                }
                any
            })
            .collect();
        if pin && self.opts.sum {
            // Where each offer is valid with key exactly `k`, at the asked keys and above.
            let up = self.widen(asked);
            let exact = self.bdd.and(same, self.x[0]);
            let exact = self.bdd.and(exact, up);
            let e: Vec<Node> = (0..n).map(|i| self.offer(v, i, exact)).collect();
            let was = self.enter(1);
            let all = e.iter().fold(FALSE, |acc, &o| self.bdd.or(acc, o));
            // Some offer has a key above `k`: the union moved to a scratch block and
            // joined with the order.
            let high = self.key(BLOCKS - 2);
            let moved = self.rename(all, &[block], &[BLOCKS - 2]);
            let over = route::better(&mut Bdds(&mut self.bdd), s, &high, &k);
            let hs = self.cube(BLOCKS - 2, self.key.clone().into_iter());
            let above = self.bdd.and_exists(moved, over, hs);
            self.enter(5);
            let (mut any, mut tied) = (FALSE, above);
            for i in 0..n {
                let wins = self.bdd.diff(d[i], tied);
                any = self.bdd.or(any, wins);
                tied = self.bdd.or(tied, e[i]);
            }
            self.enter(was);
            return any;
        }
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
                let was = self.enter(5);
                acc = self.bdd.or(acc, o);
                self.enter(was);
            }
        }
        let (mut after, mut acc) = (vec![FALSE; n], FALSE);
        for i in (0..n).rev() {
            after[i] = acc;
            if !lazy || i > first {
                let o = self.offer(v, i, gt);
                let was = self.enter(5);
                acc = self.bdd.or(acc, o);
                self.enter(was);
            }
        }
        let was = self.enter(5);
        let mut any = FALSE;
        for i in 0..n {
            let beaten = self.bdd.or(before[i], after[i]);
            let wins = self.bdd.diff(d[i], beaten);
            any = self.bdd.or(any, wins);
        }
        self.enter(was);
        if pin {
            return any;
        }
        let was = self.enter(1);
        let ks = self.cube(block, self.key.clone().into_iter());
        let r = self.bdd.exists(any, ks);
        self.enter(was);
        r
    }

    /// The admitted environments with a stable state satisfying `q` (for `no` queries, those
    /// without one).
    /// The query factor and the agreement and reach factors with every residual record
    /// eliminated, within the admitted environments.
    fn project(&mut self, any: Vec<Node>) -> Node {
        if let Some(&r) = self.projected.get(&any) {
            return r;
        }
        let was = self.enter(2);
        let s = &self.net.schema;
        let mut factors = any.clone();
        factors.extend(self.reached.clone());
        factors.extend(self.pairs.iter().map(|p| p.2));
        if !self.opts.bucket {
            factors = vec![factors.iter().fold(TRUE, |f, &g| self.bdd.and(f, g))];
        }
        let mut left: Vec<u32> = (1..=self.read.len() as u32).collect();
        while !left.is_empty() {
            let sups: Vec<Vec<u32>> = factors.iter().map(|&f| self.bdd.support(f).into_iter().filter(|&x| x >= ROUTE).map(|x| (x - ROUTE) % BLOCKS).collect()).collect();
            // The record whose factors mention the fewest other records goes first.
            let width = |b: u32| {
                let mut all: Vec<u32> = sups.iter().filter(|r| r.contains(&b)).flatten().copied().collect();
                all.sort_unstable();
                all.dedup();
                all.len()
            };
            let i = (0..left.len()).min_by_key(|&i| width(left[i])).unwrap();
            let b = left.swap_remove(i);
            let mut f = TRUE;
            let mut rest = Vec::new();
            for (&g, r) in factors.iter().zip(&sups) {
                if r.contains(&b) { f = self.bdd.and(f, g) } else { rest.push(g) }
            }
            let gs = self.cube(b, 0..s.width as usize);
            rest.push(self.bdd.exists(f, gs));
            factors = rest;
        }
        let r = factors.iter().fold(self.admit, |f, &g| self.bdd.and(f, g));
        self.enter(was);
        self.projected.insert(any, r);
        r
    }

    /// The number of tabled goals.
    pub fn goals(&self) -> usize {
        self.goals.len()
    }

    /// Replaces the cases of `edges` and the `origins` (each with its index in the network)
    /// and answers again the goals the replacement reaches; the routers, the schema, the
    /// environment, and the endpoints stay as they are.
    ///
    /// The goals around a cycle of worsening edges have one fixpoint, because an answer at
    /// a key reads only answers at better keys. So answering again from the previous
    /// answers ends in the answers of a fresh table. That needs the plan the table was
    /// built with to stand for the patched network ([`Plan::patch`] says whether it does)
    /// and the installed [`Lists`] to hold in it. Otherwise the table is rebuilt.
    pub fn patch(&mut self, edges: &[(usize, Vec<Case>)], origins: &[(usize, Origin)]) {
        assert!(self.opts.bits && !self.opts.narrow && !self.opts.joint, "a patch keeps the one goal per router of `bits`");
        self.enter(8);
        let s = &self.net.schema;
        let mut seeds = Vec::new();
        for (k, cases) in edges {
            self.out[*k] = route::transfer(&mut Bdds(&mut self.bdd), s, &self.x, cases);
            seeds.push(self.net.edges[*k].dst);
        }
        for (o, origin) in origins {
            assert!(origin.router == self.net.origins[*o].router, "a patch keeps an origin at its router");
            let mut r = route::origin(&mut Bdds(&mut self.bdd), s, origin);
            for b in r.iter_mut() {
                *b = if self.opts.min { self.bdd.simplify(*b, self.care) } else { self.bdd.and(*b, self.care) };
            }
            self.born[*o] = r;
            seeds.push(origin.router);
        }
        for v in seeds {
            for i in 0..self.at[v].len() {
                let g = self.at[v][i];
                if self.queued.insert(g) {
                    self.dirty.push_back(g);
                }
            }
        }
        self.settle();
    }

    /// Replaces the table by an empty one for `net` under `lists`, over the same store
    /// (whose nodes stay valid) and the same admitted environments.
    pub fn rebuild(&mut self, net: &'a Net, plan: &Plan, lists: Lists) {
        let bdd = std::mem::take(&mut self.bdd);
        *self = Self::over(bdd, net, plan, self.opts, self.budget);
        self.restrict(lists);
    }

    /// The number of residual records.
    pub fn cuts(&self) -> usize {
        self.read.len()
    }

    /// Installs `lists`, which must hold in every stable state of every admitted
    /// environment of the table's network. With key lists, a cut router without one holds
    /// no route.
    pub fn restrict(&mut self, lists: Lists) {
        assert!(self.lists == Lists::default(), "restrictions are installed once per table");
        if let Some(keys) = &lists.keys {
            for v in self.read.clone() {
                self.candidates(v, keys.get(&v).map_or(&[][..], |k| &k[..]));
            }
            assert!(keys.keys().all(|&v| self.guess[v].is_some()), "key lists name cut routers");
        }
        for (&(v, w), list) in &lists.pairs {
            self.pairs(v, w, list);
        }
        self.cares.clear();
        self.lists = lists;
    }

    /// Restricts cut router `v`'s residual record to no route or one of `keys` (values of
    /// the key fields in order). Exact when every stable state of every admitted
    /// environment keeps `v` inside the list (`pilot/candidates.py` proves it by search).
    fn candidates(&mut self, v: usize, keys: &[Vec<u64>]) {
        assert!(self.opts.reach, "candidate keys refine the `reach` factors");
        assert!(keys.iter().all(|k| k.len() == self.net.schema.key.len()), "a key has a value per key field");
        let b = self.guess[..v].iter().flatten().count();
        let s = &self.net.schema;
        let r = route::vars(&mut self.bdd, s, b as u32 + 1);
        let mut any = self.bdd.not(r[0]);
        for k in keys {
            let mut all = TRUE;
            for (&(f, _), &val) in s.key.iter().zip(k) {
                let t = route::test(&mut Bdds(&mut self.bdd), s, &r, &crate::net::Test::Cmp(f, crate::net::Cmp::Eq, val));
                all = self.bdd.and(all, t);
            }
            any = self.bdd.or(any, all);
        }
        self.reached[b] = self.bdd.and(self.reached[b], any);
    }

    /// Restricts cut routers `v` and `w`'s residual records to the pairs `list` of keys
    /// (`None` for no route). Exact when every stable state of every admitted environment
    /// keeps the two inside the list (`pilot/pairs.py` proves it by search).
    fn pairs(&mut self, v: usize, w: usize, list: &[[Option<Vec<u64>>; 2]]) {
        assert!(self.opts.reach, "key pairs refine the `reach` factors");
        assert!(self.guess[v].is_some() && self.guess[w].is_some(), "key pairs name cut routers");
        assert!(list.iter().flatten().flatten().all(|k| k.len() == self.net.schema.key.len()), "a key has a value per key field");
        let s = &self.net.schema;
        let blocks = [v, w].map(|v| self.guess[..v].iter().flatten().count() as u32 + 1);
        let mut any = FALSE;
        for pair in list {
            let mut all = TRUE;
            for (&b, k) in blocks.iter().zip(pair) {
                let r = route::vars(&mut self.bdd, s, b);
                let Some(k) = k else {
                    all = self.bdd.diff(all, r[0]);
                    continue;
                };
                for (&(f, _), &val) in s.key.iter().zip(k) {
                    let t = route::test(&mut Bdds(&mut self.bdd), s, &r, &crate::net::Test::Cmp(f, crate::net::Cmp::Eq, val));
                    all = self.bdd.and(all, t);
                }
                all = self.bdd.and(all, r[0]);
            }
            any = self.bdd.or(any, all);
        }
        self.pairs.push((blocks[0], blocks[1], any));
    }

    /// The admitted environments with a stable state satisfying `q` (for `no` queries,
    /// those without one).
    pub fn query(&mut self, q: &Query) -> Node {
        if self.opts.narrow {
            self.narrow();
        }
        // The join is rebuilt until a pass leaves every answer it read unchanged.
        let mut any = self.join(q);
        loop {
            let read = self.marks;
            if self.settle() == 0 && read == self.marks && self.dirty.is_empty() {
                // A join may have read further record bits; one more pass covers them.
                let again = self.join(q);
                if again == any && read == self.marks && self.dirty.is_empty() {
                    break;
                }
                any = again;
                continue;
            }
            any = self.join(q);
        }
        let r = self.project(any.clone());
        let h = self.admit;
        self.stats.cut = self.read.len();
        self.stats.goals = self.goals.len();
        self.stats.peak = self.bdd.peak;
        if self.trace {
            // The largest answers: router, nodes, environment bits, and route blocks read.
            let mut big: Vec<(usize, usize)> = (0..self.goals.len()).map(|g| (route::graph(&self.bdd, self.value[g]).len(), g)).collect();
            big.sort_unstable_by(|a, b| b.cmp(a));
            for &(n, g) in big.iter().take(8) {
                let sup = self.bdd.support(self.value[g]);
                let mut blocks: Vec<u32> = sup.iter().filter(|&&x| x >= ROUTE).map(|&x| (x - ROUTE) % BLOCKS).collect();
                blocks.sort_unstable();
                blocks.dedup();
                let held: Vec<(usize, usize)> = self.held[g].iter().map(|&(j, a)| (j, route::graph(&self.bdd, a).len())).collect();
                // The functions of routes left once the environment is read, and the size
                // of the answer with each residual record projected alone.
                let (mut seen, mut stack, mut cross) = (HashSet::new(), vec![self.value[g]], 0);
                while let Some(f) = stack.pop() {
                    if let Some((x, lo, hi)) = self.bdd.decision(f) {
                        if seen.insert(f) {
                            if x < ROUTE { stack.extend([lo, hi]) } else { cross += 1 }
                        }
                    }
                }
                let mut alone = Vec::new();
                for &b in &blocks {
                    if b > 0 && b < self.base {
                        let cube = self.cube(b, 0..self.x.len());
                        let f = self.bdd.exists(self.value[g], cube);
                        alone.push((b, route::graph(&self.bdd, f).len()));
                    }
                }
                eprintln!("trace big router={} nodes={n} env={} cross={cross} blocks={blocks:?} without={alone:?} bits={held:?}", self.goals[g].0, sup.iter().filter(|&&x| x < ROUTE).count());
            }
        }
        if std::env::var("HYBRID_TIGHT").is_ok() {
            // Experiment: the answers simplified against the stable records of each cut
            // router per environment, which the solved equations give.
            let eqs = self.join(q)[1..].to_vec();
            let mut sol = eqs.iter().chain(&self.reached.clone()).fold(self.care, |f, &g| self.bdd.and(f, g));
            sol = self.bdd.and(sol, h);
            let n = self.read.len() as u32;
            let width = self.x.len();
            let mut tight = Vec::new();
            for b in 1..=n {
                let mut c = sol;
                for o in (1..=n).filter(|&o| o != b) {
                    let cube = self.cube(o, 0..width);
                    c = self.bdd.exists(c, cube);
                }
                let cube = self.cube(b, 0..width);
                let mut multi = FALSE;
                for x in self.bdd.support(c).into_iter().filter(|&x| x >= ROUTE) {
                    let (hi, lo) = (self.bdd.restrict(c, x, true), self.bdd.restrict(c, x, false));
                    let (hi, lo) = (self.bdd.exists(hi, cube), self.bdd.exists(lo, cube));
                    let both = self.bdd.and(hi, lo);
                    multi = self.bdd.or(multi, both);
                }
                let some = self.bdd.exists(c, cube);
                eprintln!("trace tight block={b} nodes={} envs={:e} several={:e}", route::graph(&self.bdd, c).len(), self.bdd.density(some), self.bdd.density(multi));
                tight.push(c);
            }
            eprintln!("trace tight solutions={} admitted={:e}", route::graph(&self.bdd, sol).len(), self.bdd.density(h));
            // Distinct stable record tuples, over every record bit, the bits read, and the
            // key bits: the environment projected away, counted over the record variables.
            let envs = self.bdd.cube(&(0..self.net.env).map(|v| (v, true)).collect::<Vec<_>>());
            let tuples = self.bdd.exists(sol, envs);
            let mut key = vec![false; width];
            key[0] = true;
            for &i in &self.key {
                key[i] = true;
            }
            let read: Vec<Vec<bool>> = (0..n as usize).map(|b| (0..width).map(|i| key[i] || self.bits[self.read[b]][i]).collect()).collect();
            let count = |bdd: &mut Bdd, f: Node, keep: &dyn Fn(u32, usize) -> bool| {
                let drop: Vec<(u32, bool)> = (1..=n).flat_map(|b| (0..width).filter(move |&i| !keep(b, i)).map(move |i| (ROUTE + BLOCKS * i as u32 + b, true))).collect();
                let kept = n as usize * width - drop.len();
                let c = bdd.cube(&drop);
                let g = bdd.exists(f, c);
                bdd.density(g) * (kept as f64).exp2()
            };
            let all = count(&mut self.bdd, tuples, &|_, _| true);
            let rd = count(&mut self.bdd, tuples, &|b, i| read[b as usize - 1][i]);
            let ky = count(&mut self.bdd, tuples, &|_, i| key[i]);
            eprintln!("trace tight tuples all={all} read={rd} key={ky} blocks={n} width={width}");
            if std::env::var("HYBRID_TIGHT").as_deref() == Ok("key") {
                // Variant: per cut router, only the keys it holds in some stable state, the
                // environment and the other bits projected away (an environment-independent
                // candidate set).
                let nonkey: Vec<usize> = (1..width).filter(|i| !key[*i]).collect();
                for (b, c) in tight.iter_mut().enumerate() {
                    let drop = self.cube(b as u32 + 1, nonkey.iter().copied());
                    let e = self.bdd.exists(*c, envs);
                    *c = self.bdd.exists(e, drop);
                }
            }
            self.reached = tight;
            self.cares.clear();
            let (mut before, mut after, mut free) = (0, 0, 0);
            for g in 0..self.goals.len() {
                let care = self.care_of(&[self.value[g]]);
                let f = self.bdd.simplify(self.value[g], care);
                before += route::graph(&self.bdd, self.value[g]).len();
                after += route::graph(&self.bdd, f).len();
                free += self.bdd.support(f).iter().all(|&x| x < ROUTE || (x - ROUTE) % BLOCKS >= self.base) as usize;
                if before > 0 && route::graph(&self.bdd, self.value[g]).len() > 10000 {
                    eprintln!("trace tight router={} nodes={} to {}", self.goals[g].0, route::graph(&self.bdd, self.value[g]).len(), route::graph(&self.bdd, f).len());
                }
            }
            eprintln!("trace tight answers={before} to {after}, {free} of {} without residual records", self.goals.len());
            // The cost of answering from scratch when the stable records are known up front.
            self.index.clear();
            self.goals.clear();
            self.value.clear();
            self.keys.clear();
            self.readers.clear();
            self.dirty = Default::default();
            self.queued.clear();
            self.closed.clear();
            self.renamed.clear();
            self.pulled.clear();
            self.widened.clear();
            self.wins.clear();
            self.upto.clear();
            self.held.clear();
            self.open.clear();
            self.leaked.clear();
            self.bits = vec![vec![false; self.x.len()]; self.net.routers];
            let (t, made) = (Instant::now(), self.bdd.size());
            let mut any = self.join(q);
            loop {
                let read = self.bits.clone();
                let quiet = self.settle() == 0 && read == self.bits && self.dirty.is_empty();
                let again = self.join(q);
                if quiet && again == any && read == self.bits && self.dirty.is_empty() {
                    break;
                }
                any = again;
            }
            let sizes: usize = self.value.iter().map(|&f| route::graph(&self.bdd, f).len()).sum();
            eprintln!("trace tight again ms={} made={} answers={sizes} goals={}", t.elapsed().as_millis(), self.bdd.size() - made, self.goals.len());
            self.projected.clear();
            let second = self.project(any);
            eprintln!("trace tight same={} ms={}", second == r, t.elapsed().as_millis());
        }
        if q.no { self.bdd.diff(h, r) } else { r }
    }

    /// Fills the statistics of asked keys and answer sizes over all goals.
    pub fn sizes(&mut self) {
        let all = (self.key.len() as f64).exp2();
        (self.stats.asked, self.stats.asked_sum, self.stats.answer, self.stats.answer_sum) = (0.0, 0.0, 0, 0);
        for g in 0..self.goals.len() {
            let k = self.bdd.density(self.keys[g]) * all;
            let n = route::graph(&self.bdd, self.value[g]).len();
            self.stats.asked = self.stats.asked.max(k);
            self.stats.asked_sum += k;
            self.stats.answer = self.stats.answer.max(n);
            self.stats.answer_sum += n;
        }
    }
}

impl Ask<'_> {
    /// The admitted environments with a stable state satisfying `q`, by joint weakest
    /// precondition: the query as one predicate over route blocks, one per router it reads,
    /// and the selection equation of every cut router; routers are replaced by their
    /// selection functions, sinks first, until only environment and residual blocks remain.
    pub fn joint(&mut self, q: &Query) -> Node {
        let n = self.net.routers;
        let mut at: Vec<Option<u32>> = vec![None; n];
        let mut b = 0;
        for v in 0..n {
            if self.guess[v].is_some() {
                b += 1;
                at[v] = Some(b);
            }
        }
        let mut free: Vec<u32> = (self.base..BLOCKS - 2).rev().collect();
        fn place(at: &mut [Option<u32>], free: &mut Vec<u32>, v: usize) -> u32 {
            *at[v].get_or_insert_with(|| free.pop().expect("a free route block"))
        }
        let s = &self.net.schema;
        let mut p = FALSE;
        for term in &q.dnf {
            let mut all = TRUE;
            for a in term {
                let x = route::vars(&mut self.bdd, s, place(&mut at, &mut free, a.router));
                let h = route::holds(&mut Bdds(&mut self.bdd), s, &x, &a.tests);
                let h = if a.holds { h } else { self.bdd.not(h) };
                all = self.bdd.and(all, h);
            }
            p = self.bdd.or(p, all);
        }
        let sel = |me: &mut Self, at: &mut [Option<u32>], free: &mut Vec<u32>, v: usize| {
            let mut offers: Vec<Vec<Node>> = me.net.born[v].iter().map(|&o| me.born[o].clone()).collect();
            for &k in &me.net.into[v] {
                let e = &me.net.edges[k];
                let x = route::vars(&mut me.bdd, &me.net.schema, place(at, free, e.src));
                offers.push(route::transfer(&mut Bdds(&mut me.bdd), &me.net.schema, &x, &e.cases));
            }
            route::select(&mut Bdds(&mut me.bdd), &me.net.schema, &offers)
        };
        let cuts: Vec<usize> = (0..n).filter(|&v| self.guess[v].is_some()).collect();
        for &c in &cuts {
            let r = sel(self, &mut at, &mut free, c);
            let g = self.guess[c].clone().unwrap();
            let e = route::eq(&mut Bdds(&mut self.bdd), &g, &r);
            p = self.bdd.and(p, e);
        }
        let mut adj = vec![Vec::new(); n];
        self.net.edges.iter().for_each(|e| adj[e.src].push(e.dst));
        let alive: Vec<bool> = self.guess.iter().map(|g| g.is_none()).collect();
        for v in rec::sccs(&adj, &alive).into_iter().flatten() {
            let Some(block) = at[v] else { continue };
            let r = sel(self, &mut at, &mut free, v);
            p = self.subst(p, block, &r);
            at[v] = None;
            free.push(block);
            self.stats.goals += 1;
            self.stats.live = self.stats.live.max(at.iter().filter(|a| a.is_some()).count());
            self.stats.pred = self.stats.pred.max(route::graph(&self.bdd, p).len());
        }
        let was = self.enter(2);
        for &c in &cuts {
            let gs = self.cube(at[c].unwrap(), 0..s.width as usize);
            p = self.bdd.exists(p, gs);
        }
        let r = self.bdd.and(p, self.admit);
        self.enter(was);
        self.stats.cut = cuts.len();
        self.stats.peak = self.bdd.peak;
        if q.no { self.bdd.diff(self.admit, r) } else { r }
    }

    /// The query over the current answers, joined with the selection equation of every
    /// residual record read.
    fn join(&mut self, q: &Query) -> Vec<Node> {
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
        // Every residual record must be its router's selected route, whether or not the
        // query reads it: an environment in which some part of the network has no stable
        // state has no stable state at all.
        let mut factors = vec![any];
        for c in self.read.clone() {
            if let Some(&f) = self.agree.get(&c) {
                factors.push(f);
                continue;
            }
            let g = self.guess[c].clone().unwrap();
            let mut a = Bdds(&mut self.bdd);
            let eq = route::eq(&mut a, &self.x, &g);
            let mut none = g.iter().fold(TRUE, |acc, &b| {
                let nb = a.not(b);
                a.and(acc, nb)
            });
            let (held, route) = if self.opts.pin || self.opts.bits {
                // Asking is a homomorphism, so equality with the record is asked bit by
                // bit for the bits outside the key, and once for the key.
                let x = self.x.clone();
                let mut same = TRUE;
                for &i in &self.key {
                    let e = Bdds(&mut self.bdd).xnor(x[i], g[i]);
                    same = self.bdd.and(same, e);
                }
                let mut held = self.selects(c, same);
                // A bit of the record that no goal reads is free, so it needs no equation.
                let rest: Vec<usize> = (1..x.len()).filter(|i| !self.key.contains(i) && self.bits[c][*i]).collect();
                for i in rest {
                    let bit = self.selects(c, x[i]);
                    let e = Bdds(&mut self.bdd).xnor(bit, g[i]);
                    held = self.bdd.and(held, e);
                }
                held = self.bdd.and(held, g[0]);
                none = self.bdd.not(g[0]);
                (held, self.selects(c, x[0]))
            } else {
                (self.body(c, eq), self.body(c, self.x[0]))
            };
            let empty = self.bdd.diff(none, route);
            let agree = self.bdd.or(held, empty);
            self.agree.insert(c, agree);
            factors.push(agree);
        }
        factors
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
