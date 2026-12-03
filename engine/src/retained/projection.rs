//! Projection of the retained equations with a shared symbolic witness certificate.

use std::ops::AddAssign;

use super::{Goals, Witness};
use crate::bdd::{Bdd, FALSE, Node, TRUE};
use crate::expr::{Def, Expr};
use crate::spec::{Lit, Query};

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Method {
    Retained,
    Cubes,
    Lazy,
}

#[derive(Clone, Copy, Debug, Default)]
pub struct Counters {
    expanded: usize,
    initial: usize,
    regional: usize,
    branched: usize,
    frames: usize,
    certified: usize,
    peak: usize,
    models: usize,
    cubes: usize,
    literals: usize,
    generalize: std::time::Duration,
}

impl AddAssign for Counters {
    fn add_assign(&mut self, r: Self) {
        self.expanded += r.expanded;
        self.initial += r.initial;
        self.regional += r.regional;
        self.branched += r.branched;
        self.frames += r.frames;
        self.certified += r.certified;
        self.peak = self.peak.max(r.peak);
        self.models += r.models;
        self.cubes += r.cubes;
        self.literals += r.literals;
        self.generalize += r.generalize;
    }
}

impl Counters {
    pub fn report(&self, query: &str) {
        self.log("projection_stats", query);
    }

    fn log(&self, tag: &str, query: &str) {
        eprintln!(
            "{tag} query={query} selections_expanded={} selections_determined={} determined_initial={} determined_regional={} selections_branched={} frames={} regions_certified={} peak_bdd_nodes={} models={} cubes={} cube_literals={} generalize_ms={:.3}",
            self.expanded,
            self.initial + self.regional,
            self.initial,
            self.regional,
            self.branched,
            self.frames,
            self.certified,
            self.peak,
            self.models,
            self.cubes,
            self.literals,
            self.generalize.as_secs_f64() * 1000.0
        );
    }
}

/// A singleton input represents equality. Other equations use the signed AND gates of the store.
struct Circuit {
    query: Expr,
    inputs: Vec<Vec<Expr>>,
    active: Vec<usize>,
    gates: Vec<usize>,
    choices: Vec<usize>,
    ranks: Vec<(Expr, Expr)>,
}

fn value(bdd: &mut Bdd, values: &[Node], e: Expr) -> Node {
    match e {
        Expr::Env(f) => f,
        Expr::Wire(x) => {
            let f = values[x.unsigned_abs() as usize];
            if x > 0 { f } else { bdd.not(f) }
        }
    }
}

impl Circuit {
    fn new(g: &mut Goals<'_>, query: Expr) -> Self {
        let mut ranks = Vec::new();
        let mut todo = vec![query];
        for rank in g.memo.iter().flatten() {
            let rhs = g.store.resolve(&mut g.bdd, rank.selection.expect("every rank must be defined"));
            ranks.push((Expr::Wire(rank.slot), rhs));
            todo.push(rhs);
        }
        let n = g.store.defs.len() + 1;
        let mut inputs = vec![Vec::new(); n];
        let mut seen = vec![false; n];
        while let Some(e) = todo.pop() {
            let Expr::Wire(x) = e else { continue };
            let i = x.unsigned_abs() as usize;
            if std::mem::replace(&mut seen[i], true) {
                continue;
            }
            let args: &[Expr] = match &g.store.defs[i - 1] {
                Def::Selection(rhs) => rhs.as_slice(),
                Def::And(args) => args,
            };
            inputs[i] = args.iter().map(|&a| g.store.resolve(&mut g.bdd, a)).collect();
            todo.extend_from_slice(&inputs[i]);
        }
        let active: Vec<_> = (1..n).filter(|&i| seen[i]).collect();
        let gates = active.iter().copied().filter(|&i| matches!(g.store.defs[i - 1], Def::And(_))).collect();
        let mut choices = Vec::new();
        // Memo order is router, then candidate rank. An inlined rank is its RHS.
        for (lhs, rhs) in &mut ranks {
            let Expr::Wire(x) = *lhs else { unreachable!() };
            if seen[x as usize] {
                choices.push(x as usize);
            } else {
                *lhs = match g.store.resolve(&mut g.bdd, *lhs) {
                    Expr::Wire(_) => *rhs,
                    env => env,
                };
            }
        }
        Self { query, inputs, active, gates, choices, ranks }
    }

    /// Recomputes gates from selection functions, then checks each rank on the same state.
    fn certificate(&self, bdd: &mut Bdd, region: Node, values: &mut [Node]) -> Node {
        // Cutting selection references leaves gates in their construction order.
        for &i in &self.gates {
            values[i] = self.inputs[i].iter().fold(TRUE, |acc, &a| {
                let f = value(bdd, values, a);
                bdd.and(acc, f)
            });
        }
        let q = value(bdd, values, self.query);
        let mut valid = bdd.and(region, q);
        for &(lhs, rhs) in &self.ranks {
            if lhs == rhs {
                continue;
            }
            let a = value(bdd, values, lhs);
            let b = value(bdd, values, rhs);
            let mismatch = bdd.xor(a, b);
            valid = bdd.diff(valid, mismatch);
        }
        valid
    }
}

/// A cube containing the model and disjoint from all admitted counterexamples.
fn generalize(bdd: &mut Bdd, mut bad: Node, model: &[bool]) -> Vec<Lit> {
    let root = bad;
    let mut lits = Vec::new();
    while let Some((bit, lo, hi)) = bdd.decision(bad) {
        let up = model[bit as usize + 1];
        lits.push((bit, up));
        bad = if up { hi } else { lo };
    }
    assert_eq!(bad, FALSE, "the model must belong to its selection certificate");
    for i in (0..lits.len()).rev() {
        let lit = lits.remove(i);
        let cube = bdd.cube(&lits);
        if bdd.and(root, cube) != FALSE {
            lits.insert(i, lit);
        }
    }
    lits
}

impl Goals<'_> {
    fn cubes(
        &mut self,
        c: &Circuit,
        q: &Query,
        first: bool,
        stats: &mut Counters,
    ) -> (Node, Option<Witness>) {
        let mut cnf = self.build(c.query);
        let mut covered = FALSE;
        while let Some(model) = cnf.solve(&self.store, &q.name, "cubes", &mut self.time) {
            stats.models += 1;
            let witness = self.decode(&model, |x| cnf.value(x, &model));
            assert!(
                self.bdd.eval(self.live, |l| model[l as usize + 1])
                    && self.spec.stable(&witness.0, &witness.1)
                    && q.holds(&witness.1, self.spec.top),
                "projection witness fails the concrete check"
            );
            let start = std::time::Instant::now();
            let mut values = vec![FALSE; c.inputs.len()];
            for &i in &c.choices {
                values[i] = Node::from(cnf.value(i as i32, &model));
            }
            let valid = c.certificate(&mut self.bdd, self.live, &mut values);
            let bad = self.bdd.diff(self.live, valid);
            let lits = generalize(&mut self.bdd, bad, &model);
            let cube = self.bdd.cube(&lits);
            let admitted = self.bdd.and(cube, self.live);
            covered = self.bdd.or(covered, admitted);
            cnf.block(&lits);
            stats.cubes += 1;
            stats.certified += 1;
            stats.literals += lits.len();
            stats.generalize += start.elapsed();
            if !first && stats.cubes.is_power_of_two() {
                stats.peak = self.bdd.peak;
                stats.log("projection_progress", &q.name);
            }
            if first && !q.no {
                return (admitted, Some(witness));
            }
        }
        (if q.no { self.bdd.diff(self.live, covered) } else { covered }, None)
    }
}

#[derive(Clone, Copy, Default)]
struct Facts {
    region: [Node; 2],
    total: bool,
}

/// A deferred false child restores its parent's facts before installing its own decision.
struct Sibling {
    choice: usize,
    open: Node,
    outside: Node,
    mark: usize,
}

struct Frame<'a> {
    c: &'a Circuit,
    bdd: &'a mut Bdd,
    live: Node,
    facts: Vec<Facts>,
    trail: Vec<(usize, Facts)>,
    watch: Vec<Vec<usize>>,
    queue: std::collections::VecDeque<usize>,
    queued: Vec<bool>,
}

impl<'a> Frame<'a> {
    fn new(c: &'a Circuit, bdd: &'a mut Bdd, live: Node) -> Self {
        let n = c.inputs.len();
        let mut watch = vec![Vec::new(); n];
        let mut queued = vec![false; n];
        for &i in &c.active {
            queued[i] = true;
            watch[i].push(i);
            for &arg in &c.inputs[i] {
                if let Expr::Wire(x) = arg {
                    watch[x.unsigned_abs() as usize].push(i);
                }
            }
        }
        let mut f = Self {
            c,
            bdd,
            live,
            facts: vec![Facts::default(); n],
            trail: Vec::new(),
            watch,
            queue: c.active.iter().copied().collect(),
            queued,
        };
        f.force(c.query, true, live);
        f
    }

    fn bounds(&mut self, e: Expr) -> [Node; 2] {
        match e {
            Expr::Env(f) => [self.bdd.not(f), f],
            Expr::Wire(x) => {
                let fact = self.facts[x.unsigned_abs() as usize];
                let [lo, hi] = fact.region;
                // On this frame a total selection is the environment function hi.
                let lo = if fact.total { self.bdd.not(hi) } else { lo };
                if x > 0 { [lo, hi] } else { [hi, lo] }
            }
        }
    }

    fn force(&mut self, e: Expr, up: bool, region: Node) {
        let w = self.bdd.and(self.live, region);
        if w == FALSE {
            return;
        }
        let x = match e {
            Expr::Wire(x) => x,
            Expr::Env(f) => {
                let bad = if up { self.bdd.diff(w, f) } else { self.bdd.and(w, f) };
                self.live = self.bdd.diff(self.live, bad);
                return;
            }
        };
        let i = x.unsigned_abs() as usize;
        let v = usize::from(up == (x > 0));
        let old = self.facts[i];
        let conflict = self.bdd.and(w, old.region[1 - v]);
        self.live = self.bdd.diff(self.live, conflict);
        let joined = self.bdd.or(old.region[v], w);
        if joined != old.region[v] {
            self.trail.push((i, old));
            self.facts[i].region[v] = joined;
            for &eq in &self.watch[i] {
                if !std::mem::replace(&mut self.queued[eq], true) {
                    self.queue.push_back(eq);
                }
            }
        }
    }

    /// Prefix and suffix intersections give each input the truth of all its siblings.
    fn propagate(&mut self) {
        while let Some(i) = self.queue.pop_front() {
            self.queued[i] = false;
            if self.live == FALSE {
                break;
            }
            let out = Expr::Wire(i as i32);
            let [no, yes] = self.bounds(out);
            let c = self.c;
            let args = &c.inputs[i];
            let mut prefix = Vec::with_capacity(args.len());
            let (mut all, mut any_false) = (TRUE, FALSE);
            for &a in args {
                let [f, t] = self.bounds(a);
                prefix.push((all, t));
                all = self.bdd.and(all, t);
                any_false = self.bdd.or(any_false, f);
            }
            self.force(out, true, all);
            self.force(out, false, any_false);
            let mut suffix = TRUE;
            for (&a, (before, t)) in args.iter().zip(prefix).rev() {
                self.force(a, true, yes);
                let others = self.bdd.and(before, suffix);
                let last = self.bdd.and(no, others);
                self.force(a, false, last);
                suffix = self.bdd.and(suffix, t);
            }
        }
    }

    fn substitute(&mut self, i: usize) {
        self.trail.push((i, self.facts[i]));
        self.facts[i].total = true;
    }

    fn choose(&mut self, stats: &mut Counters) -> Option<(usize, Node)> {
        let mut first = None;
        let c = self.c;
        for &i in &c.choices {
            if self.facts[i].total {
                continue;
            }
            let [f, t] = self.facts[i].region;
            let known = self.bdd.or(f, t);
            let open = self.bdd.diff(self.live, known);
            if open == FALSE {
                self.substitute(i);
                stats.regional += 1;
            } else if first.is_none() {
                first = Some((i, open));
            }
        }
        first
    }

    fn restore(&mut self, mark: usize) {
        for i in self.queue.drain(..) {
            self.queued[i] = false;
        }
        for (i, old) in self.trail.drain(mark..).rev() {
            self.facts[i] = old;
        }
    }

    fn absent(&mut self, domain: Node, covered: Node, pending: Node) -> Node {
        let front = self.bdd.or(self.live, pending);
        let possible = self.bdd.or(front, covered);
        self.bdd.diff(domain, possible)
    }

    /// Returns the projected region and, for a positive decision, its wire functions.
    fn search(
        mut self,
        domain: Node,
        q: &Query,
        first: bool,
        stats: &mut Counters,
    ) -> (Node, Option<Vec<Node>>) {
        let no = q.no;
        let (mut covered, mut pending) = (FALSE, FALSE);
        let mut stack = Vec::new();
        loop {
            stats.frames += 1;
            if !first && stats.frames.is_power_of_two() {
                stats.peak = self.bdd.peak;
                stats.log("projection_progress", &q.name);
            }
            self.propagate();
            if first && no {
                let absent = self.absent(domain, covered, pending);
                if absent != FALSE {
                    return (absent, None);
                }
            }
            if self.live != FALSE {
                if let Some((i, open)) = self.choose(stats) {
                    stats.branched += 1;
                    stack.push(Sibling { choice: i, open, outside: pending, mark: self.trail.len() });
                    pending = self.bdd.or(pending, open);
                    self.force(Expr::Wire(i as i32), true, open);
                    self.substitute(i);
                    continue;
                }
                let mut values: Vec<_> = self.facts.iter().map(|f| f.region[1]).collect();
                let proven = self.c.certificate(self.bdd, self.live, &mut values);
                if proven != FALSE {
                    stats.certified += 1;
                    if first && !no {
                        return (proven, Some(values));
                    }
                    covered = self.bdd.or(covered, proven);
                }
            }
            // A failed leaf can prove absence only outside every deferred sibling.
            self.live = FALSE;
            if first && no {
                let absent = self.absent(domain, covered, pending);
                if absent != FALSE {
                    return (absent, None);
                }
            }
            loop {
                let Some(s) = stack.pop() else {
                    return (if no { self.bdd.diff(domain, covered) } else { covered }, None);
                };
                pending = s.outside;
                self.restore(s.mark);
                self.live = self.bdd.diff(s.open, covered);
                if self.live != FALSE {
                    self.force(Expr::Wire(s.choice as i32), false, self.live);
                    self.substitute(s.choice);
                    break;
                }
            }
        }
    }
}

impl Goals<'_> {
    /// Searches or generalizes SAT models on the same complete system of equations.
    ///
    /// # Panics
    ///
    /// Complete-model blocking uses [`Goals::whole`]. Passing [`Method::Retained`]
    /// for a nonempty domain panics.
    pub fn project(&mut self, q: &Query, method: Method, first: bool) -> (Node, Option<Witness>, Counters) {
        if self.live == FALSE {
            return (FALSE, None, Counters { peak: self.bdd.peak, ..Counters::default() });
        }
        let old_peak = self.bdd.peak;
        self.bdd.peak = self.bdd.size();
        let before = (self.store.reserved, self.store.determined);
        let query = self.query(q);
        let c = Circuit::new(self, query);
        let mut stats = Counters {
            expanded: self.store.reserved - before.0,
            initial: self.store.determined - before.1,
            ..Counters::default()
        };
        let (answer, mut witness) = match method {
            Method::Cubes => self.cubes(&c, q, first, &mut stats),
            Method::Lazy => {
                let domain = self.live;
                let (answer, functions) =
                    Frame::new(&c, &mut self.bdd, domain).search(domain, q, first, &mut stats);
                let witness = functions.map(|fs| {
                    let env = self.environment(answer).expect("a certificate must contain an environment");
                    let mut levels = vec![false; env.len() + 1];
                    for (&l, &b) in self.spec.order.iter().zip(&env) {
                        levels[l as usize + 1] = b;
                    }
                    let truth: Vec<_> =
                        fs.iter().map(|&f| self.bdd.eval(f, |l| levels[l as usize + 1])).collect();
                    self.decode(&levels, |x| truth[x.unsigned_abs() as usize] == (x > 0))
                });
                (answer, witness)
            }
            Method::Retained => unreachable!("complete-model blocking uses whole"),
        };
        if first && q.no {
            witness = self.environment(answer).map(|env| (env, Vec::new()));
        }
        stats.peak = self.bdd.peak;
        self.bdd.peak = old_peak.max(stats.peak);
        (answer, witness, stats)
    }
}
