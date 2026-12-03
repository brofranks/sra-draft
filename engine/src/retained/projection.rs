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
        eprintln!("projection_stats query={query} selections_expanded={} selections_determined={} determined_initial={} determined_regional={} selections_branched={} frames={} regions_certified={} peak_bdd_nodes={} models={} cubes={} cube_literals={} generalize_ms={:.3}",
            self.expanded, self.initial + self.regional, self.initial, self.regional, self.branched,
            self.frames, self.certified, self.peak, self.models, self.cubes, self.literals,
            self.generalize.as_secs_f64() * 1000.0);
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
            if std::mem::replace(&mut seen[i], true) { continue; }
            let args: &[Expr] = match &g.store.defs[i - 1] {
                Def::Selection(rhs) => rhs.as_slice(),
                Def::And(args) => args,
            };
            inputs[i] = args.iter().map(|&a| g.store.resolve(&mut g.bdd, a)).collect();
            todo.extend_from_slice(&inputs[i]);
        }
        let active: Vec<_> = (1..n).filter(|&i| seen[i]).collect();
        let gates = active.iter().copied().filter(|&i| matches!(g.store.defs[i-1], Def::And(_))).collect();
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
            if lhs == rhs { continue; }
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
        if bdd.and(root, cube) != FALSE { lits.insert(i, lit); }
    }
    lits
}

impl Goals<'_> {
    fn cubes(&mut self, c: &Circuit, q: &Query, first: bool, stats: &mut Counters) -> (Node, Option<Witness>) {
        let mut cnf = self.build(c.query);
        let mut covered = FALSE;
        while let Some(model) = cnf.solve(&self.store, &q.name, "cubes", &mut self.time) {
            stats.models += 1;
            let witness = self.decode(&model, |x| cnf.value(x, &model));
            assert!(self.bdd.eval(self.live, |l| model[l as usize + 1])
                && self.spec.stable(&witness.0, &witness.1) && q.holds(&witness.1, self.spec.top),
                "projection witness fails the concrete check");
            let start = std::time::Instant::now();
            let mut values = vec![FALSE; c.inputs.len()];
            for &i in &c.choices { values[i] = Node::from(cnf.value(i as i32, &model)); }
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
            if first && !q.no { return (admitted, Some(witness)); }
        }
        (if q.no { self.bdd.diff(self.live, covered) } else { covered }, None)
    }
}
