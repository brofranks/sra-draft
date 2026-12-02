//! The BDD kernel against truth tables, and the environment sets of backward questions against
//! brute force over every environment and every state.

use hybrid_search::bdd::{Bdd, FALSE, Node, TRUE};
use hybrid_search::goal::Goals;
use hybrid_search::scenario::{self, Gr, Query as Explicit, Rng};
use hybrid_search::spec::{Atom, Case, Edge, Query, Spec, Term};

/// A random formula over `n` variables, as a BDD and as a truth table.
fn formula(bdd: &mut Bdd, n: u32, depth: u32, rng: &mut Rng) -> (Node, Vec<bool>) {
    let rows = 1usize << n;
    if depth == 0 || rng.below(4) == 0 {
        let (v, b) = (rng.below(n as usize) as u32, rng.below(2) == 1);
        return (bdd.lit(v, b), (0..rows).map(|a| (a >> v & 1 == 1) == b).collect());
    }
    let (f, tf) = formula(bdd, n, depth - 1, rng);
    let (g, tg) = formula(bdd, n, depth - 1, rng);
    match rng.below(4) {
        0 => (bdd.and(f, g), tf.iter().zip(&tg).map(|(a, b)| a & b).collect()),
        1 => (bdd.or(f, g), tf.iter().zip(&tg).map(|(a, b)| a | b).collect()),
        2 => (bdd.diff(f, g), tf.iter().zip(&tg).map(|(a, b)| a & !b).collect()),
        _ => (bdd.not(f), tf.iter().map(|a| !a).collect()),
    }
}

fn table(bdd: &Bdd, f: Node, n: u32) -> Vec<bool> {
    (0..1usize << n).map(|a| bdd.eval(f, |v| a >> v & 1 == 1)).collect()
}

#[test]
fn bdd_matches_truth_tables() {
    let n = 7;
    let mut rng = Rng(7);
    let mut bdd = Bdd::default();
    for _ in 0..300 {
        let (f, tf) = formula(&mut bdd, n, 6, &mut rng);
        assert_eq!(table(&bdd, f, n), tf);
        assert_eq!(f == FALSE, tf.iter().all(|&b| !b));
        assert_eq!(f == TRUE, tf.iter().all(|&b| b));
        assert!((bdd.density(f) - tf.iter().filter(|&&b| b).count() as f64 / tf.len() as f64).abs() < 1e-12);
        if let Some(w) = bdd.witness(f) {
            assert!(bdd.eval(f, |v| w.iter().any(|&(u, b)| u == v && b)));
        }
        let vars: Vec<u32> = (0..n).filter(|_| rng.below(2) == 1).collect();
        let cube = bdd.cube(&vars.iter().map(|&v| (v, true)).collect::<Vec<_>>());
        let ex = bdd.exists(f, cube);
        let mask: usize = vars.iter().map(|&v| 1 << v).sum();
        let want: Vec<bool> = (0..1usize << n).map(|a| (0..1usize << n).any(|b| b & !mask == a & !mask && tf[b])).collect();
        assert_eq!(table(&bdd, ex, n), want);
        let (v, val) = (rng.below(n as usize) as u32, rng.below(2) == 1);
        let r = bdd.restrict(f, v, val);
        let want: Vec<bool> = (0..1usize << n).map(|a| tf[if val { a | 1 << v } else { a & !(1 << v) }]).collect();
        assert_eq!(table(&bdd, r, n), want);
    }
    // Compaction keeps exactly the functions it is given, under their new nodes.
    let kept: Vec<(Node, Vec<bool>)> = (0..20).map(|_| formula(&mut bdd, n, 6, &mut rng)).collect();
    let map = bdd.compact(&kept.iter().map(|k| k.0).collect::<Vec<_>>());
    assert!(bdd.size() <= kept.len() * 200 + 2);
    for (f, tf) in &kept {
        assert_eq!(table(&bdd, map[*f as usize], n), *tf);
    }
    for k in 0..4 {
        let vars = [0, 2, 3, 5, 6];
        let f = bdd.at_most_false(&vars, k);
        let want: Vec<bool> = (0..1usize << n).map(|a| vars.iter().filter(|&&v| a >> v & 1 == 0).count() <= k).collect();
        assert_eq!(table(&bdd, f, n), want);
    }
}

/// Every state of `spec`: a rank and attribute bits per router, attributes clear at `top`.
fn states(spec: &Spec) -> Vec<Vec<(usize, Vec<bool>)>> {
    let a = spec.attrs as usize;
    let one: Vec<(usize, Vec<bool>)> = (0..spec.top)
        .flat_map(|x| (0..1usize << a).map(move |m| (x, (0..a).map(|j| m >> j & 1 == 1).collect())))
        .chain([(spec.top, vec![false; a])])
        .collect();
    let mut all = vec![Vec::new()];
    for _ in 0..spec.origin.len() {
        all = all.iter().flat_map(|s: &Vec<_>| one.iter().map(move |o| [s.clone(), vec![o.clone()]].concat())).collect();
    }
    all
}

/// Whether `q` holds in `env` by brute force over `all` states: some stable state satisfies
/// its formula, or with `no`, none does.
fn wanted(spec: &Spec, q: &Query, env: &[bool], all: &[Vec<(usize, Vec<bool>)>]) -> bool {
    q.no != all.iter().any(|s| spec.stable(env, s) && q.holds(s, spec.top))
}

/// A random query over `spec`: one or two terms of one to three signed atoms, of either kind,
/// and now and then the empty term, which every state satisfies.
fn joint(rng: &mut Rng, spec: &Spec) -> Query {
    let no = rng.below(2) == 1;
    if rng.below(6) == 0 {
        return Query { name: "j".into(), no, terms: vec![Vec::new()] };
    }
    let terms = (0..1 + rng.below(2))
        .map(|_| {
            (0..1 + rng.below(3))
                .map(|_| {
                    let v = rng.below(spec.origin.len());
                    let bad: Vec<usize> = (0..=spec.top).filter(|_| rng.below(2) == 1).collect();
                    let attr = if spec.attrs > 0 && rng.below(3) == 0 { vec![(rng.below(spec.attrs as usize) as u32, rng.below(2) == 1)] } else { Vec::new() };
                    (Atom { v, bad, attr }, rng.below(3) != 0)
                })
                .collect()
        })
        .collect();
    Query { name: "j".into(), no, terms }
}

/// Checks the environments where backward questions find `q`, in both modes, against brute
/// force; returns whether the query is satisfiable.
fn agree(spec: &Spec, q: &Query, budget: Option<u32>) -> bool {
    let all = states(spec);
    let want: Vec<bool> = (0..1u64 << spec.bits)
        .map(|m| {
            let env: Vec<bool> = (0..spec.bits).map(|i| m >> i & 1 == 1).collect();
            let admitted = spec.admits(&env) && budget.is_none_or(|k| spec.fail.iter().filter(|&&i| !env[i as usize]).count() <= k as usize);
            admitted && wanted(spec, q, &env, &all)
        })
        .collect();
    for first in [false, true] {
        let mut goals = Goals::new(spec, budget);
        let found = goals.answer(q, None, first);
        let got: Vec<bool> = (0..1u64 << spec.bits).map(|m| holds(spec, &goals.eng.bdd, found, spec.top, &(0..spec.bits).map(|i| m >> i & 1 == 1).collect::<Vec<_>>(), &[])).collect();
        if first {
            assert_eq!(got.contains(&true), want.contains(&true), "first-leaf mode decided wrongly");
            assert!(got.iter().zip(&want).all(|(g, w)| !g || *w), "a witness environment that is none");
        } else {
            assert_eq!(got, want);
        }
    }
    want.contains(&true)
}

fn lift(spec: &scenario::Spec, query: &Explicit) -> (Spec, Query) {
    let (vars, rows) = &query.rels[0];
    let q = Query::one(String::new(), Atom { v: vars[0], bad: rows.iter().map(|r| r[0]).collect(), attr: Vec::new() });
    (Spec::from_scenario(spec), q)
}

#[test]
fn explicit_families() {
    let (mut sat, mut gr) = (0, 0);
    for seed in 1..8 {
        let mut rng = Rng(seed);
        let links = scenario::random_graph(4, 2, &mut rng);
        let spec = scenario::hop_count(4, &links, links.len().min(5), 4);
        for budget in 0..3 {
            let q = Explicit { rels: vec![(vec![3], vec![vec![4]])], budget: Some(budget) };
            let (s, q) = lift(&spec, &q);
            sat += agree(&s, &q, Some(budget)) as usize;
        }
        for leak in [false, true] {
            let (spec, query, _) = scenario::gao_rexford(3, 2, &Gr { len_max: 1 }, leak, &mut Rng(seed));
            if ((spec.top + 1) as f64).powi(spec.origin.len() as i32) <= 1e6 {
                gr += 1;
                let (s, q) = lift(&spec, &query);
                sat += agree(&s, &q, query.budget) as usize;
            }
        }
    }
    let (s, q) = lift(&scenario::ring_gadget(2), &Explicit { rels: vec![(vec![0], vec![vec![0]])], budget: None });
    // A dispute wheel has no order that every transfer worsens.
    assert!(!s.increasing());
    assert!(agree(&s, &q, None));
    let (s, q) = lift(&scenario::ring_gadget(3), &Explicit { rels: vec![(vec![0], vec![vec![0], vec![1], vec![2], vec![3]])], budget: Some(0) });
    assert!(!agree(&s, &q, Some(0)));
    assert!(sat > 0 && gr > 4, "sat={sat} gr={gr}");
}

/// Small specs whose stable states are not all grounded in an origin, or exist in no
/// environment, each with the budget it is asked under.
fn gadgets() -> Vec<(Spec, Option<u32>)> {
    let link = |src, dst, table: &[usize]| scenario::Edge { src, dst, cases: vec![(scenario::Cube::default(), table.to_vec())] };
    // A router that passes its own route to itself holds rank 0 or no route, both stably.
    let own = scenario::Spec { bits: 0, top: 1, origin: vec![1], edges: vec![link(0, 0, &[0, 1])] };
    // Two routers without origins that pass rank 0 to each other hold it stably.
    let cycle = scenario::Spec { bits: 0, top: 1, origin: vec![1, 1], edges: vec![link(0, 1, &[0, 1]), link(1, 0, &[0, 1])] };
    // That cycle feeds router 5 rank 1 through routers 2 and 3 where router 0 has no route,
    // and rank 0 through router 4 where it has one, so router 5 never selects rank 1.
    let pass = [0, 2, 2];
    let edges = vec![link(0, 1, &pass), link(1, 0, &pass), link(0, 2, &pass), link(2, 3, &pass), link(0, 4, &pass), link(3, 5, &[2, 1, 2]), link(4, 5, &[2, 0, 2])];
    let six = scenario::Spec { bits: 0, top: 2, origin: vec![2, 2, 2, 1, 1, 2], edges };
    // BAD GADGET beside a router it never reaches: no environment where the gadget has no
    // stable state has one.
    let mut beside = scenario::ring_gadget(3);
    beside.origin.push(1);
    let (apart, chain, odd) = (scenario::ring_gadgets(&[2, 2], false), scenario::ring_gadgets(&[2, 2], true), scenario::ring_gadgets(&[2, 3], false));
    let fixed = [own, cycle, six, beside, scenario::ring_gadget(2), scenario::ring_gadget(3), scenario::ring_gadget(4), apart, chain, odd];
    let mut specs: Vec<(Spec, Option<u32>)> = fixed.iter().enumerate().map(|(k, s)| (Spec::from_scenario(s), [None, Some(1)][k % 2])).collect();
    specs.push((Spec::parse(include_str!("../../specs/disagree.spec")).0, None));
    specs
}

/// A random spec with attribute bits: three routers, two environment bits, two attribute bits,
/// guards that are single terms or disjunctions, and sometimes an `assume` constraint.
fn random(rng: &mut Rng, increasing: bool, groups: u32) -> Spec {
    let (n, bits, attrs, top) = (3, 2u32, 2u32, 3usize);
    // With two groups, a rank's group is its parity and tables keep routes in their group.
    let group: Vec<u32> = (0..=top).map(|x| if x < top { x as u32 % groups } else { 0 }).collect();
    let lit = |rng: &mut Rng, k: u32| (rng.below(k as usize) as u32, rng.below(2) == 1);
    let mut edges = Vec::new();
    for src in 0..n {
        for dst in 0..n {
            // A third of the routers have a self-edge, which reads the router's own route.
            if rng.below(3) < 1 + (src == dst) as usize {
                continue;
            }
            let case = |rng: &mut Rng, guard: Vec<Term>| {
                let table: Vec<usize> = (0..=top)
                    .map(|x| {
                        let ok: Vec<usize> = (0..=top).filter(|&t| t == top || group[t] == group[x] && (!increasing || t > x)).collect();
                        if x == top { top } else { ok[rng.below(ok.len())] }
                    })
                    .collect();
                let write: Vec<Vec<(u32, bool)>> = (0..=top).map(|_| if rng.below(2) == 1 { vec![lit(rng, attrs)] } else { Vec::new() }).collect();
                Case::new(guard, &table, &write, top)
            };
            let term = |env: Vec<(u32, bool)>, attr: Vec<(u32, bool)>| Term { env, attr, ..Term::default() };
            let (e, a) = (lit(rng, bits), lit(rng, attrs));
            let cases = match rng.below(5) {
                0 => vec![case(rng, vec![term(vec![e], Vec::new())])],
                1 => vec![case(rng, vec![term(Vec::new(), vec![(a.0, true)])]), case(rng, vec![term(vec![e], vec![(a.0, false)])])],
                // `e or a` and its complement, `not e and not a`.
                2 => vec![
                    case(rng, vec![term(vec![e], Vec::new()), term(Vec::new(), vec![a])]),
                    case(rng, vec![term(vec![(e.0, !e.1)], vec![(a.0, !a.1)])]),
                ],
                // Predicate 0 and its complement.
                3 => vec![
                    case(rng, vec![Term { pred: vec![(0, true)], ..Term::default() }]),
                    case(rng, vec![Term { pred: vec![(0, false)], attr: vec![a], ..Term::default() }]),
                ],
                _ => vec![case(rng, vec![term(Vec::new(), vec![a])])],
            };
            edges.push(Edge { src, dst, cases });
        }
    }
    let origin: Vec<usize> = (0..n).map(|v| if v == 0 { rng.below(top) } else { top }).collect();
    let inject = (0..n).map(|v| if v == 0 { vec![(0, rng.below(bits as usize) as u32)] } else { Vec::new() }).collect();
    // A random variable order exercises the level mapping.
    let mut order: Vec<u32> = (0..bits + groups * attrs).collect();
    for i in (1..order.len()).rev() {
        order.swap(i, rng.below(i + 1));
    }
    let assume = if rng.below(3) == 0 { vec![vec![lit(rng, bits)], vec![lit(rng, bits)]] } else { Vec::new() };
    let preds = vec![vec![vec![lit(rng, bits)], vec![lit(rng, bits), lit(rng, bits)]]];
    Spec { bits, attrs, top, origin, inject, fail: (0..bits).collect(), groups, group, order, assume, preds, sels: Vec::new(), edges }
}

/// `spec` with two random selection atoms that its guards read: each term of a case reads one
/// with probability one half, and a third of the edges with one case split it into the case
/// where an atom holds and the case where it fails, keeping a random part of the entries.
fn layered(rng: &mut Rng, spec: &Spec) -> Spec {
    let mut spec = spec.clone();
    let (n, top, attrs) = (spec.origin.len(), spec.top, spec.attrs);
    spec.sels = (0..2)
        .map(|_| {
            let bad: Vec<usize> = (0..=top).filter(|_| rng.below(2) == 1).collect();
            let attr = if attrs > 0 && rng.below(3) == 0 { vec![(rng.below(attrs as usize) as u32, rng.below(2) == 1)] } else { Vec::new() };
            Atom { v: rng.below(n), bad, attr }
        })
        .collect();
    for e in &mut spec.edges {
        if e.cases.len() == 1 && rng.below(3) == 0 {
            let k = rng.below(2) as u32;
            let mut other = e.cases[0].clone();
            other.entries.retain(|_| rng.below(2) == 1);
            e.cases[0].guard.iter_mut().for_each(|t| t.sel.push((k, true)));
            other.guard.iter_mut().for_each(|t| t.sel.push((k, false)));
            e.cases.push(other);
            continue;
        }
        for t in e.cases.iter_mut().flat_map(|c| c.guard.iter_mut()) {
            if rng.below(2) == 0 {
                t.sel.push((rng.below(2) as u32, rng.below(2) == 1));
            }
        }
    }
    spec
}

/// `spec` with its ranks below `top` permuted within their groups, as a translator numbering
/// ranks router by router would: every transfer may still worsen routes in some order while
/// rank indices no longer show it.
fn renumber(rng: &mut Rng, spec: &Spec) -> Spec {
    let top = spec.top;
    let mut perm: Vec<usize> = (0..=top).collect();
    for i in (1..top).rev() {
        let j = rng.below(i + 1);
        if spec.group[i] == spec.group[j] {
            perm.swap(i, j);
        }
    }
    let mut s = spec.clone();
    s.origin = spec.origin.iter().map(|&x| perm[x]).collect();
    for x in 0..top {
        s.group[perm[x]] = spec.group[x];
    }
    for c in s.edges.iter_mut().flat_map(|e| &mut e.cases) {
        c.entries = c.entries.iter().map(|(x, t, w)| (perm[*x], perm[*t], w.clone())).collect();
        c.entries.sort_unstable_by_key(|e| e.0);
    }
    s
}

/// Specializing to the class of an environment's predicate values keeps every stable state.
#[test]
fn specialized_classes() {
    for seed in 1..60 {
        let mut rng = Rng(seed);
        let spec = random(&mut rng, false, 1);
        let spec = with_prefix(&mut rng, &spec);
        let (classes, envs): (Vec<Vec<bool>>, Vec<Vec<(u32, bool)>>) = hybrid_search::spec::classes(&spec).into_iter().unzip();
        for (sig, lits) in classes.iter().zip(&envs) {
            let mut env = vec![false; spec.bits as usize];
            for &(i, b) in lits {
                env[i as usize] = b;
            }
            assert!(spec.admits(&env) && &spec.pred_values(&env) == sig, "a class's environment lies outside it");
        }
        let all = states(&spec);
        for m in 0..1u64 << spec.bits {
            let env: Vec<bool> = (0..spec.bits).map(|i| m >> i & 1 == 1).collect();
            if !spec.admits(&env) {
                continue;
            }
            let values = spec.pred_values(&env);
            assert!(classes.contains(&values), "the classes miss an admitted environment");
            let special = spec.specialize(&values.iter().map(|&b| Some(b)).collect::<Vec<_>>());
            for s in &all {
                assert_eq!(spec.stable(&env, s), special.stable(&env, s));
            }
        }
    }
}

#[test]
fn attribute_specs() {
    let (mut sat, mut hidden) = (0, 0);
    for seed in 1..120 {
        let mut rng = Rng(seed);
        // Every fourth spec strictly worsens every route, so it is increasing; as many again
        // are such specs renumbered, which stay increasing when the renumbering keeps each
        // router's preference.
        let spec = random(&mut rng, seed % 2 == 0, 1 + (seed % 3 == 1) as u32);
        assert!(seed % 2 != 0 || spec.increasing());
        let spec = if seed % 4 == 2 { renumber(&mut rng, &spec) } else { spec };
        hidden += (spec.increasing() && spec.edges.iter().flat_map(|e| &e.cases).flat_map(|c| &c.entries).any(|e| e.1 < e.0)) as usize;
        let v = rng.below(3);
        let bad: Vec<usize> = (0..=spec.top).filter(|_| rng.below(2) == 1).collect();
        let attr = if rng.below(2) == 1 { vec![(rng.below(2) as u32, rng.below(2) == 1)] } else { Vec::new() };
        let q = Query::one("q".into(), Atom { v, bad, attr });
        let (s, qs) = Spec::parse(&spec.text(&[q.clone()]));
        assert_eq!(s.text(&qs), spec.text(&[q.clone()]));
        let budget = if seed % 3 == 0 { Some(1) } else { None };
        let hit = agree(&spec, &q, budget);
        sat += hit as usize;
        // With SYM_DUMP=<dir>, each case and its brute-force answer are written for an
        // independent solver to check.
        if let Ok(dir) = std::env::var("SYM_DUMP") {
            let k = budget.map_or(String::new(), |k| format!("-k{k}"));
            std::fs::write(format!("{dir}/{seed}{k}-{}.spec", hit as u8), spec.text(&[q.clone()])).unwrap();
        }
    }
    assert!(sat > 10 && sat < 110, "sat={sat}");
    assert!(hidden > 3, "hidden={hidden}");
}


/// Checks the screen's bounds on `spec` against brute force, when it applies: every route of
/// every stable state lies in a selectable fact, and no router selects worse than its always
/// offered rank. Returns whether the screen applied, and whether it bounded anything.
fn bounded(spec: &Spec, wide: usize) -> (bool, bool) {
    let Some(sc) = hybrid_search::screen::screen(spec, wide) else { return (false, false) };
    let all = states(spec);
    for m in 0..1u64 << spec.bits {
        let env: Vec<bool> = (0..spec.bits).map(|i| m >> i & 1 == 1).collect();
        let preds = spec.pred_values(&env);
        for s in all.iter().filter(|s| spec.admits(&env) && spec.stable(&env, s)) {
            for (v, (x, a)) in s.iter().enumerate() {
                assert!(sc.best[v].is_none_or(|b| *x <= b), "router {v} selects {x} beyond its bound in {m:b}");
                let covers = |f: &hybrid_search::screen::Fact| {
                    let c = &sc.cubes;
                    f.x == *x && c.lits(f.attr).all(|l| a[l.0 as usize] == l.1) && c.lits(f.pred).all(|l| preds[l.0 as usize] == l.1) && c.lits(f.env).all(|l| env[l.0 as usize] == l.1)
                };
                assert!(*x == spec.top || sc.may[v].iter().any(covers), "no fact covers router {v} at {x} in {m:b}");
                // A query for exactly this route stays open, on a fact that covers it.
                let q = Atom { v, bad: vec![*x], attr: a.iter().enumerate().map(|(j, &b)| (j as u32, b)).collect() };
                assert!(sc.open(&q).is_none_or(|facts| facts.iter().any(|&i| *x < spec.top && covers(&sc.may[v][i]))), "the screen refutes a stable state");
            }
        }
    }
    let ranks = |v: usize| (0..spec.top).filter(|&x| sc.may[v].iter().any(|f| f.x == x && sc.best[v].is_none_or(|b| x <= b))).count();
    (true, (0..spec.origin.len()).any(|v| sc.best[v].is_some() || ranks(v) < spec.top))
}

#[test]
fn screen_bounds() {
    let (mut applied, mut useful) = (0, 0);
    for seed in 1..400 {
        let mut rng = Rng(seed);
        let spec = random(&mut rng, seed % 2 == 0, 1 + (seed % 3 == 1) as u32);
        let spec = if seed % 4 == 2 { renumber(&mut rng, &spec) } else { spec };
        // Every third spec joins facts early, which must keep the bounds sound.
        let (a, u) = bounded(&spec, if seed % 3 == 0 { 1 + seed as usize % 2 } else { hybrid_search::screen::WIDE });
        applied += a as usize;
        useful += u as usize;
    }
    assert!(applied > 200 && useful > 100, "applied={applied} useful={useful}");
    // The ring gadgets have two stable states or none, all derived from origins.
    for n in [2, 3] {
        assert_eq!(bounded(&Spec::from_scenario(&scenario::ring_gadget(n)), 1), (true, true));
    }
    // Two routers without origins that pass rank 0 to each other hold it stably, with no
    // derivation from an origin.
    let pass = |src, dst| scenario::Edge { src, dst, cases: vec![(scenario::Cube::default(), vec![0, 1])] };
    let cycle = scenario::Spec { bits: 0, top: 1, origin: vec![1, 1], edges: vec![pass(0, 1), pass(1, 0)] };
    let cycle = Spec::from_scenario(&cycle);
    assert!(states(&cycle).iter().any(|s| s[0].0 == 0 && cycle.stable(&[], s)));
    assert!(hybrid_search::screen::screen(&cycle, 1).is_none());
}

/// The value `holds` and `fix` give the spec's variable `i`: an environment bit, or an
/// attribute bit, set only in the group of rank `x` and as `a` says.
fn value(spec: &Spec, x: usize, env: &[bool], a: &[bool], i: usize) -> bool {
    if i < spec.bits as usize {
        return env[i];
    }
    let k = (i - spec.bits as usize) as u32;
    x < spec.top && k / spec.attrs == spec.group[x] && a[(k % spec.attrs) as usize]
}

/// Whether `f`, a set of routes of rank `x`, holds in `env` with attribute bits `a`.
///
/// # Panics
///
/// Panics when `f` reads a level beyond the spec's own, such as an assumption bit.
fn holds(spec: &Spec, bdd: &Bdd, f: Node, x: usize, env: &[bool], a: &[bool]) -> bool {
    bdd.eval(f, |lvl| {
        let i = spec.order.iter().position(|&l| l == lvl);
        value(spec, x, env, a, i.unwrap_or_else(|| panic!("level {lvl} is neither an environment nor an attribute bit")))
    })
}

/// `f`, a set of routes of rank `x`, with the spec's own levels fixed as [`holds`] fixes them,
/// leaving the levels beyond them.
fn fix(spec: &Spec, bdd: &mut Bdd, f: Node, x: usize, env: &[bool], a: &[bool]) -> Node {
    spec.order.iter().enumerate().fold(f, |g, (i, &lvl)| bdd.restrict(g, lvl, value(spec, x, env, a, i)))
}

/// Questions asked backward agree with brute force, on specs with and without cycles. In each
/// admitted environment, every valuation of the assumption and priority bits that
/// [`Goals::consistent`] admits gives each router exactly one route, together a stable state,
/// and every stable state is given by some valuation. Questions within half the environments
/// agree with those within all of them, in a scrambled order. A query holds where some stable
/// state satisfies it, jointly over its atoms, and a `no` query where none does.
///
/// [`Goals::consistent`]: hybrid_search::goal::Goals::consistent
#[test]
fn goals_match_brute_force() {
    let mut specs: Vec<(Spec, Option<u32>)> = Vec::new();
    for seed in 1..200 {
        let mut rng = Rng(seed);
        let spec = random(&mut rng, seed % 2 == 0, 1 + (seed % 3 == 1) as u32);
        let spec = if seed % 4 == 2 { renumber(&mut rng, &spec) } else { spec };
        specs.push((spec, if seed % 3 == 0 { Some(1) } else { None }));
    }
    for seed in 200..300 {
        let mut rng = Rng(seed);
        let spec = random(&mut rng, seed % 2 == 0, 1 + (seed % 3 == 1) as u32);
        specs.push((layered(&mut rng, &spec), if seed % 3 == 0 { Some(1) } else { None }));
    }
    specs.extend(gadgets());
    let (mut decided, mut sat, mut none, mut several, mut cyclic) = (0, 0, 0, 0, 0);
    for (seed, (spec, budget)) in specs.iter().enumerate() {
        let mut rng = Rng(seed as u64 + 1000);
        let n = spec.origin.len();
        cyclic += !spec.increasing() as usize;
        let all = states(spec);
        let envs: Vec<Vec<bool>> = (0..1u64 << spec.bits).map(|m| (0..spec.bits).map(|i| m >> i & 1 == 1).collect()).collect();
        let admitted = |env: &[bool]| spec.admits(env) && budget.is_none_or(|k| spec.fail.iter().filter(|&&i| !env[i as usize]).count() <= k as usize);
        let mut goals = Goals::new(spec, *budget);
        let mut pairs: Vec<(usize, usize)> = (0..n).flat_map(|v| (0..=spec.top).map(move |x| (v, x))).collect();
        for i in (1..pairs.len()).rev() {
            pairs.swap(i, rng.below(i + 1));
        }
        let live = goals.live;
        let half = if spec.bits == 0 { TRUE } else { goals.eng.bdd.lit(goals.eng.level(rng.below(spec.bits as usize) as u32), rng.below(2) == 1) };
        let region = goals.eng.bdd.and(live, half);
        let parts: Vec<Node> = pairs.iter().map(|&(v, x)| goals.select(v, x, region)).collect();
        let whole: Vec<Node> = pairs.iter().map(|&(v, x)| goals.select(v, x, live)).collect();
        let (inside, agree) = (goals.consistent(region), goals.consistent(live));
        let bdd = &mut goals.eng.bdd;
        let (inside, agree) = (inside.iter().flat_map(|b| &b.factors).fold(TRUE, |f, &g| bdd.and(f, g)), agree.iter().flat_map(|b| &b.factors).fold(TRUE, |f, &g| bdd.and(f, g)));
        for (k, (&p, &w)) in parts.iter().zip(&whole).enumerate() {
            assert_eq!(p, bdd.and(w, region), "spec {seed}: {:?} differs within half the environments", pairs[k]);
        }
        let (inside, outside) = (bdd.and(inside, region), bdd.and(agree, region));
        assert_eq!(inside, outside, "spec {seed}: consistency differs within half the environments");
        for env in envs.iter().filter(|e| admitted(e)) {
            let r = fix(spec, bdd, agree, spec.top, env, &[]);
            // Per router, its routes and the consistent valuations that give each.
            let mut options: Vec<Vec<((usize, Vec<bool>), Node)>> = vec![Vec::new(); n];
            for (&(v, x), &f) in pairs.iter().zip(&whole) {
                let count = if x < spec.top { 1usize << spec.attrs } else { 1 };
                for m in 0..count {
                    let a: Vec<bool> = (0..spec.attrs as usize).map(|j| m >> j & 1 == 1).collect();
                    let g = fix(spec, bdd, f, x, env, &a);
                    let g = bdd.and(g, r);
                    if g != FALSE {
                        options[v].push(((x, a), g));
                    }
                }
            }
            for (v, opts) in options.iter().enumerate() {
                let mut union = FALSE;
                for &(_, g) in opts {
                    assert_eq!(bdd.and(union, g), FALSE, "spec {seed}: router {v} holds two routes at once");
                    union = bdd.or(union, g);
                }
                assert_eq!(union, r, "spec {seed}: router {v} holds no route");
            }
            let mut decoded = Vec::new();
            let mut stack = vec![(Vec::new(), r)];
            while let Some((s, g)) = stack.pop() {
                if s.len() == n {
                    decoded.push(s);
                    continue;
                }
                for (route, h) in &options[s.len()] {
                    let both = bdd.and(g, *h);
                    if both != FALSE {
                        stack.push(([s.clone(), vec![route.clone()]].concat(), both));
                    }
                }
            }
            let mut stable: Vec<Vec<(usize, Vec<bool>)>> = all.iter().filter(|s| spec.stable(env, s)).cloned().collect();
            decoded.sort_unstable();
            stable.sort_unstable();
            assert_eq!(decoded, stable, "spec {seed}: the consistent valuations are not the stable states in {env:?}");
            none += stable.is_empty() as usize;
            several += (stable.len() > 1) as usize;
        }
        // Queries on fresh answers, in both modes, against every stable state: one atom, then
        // joint ones of either kind, and last the environments without a stable state.
        for k in 0..5 {
            let q = match k {
                0 | 1 => {
                    let v = rng.below(n);
                    let bad: Vec<usize> = (0..=spec.top).filter(|_| rng.below(2) == 1).collect();
                    let attr = if spec.attrs > 0 && rng.below(2) == 1 { vec![(rng.below(spec.attrs as usize) as u32, rng.below(2) == 1)] } else { Vec::new() };
                    Query::one("q".into(), Atom { v, bad, attr })
                }
                4 => Query { name: "unstable".into(), no: true, terms: vec![Vec::new()] },
                _ => joint(&mut rng, spec),
            };
            let want: Vec<bool> = envs.iter().map(|env| admitted(env) && wanted(spec, &q, env, &all)).collect();
            for first in [false, true] {
                let mut goals = Goals::new(spec, *budget);
                let found = goals.answer(&q, None, first);
                decided += 1;
                let got: Vec<bool> = envs.iter().map(|env| holds(spec, &goals.eng.bdd, found, spec.top, env, &[])).collect();
                sat += want.contains(&true) as usize;
                if first {
                    assert_eq!(got.contains(&true), want.contains(&true), "spec {seed}");
                    assert!(got.iter().zip(&want).all(|(g, w)| !g || *w), "spec {seed}: a witness that is none");
                } else {
                    assert_eq!(got, want, "spec {seed}");
                }
                // A witness of a `some` answer is a stable state satisfying the formula there.
                if !q.no && found != FALSE {
                    let path = goals.eng.bdd.witness(found).unwrap();
                    let path = goals.valuation(&q, None, &path);
                    let (env, state) = goals.state(&path);
                    let state = state.expect("a consistent valuation settles");
                    assert!(spec.stable(&env, &state) && q.holds(&state, spec.top), "spec {seed}: a witness that is no stable state of the query");
                }
            }
        }
    }
    eprintln!("decided={decided} sat={sat} none={none} several={several} cyclic={cyclic}");
    assert!(decided > 300 && sat > 60 && none > 0 && several > 0 && cyclic > 0, "decided={decided} sat={sat} none={none} several={several} cyclic={cyclic}");
}

/// Joint queries and kinds on DISAGREE and BAD GADGET ([`scenario::ring_gadget`]), parsed
/// from the query line: a router holds rank 0 through its successor's direct route, rank 1
/// directly. In DISAGREE each router may prefer its successor, but not both in one state,
/// and both hold their direct routes only where their imports are down.
/// In BAD GADGET with every import up no state is stable, so a `no` query holds there even
/// for a formula every stable state satisfies.
#[test]
fn joint_queries_on_ring_gadgets() {
    let cases: [(usize, &[(&str, bool)]); 2] = [
        (2, &[("0 0", true), ("1 0", true), ("0 0 & 1 0", false), ("0 1 & 1 1", true), ("0 0 & 1 1", true), ("0 0 & !1 1", false), ("0 0 | 1 0", true), ("no 0 0", true), ("no 0 0 1", false), ("no 0 0 | 0 1", false), ("no", false), ("", true)]),
        (3, &[("0 0", true), ("0 0 & 1 0", false), ("0 0 & !1 1", false), ("no", true), ("no 0 0 1", true), ("", true)]),
    ];
    for (n, lines) in cases {
        let ring = Spec::from_scenario(&scenario::ring_gadget(n));
        for &(line, want) in lines {
            let (spec, qs) = Spec::parse(&format!("{}query q {line}\n", ring.text(&[])));
            assert_eq!(Spec::parse(&spec.text(&qs)).1[0].terms.len(), qs[0].terms.len(), "{line}: the query line does not round-trip");
            assert_eq!(agree(&spec, &qs[0], None), want, "ring {n}: {line}");
            assert_eq!(hybrid_search::solve::solve(&spec, &qs, None, 1).answers[0], Some(want), "ring {n}: {line} by solve");
        }
    }
}

/// A live self-import beats the direct route that produced it. It is enabled
/// only between the two small probes. The third bit admits the prefix class,
/// and the fourth is free in every stable-state equation.
#[test]
fn quantified_absence_returns_the_mixed_environment() {
    let (spec, qs) = Spec::parse("sym bits 4 attrs 0 top 2\norigin 1\nfail 0 1\n\
        assume e2\norder 1 3 2 0\nedge 0 0 1\ncase e0 !e1 : 1>0\nquery stuck no\n");
    let solve = |k| hybrid_search::solve::solve(&spec, &qs, Some(k), 1);
    let found = solve(1);
    assert_eq!(found.how[0], "E");
    assert_eq!(found.answers[0], Some(true));
    let (env, state) = found.witness[0].as_ref().unwrap();
    assert_eq!(&env[..3], &[true, false, true]);
    assert!(state.is_empty());
    assert_eq!(solve(0).answers[0], Some(false));
}

/// Agreements of gadgets apart from each other stay in blocks of their own, while chained
/// gadgets interact and share one.
#[test]
fn blocks_of_ring_gadgets() {
    for (chain, want) in [(false, 3), (true, 1)] {
        let spec = Spec::from_scenario(&scenario::ring_gadgets(&[2, 2, 3], chain));
        let mut goals = Goals::new(&spec, None);
        let live = goals.live;
        assert_eq!(goals.consistent(live).len(), want, "chain {chain}");
    }
}

/// Twenty-one chained DISAGREE gadgets, as many as an environment of 64 bits holds, each
/// link beside the next gadget's ring bits in the variable order, form one block too large
/// to conjoin whole. A joint query has a witness
/// that is a stable state, and every environment has one, since each gadget settles given
/// the one before it.
#[test]
fn chained_ring_gadgets() {
    let m = 21;
    let mut chain = Spec::from_scenario(&scenario::ring_gadgets(&vec![2; m], true));
    let mut level = 0..;
    for g in 0..m {
        for b in [2 * g, 2 * g + 1].into_iter().chain((g + 1 < m).then_some(2 * m + g)) {
            chain.order[b] = level.next().unwrap();
        }
    }
    let (spec, qs) = Spec::parse(&format!("{}query joint 0 0 & {} 1\nquery stuck no\n", chain.text(&[]), 2 * (m - 1)));
    let mut goals = Goals::new(&spec, None);
    let found = goals.answer(&qs[0], None, true);
    let path = goals.eng.bdd.witness(found).expect("the joint query holds somewhere");
    let path = goals.valuation(&qs[0], None, &path);
    let (env, state) = goals.state(&path);
    let state = state.expect("a consistent valuation settles");
    assert!(spec.stable(&env, &state) && qs[0].holds(&state, spec.top), "a witness that is no stable state of the query");
    assert_eq!(goals.answer(&qs[1], None, false), FALSE, "an environment without a stable state");
}

/// `spec` with two more environment bits that only its predicates and `assume` read, as a
/// symbolic prefix is: predicates over them replace the spec's own, and guards read either.
fn with_prefix(rng: &mut Rng, spec: &Spec) -> Spec {
    let mut s = spec.clone();
    let (a, b) = (spec.bits, spec.bits + 1);
    let lit = |rng: &mut Rng| (if rng.below(2) == 1 { a } else { b }, rng.below(2) == 1);
    s.preds = (0..2).map(|_| (0..1 + rng.below(2)).map(|_| vec![lit(rng)]).collect()).collect();
    s.assume = if rng.below(2) == 1 { vec![vec![(a, true)], vec![(b, false)]] } else { Vec::new() };
    // One predicate per edge, so a case and its complement stay disjoint.
    for e in &mut s.edges {
        let k = rng.below(2) as u32;
        for l in e.cases.iter_mut().flat_map(|c| c.guard.iter_mut()).flat_map(|t| t.pred.iter_mut()) {
            l.0 = k;
        }
    }
    s.bits += 2;
    let mut order: Vec<u32> = (0..s.bits + s.groups * s.attrs).collect();
    for i in (1..order.len()).rev() {
        order.swap(i, rng.below(i + 1));
    }
    s.order = order;
    s
}

/// A spec whose predicates share a bit with its guards is refused rather than specialized
/// into classes whose answers do not compose with their environments.
#[test]
#[should_panic(expected = "a predicate reads an environment bit that the network also reads")]
fn specialize_refuses_coupled_predicates() {
    let spec = random(&mut Rng(1), true, 1);
    spec.specialize(&vec![Some(false); spec.preds.len()]);
}

/// A case with two entries for one sender rank is refused: the concrete transfer would take
/// one of them and the symbolic one both.
#[test]
#[should_panic(expected = "a case maps one sender rank twice")]
fn parse_refuses_repeated_sender_ranks() {
    Spec::parse("sym bits 1 attrs 0 top 2\norigin 1 1\nedge 1 0\ncase e0 : 1>0 1>1\n");
}

/// An entry that writes one attribute bit twice is refused.
#[test]
#[should_panic(expected = "an entry writes an attribute bit twice")]
fn parse_refuses_repeated_writes() {
    Spec::parse("sym bits 1 attrs 1 top 2\norigin 1 1\nedge 1 0\ncase e0 : 1>0;a0=0;a0=1\n");
}

/// An inject line that names one attribute bit twice is refused.
#[test]
#[should_panic(expected = "an inject line names an attribute bit twice")]
fn parse_refuses_repeated_injections() {
    Spec::parse("sym bits 2 attrs 1 top 2\norigin 1 1\ninject 1 0 0 0 1\n");
}

/// The backward check refutes only queries no stable state satisfies, with and without a
/// forward screen, on random specs (increasing or not), specs with predicates, and the ring
/// gadgets; and it refutes some the forward screen leaves open.
#[test]
fn backward_check_is_sound() {
    use hybrid_search::screen::{Backward, WIDE, screen};
    let (mut refuted, mut beyond, mut asked) = (0, 0, 0);
    let mut specs: Vec<Spec> = Vec::new();
    for seed in 1..300 {
        let mut rng = Rng(seed);
        let spec = random(&mut rng, seed % 2 == 0, 1 + (seed % 3 == 1) as u32);
        specs.push(if seed % 5 == 0 && spec.increasing() { with_prefix(&mut rng, &spec) } else { spec });
    }
    specs.extend(gadgets().into_iter().map(|g| g.0));
    for (seed, spec) in specs.iter().enumerate() {
        let mut rng = Rng(seed as u64 + 1000);
        let sc = screen(spec, WIDE);
        // Budgets: none, 1, and 0, where every failure bit is assumed set.
        let budget = [None, Some(1), Some(0)][seed % 3];
        let assumed: Vec<(u32, bool)> = if budget == Some(0) { spec.fail.iter().map(|&i| (i, true)).collect() } else { Vec::new() };
        let checks = [Backward::new(spec, None, &assumed, 2), Backward::new(spec, sc.as_ref(), &assumed, 2)];
        // One parallel edge per case offers what the edge does, since an edge's cases are
        // disjoint, so the check without a screen refutes alike.
        let split = Spec { edges: spec.edges.iter().flat_map(|e| e.cases.iter().map(|c| Edge { src: e.src, dst: e.dst, cases: vec![c.clone()] })).collect(), ..spec.clone() };
        let parallel = Backward::new(&split, None, &assumed, 2);
        let all = states(spec);
        for _ in 0..6 {
            let v = rng.below(spec.origin.len());
            let bad: Vec<usize> = (0..=spec.top).filter(|_| rng.below(2) == 1).collect();
            let attr = match if spec.attrs > 0 { rng.below(4) } else { 2 } {
                0 => vec![(0, true)],
                1 => vec![(0, true), (0, false)],
                _ => Vec::new(),
            };
            let q = Atom { v, bad, attr };
            asked += 1;
            let hit = (0..1u64 << spec.bits).any(|m| {
                let env: Vec<bool> = (0..spec.bits).map(|i| m >> i & 1 == 1).collect();
                spec.admits(&env)
                    && budget.is_none_or(|k| spec.fail.iter().filter(|&&i| !env[i as usize]).count() <= k as usize)
                    && all.iter().any(|s| spec.stable(&env, s) && q.bad.contains(&s[v].0) && (s[v].0 == spec.top || q.attr.iter().all(|&(j, b)| s[v].1[j as usize] == b)))
            });
            assert_eq!(parallel.refutes(&q), checks[0].refutes(&q), "spec {seed}: parallel edges change the check");
            for (k, check) in checks.iter().enumerate() {
                if check.refutes(&q) {
                    assert!(!hit, "spec {seed}: the backward check refutes a satisfiable query (screen {k})");
                    refuted += 1;
                    let forward = sc.as_ref().and_then(|s| s.open(&q)).is_some_and(|f| f.is_empty());
                    beyond += (!forward) as usize;
                }
            }
        }
    }
    assert!(refuted > 200 && beyond > 20, "asked={asked} refuted={refuted} beyond={beyond}");
}

/// The backward check, started from the forward screen and refitted to a spec with some
/// predicates fixed, refutes only queries no stable state of that spec
/// satisfies, under budgets none, 0, and 1.
#[test]
fn refitted_check_is_sound() {
    use hybrid_search::screen::{Backward, WIDE, screen};
    let (mut asked, mut refuted) = (0, 0);
    for seed in 1..200 {
        let mut rng = Rng(seed);
        let spec = random(&mut rng, seed % 2 == 0, 1 + (seed % 3 == 1) as u32);
        let spec = with_prefix(&mut rng, &spec);
        let budget = [None, Some(1), Some(0)][seed as usize % 3];
        let assumed: Vec<(u32, bool)> = if budget == Some(0) { spec.fail.iter().map(|&i| (i, true)).collect() } else { Vec::new() };
        let base = Backward::new(&spec, screen(&spec, WIDE).as_ref(), &assumed, 2);
        for _ in 0..3 {
            let fixed: Vec<Option<bool>> = spec.preds.iter().map(|_| [None, Some(false), Some(true)][rng.below(3)]).collect();
            let part = spec.fix(&fixed);
            let check = base.refit(&part, &fixed, &assumed);
            let all = states(&part);
            for _ in 0..4 {
                let v = rng.below(part.origin.len());
                let q = Atom { v, bad: (0..=part.top).filter(|_| rng.below(2) == 1).collect(), attr: Vec::new() };
                asked += 1;
                if !check.refutes(&q) {
                    continue;
                }
                refuted += 1;
                let hit = (0..1u64 << part.bits).any(|m| {
                    let env: Vec<bool> = (0..part.bits).map(|i| m >> i & 1 == 1).collect();
                    part.admits(&env)
                        && budget.is_none_or(|k| part.fail.iter().filter(|&&i| !env[i as usize]).count() <= k as usize)
                        && all.iter().any(|s| part.stable(&env, s) && q.bad.contains(&s[v].0))
                });
                assert!(!hit, "spec {seed}: the refitted check refutes a satisfiable query");
            }
        }
    }
    assert!(refuted > 100, "asked={asked} refuted={refuted}");
}

/// The whole flow (screens, groups of prefix classes, and questions) answers every query as
/// brute force does, on specs with prefix-like predicates, increasing or not, under budgets
/// none, 0, and 1.
#[test]
fn solve_matches_brute_force() {
    use hybrid_search::solve::solve;
    let (mut asked, mut sat) = (0, 0);
    let mut specs: Vec<(Spec, Option<u32>)> = (1..150u64)
        .map(|seed| {
            let mut rng = Rng(seed);
            let spec = random(&mut rng, seed % 3 != 0, 1 + (seed % 4 == 1) as u32);
            let spec = with_prefix(&mut rng, &spec);
            (if seed >= 100 { layered(&mut rng, &spec) } else { spec }, [None, Some(0), Some(1)][seed as usize % 3])
        })
        .collect();
    specs.extend(gadgets());
    for (seed, (spec, budget)) in specs.iter().enumerate() {
        let (spec, budget) = (spec, *budget);
        let mut rng = Rng(seed as u64 + 2000);
        let all = states(spec);
        let queries: Vec<Query> = (0..4)
            .map(|_| {
                let v = rng.below(spec.origin.len());
                let bad: Vec<usize> = (0..=spec.top).filter(|_| rng.below(2) == 1).collect();
                let attr = if spec.attrs > 0 && rng.below(3) == 0 { vec![(rng.below(spec.attrs as usize) as u32, rng.below(2) == 1)] } else { Vec::new() };
                Query::one(String::new(), Atom { v, bad, attr })
            })
            .collect();
        let queries: Vec<Query> = queries.into_iter().chain((0..2).map(|_| joint(&mut rng, spec))).collect();
        let sol = solve(spec, &queries, budget, 1 + seed % 2);
        for (idx, (q, answer)) in queries.iter().zip(&sol.answers).enumerate() {
            let got = answer.expect("the small concrete instance must be decided");
            let want = (0..1u64 << spec.bits).any(|m| {
                let env: Vec<bool> = (0..spec.bits).map(|i| m >> i & 1 == 1).collect();
                spec.admits(&env)
                    && budget.is_none_or(|k| spec.fail.iter().filter(|&&i| !env[i as usize]).count() <= k as usize)
                    && wanted(spec, q, &env, &all)
            });
            assert_eq!(got, want, "seed {seed}: {q:?}");
            if let Some((env, state)) = &sol.witness[idx] {
                let admitted = spec.admits(env) && budget.is_none_or(|k| spec.fail.iter().filter(|&&i| !env[i as usize]).count() <= k as usize);
                let shown = if q.no { state.is_empty() && wanted(spec, q, env, &all) } else { spec.stable(env, state) && q.holds(state, spec.top) };
                assert!(got && admitted && shown, "seed {seed}: the witness of {q:?} fails");
            }
            assert_eq!(got, sol.witness[idx].is_some());
            asked += 1;
            sat += want as usize;
        }
    }
    assert!(sat > 100 && sat < asked - 100, "asked={asked} sat={sat}");
}

/// A BGP route resolved over an IGP diamond: router 5 takes egress 4's route at rank 5 while
/// router 3 reaches the egress at IGP distance 2, at rank 6 at distance 3, and not at all
/// without an IGP route. A second spec feeds the BGP selection back into the IGP, so that it
/// has no stable state where both IGP paths are up.
#[test]
fn layers_over_a_diamond() {
    let base = "sym bits 4 attrs 0 top 8\norigin 0 8 8 8 4 8\nfail 0 1 2 3\nsel 3 2\nsel 3 3\n\
        edge 0 1 1\ncase e0 : 0>1\nedge 0 2 1\ncase e1 : 0>1\nedge 2 3 1\ncase e3 : 1>3\n\
        edge 4 5 2\ncase s0 : 4>5\ncase !s0 s1 : 4>6\n";
    let queries = "query near 5 5\nquery far 5 6\nquery lost 5 8\nquery every no 5 5 | 5 6 | 5 8\n\
        query both 3 2 & 5 6\nquery unstable no\n";
    let resolved = format!("{base}edge 1 3 1\ncase e2 : 1>2\n{queries}");
    let fed = format!("{base}sel 5 5\nedge 1 3 1\ncase e2 !s2 : 1>2\n{queries}");
    // Per spec and budget none, 0, and 1, the expected answer of each query.
    let want = [[[1, 1, 1, 0, 0, 0], [1, 0, 0, 0, 0, 0], [1, 1, 0, 0, 0, 0]], [[0, 1, 1, 1, 0, 1], [0, 0, 0, 1, 0, 1], [0, 1, 0, 1, 0, 1]]];
    for (text, want) in [resolved, fed].iter().zip(want) {
        let (spec, queries) = Spec::parse(text);
        assert_eq!(Spec::parse(&spec.text(&queries)).0.text(&queries), spec.text(&queries), "the text round trip differs");
        assert_eq!(spec.increasing(), text.contains("case e2 :"), "the reads make a cycle exactly where the BGP selection feeds the IGP");
        for (budget, want) in [None, Some(0), Some(1)].into_iter().zip(want) {
            let got: Vec<u8> = queries.iter().map(|q| agree(&spec, q, budget) as u8).collect();
            assert_eq!(got, want, "budget {budget:?}");
        }
    }
}
