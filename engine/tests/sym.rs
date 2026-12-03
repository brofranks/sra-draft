//! The BDD kernel against truth tables, and the lifted search's environment sets against brute
//! force over every environment and every state.

use hybrid_search::bdd::{Bdd, FALSE, Node, TRUE};
use hybrid_search::scenario::{self, Gr, Query as Explicit, Rng};
use hybrid_search::sym::{Case, Edge, Engine, Query, Spec};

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

/// Checks the lifted search's environment set, its first-leaf mode, and root soundness against
/// brute force; returns whether the query is satisfiable.
fn agree(spec: &Spec, q: &Query, budget: Option<u32>) -> bool {
    let mut eng = Engine::new(spec);
    let live = eng.budget(budget);
    let root = eng.start(live);
    let free = eng.propagate(root.clone());
    let mut st = root;
    eng.restrict(&mut st, q);
    let found = eng.search(st.clone(), false);
    let first = eng.search(st, true);
    let fwd = eng.forward(live, 64);
    let hybrid = eng.answer(free.as_ref(), Some(&fwd), q, false);
    assert_eq!(hybrid, found, "the hybrid answer differs from the full search");
    let some = eng.answer(free.as_ref(), Some(&fwd), q, true);
    assert_eq!(some != FALSE, found != FALSE);
    assert_eq!(eng.bdd.diff(some, found), FALSE);
    assert_eq!(eng.answer(free.as_ref(), None, q, false), found);
    let all = states(spec);
    let mut any = false;
    for m in 0..1u64 << spec.bits {
        let env: Vec<bool> = (0..spec.bits).map(|i| m >> i & 1 == 1).collect();
        let at = |lvl: u32| spec.order.iter().position(|&l| l == lvl).is_some_and(|i| env[i]);
        let admitted = budget.is_none_or(|k| spec.fail.iter().filter(|&&i| !env[i as usize]).count() <= k as usize);
        let stable: Vec<&Vec<(usize, Vec<bool>)>> = all.iter().filter(|s| admitted && spec.stable(&env, s)).collect();
        let hit = stable.iter().any(|s| q.bad.contains(&s[q.v].0) && (s[q.v].0 == spec.top || q.attr.iter().all(|&(j, b)| s[q.v].1[j as usize] == b)));
        assert_eq!(eng.bdd.eval(found, at), hit, "environment {m:b}");
        any |= hit;
        // Root propagation without the query keeps every stable state.
        for s in &stable {
            let st = free.as_ref().expect("root propagation refuted a stable state");
            for (v, (x, a)) in s.iter().enumerate() {
                let attr = |lvl: u32| match spec.order.iter().position(|&l| l == lvl) {
                    Some(i) if i < spec.bits as usize => env[i],
                    Some(i) => a[i - spec.bits as usize],
                    None => false,
                };
                assert!(eng.bdd.eval(st.g[v][*x], attr), "root excludes router {v} at {x} in {m:b}");
            }
        }
    }
    assert_eq!(first != FALSE, any);
    any
}

fn lift(spec: &scenario::Spec, query: &Explicit) -> (Spec, Query) {
    let (vars, rows) = &query.rels[0];
    let q = Query { name: String::new(), v: vars[0], bad: rows.iter().map(|r| r[0]).collect(), attr: Vec::new() };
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
            // Forward rounds are exact on increasing specs.
            let mut eng = Engine::new(&s);
            let live = eng.budget(Some(budget));
            let st = eng.start(live);
            let mut qs = st.clone();
            eng.restrict(&mut qs, &q);
            let set = eng.search(qs, false);
            let fwd = eng.forward(live, 64);
            assert_eq!((eng.hits(&fwd.state, &q), fwd.changing), (set, FALSE));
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
    assert!(agree(&s, &q, None));
    let (s, q) = lift(&scenario::ring_gadget(3), &Explicit { rels: vec![(vec![0], vec![vec![0], vec![1], vec![2], vec![3]])], budget: Some(0) });
    assert!(!agree(&s, &q, Some(0)));
    assert!(sat > 0 && gr > 4, "sat={sat} gr={gr}");
}

/// A random spec with attribute bits: three routers, two environment bits, two attribute bits.
fn random(rng: &mut Rng) -> Spec {
    let (n, bits, attrs, top) = (3, 2u32, 2u32, 3usize);
    let lit = |rng: &mut Rng, k: u32| (rng.below(k as usize) as u32, rng.below(2) == 1);
    let mut edges = Vec::new();
    for src in 0..n {
        for dst in 0..n {
            if src == dst || rng.below(3) == 0 {
                continue;
            }
            let case = |rng: &mut Rng, env: Vec<(u32, bool)>, attr: Vec<(u32, bool)>| Case {
                env,
                attr,
                table: (0..=top).map(|x| if x == top { top } else { rng.below(top + 1) }).collect(),
                write: (0..=top).map(|_| if rng.below(2) == 1 { vec![lit(rng, attrs)] } else { Vec::new() }).collect(),
            };
            let (e, a) = (lit(rng, bits), lit(rng, attrs));
            let cases = match rng.below(3) {
                0 => vec![case(rng, vec![e], Vec::new())],
                1 => vec![case(rng, Vec::new(), vec![(a.0, true)]), case(rng, vec![e], vec![(a.0, false)])],
                _ => vec![case(rng, Vec::new(), vec![a])],
            };
            edges.push(Edge { src, dst, cases });
        }
    }
    let origin: Vec<usize> = (0..n).map(|v| if v == 0 { rng.below(top) } else { top }).collect();
    let inject = (0..n).map(|v| if v == 0 { vec![(0, rng.below(bits as usize) as u32)] } else { Vec::new() }).collect();
    // A random variable order exercises the level mapping.
    let mut order: Vec<u32> = (0..bits + attrs).collect();
    for i in (1..order.len()).rev() {
        order.swap(i, rng.below(i + 1));
    }
    Spec { bits, attrs, top, origin, inject, fail: (0..bits).collect(), order, edges }
}

#[test]
fn attribute_specs() {
    let mut sat = 0;
    for seed in 1..120 {
        let mut rng = Rng(seed);
        let spec = random(&mut rng);
        let v = rng.below(3);
        let bad: Vec<usize> = (0..=spec.top).filter(|_| rng.below(2) == 1).collect();
        let attr = if rng.below(2) == 1 { vec![(rng.below(2) as u32, rng.below(2) == 1)] } else { Vec::new() };
        let q = Query { name: "q".into(), v, bad, attr };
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
}
