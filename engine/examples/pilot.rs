//! One fresh-process baseline run: build a scenario, solve it with the table engine, and
//! compare against an oracle outside the timed region.
//!
//! Usage: `pilot <family> <size> <bits> <seed> [engine] [budget]`, where engine is
//! `table|enum|bits` plus optional `-env-first` / `-lazy` / `-no-select` / `-no-bounds` suffixes, or `fwd`
//! (forward enumeration), and budget is
//! the failure budget (default 1 for `hop` and `fat`, none for `file:`). The default engine is
//! `table`, the unchanged baseline engine; `enum` and `bits` are the generic search with the environment
//! enumerated or as Boolean variables). Families: `hop` (random graph, target
//! unreachable within a failure budget of 1), `fat` (fat tree of arity `size`, farthest edge
//! switch stretched or unreachable within budget 1), `gr` / `gr-leak` (Gao-Rexford with `bits`
//! external announcers; no-transit at a watched AS), `ring` (gadget of `size` nodes, query
//! node 0 takes its preferred route), `file:<path>` (a translated spec; `size` selects the query).
//! Engines ending in `-all` (`fwd-all`, `bits-all`) answer every query of a `file:` spec at once. With
//! `DUMP=<path>` set, the built spec and query are written in `Spec::text` form.
//!
//! The lifted engines over BDD guards (`sym.rs`): `sym` (first violating leaf), `sym-set` (every
//! violating environment), and `sym-fwd` (symbolic synchronous rounds); with `-all`, every
//! query of a `file:` spec in either format, sharing one root propagation or one forward run.

use std::rc::Rc;
use std::time::Instant;

use hybrid_search::scenario::{self, Env, Gr, Query, Rng, Spec};
use hybrid_search::search::{Factor, Order};
use hybrid_search::sym;

fn build(family: &str, size: usize, bits: usize, seed: u64, given: Option<u32>) -> (Spec, Query) {
    let budget = given.unwrap_or(1);
    let mut rng = Rng(seed | 1);
    match family {
        "hop" => {
            let links = scenario::random_graph(size, size / 2, &mut rng);
            let spec = scenario::hop_count(size, &links, bits.min(links.len()).min(64), size);
            let query = Query { rels: vec![(vec![size - 1], vec![vec![size]])], budget: Some(budget) };
            (spec, query)
        }
        "fat" => {
            let (n, links) = scenario::fat_tree(size);
            let top = 7;
            let spec = scenario::hop_count(n, &links, bits.min(links.len()).min(64), top);
            // The last edge switch sits in the last pod: 4 hops away when nothing fails.
            let target = size * size / 2 - 1;
            let query = Query { rels: vec![(vec![target], (5..=top).map(|r| vec![r]).collect())], budget: Some(budget) };
            (spec, query)
        }
        "gr" | "gr-leak" => {
            let (spec, query, _) = scenario::gao_rexford(size, bits, &Gr { len_max: 5 }, family == "gr-leak", &mut rng);
            (spec, query)
        }
        "ring" => (scenario::ring_gadget(size), Query { rels: vec![(vec![0], vec![vec![0]])], budget: None }),
        // `file:<path>`: a translated spec; `size` picks its query.
        f if f.starts_with("file:") => {
            let (spec, mut queries) = Spec::parse(&std::fs::read_to_string(&f[5..]).unwrap());
            let q = queries.swap_remove(size);
            eprintln!("query {}", q.name);
            (spec, Query { rels: vec![(vec![q.v], q.bad.into_iter().map(|r| vec![r]).collect())], budget: given })
        }
        _ => panic!("unknown family {family}"),
    }
}

/// Every environment the query admits, lazily when there is no budget.
fn envs(spec: &Spec, query: &Query) -> Box<dyn Iterator<Item = u64>> {
    match query.budget {
        Some(_) => Box::new(query.envs(spec.bits).into_iter()),
        None => Box::new(0..=((1u128 << spec.bits) - 1) as u64),
    }
}

/// Each router's incoming edges.
fn incoming(spec: &Spec) -> Vec<Vec<usize>> {
    let mut into = vec![Vec::new(); spec.origin.len()];
    for (i, e) in spec.edges.iter().enumerate() {
        into[e.dst].push(i);
    }
    into
}

/// Asynchronous forward simulation in router order (each update reads the current state) from
/// the origins: a stable state, or `None` if a sweep still changes after `n * (top + 1)` sweeps.
fn simulate(spec: &Spec, into: &[Vec<usize>], env: u64) -> Option<Vec<usize>> {
    let mut state = spec.origin.clone();
    for _ in 0..=spec.origin.len() * (spec.top + 1) {
        let mut changed = false;
        for (v, edges) in into.iter().enumerate() {
            let best = edges.iter().fold(spec.origin[v], |m, &i| {
                let e = &spec.edges[i];
                m.min(spec.transfer(e, env, state[e.src]))
            });
            changed |= best != state[v];
            state[v] = best;
        }
        if !changed {
            return Some(state);
        }
    }
    None
}

/// Every query of a spec file at once: `fwd-all` simulates each admitted environment once and
/// evaluates every query on its stable state.
fn all(path: &str, engine: &str, budget: Option<u32>) {
    let (spec, named) = Spec::parse(&std::fs::read_to_string(path).unwrap());
    let query = Query { rels: Vec::new(), budget };
    let start = Instant::now();
    let mut sat = vec![false; named.len()];
    match engine {
        "fwd-all" => {
            let into = incoming(&spec);
            for env in envs(&spec, &query) {
                let s = simulate(&spec, &into, env).expect("spec diverges");
                for (q, hit) in named.iter().zip(&mut sat) {
                    *hit |= q.bad.contains(&s[q.v]);
                }
            }
        }
        "bits-all" => {
            // One query-free root propagation answers every query whose bad ranks the source
            // cannot select; only the rest are searched, each from a copy of the shared problem.
            let base = spec.problem(&query, Env::Bits);
            let root = base.root().expect("the network has no stable state within the budget");
            let mut searched = 0;
            for (q, hit) in named.iter().zip(&mut sat) {
                let v = spec.bits as usize + q.v;
                if q.bad.iter().any(|&r| root[v][r]) {
                    searched += 1;
                    let mut problem = base.clone();
                    problem.order = Order::First;
                    problem.factors.push(Rc::new(Factor { vars: vec![v], rows: q.bad.iter().map(|&r| vec![r]).collect() }));
                    *hit = problem.solve().0.is_some();
                }
            }
            eprintln!("searched={searched}");
        }
        _ => panic!("unknown all-queries engine {engine}"),
    }
    let answers: String = sat.iter().map(|&b| if b { '1' } else { '0' }).collect();
    println!(
        "file={path} engine={engine} queries={} sat={} total_ms={:.1} answers={answers}",
        named.len(), sat.iter().filter(|&&b| b).count(), start.elapsed().as_secs_f64() * 1e3,
    );
}

/// One family query on the lifted engine.
fn sym_one(family: &str, size: usize, spec: &Spec, query: &Query, engine: &str) {
    let start = Instant::now();
    let s = sym::Spec::from_scenario(spec);
    // Each relation must be a product of per-router rank sets; its factors restrict one state.
    let mut parts = Vec::new();
    for (vars, rows) in &query.rels {
        let sets: Vec<Vec<usize>> = (0..vars.len())
            .map(|j| {
                let mut xs: Vec<usize> = rows.iter().map(|r| r[j]).collect();
                xs.sort_unstable();
                xs.dedup();
                xs
            })
            .collect();
        assert_eq!(sets.iter().map(Vec::len).product::<usize>(), rows.len(), "the lifted engine takes product relations");
        parts.extend(vars.iter().zip(sets).map(|(&v, bad)| sym::Query { name: String::new(), v, bad, attr: Vec::new() }));
    }
    let mut eng = sym::Engine::new(&s);
    let live = eng.budget(query.budget);
    let built = start.elapsed();
    let found = if engine == "sym-fwd" {
        let fwd = eng.forward(live, s.origin.len() * (s.top + 1) + 1);
        eprintln!("diverging={:.3e}", eng.bdd.density(fwd.changing));
        parts.iter().fold(hybrid_search::bdd::TRUE, |f, q| {
            let h = eng.hits(&fwd.state, q);
            eng.bdd.and(f, h)
        })
    } else {
        let mut st = eng.start(live);
        for q in &parts {
            eng.restrict(&mut st, q);
        }
        eng.search(st, engine == "sym")
    };
    println!(
        "family={family} size={size} routers={} edges={} bits={} routes={} engine={engine} sat={} frac={:.3e} build_ms={:.1} total_ms={:.1} nodes={} stats={:?}",
        s.origin.len(), s.edges.len(), s.bits, s.top + 1, found != hybrid_search::bdd::FALSE, eng.bdd.density(found),
        built.as_secs_f64() * 1e3, start.elapsed().as_secs_f64() * 1e3, eng.bdd.size(), eng.stats,
    );
}

/// Per satisfiable query, the quantified questions its environment set answers. The failure
/// bits (`fail`) are the availability scenario and the other environment bits are inputs:
/// the fraction of all environments that violate, of availability scenarios where some input
/// violates and where every input does, and one violating scenario's present and absent actors
/// (a BDD path; unlisted actors are unconstrained).
fn report(eng: &mut sym::Engine, queries: &[sym::Query], answers: &[hybrid_search::bdd::Node]) {
    let spec = eng.spec;
    let inputs: Vec<(u32, bool)> = (0..spec.bits).filter(|i| !spec.fail.contains(i)).map(|i| (eng.level(i), true)).collect();
    let cube = eng.bdd.cube(&inputs);
    for (q, &a) in queries.iter().zip(answers).filter(|(_, a)| **a != hybrid_search::bdd::FALSE) {
        let some = eng.bdd.exists(a, cube);
        let every = eng.bdd.forall(a, cube);
        let path = eng.bdd.witness(some).unwrap();
        let actors = |value: bool| -> Vec<u32> {
            spec.fail.iter().copied().filter(|&i| path.contains(&(eng.level(i), value))).collect()
        };
        // One violating environment in full: the set bits of a path of `a`, others clear.
        let path = eng.bdd.witness(a).unwrap();
        let set: Vec<u32> = (0..spec.bits).filter(|&i| path.contains(&(eng.level(i), true))).collect();
        eprintln!(
            "query={} violating={:.3e} some-input={:.3e} every-input={:.3e} present={:?} absent={:?} witness={set:?}",
            q.name, eng.bdd.density(a), eng.bdd.density(some), eng.bdd.density(every), actors(true), actors(false),
        );
    }
}

/// Every query of a spec file on the lifted engine: `sym-all` (the hybrid: forward rounds and
/// one query-free root propagation, searching only what they leave open; `sym-sets-all` also
/// computes every query's full environment set and reports on it), `sym-fwd-all`
/// (forward rounds only, complete on increasing specs), and `sym-search-all` (root propagation
/// and search, without forward rounds).
fn sym_all(path: &str, engine: &str, budget: Option<u32>) {
    let start = Instant::now();
    let (spec, queries) = sym::Spec::parse(&std::fs::read_to_string(path).unwrap());
    let mut eng = sym::Engine::new(&spec);
    let live = eng.budget(budget);
    let rounds = spec.origin.len() * (spec.top + 1) + 1;
    let fwd = (engine != "sym-search-all").then(|| eng.forward(live, rounds));
    if let Some(f) = &fwd {
        eprintln!("diverging={:.3e} tied={:.3e}", eng.bdd.density(f.changing), eng.bdd.density(f.tied));
    }
    let sat: Vec<bool> = if let (Some(f), "sym-fwd-all") = (&fwd, engine) {
        queries.iter().map(|q| eng.hits(&f.state, q) != hybrid_search::bdd::FALSE).collect()
    } else {
        let root = eng.start(live);
        let root = eng.propagate(root);
        let sets = engine == "sym-sets-all";
        let answers: Vec<_> = queries.iter().map(|q| eng.answer(root.as_ref(), fwd.as_ref(), q, !sets)).collect();
        if sets {
            report(&mut eng, &queries, &answers);
        }
        answers.iter().map(|&a| a != hybrid_search::bdd::FALSE).collect()
    };
    let answers: String = sat.iter().map(|&b| if b { '1' } else { '0' }).collect();
    println!(
        "file={path} engine={engine} bits={} routes={} queries={} sat={} total_ms={:.1} nodes={} stats={:?} answers={answers}",
        spec.bits, spec.top + 1, queries.len(), sat.iter().filter(|&&b| b).count(),
        start.elapsed().as_secs_f64() * 1e3, eng.bdd.size(), eng.stats,
    );
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    let engine = args.get(5).map_or("table", String::as_str);
    let budget = args.get(6).map(|b| b.parse().unwrap());
    if engine.starts_with("sym") && engine.ends_with("-all") {
        return sym_all(&args[1][5..], engine, budget);
    }
    if engine.ends_with("-all") {
        return all(&args[1][5..], engine, budget);
    }
    let (family, size, bits, seed) = (&args[1], args[2].parse().unwrap(), args[3].parse().unwrap(), args[4].parse().unwrap());
    let (spec, query) = build(family, size, bits, seed, budget);
    if let Ok(path) = std::env::var("DUMP") {
        std::fs::write(path, spec.text(&query)).unwrap();
    }
    if engine.starts_with("sym") {
        return sym_one(family, size, &spec, &query, engine);
    }
    let start = Instant::now();
    let (found, stats, built) = match engine {
        "table" => {
            let (network, factors) = spec.to_table(&query);
            let built = start.elapsed();
            let result = network.solve(&factors);
            if let Some(w) = &result.witness {
                assert!(network.check(&factors, w), "engine witness fails check");
            }
            (result.witness.map(|w| (w.environment as u64, w.routes)), format!("{:?}", result.stats), built)
        }
        "fwd" => {
            // Forward enumeration: one simulation per admitted environment. It sees one stable
            // state per environment, so it is complete only for increasing specs.
            let into = incoming(&spec);
            let mut diverged = 0;
            let found = envs(&spec, &query).find_map(|env| match simulate(&spec, &into, env) {
                Some(s) => query.holds(&s).then_some((env, s)),
                None => {
                    diverged += 1;
                    None
                }
            });
            (found, format!("diverged={diverged}"), start.elapsed())
        }
        _ => {
            let env = if engine == "enum" { Env::Enumerated } else { Env::Bits };
            let mut problem = spec.problem(&query, env);
            if engine.contains("env-first") {
                problem.order = Order::First;
            }
            if engine.contains("lazy") {
                problem.order = Order::Lazy;
            }
            problem.select = !engine.contains("no-select");
            problem.bounds = !engine.contains("no-bounds");
            let built = start.elapsed();
            let (found, stats) = problem.solve();
            (found.map(|a| spec.decode(env, &a)), format!("{stats:?}"), built)
        }
    };
    let total = start.elapsed();
    if let Some((x, routes)) = &found {
        assert!(query.admits(spec.bits, *x) && spec.stable(*x, routes) && query.holds(routes), "witness is not a stable query answer");
    }
    let envs = query.count(spec.bits) as f64;
    let space = ((spec.top + 1) as f64).powi(spec.origin.len() as i32) * envs;
    let (oracle, kind) = if envs > 1e6 {
        (None, "none")
    } else if spec.increasing() {
        (Some(scenario::increasing_oracle(&spec, &query).is_some()), "sync")
    } else if space <= 1e8 {
        (Some(scenario::brute_oracle(&spec, &query).is_some()), "brute")
    } else {
        (None, "none")
    };
    // Forward enumeration may miss answers in other stable states of a non-increasing spec.
    let complete = engine != "fwd" || spec.increasing();
    assert!(!complete || oracle.is_none_or(|o| o == found.is_some()), "engine disagrees with the {kind} oracle");
    println!(
        "family={family} size={size} routers={} edges={} bits={} routes={} engine={engine} sat={} oracle={kind} agree={} build_ms={:.1} total_ms={:.1} stats={stats}",
        spec.origin.len(), spec.edges.len(), spec.bits, spec.top + 1, found.is_some(),
        oracle.map_or("-", |o| if o == found.is_some() { "yes" } else { "no" }),
        built.as_secs_f64() * 1e3, total.as_secs_f64() * 1e3,
    );
}
