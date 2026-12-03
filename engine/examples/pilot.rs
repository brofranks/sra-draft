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
//! Every query of a `file:` spec on the lifted engine over BDD guards: `sym-all`
//! ([`hybrid_search::solve::solve`]).
//!
//! The `sym-project` engine prints one exact environment count and hash per
//! named query, in file order, using the complete unspecialized spec.
//! On this branch it blocks complete SAT models. The `sym-project-lazy` and
//! `sym-project-cubes` modes print the same summary using selection search
//! and generalized SAT cubes. Their decision modes are `sym-lazy` and
//! `sym-cubes`. Both report counters for each query.

#[path = "pilot/projection.rs"]
mod projection;

use hybrid_search::retained::Method;

use std::rc::Rc;
use std::time::Instant;

use hybrid_search::scenario::{self, Env, Gr, Query, Rng, Spec};
use hybrid_search::search::{Factor, Order};
use hybrid_search::spec;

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

/// Every query of a spec file (`sym-all`): [`hybrid_search::solve::solve`] on every core.
fn sym_solve(path: &str, budget: Option<u32>, method: Method, engine: &str) {
    let start = Instant::now();
    let (spec, queries) = spec::Spec::parse(&std::fs::read_to_string(path).unwrap());
    let parsed = start.elapsed();
    let ms = |d: std::time::Duration| d.as_secs_f64() * 1e3;
    eprintln!("parse_ms={:.3}", ms(parsed));
    let start = Instant::now();
    let threads = std::thread::available_parallelism().map_or(1, |n| n.get());
    let sol = hybrid_search::solve::solve_with(&spec, &queries, budget, threads, method);
    if method != Method::Retained {
        for (q, stats) in queries.iter().zip(&sol.counters) { stats.report(&q.name); }
    }
    let answers: String = sol.answers.iter().map(|b| match b { Some(true) => '1', Some(false) => '0', None => '?' }).collect();
    for (q, a) in queries.iter().zip(&sol.answers) {
        if a.is_none() { eprintln!("query={} unknown_reason=no_absence_witness_in_small_probes", q.name); }
    }
    let refuted = sol.how.iter().filter(|h| h.starts_with(['f', 'b'])).count();
    eprintln!("how={}", sol.how.join(","));
    // Every satisfiable answer's witness is checked against the concrete semantics: its
    // environment is admitted, and its state is stable there and satisfies the query. A
    // `no` query's witness is its environment alone.
    let checking = Instant::now();
    let mut ok = 0;
    for (i, q) in queries.iter().enumerate().filter(|p| sol.answers[p.0] == Some(true)) {
        let (env, state) = sol.witness[i].as_ref().unwrap_or_else(|| panic!("query {} holds without a witness", q.name));
        let failed = spec.fail.iter().filter(|&&b| !env[b as usize]).count();
        assert!(spec.admits(env) && budget.is_none_or(|k| failed <= k as usize), "query {}: witness not admitted", q.name);
        assert!(q.no || spec.stable(env, state) && q.holds(state, spec.top), "query {}: witness fails the concrete check", q.name);
        ok += 1;
    }
    let stages: Vec<String> = sol.ms.iter().map(|(s, t)| format!("{s}:{t:.0}")).collect();
    let check_ms = ms(checking.elapsed());
    eprintln!("stages_ms={} check_ms={check_ms:.3} witnesses_ok={ok}", stages.join(","));
    let total = (parsed + start.elapsed()).as_secs_f64() * 1e3;
    let stages = sol.ms.iter().map(|(stage, time)| format!("{stage}_ms={time:.3}")).collect::<Vec<_>>().join(" ");
    let (setup, factor, witness) =
        (ms(sol.time.setup), ms(sol.time.factors), ms(sol.time.witness));
    let (cnf, sat_wall) = (ms(sol.time.cnf), ms(sol.time.sat_wall));
    let (vars, clauses) = (sol.time.cnf_vars, sol.time.cnf_clauses);
    let decode_check = witness + check_ms;
    println!(
        "file={path} engine={engine} bits={} routes={} queries={} refuted={refuted} groups={} asked={} threads={threads} sat={} parse_ms={:.3} total_ms={total:.1} peak={} answers={answers} witnesses_ok={ok} {stages} setup_ms={setup:.3} factor_ms={factor:.3} witness_ms={witness:.3} check_ms={check_ms:.3} cnf_ms={cnf:.3} sat_wall_ms={sat_wall:.3} cnf_vars={vars} cnf_clauses={clauses} decode_check_ms={decode_check:.3}",
        spec.bits, spec.top + 1, queries.len(), sol.groups, sol.asked, sol.answers.iter().filter(|&&b| b == Some(true)).count(),
        ms(parsed), sol.peak,
    );
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    let engine = args.get(5).map_or("table", String::as_str);
    let budget = args.get(6).map(|b| b.parse().unwrap());
    match engine {
        "sym-project" => return projection::run(&args[1][5..], budget, Method::Retained),
        "sym-project-lazy" => return projection::run(&args[1][5..], budget, Method::Lazy),
        "sym-project-cubes" => return projection::run(&args[1][5..], budget, Method::Cubes),
        "sym-all" => return sym_solve(&args[1][5..], budget, Method::Retained, engine),
        "sym-lazy" => return sym_solve(&args[1][5..], budget, Method::Lazy, engine),
        "sym-cubes" => return sym_solve(&args[1][5..], budget, Method::Cubes, engine),
        _ => (),
    }
    if engine.ends_with("-all") {
        return all(&args[1][5..], engine, budget);
    }
    let (family, size, bits, seed) = (&args[1], args[2].parse().unwrap(), args[3].parse().unwrap(), args[4].parse().unwrap());
    let (spec, query) = build(family, size, bits, seed, budget);
    if let Ok(path) = std::env::var("DUMP") {
        std::fs::write(path, spec.text(&query)).unwrap();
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
