//! `search SPEC [none|BUDGET] [QUERY]`: decides a record spec's queries by search modulo
//! routing, one line per query: name, kind, `search`, `sat`/`unsat`/`skip`, milliseconds, and
//! statistics. Every `sat` answer is certified by a concrete stable state.
//!
//! `SEARCH_KLEENE=1` turns off the two-completion bounds on monotone specs;
//! `SEARCH_PROBE=N` instead reports, over N sampled admitted environments with a fraction of
//! their bits kept, how much three-valued simulation knows; `SEARCH_CHECK=1` checks every
//! learned clause against a solution built from the backward engine's answer.

use std::time::Instant;

use hybrid_search::net::Net;
use hybrid_search::rec::Plan;
use hybrid_search::search::Search;

fn main() {
    let args: Vec<String> = std::env::args().collect();
    let net = Net::parse(&std::fs::read_to_string(&args[1]).expect("spec must be readable"));
    let budget = args.get(2).filter(|b| *b != "none").map(|b| b.parse().expect("budget"));
    let plan = Plan::new(&net);
    let cut = plan.cut.iter().filter(|&&c| c).count();
    let mono = hybrid_search::search::monotone(&net) && cut == 0;
    println!("# search routers={} edges={} cut={cut} width={} env={} bounds={mono}", net.routers, net.edges.len(), net.schema.width, net.env);
    for q in net.queries.iter().filter(|q| args.get(3).is_none_or(|n| *n == q.name)) {
        let kind = if q.no { "no" } else { "some" };
        if q.no && cut > 0 {
            println!("{}\t{kind}\tsearch\tskip\t0", q.name);
            continue;
        }
        let t = Instant::now();
        let mut s = Search::new(&net, &plan, q, budget);
        s.bounds &= std::env::var("SEARCH_KLEENE").is_err();
        if let Ok(n) = std::env::var("SEARCH_PROBE") {
            // Strength of three-valued simulation on sampled admitted environments, at
            // several fractions of assigned bits.
            let n: usize = n.parse().unwrap();
            let mut bdd = hybrid_search::bdd::Bdd::default();
            let h = hybrid_search::route::admitted(&mut bdd, &net, budget);
            let mut seed = 7u64;
            let mut rnd = || { seed = seed.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407); seed >> 33 };
            for p in [100u64, 90, 75, 50, 25] {
                let (mut va, mut wh, mut known, mut got) = (0.0, 0.0, 0, 0);
                while got < n {
                    let mut env: Vec<bool> = (0..net.env).map(|_| rnd() % 2 == 0).collect();
                    for &e in &net.fail { env[e as usize] = true; }
                    let k = budget.unwrap_or(net.fail.len());
                    for _ in 0..k { let i = rnd() as usize % net.fail.len().max(1); if !net.fail.is_empty() { env[net.fail[i] as usize] = false; } }
                    if !bdd.eval(h, |x| env[x as usize]) { continue; }
                    got += 1;
                    let part: Vec<Option<bool>> = env.iter().map(|&b| (rnd() % 100 < p).then_some(b)).collect();
                    let (v, w, qv) = s.strength(&part);
                    va += v; wh += w; known += qv.is_some() as usize;
                }
                println!("{}\tprobe p={p} valid_known={:.3} record_known={:.3} query_known={:.3}", q.name, va / n as f64, wh / n as f64, known as f64 / n as f64);
            }
            continue;
        }
        if std::env::var("SEARCH_CHECK").is_ok() {
            // A solution from an environment of the backward engine's answer, completed by
            // search with that environment fixed: every learned clause must admit it.
            use hybrid_search::ask::{Ask, Opts};
            let opts = Opts { bits: true, min: true, mid: true, need: true, prod: true, reach: true, bucket: true, ..Opts::default() };
            let mut a = Ask::new(&net, &plan, opts, budget);
            let set = a.query(q, budget);
            if let Some(cube) = a.bdd.witness(set) {
                let mut env = vec![false; net.env as usize];
                cube.into_iter().for_each(|(x, b)| env[x as usize] = b);
                let lits: Vec<(usize, bool)> = env.into_iter().enumerate().collect();
                let mut fixed = Search::new(&net, &plan, q, budget);
                assert!(fixed.run_from(&lits).is_some(), "search must complete an environment of the answer");
                s.truth = fixed.found;
            }
        }
        let w = s.run();
        let ms = t.elapsed().as_secs_f64() * 1e3;
        let st = &s.stats;
        println!(
            "{}\t{kind}\tsearch\t{}\t{ms:.1}\tdecisions={} conflicts={} sims={} evals={} learned_lits={} sim_ms={:.1}",
            q.name,
            if w.is_some() { "sat" } else { "unsat" },
            st.decisions, st.conflicts, st.sims, st.evals, st.learned_lits, st.ms_sim
        );
    }
}
