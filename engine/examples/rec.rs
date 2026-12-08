//! `rec SPEC project|decide [none|BUDGET] [QUERY]`: answers a record spec's queries.
//!
//! One line per query: name, kind, mode, answer (`sat`/`unsat`), environment count and
//! FNV-1a hash (project only), milliseconds, and the plan's statistics.

use std::time::Instant;

use hybrid_search::net::Net;
use hybrid_search::rec::{self, Plan};

fn main() {
    let args: Vec<String> = std::env::args().collect();
    if args.len() < 3 {
        eprintln!("usage: rec SPEC project|decide [none|BUDGET] [QUERY]");
        std::process::exit(2);
    }
    let start = Instant::now();
    let net = Net::parse(&std::fs::read_to_string(&args[1]).expect("spec must be readable"));
    let budget = args.get(3).filter(|b| *b != "none").map(|b| b.parse().expect("budget"));
    let plan = Plan::new(&net);
    // `HYBRID_NEED` selects earlier evaluation modes for comparisons (see `rec::Need`).
    let directed = match std::env::var("HYBRID_NEED").as_deref() {
        Ok("all") => rec::Need::All,
        Ok("goals") => rec::Need::Goals,
        _ => rec::Need::Floor,
    };
    let parse_ms = start.elapsed().as_secs_f64() * 1e3;
    let worse = plan.worse.iter().filter(|&&w| w).count();
    let cut = plan.cut.iter().filter(|&&c| c).count();
    println!("# cuts {}", (0..net.routers).filter(|&v| plan.cut[v]).map(|v| v.to_string()).collect::<Vec<_>>().join(" "));
    println!("# plan routers={} edges={} worsening={worse} cut={cut} width={} env={} setup_ms={parse_ms:.1}", net.routers, net.edges.len(), net.schema.width, net.env);
    for q in net.queries.iter().filter(|q| args.get(4).is_none_or(|n| *n == q.name)) {
        let t = Instant::now();
        let kind = if q.no { "no" } else { "some" };
        match args[2].as_str() {
            "project" => {
                let a = rec::project(&net, &plan, q, budget, directed);
                let ms = t.elapsed().as_secs_f64() * 1e3;
                let (count, hash) = rec::summary(&a.bdd, a.set, net.env);
                let st = &a.stats;
                println!(
                    "{}\t{kind}\tproject\t{}\t{count}\t{}\t{ms:.1}\trelevant={} live={} goal_nodes={} cut={} guess_bits={} rounds={} join={} peak={} ms={:.1}/{:.1}/{:.1} made={}/{}/{} left={:.2e} bounds={} live2={}",
                    q.name,
                    if count > 0.0 { "sat" } else { "unsat" },
                    hash.map_or("-".into(), |h| format!("{h:016x}")),
                    st.relevant, st.live, st.goal_nodes, st.cut, st.guess_bits, st.rounds, st.join, st.peak,
                    st.ms[0], st.ms[1], st.ms[2], st.made[0], st.made[1], st.made[2], st.left, st.bounds, st.live2
                );
            }
            "decide" if q.no => println!("{}\t{kind}\tdecide\tskip\t-\t-\t0", q.name),
            "decide" => {
                let (w, st) = rec::decide(&net, &plan, q, budget, directed);
                // `REC_KEYS=1`: the key of every cut router in the witness, for candidate
                // generation (`pilot/candidates.py`).
                if let (Some(w), true) = (&w, std::env::var("REC_KEYS").is_ok()) {
                    let sch = &net.schema;
                    for v in (0..net.routers).filter(|&v| plan.cut[v]) {
                        let r = &w.state[v];
                        let vals: Vec<String> = sch.key.iter().map(|&(f, _)| (0..sch.widths[f]).map(|i| (r[sch.bit(f, i)] as u64) << i).sum::<u64>().to_string()).collect();
                        println!("key\t{v}\t{}", if r[0] { vals.join(" ") } else { "none".into() });
                    }
                }
                let ms = t.elapsed().as_secs_f64() * 1e3;
                println!(
                    "{}\t{kind}\tdecide\t{}\t-\t-\t{ms:.1}\trelevant={} live={} goal_nodes={} wires={} cnf_vars={} cnf_clauses={} solver_ms={:.1} peak={} ms={:.1}/{:.1}",
                    q.name,
                    if w.is_some() { "sat" } else { "unsat" },
                    st.relevant, st.live, st.goal_nodes, st.guess_bits, st.sat.vars, st.sat.clauses, st.sat.solver.as_secs_f64() * 1e3, st.peak,
                    st.ms[0], st.ms[1]
                );
            }
            m => panic!("unknown mode {m}"),
        }
    }
}
