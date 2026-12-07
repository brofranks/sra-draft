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
    let parse_ms = start.elapsed().as_secs_f64() * 1e3;
    let worse = plan.worse.iter().filter(|&&w| w).count();
    let cut = plan.cut.iter().filter(|&&c| c).count();
    println!("# plan routers={} edges={} worsening={worse} cut={cut} width={} env={} setup_ms={parse_ms:.1}", net.routers, net.edges.len(), net.schema.width, net.env);
    for q in net.queries.iter().filter(|q| args.get(4).is_none_or(|n| *n == q.name)) {
        let t = Instant::now();
        let kind = if q.no { "no" } else { "some" };
        match args[2].as_str() {
            "project" => {
                let a = rec::project(&net, &plan, q, budget);
                let ms = t.elapsed().as_secs_f64() * 1e3;
                let (count, hash) = rec::summary(&a.bdd, a.set, net.env);
                let st = &a.stats;
                println!(
                    "{}\t{kind}\tproject\t{}\t{count}\t{}\t{ms:.1}\trelevant={} cut={} guess_bits={} rounds={} join={} peak={}",
                    q.name,
                    if count > 0.0 { "sat" } else { "unsat" },
                    hash.map_or("-".into(), |h| format!("{h:016x}")),
                    st.relevant, st.cut, st.guess_bits, st.rounds, st.join, st.peak
                );
            }
            "decide" if q.no => println!("{}\t{kind}\tdecide\tskip\t-\t-\t0", q.name),
            "decide" => {
                let (w, st) = rec::decide(&net, &plan, q, budget);
                let ms = t.elapsed().as_secs_f64() * 1e3;
                println!(
                    "{}\t{kind}\tdecide\t{}\t-\t-\t{ms:.1}\trelevant={} wires={} cnf_vars={} cnf_clauses={} solver_ms={:.1} peak={}",
                    q.name,
                    if w.is_some() { "sat" } else { "unsat" },
                    st.relevant, st.guess_bits, st.sat.vars, st.sat.clauses, st.sat.solver.as_secs_f64() * 1e3, st.peak
                );
            }
            m => panic!("unknown mode {m}"),
        }
    }
}
