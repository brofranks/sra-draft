//! `ask SPEC [none|BUDGET] [QUERY]`: answers a record spec's queries backward.
//!
//! One line per query: name, kind, `ask`, answer, environment count and FNV-1a hash,
//! milliseconds, and statistics. `HYBRID_ASK` lists optional steps (`up`, `lazy`, `factor`, `canon`, `split`, `pin`, `care`, `need`, `wide`, `sum`, `joint`, `prod`, `min`, `bits`, `mid`, `reach`, `narrow`, `bucket`), and
//! `HYBRID_CHECK=1` compares every answer set with the forward record engine.

use std::time::Instant;

use hybrid_search::ask::{self, Ask, Opts};
use hybrid_search::net::Net;
use hybrid_search::rec::{self, Plan};

fn run() {
    let args: Vec<String> = std::env::args().collect();
    if args.len() < 2 {
        eprintln!("usage: ask SPEC [none|BUDGET] [QUERY]");
        std::process::exit(2);
    }
    let net = Net::parse(&std::fs::read_to_string(&args[1]).expect("spec must be readable"));
    let budget = args.get(2).filter(|b| *b != "none").map(|b| b.parse().expect("budget"));
    let plan = Plan::new(&net);
    let flags = std::env::var("HYBRID_ASK").unwrap_or_default();
    let opts = Opts { up: flags.contains("up"), lazy: flags.contains("lazy"), factor: flags.contains("factor"), canon: flags.contains("canon"), split: flags.contains("split"), pin: flags.contains("pin"), care: flags.contains("care"), need: flags.contains("need"), wide: flags.contains("wide"), sum: flags.contains("sum"), joint: flags.contains("joint"), prod: flags.contains("prod"), min: flags.contains("min"), bits: flags.contains("bits"), mid: flags.contains("mid"), reach: flags.contains("reach"), bucket: flags.contains("bucket"), narrow: flags.contains("narrow") };
    let check = std::env::var("HYBRID_CHECK").is_ok();
    let cut = plan.cut.iter().filter(|&&c| c).count();
    println!("# ask routers={} edges={} cut={cut} width={} env={} opts={flags}", net.routers, net.edges.len(), net.schema.width, net.env);
    let mut bad = false;
    for q in net.queries.iter().filter(|q| args.get(3).is_none_or(|n| *n == q.name)) {
        let t = Instant::now();
        let mut a = Ask::new(&net, &plan, opts, budget);
        // `HYBRID_KEYS=FILE`: proved-complete candidate keys per cut router.
        if let Ok(path) = std::env::var("HYBRID_KEYS") {
            let mut keys: std::collections::BTreeMap<usize, Vec<Vec<u64>>> = Default::default();
            for l in std::fs::read_to_string(&path).expect("keys must be readable").lines() {
                let w: Vec<u64> = l.split_whitespace().map(|x| x.parse().expect("number")).collect();
                keys.entry(w[0] as usize).or_default().push(w[1..].to_vec());
            }
            for v in (0..net.routers).filter(|&v| plan.cut[v]) {
                a.candidates(v, keys.get(&v).map_or(&[][..], |k| &k[..]));
            }
        }
        let set = if opts.joint { a.joint(q, budget) } else { a.query(q, budget) };
        let ms = t.elapsed().as_secs_f64() * 1e3;
        let (count, hash) = rec::summary(&a.bdd, set, net.env);
        let st = a.stats.clone();
        let verdict = if check {
            let f = rec::project(&net, &plan, q, budget, rec::Need::Goals);
            let want = ask::copy(&f.bdd, f.set, &mut a.bdd);
            let diff = a.bdd.xor(set, want);
            match a.bdd.witness(diff) {
                None => " check=ok".to_string(),
                Some(w) => {
                    bad = true;
                    format!(" check=DIFF at {:?} forward_count={}", w, rec::summary(&f.bdd, f.set, net.env).0)
                }
            }
        } else {
            String::new()
        };
        println!(
            "{}\t{}\task\t{}\t{count}\t{}\t{ms:.1}\tasks={} hits={} goals={} up={} keys={} live={} depth={} pred={} redo={} grown={} split={} terms={} cut={} peak={} asked={:.0}/{:.1} answer={}/{:.0} ms={} made={}{verdict}",
            q.name,
            if q.no { "no" } else { "some" },
            if count > 0.0 { "sat" } else { "unsat" },
            hash.map_or("-".into(), |h| format!("{h:016x}")),
            st.asks, st.hits, st.goals, st.up, st.keys, st.live, st.depth, st.pred, st.redo, st.grown, st.split, st.terms, st.cut, st.peak, st.asked, st.asked_sum / st.goals.max(1) as f64, st.answer, st.answer_sum as f64 / st.goals.max(1) as f64, st.ms.iter().map(|m| format!("{m:.0}")).collect::<Vec<_>>().join("/"), st.made.iter().map(|m| (m / 1000).to_string()).collect::<Vec<_>>().join("/")
        );
    }
    if bad {
        std::process::exit(1);
    }
}

fn main() {
    std::thread::Builder::new().stack_size(1 << 30).spawn(run).unwrap().join().unwrap();
}
