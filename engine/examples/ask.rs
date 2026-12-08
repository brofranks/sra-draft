//! `ask SPEC [none|BUDGET] [QUERY]`: answers a record spec's queries backward.
//!
//! One line per query: name, kind, `ask`, answer, environment count and FNV-1a hash,
//! milliseconds, and statistics. `HYBRID_ASK` lists optional steps (`up`, `lazy`, `factor`, `canon`, `split`, `pin`, `care`, `need`, `wide`, `sum`, `joint`, `prod`, `min`, `bits`, `mid`, `reach`, `narrow`, `bucket`), and
//! `HYBRID_CHECK=1` compares every answer set with the forward record engine.
//!
//! `HYBRID_SHARE=1` answers every query from one goal table. `HYBRID_NEXT=SPEC` then edits
//! the network into `SPEC` (same routers, origins, and edges in the same order) in that
//! table and answers the queries again: one `# edit` line with the origins and edges that
//! differ, what became of the table, and the goals answered again, then per query a `warm`
//! line with the new answer, its time, the time and agreement of a fresh table (`cold`),
//! and the count of environments whose answer the edit changed (`diff`).
//!
//! `HYBRID_PLACE` fixes the variable order: unset, environment bits come before route
//! variables; `beside` puts each environment bit that an origin binds to a key bit beside
//! that key bit; `last` puts every environment bit after the route variables. The forward
//! comparison of `HYBRID_CHECK` uses the same order. `HYBRID_CUBE="e3 !e7 ..."` answers
//! within that cube of environments only.

use std::time::Instant;

use hybrid_search::ask::{self, Ask, Opts};
use hybrid_search::net::Net;
use hybrid_search::rec::{self, Plan};

/// A fresh table, with the candidate keys of `HYBRID_KEYS=FILE` (proved complete per cut
/// router) when set, and the key pairs of `HYBRID_PAIRS=FILE` (proved complete per two cut
/// routers, `v w : key ; key` with `-` for no route).
fn fresh<'a>(net: &'a Net, plan: &Plan, opts: Opts, budget: Option<usize>, keys: &str) -> Ask<'a> {
    let mut a = Ask::new(net, plan, opts, budget);
    if let Ok(path) = std::env::var(keys) {
        let mut keys: std::collections::BTreeMap<usize, Vec<Vec<u64>>> = Default::default();
        for l in std::fs::read_to_string(&path).expect("keys must be readable").lines() {
            let w: Vec<u64> = l.split_whitespace().map(|x| x.parse().expect("number")).collect();
            keys.entry(w[0] as usize).or_default().push(w[1..].to_vec());
        }
        for v in (0..net.routers).filter(|&v| plan.cut[v]) {
            a.candidates(v, keys.get(&v).map_or(&[][..], |k| &k[..]));
        }
    }
    if let Ok(path) = std::env::var("HYBRID_PAIRS") {
        let mut pairs: std::collections::BTreeMap<(usize, usize), Vec<[Option<Vec<u64>>; 2]>> = Default::default();
        for l in std::fs::read_to_string(&path).expect("pairs must be readable").lines() {
            let (at, held) = l.split_once(" : ").expect("`v w : key ; key`");
            let at: Vec<usize> = at.split_whitespace().map(|x| x.parse().expect("router")).collect();
            let mut held = held.split(';').map(|k| (k.trim() != "-").then(|| k.split_whitespace().map(|x| x.parse().expect("number")).collect()));
            pairs.entry((at[0], at[1])).or_default().push([held.next().unwrap(), held.next().unwrap()]);
        }
        for ((v, w), list) in pairs {
            a.pairs(v, w, &list);
        }
    }
    a
}

fn run() {
    let args: Vec<String> = std::env::args().collect();
    if args.len() < 2 {
        eprintln!("usage: ask SPEC [none|BUDGET] [QUERY]");
        std::process::exit(2);
    }
    let net = Net::parse(&std::fs::read_to_string(&args[1]).expect("spec must be readable"));
    let budget = args.get(2).filter(|b| *b != "none").map(|b| b.parse().expect("budget"));
    // `HYBRID_PLACE=beside`: environment bits bound to key bits get levels beside them.
    // `HYBRID_PLACE=last`: every environment bit comes after every route variable.
    if let Ok(how) = std::env::var("HYBRID_PLACE") {
        hybrid_search::route::place(&net, how != "last");
    }
    let plan = Plan::new(&net);
    let flags = std::env::var("HYBRID_ASK").unwrap_or_default();
    let opts = Opts { up: flags.contains("up"), lazy: flags.contains("lazy"), factor: flags.contains("factor"), canon: flags.contains("canon"), split: flags.contains("split"), pin: flags.contains("pin"), care: flags.contains("care"), need: flags.contains("need"), wide: flags.contains("wide"), sum: flags.contains("sum"), joint: flags.contains("joint"), prod: flags.contains("prod"), min: flags.contains("min"), bits: flags.contains("bits"), mid: flags.contains("mid"), reach: flags.contains("reach"), bucket: flags.contains("bucket"), narrow: flags.contains("narrow") };
    let check = std::env::var("HYBRID_CHECK").is_ok();
    let cut = plan.cut.iter().filter(|&&c| c).count();
    println!("# ask routers={} edges={} cut={cut} width={} env={} opts={flags}", net.routers, net.edges.len(), net.schema.width, net.env);
    let mut bad = false;
    let next = std::env::var("HYBRID_NEXT").ok().map(|p| Net::parse(&std::fs::read_to_string(&p).expect("spec must be readable")));
    let share = next.is_some() || std::env::var("HYBRID_SHARE").is_ok();
    let queries: Vec<_> = net.queries.iter().filter(|q| args.get(3).is_none_or(|n| *n == q.name)).collect();
    let mut a = fresh(&net, &plan, opts, budget, "HYBRID_KEYS");
    let mut sets = Vec::new();
    for (i, q) in queries.iter().enumerate() {
        let t = Instant::now();
        if !share && i > 0 {
            a = fresh(&net, &plan, opts, budget, "HYBRID_KEYS");
        }
        let set = if opts.joint { a.joint(q, budget) } else { a.query(q, budget) };
        let ms = t.elapsed().as_secs_f64() * 1e3;
        sets.push(set);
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
    if let Some(next) = &next {
        let t = Instant::now();
        let plan = Plan::new(next);
        let planned = t.elapsed().as_secs_f64() * 1e3;
        // Milliseconds in the engine's own phases, without the driver's bookkeeping.
        let work = |a: &Ask| a.stats.ms[..8].iter().sum::<f64>();
        let (redo, same, worked) = (a.stats.redo, a.stats.same, work(&a));
        let t = Instant::now();
        let (changed, table) = a.edit(next, &plan, budget);
        if table != "kept" {
            // The store was kept, so the old answers still stand; the candidate keys of
            // the old network do not.
            assert!(std::env::var("HYBRID_KEYS").is_err(), "candidate keys must be proved again after this edit");
        }
        let (redo, same, worked) = if table == "kept" { (redo, same, worked) } else { (0, 0, 0.0) };
        println!("# edit changed={changed} table={table} plan_ms={planned:.1} edit_ms={:.1} work_ms={:.1} redo={} same={} goals={}", t.elapsed().as_secs_f64() * 1e3, work(&a) - worked, a.stats.redo - redo, a.stats.same - same, a.goals());
        for (q, &old) in queries.iter().zip(&sets) {
            let (redo, same, worked) = (a.stats.redo, a.stats.same, work(&a));
            let t = Instant::now();
            let set = a.query(q, budget);
            let warm = t.elapsed().as_secs_f64() * 1e3;
            let t = Instant::now();
            let mut c = fresh(next, &plan, opts, budget, "HYBRID_NEXT_KEYS");
            let want = c.query(q, budget);
            let cold = t.elapsed().as_secs_f64() * 1e3;
            let want = ask::copy(&c.bdd, want, &mut a.bdd);
            bad |= want != set;
            let (count, hash) = rec::summary(&a.bdd, set, net.env);
            let moved = a.bdd.xor(old, set);
            println!(
                "{}\t{}\twarm\t{}\t{count}\t{}\t{warm:.1}\tcold_ms={cold:.1} check={} diff={} work_ms={:.1} redo={} same={} goals={} cold_goals={} cold_redo={}",
                q.name,
                if q.no { "no" } else { "some" },
                if count > 0.0 { "sat" } else { "unsat" },
                hash.map_or("-".into(), |h| format!("{h:016x}")),
                if want == set { "ok" } else { "DIFF" },
                rec::summary(&a.bdd, moved, net.env).0,
                work(&a) - worked,
                a.stats.redo - redo,
                a.stats.same - same,
                a.stats.goals,
                c.stats.goals,
                c.stats.redo
            );
        }
    }
    if bad {
        std::process::exit(1);
    }
}

fn main() {
    std::thread::Builder::new().stack_size(1 << 30).spawn(run).unwrap().join().unwrap();
}
