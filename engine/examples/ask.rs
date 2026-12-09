//! `ask SPEC [none|BUDGET] [QUERY]`: answers a record spec's queries backward.
//!
//! One line per query: name, kind, `ask`, answer, environment count and FNV-1a hash,
//! milliseconds, and statistics. `HYBRID_ASK` lists optional steps (`up`, `lazy`, `factor`, `canon`, `split`, `pin`, `care`, `need`, `wide`, `sum`, `joint`, `prod`, `min`, `bits`, `mid`, `reach`, `narrow`, `bucket`), and
//! `HYBRID_CHECK=1` compares every answer set with the forward record engine.
//!
//! `HYBRID_SHARE=1` answers every query from one goal table. An edit then replaces origins
//! and the cases of edges in that table and answers the queries again, either
//! `HYBRID_NEXT=SPEC` (one step: whatever differs in `SPEC`, which has the same origins and
//! edges at the same routers in the same order) or `HYBRID_PATCH=FILE` (a step per
//! `step NAME` line, followed by the replaced items in spec syntax, each `origin` and
//! `edge` line prefixed with `@INDEX`). Per step: an `# edit` line with what changed,
//! whether the plan stands (`fate`), what became of the table (`kept`, or rebuilt for the
//! `cut`, the `routes`, or the `lists`), and the goals answered again; per query a `warm`
//! line with the new answer, its time, the agreement and time of a fresh table for the
//! edited network (`cold`, one table per step; `HYBRID_UNCHECKED=1` skips it), and the
//! count of environments whose answer the step changed (`diff`); and a `# total` line with
//! the time from the patch to the last answer. A step named `revert...` must return the
//! answers of the unedited network (`base=`).
//!
//! `HYBRID_KEYS=FILE` (`router key...` lines) and `HYBRID_PAIRS=FILE` (`v w : key ; key`
//! lines, `-` for no route) restrict residual records to lists proved complete for the
//! network. An edit needs the lists proved for the edited network, `HYBRID_NEXT_KEYS` and
//! `HYBRID_NEXT_PAIRS`; the table is kept only if they are the same lists.
//!
//! `HYBRID_PLACE` fixes the variable order: unset, environment bits come before route
//! variables; `beside` puts each environment bit that an origin binds to a key bit beside
//! that key bit; `last` puts every environment bit after the route variables. The forward
//! comparison of `HYBRID_CHECK` uses the same order. `HYBRID_CUBE="e3 !e7 ..."` answers
//! within that cube of environments only.

use std::collections::{BTreeMap, HashMap};
use std::time::Instant;

use hybrid_search::ask::{self, Ask, Lists, Opts};
use hybrid_search::net::{Case, Net, Origin};
use hybrid_search::rec::{self, Plan};

fn text(path: &str) -> String {
    std::fs::read_to_string(path).unwrap_or_else(|e| panic!("{path} must be readable: {e}"))
}

/// The lists in the files that environment variables `keys` and `pairs` name.
fn lists(keys: &str, pairs: &str) -> Lists {
    let mut lists = Lists::default();
    if let Ok(path) = std::env::var(keys) {
        let mut all: BTreeMap<usize, Vec<Vec<u64>>> = BTreeMap::new();
        for l in text(&path).lines() {
            let w: Vec<u64> = l.split_whitespace().map(|x| x.parse().expect("number")).collect();
            all.entry(w[0] as usize).or_default().push(w[1..].to_vec());
        }
        lists.keys = Some(all);
    }
    if let Ok(path) = std::env::var(pairs) {
        for l in text(&path).lines() {
            let (at, held) = l.split_once(" : ").expect("`v w : key ; key`");
            let at: Vec<usize> = at.split_whitespace().map(|x| x.parse().expect("router")).collect();
            let mut held = held.split(';').map(|k| (k.trim() != "-").then(|| k.split_whitespace().map(|x| x.parse().expect("number")).collect()));
            lists.pairs.entry((at[0], at[1])).or_default().push([held.next().unwrap(), held.next().unwrap()]);
        }
    }
    lists
}

fn fresh<'a>(net: &'a Net, plan: &Plan, opts: Opts, budget: Option<usize>, lists: Lists) -> Ask<'a> {
    let mut a = Ask::new(net, plan, opts, budget);
    a.restrict(lists);
    a
}

/// One edit: the replaced cases of edges and the replaced origins, each with its index, and
/// the milliseconds it took to read.
struct Step {
    name: String,
    edges: Vec<(usize, Vec<Case>)>,
    origins: Vec<(usize, Origin)>,
    ms: f64,
}

/// The steps of a patch file for `net`.
fn steps(net: &Net, patch: &str) -> Vec<Step> {
    let mut raw: Vec<(String, Vec<usize>, Vec<usize>, String)> = Vec::new();
    for line in patch.lines().filter(|l| !l.trim().is_empty()) {
        if let Some(name) = line.strip_prefix("step") {
            raw.push((name.trim().into(), Vec::new(), Vec::new(), String::new()));
            continue;
        }
        let step = raw.last_mut().expect("a patch starts with `step NAME`");
        let item = match line.strip_prefix('@') {
            Some(rest) => {
                let (k, item) = rest.split_once(' ').expect("@INDEX item");
                let k = k.parse().expect("index");
                if item.starts_with("edge") { step.1.push(k) } else { step.2.push(k) }
                item
            }
            None => line,
        };
        step.3 += item;
        step.3.push('\n');
    }
    raw.into_iter()
        .map(|(name, es, os, body)| {
            let t = Instant::now();
            let (origins, edges) = net.fragment(&body);
            assert!(es.len() == edges.len() && os.len() == origins.len(), "every patched origin and edge carries its index");
            for (&k, e) in es.iter().zip(&edges) {
                assert!((e.src, e.dst) == (net.edges[k].src, net.edges[k].dst), "a patch keeps the endpoints of edge {k}");
            }
            let edges = es.into_iter().zip(edges.into_iter().map(|e| e.cases)).collect();
            Step { name, edges, origins: os.into_iter().zip(origins).collect(), ms: t.elapsed().as_secs_f64() * 1e3 }
        })
        .collect()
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
    let next = std::env::var("HYBRID_NEXT").ok().map(|p| Net::parse(&text(&p)));
    let patch = std::env::var("HYBRID_PATCH").ok().map(|p| text(&p));
    let share = next.is_some() || patch.is_some() || std::env::var("HYBRID_SHARE").is_ok();
    let queries: Vec<_> = net.queries.iter().filter(|q| args.get(3).is_none_or(|n| *n == q.name)).collect();
    let listed = lists("HYBRID_KEYS", "HYBRID_PAIRS");
    let mut a = fresh(&net, &plan, opts, budget, listed.clone());
    let mut sets = Vec::new();
    for (i, q) in queries.iter().enumerate() {
        let t = Instant::now();
        if !share && i > 0 {
            a = fresh(&net, &plan, opts, budget, listed.clone());
        }
        let set = if opts.joint { a.joint(q) } else { a.query(q) };
        let ms = t.elapsed().as_secs_f64() * 1e3;
        sets.push(set);
        a.sizes();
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
    let mut todo = Vec::new();
    if let Some(next) = &next {
        let t = Instant::now();
        let (edges, origins) = net.diff(next);
        todo.push(Step { name: "next".into(), edges, origins, ms: t.elapsed().as_secs_f64() * 1e3 });
    }
    if let Some(patch) = &patch {
        todo.extend(steps(&net, patch));
    }
    // The network after the steps so far, as replacements of the spec's origins and edges.
    let mut plan = plan;
    let (mut cases, mut born): (HashMap<usize, Vec<Case>>, HashMap<usize, Origin>) = Default::default();
    let current = |cases: &HashMap<usize, Vec<Case>>, born: &HashMap<usize, Origin>| -> &'static Net {
        let mut n = net.clone();
        cases.iter().for_each(|(&k, c)| n.edges[k].cases = c.clone());
        born.iter().for_each(|(&o, b)| n.origins[o] = b.clone());
        Box::leak(Box::new(n))
    };
    let checked = std::env::var("HYBRID_UNCHECKED").is_err();
    // Milliseconds in the engine's own phases, without the driver's bookkeeping.
    let work = |a: &Ask| a.stats.ms[..8].iter().sum::<f64>();
    for (n, step) in todo.iter().enumerate() {
        // The lists must be proved for the edited network before its table is used.
        let proved = if a.lists == Lists::default() {
            Lists::default()
        } else {
            assert!(next.is_some() && todo.len() == 1 && (std::env::var("HYBRID_NEXT_KEYS").is_ok() || std::env::var("HYBRID_NEXT_PAIRS").is_ok()), "lists must be proved again for the edited network (HYBRID_NEXT_KEYS, HYBRID_NEXT_PAIRS)");
            lists("HYBRID_NEXT_KEYS", "HYBRID_NEXT_PAIRS")
        };
        let (redo, same, worked) = (a.stats.redo, a.stats.same, work(&a));
        let t = Instant::now();
        let fate = plan.patch(&net, &step.edges, &step.origins);
        step.edges.iter().for_each(|(k, c)| drop(cases.insert(*k, c.clone())));
        step.origins.iter().for_each(|(o, b)| drop(born.insert(*o, b.clone())));
        let mut table = "kept";
        if fate != "kept" || proved != a.lists {
            let now = current(&cases, &born);
            let again = Plan::new(now);
            if proved != a.lists {
                table = "lists";
            } else if again.cut != plan.cut || (fate == "routes" && a.cuts() > 0) {
                table = fate;
            }
            plan = again;
            if table != "kept" {
                a.rebuild(now, &plan, proved.clone());
            }
        }
        let planned = t.elapsed().as_secs_f64() * 1e3;
        let t = Instant::now();
        if table == "kept" {
            a.patch(&step.edges, &step.origins);
        }
        let edited = t.elapsed().as_secs_f64() * 1e3;
        let (redo, same, worked) = if table == "kept" { (redo, same, worked) } else { (0, 0, 0.0) };
        println!(
            "# edit step={n} name={} changed={} fate={fate} table={table} read_ms={:.2} plan_ms={planned:.2} edit_ms={edited:.2} work_ms={:.2} redo={} same={} goals={} nodes={}",
            step.name,
            step.edges.len() + step.origins.len(),
            step.ms,
            work(&a) - worked,
            a.stats.redo - redo,
            a.stats.same - same,
            a.goals(),
            a.bdd.size()
        );
        if std::env::var("HYBRID_FINE").is_ok() {
            // Goals answered again although no change met the keys they asked: `stayed`
            // would be saved by a cutoff on asked keys; `changed` must be 0 for it to be sound.
            println!("# fine step={n} stayed={} changed={}", a.fine[1], a.fine[0]);
            a.fine = [0; 2];
        }
        let mut reference = checked.then(|| {
            let now = current(&cases, &born);
            (fresh(now, &Plan::new(now), opts, budget, proved.clone()), 0.0)
        });
        let (mut answered, mut base) = (0.0, true);
        for (q, &old) in queries.iter().zip(&sets) {
            let (redo, same, worked) = (a.stats.redo, a.stats.same, work(&a));
            let t = Instant::now();
            let set = a.query(q);
            let warm = t.elapsed().as_secs_f64() * 1e3;
            answered += warm;
            base &= set == old;
            let check = match &mut reference {
                Some((c, cold)) => {
                    let t = Instant::now();
                    let want = c.query(q);
                    *cold += t.elapsed().as_secs_f64() * 1e3;
                    let want = ask::copy(&c.bdd, want, &mut a.bdd);
                    bad |= want != set;
                    if want == set { "ok" } else { "DIFF" }
                }
                None => "-",
            };
            let (count, hash) = rec::summary(&a.bdd, set, net.env);
            let moved = a.bdd.xor(old, set);
            println!(
                "{}\t{}\twarm\t{}\t{count}\t{}\t{warm:.2}\tcheck={check} diff={} work_ms={:.2} redo={} same={} goals={}",
                q.name,
                if q.no { "no" } else { "some" },
                if count > 0.0 { "sat" } else { "unsat" },
                hash.map_or("-".into(), |h| format!("{h:016x}")),
                rec::summary(&a.bdd, moved, net.env).0,
                work(&a) - worked,
                a.stats.redo - redo,
                a.stats.same - same,
                a.goals()
            );
        }
        if step.name.starts_with("revert") {
            bad |= !base;
        }
        println!(
            "# total step={n} name={} table={table} ms={:.2} answers_ms={answered:.2} cold_ms={} cold_goals={} base={}",
            step.name,
            step.ms + planned + edited + answered,
            reference.as_ref().map_or("-".into(), |(_, cold)| format!("{cold:.1}")),
            reference.as_ref().map_or("-".into(), |(c, _)| c.goals().to_string()),
            if base { "yes" } else { "no" }
        );
    }
    if bad {
        std::process::exit(1);
    }
}

fn main() {
    std::thread::Builder::new().stack_size(1 << 30).spawn(run).unwrap().join().unwrap();
}
