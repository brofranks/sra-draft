//! Runs the archived winner search on one attribute-free family query.
//!
//! Usage: lifted SPEC decision|projection none|BUDGET. Each conjunct restricts
//! the same state. Absence requires exhausting the positive search first.

#[path = "lifted/projection.rs"]
mod projection;

use std::fmt::Write;
use std::time::Instant;

use hybrid_search::bdd::FALSE;
use hybrid_search::sym::{Engine, Query, Spec};

fn main() {
    let args: Vec<_> = std::env::args().collect();
    let full = match args[2].as_str() {
        "projection" => true,
        "decision" => false,
        _ => panic!("expected decision or projection"),
    };
    let budget = (args[3] != "none").then(|| args[3].parse().expect("expected a failure budget"));
    let start = Instant::now();
    let text = std::fs::read_to_string(&args[1]).expect("the spec must be readable");
    let header: Vec<_> = text.lines().next().unwrap().split_whitespace().collect();
    assert!(header.starts_with(&["sym", "bits"]) && header[4] == "0", "expected an attribute-free sym family");
    let top: usize = header[6].parse().unwrap();
    let mut network = String::new();
    let mut query = None;
    for line in text.lines() {
        let words: Vec<_> = line.split_whitespace().collect();
        match words[0] {
            "case" => {
                let (guard, entries) = line.split_once(':').expect("a case needs a rank table");
                assert!(guard.split_whitespace().skip(1).all(|w| w.trim_start_matches('!').starts_with('e')),
                    "only a cube of environment literals is supported");
                let mut table = vec![top; top + 1];
                for entry in entries.split_whitespace() {
                    let (src, dst) = entry.split_once('>').expect("expected a sparse rank entry");
                    table[src.parse::<usize>().unwrap()] = dst.parse().unwrap();
                }
                write!(network, "{guard}:").unwrap();
                for r in table { write!(network, " {r}").unwrap(); }
                network.push('\n');
            }
            "query" => {
                assert!(query.is_none(), "one named query per run");
                let no = words.get(2) == Some(&"no");
                let mut atoms = Vec::new();
                let terms = &words[2 + usize::from(no)..];
                if !terms.is_empty() {
                    for atom in terms.split(|w| *w == "&") {
                        atoms.push(Query { name: String::new(), v: atom[0].parse().expect("expected a positive router atom"),
                            bad: atom[1..].iter().map(|r| r.parse().expect("expected a rank")).collect(), attr: Vec::new() });
                    }
                }
                query = Some((words[1], no, atoms));
            }
            _ => writeln!(network, "{line}").unwrap(),
        }
    }
    let (name, no, atoms) = query.expect("expected a named query");
    let (spec, _) = Spec::parse(&network);
    let mut eng = Engine::new(&spec);
    let live = eng.budget(budget);
    let mut state = eng.start(live);
    for atom in &atoms { eng.restrict(&mut state, atom); }
    let hit = eng.search(state, !full && !no);
    let answer = if no { eng.bdd.diff(live, hit) } else { hit };
    if full {
        let mut order: Vec<_> = (0..spec.bits).map(|i| (eng.level(i), i)).collect();
        order.sort_unstable();
        let (count, hash) = projection::summary(&eng.bdd, answer, &order);
        println!("projection=0 query={name} count={count} hash={hash:032x}");
    }
    println!("answers={} branches={} rank_splits={} leaves={} total_ms={:.3}",
        u8::from(answer != FALSE), eng.stats.winner_branches, eng.stats.rank_splits,
        eng.stats.leaves, start.elapsed().as_secs_f64() * 1e3);
}
