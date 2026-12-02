//! Native Z3 checks for routing residuals, with model bits in BDD level order.

use std::fs::{self, File, OpenOptions};
use std::io::{self, BufWriter, Seek, Write};
use std::os::unix::fs::OpenOptionsExt;
use std::process::{Command, Output};
use std::sync::atomic::{AtomicUsize, Ordering};
use std::time::Instant;

use crate::bdd::{Bdd, Node};
use crate::goal::{Answer, Times};
use crate::spec::Lit;

fn input<T>(emit: impl FnOnce(&mut BufWriter<&mut File>) -> io::Result<T>) -> (File, T) {
    static NEXT: AtomicUsize = AtomicUsize::new(0);
    let name = format!("hybrid-{}-{}", std::process::id(), NEXT.fetch_add(1, Ordering::Relaxed));
    let path = std::env::temp_dir().join(name);
    let mut file = OpenOptions::new().read(true).write(true).create_new(true).mode(0o600)
        .open(&path).expect("the solver input must open");
    // The inherited descriptor keeps the file alive even if a timeout kills the parent.
    fs::remove_file(path).expect("the open solver input must be unlinked");
    let mut writer = BufWriter::new(&mut file);
    let result = emit(&mut writer).expect("the solver input must be written");
    writer.flush().expect("the solver input must be flushed");
    drop(writer);
    file.rewind().expect("solver input must rewind");
    (file, result)
}

fn z3(file: File, args: &[&str]) -> Output {
    Command::new("/repos/.hybrid/venv/bin/z3").args(args).arg("/dev/stdin")
        .stdin(file).output().expect("z3 must run")
}

fn stdout(output: &Output) -> &str {
    assert!(output.status.success(), "z3 failed ({}): {}{}", output.status,
        String::from_utf8_lossy(&output.stderr), String::from_utf8_lossy(&output.stdout));
    std::str::from_utf8(&output.stdout).expect("z3 output must be UTF-8")
}

/// Solves the DIMACS conjunction, returning true BDD level bits on SAT.
pub fn solve(bdd: &Bdd, roots: &[Node], levels: u32, time: &mut Times) -> Answer {
    let start = Instant::now();
    let (file, (vars, clauses)) = input(|out| bdd.dimacs(roots, levels, out));
    time.cnf += start.elapsed();
    time.cnf_vars += vars;
    time.cnf_clauses += clauses;
    eprintln!("phase=sat_solver cnf_ms={:.3} cnf_vars={} cnf_clauses={}",
        time.cnf.as_secs_f64() * 1e3, time.cnf_vars, time.cnf_clauses);

    let start = Instant::now();
    let output = z3(file, &["-dimacs"]);
    time.sat_wall += start.elapsed();
    eprintln!("sat_wall_ms={:.3}", time.sat_wall.as_secs_f64() * 1e3);
    let start = Instant::now();
    let text = stdout(&output);
    match text.lines().find_map(|line| line.strip_prefix("s ")) {
        Some("UNSATISFIABLE") => Answer::Unsat,
        Some("SATISFIABLE") => {
            let mut path = Vec::new();
            let mut ended = false;
            for word in text.lines().filter_map(|line| line.strip_prefix("v ")).flat_map(str::split_whitespace) {
                let id: i64 = word.parse().expect("a model literal must be an integer");
                if id == 0 {
                    ended = true;
                    break;
                }
                if id > 0 && id <= i64::from(levels) {
                    path.push((id as u32 - 1, true));
                }
            }
            assert!(ended, "z3 must terminate its model with zero");
            time.witness += start.elapsed();
            Answer::Sat(path)
        }
        Some("UNKNOWN") => Answer::Unknown,
        _ => panic!("z3 must report a DIMACS result: {}", text.trim()),
    }
}

/// Finds an admitted environment with no satisfying internal valuation.
pub fn forall(bdd: &Bdd, admitted: Node, factors: &[Node], env: &[u32],
    internal: std::ops::Range<u32>, time: &mut Times) -> Answer {
    let start = Instant::now();
    let (file, ()) = input(|out| bdd.smt2(admitted, factors, env, internal, out));
    time.smt_export += start.elapsed();
    eprintln!("phase=forall_solver smt_export_ms={:.3}", time.smt_export.as_secs_f64() * 1e3);

    let start = Instant::now();
    let output = z3(file, &["-smt2", "-model"]);
    time.forall_wall += start.elapsed();
    eprintln!("forall_wall_ms={:.3}", time.forall_wall.as_secs_f64() * 1e3);
    let text = stdout(&output);
    let mut lines = text.lines();
    match lines.next() {
        Some("unsat") => Answer::Unsat,
        Some("unknown") => Answer::Unknown,
        Some("sat") => {
            // Only environment constants are declared. A named Boolean has
            // the model entry (define-fun bLEVEL () Bool VALUE).
            let mut values = std::collections::HashMap::new();
            let mut words = lines.flat_map(|l| l.split(|c: char| c.is_whitespace() || c == '(' || c == ')'))
                .filter(|s| !s.is_empty());
            while let Some(word) = words.next() {
                if word != "define-fun" { continue; }
                let name = words.next().expect("a model definition must have a name");
                let Some(v) = name.strip_prefix('b').and_then(|n| n.parse::<u32>().ok()) else { continue };
                assert_eq!(words.next(), Some("Bool"), "an environment bit must be Boolean");
                let b = words.next().expect("an environment bit must have a value");
                values.insert(v, b.parse::<bool>().expect("a model bit must be true or false"));
            }
            Answer::Sat(env.iter().map(|v| (*v, *values.get(v).expect("z3 must supply every environment bit"))).collect())
        }
        _ => panic!("z3 must report an SMT result: {}", text.trim()),
    }
}
