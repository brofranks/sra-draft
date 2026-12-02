//! A native Z3 process for a DIMACS conjunction, with model bits in BDD level order.

use std::fs::{self, OpenOptions};
use std::io::{BufWriter, Seek, Write};
use std::os::unix::fs::OpenOptionsExt;
use std::process::Command;
use std::sync::atomic::{AtomicUsize, Ordering};
use std::time::Instant;

use crate::bdd::{Bdd, Node};
use crate::goal::Times;
use crate::spec::Lit;

/// Writes the clauses and solves them, returning true BDD level bits on SAT.
pub fn solve(bdd: &Bdd, roots: &[Node], levels: u32, time: &mut Times) -> Option<Vec<Lit>> {
    let start = Instant::now();
    static NEXT: AtomicUsize = AtomicUsize::new(0);
    let name = format!("hybrid-{}-{}.cnf", std::process::id(), NEXT.fetch_add(1, Ordering::Relaxed));
    let path = std::env::temp_dir().join(name);
    let mut file = OpenOptions::new().read(true).write(true).create_new(true).mode(0o600)
        .open(&path).expect("the DIMACS file must open");
    // The inherited descriptor keeps the file alive even if a timeout kills the parent.
    fs::remove_file(path).expect("the open DIMACS file must be unlinked");
    let mut writer = BufWriter::new(&mut file);
    let (vars, clauses) = bdd.dimacs(roots, levels, &mut writer).expect("DIMACS must be written");
    writer.flush().expect("DIMACS must be flushed");
    drop(writer);
    file.rewind().expect("DIMACS input must rewind");
    time.cnf += start.elapsed();
    time.cnf_vars += vars;
    time.cnf_clauses += clauses;
    eprintln!("phase=sat_solver cnf_ms={:.3} cnf_vars={} cnf_clauses={}",
        time.cnf.as_secs_f64() * 1e3, time.cnf_vars, time.cnf_clauses);

    let start = Instant::now();
    let output = Command::new("/repos/.hybrid/venv/bin/z3")
        .args(["-dimacs", "/dev/stdin"]).stdin(file).output().expect("z3 must run");
    time.sat_wall += start.elapsed();
    eprintln!("sat_wall_ms={:.3}", time.sat_wall.as_secs_f64() * 1e3);
    assert!(output.status.success(), "z3 failed ({}): {}", output.status, String::from_utf8_lossy(&output.stderr));
    let start = Instant::now();
    let text = std::str::from_utf8(&output.stdout).expect("z3 output must be UTF-8");
    match text.lines().find_map(|line| line.strip_prefix("s ")) {
        Some("UNSATISFIABLE") => None,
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
            Some(path)
        }
        Some("UNKNOWN") => panic!("sat solver returned unknown"),
        _ => panic!("z3 must report a DIMACS result: {}", text.trim()),
    }
}
