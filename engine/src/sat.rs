//! A fresh Z3 SAT process for a DIMACS conjunction, with model bits in BDD level order.

use std::io::{BufRead, BufReader, Read, Write};
use std::process::{Command, Stdio};
use std::time::Instant;

use crate::goal::Times;
use crate::spec::Lit;

/// Solves the clauses and returns the true level bits of one model, or `None` on UNSAT.
pub fn solve(cnf: Vec<u8>, levels: u32, time: &mut Times) -> Option<Vec<Lit>> {
    let start = Instant::now();
    let mut child = Command::new("/repos/.hybrid/venv/bin/python3")
        .arg(concat!(env!("CARGO_MANIFEST_DIR"), "/../baselines/sat.py"))
        .arg(levels.to_string())
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .spawn()
        .expect("the SAT helper must start");
    let mut out = BufReader::new(child.stdout.take().unwrap());
    let mut ready = String::new();
    out.read_line(&mut ready).expect("the SAT helper must report startup");
    assert_eq!(ready.trim_end(), "ready", "the SAT helper must finish startup");
    time.sat_startup += start.elapsed();
    eprintln!("phase=sat_solver sat_startup_ms={:.3}", time.sat_startup.as_secs_f64() * 1e3);

    let mut input = child.stdin.take().unwrap();
    input.write_all(&cnf).expect("the SAT helper must read the clauses");
    drop(cnf);
    drop(input);
    let mut answer = String::new();
    out.read_to_string(&mut answer).expect("the SAT helper must return an answer");
    assert!(child.wait().expect("the SAT helper must exit").success(), "the SAT helper failed");
    time.sat_wall += start.elapsed();

    let mut words = answer.split_whitespace();
    match words.next() {
        Some("unsat") => None,
        Some("sat") => {
            let start = Instant::now();
            let path = words.map(|id| {
                let id: u32 = id.parse().expect("a model must name a DIMACS level");
                assert!((1..=levels).contains(&id), "a model level must be in range");
                (id - 1, true)
            }).collect();
            time.witness += start.elapsed();
            Some(path)
        }
        Some("unknown") => panic!("sat solver returned unknown"),
        _ => panic!("the SAT helper must report a result"),
    }
}
