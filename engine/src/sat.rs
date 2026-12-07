//! Shared-node DIMACS export and the native Z3 process for retained equations.

use std::fs::{self, OpenOptions};
use std::io::{BufWriter, Seek, Write};
use std::os::unix::fs::OpenOptionsExt;
use std::process::Command;
use std::sync::atomic::{AtomicUsize, Ordering};
use std::time::Instant;

use crate::bdd::{Bdd, FALSE, Mixed, Node, TRUE};
use crate::expr::{Def, Expr, Store};

/// Time and size of the CNF handoffs.
#[derive(Default, Debug)]
pub struct SatTime {
    pub cnf: std::time::Duration,
    pub solver: std::time::Duration,
    pub vars: usize,
    pub clauses: usize,
}

pub struct Cnf {
    vars: i32,
    clauses: Vec<Vec<i32>>,
    env: Mixed<Node, i32>,
    wires: Mixed<i32, i32>,
}

impl Cnf {
    pub fn new(bits: u32) -> Self {
        let one = bits as i32 + 1;
        Self {
            vars: one,
            clauses: vec![vec![one]],
            env: [(FALSE, -one), (TRUE, one)].into_iter().collect(),
            wires: Mixed::default(),
        }
    }

    fn fresh(&mut self) -> i32 {
        self.vars += 1;
        self.vars
    }

    /// Encodes y = ite(x, hi, lo), sharing decisions and using signed input literals directly.
    fn leaf(&mut self, bdd: &Bdd, root: Node) -> i32 {
        let mut stack = vec![(root, false)];
        while let Some((f, ready)) = stack.pop() {
            if self.env.contains_key(&f) {
                continue;
            }
            let (level, lo, hi) = bdd.decision(f).expect("a nonterminal must have children");
            let x = level as i32 + 1;
            let y = match (lo, hi) {
                (FALSE, TRUE) => x,
                (TRUE, FALSE) => -x,
                _ if !ready => {
                    stack.extend([(f, true), (hi, false), (lo, false)]);
                    continue;
                }
                _ => {
                    let y = self.fresh();
                    let (l, h) = (self.env[&lo], self.env[&hi]);
                    self.clauses.extend([
                        vec![x, l, -y],
                        vec![x, -l, y],
                        vec![-x, h, -y],
                        vec![-x, -h, y],
                    ]);
                    y
                }
            };
            self.env.insert(f, y);
        }
        self.env[&root]
    }

    /// Allocates a wire before following its definition, including a reference to itself.
    pub fn lit(&mut self, store: &Store, bdd: &mut Bdd, expr: Expr) -> i32 {
        let x = match store.resolve(bdd, expr) {
            Expr::Env(f) => return self.leaf(bdd, f),
            Expr::Wire(x) => x,
        };
        let id = x.abs();
        if let Some(&y) = self.wires.get(&id) {
            return y * x.signum();
        }
        let y = self.fresh();
        self.wires.insert(id, y);
        match &store.defs[id as usize - 1] {
            Def::Selection(rhs) => {
                let r = self.lit(
                    store,
                    bdd,
                    rhs.expect("an exported rank must have a definition"),
                );
                if y != r {
                    self.clauses.extend([vec![-y, r], vec![y, -r]]);
                }
            }
            Def::And(args) => {
                let mut reverse = vec![y];
                for &arg in args {
                    let a = self.lit(store, bdd, arg);
                    self.clauses.push(vec![-y, a]);
                    reverse.push(-a);
                }
                self.clauses.push(reverse);
            }
        }
        y * x.signum()
    }

    pub fn assert(&mut self, lit: i32) {
        self.clauses.push(vec![lit]);
    }

    /// Excludes the cube of BDD levels given in `lits`, possibly the empty cube.
    pub fn block(&mut self, lits: &[(u32, bool)]) {
        self.clauses.push(lits.iter().map(|&(level, up)| {
            let id = level as i32 + 1;
            if up { -id } else { id }
        }).collect());
    }

    pub fn value(&self, wire: i32, model: &[bool]) -> bool {
        model[self.wires[&wire.abs()] as usize] == (wire > 0)
    }

    /// Writes the current conjunction and returns one model, completing unused inputs as false.
    pub fn solve(
        &self,
        store: &Store,
        q: &str,
        scope: &str,
        time: &mut SatTime,
    ) -> Option<Vec<bool>> {
        let start = Instant::now();
        let vars = self.vars as usize;
        let clauses = self.clauses.len();
        eprintln!(
            "solver_call query={q} scope={scope} cnf_vars={vars} cnf_clauses={clauses} expr_nodes={} selections_reserved={} selections_determined={} selections_unresolved={}",
            store.defs.len(),
            store.reserved,
            store.determined,
            store.reserved - store.determined
        );
        static NEXT: AtomicUsize = AtomicUsize::new(0);
        let name = format!(
            "hybrid-{}-{}.cnf",
            std::process::id(),
            NEXT.fetch_add(1, Ordering::Relaxed)
        );
        let path = std::env::temp_dir().join(name);
        let mut file = OpenOptions::new()
            .read(true)
            .write(true)
            .create_new(true)
            .mode(0o600)
            .open(&path)
            .expect("the DIMACS file must open");
        // The inherited descriptor keeps the file alive even if a timeout kills the parent.
        fs::remove_file(path).expect("the open DIMACS file must be unlinked");
        let mut writer = BufWriter::new(&mut file);
        writeln!(writer, "p cnf {vars} {clauses}").expect("the DIMACS header must be written");
        for clause in &self.clauses {
            for lit in clause {
                write!(writer, "{lit} ").expect("a literal must be written");
            }
            writeln!(writer, "0").expect("the clause must be terminated");
        }
        writer.flush().expect("DIMACS must be flushed");
        drop(writer);
        file.rewind().expect("DIMACS input must rewind");
        time.cnf += start.elapsed();
        time.vars += vars;
        time.clauses += clauses;
        let start = Instant::now();
        let output = Command::new(std::env::var("HYBRID_Z3").unwrap_or_else(|_| "/repos/.hybrid/venv/bin/z3".into()))
            .args(["-dimacs", "/dev/stdin"])
            .stdin(file)
            .output()
            .expect("z3 must run");
        time.solver += start.elapsed();
        assert!(
            output.status.success(),
            "z3 failed ({}): {}",
            output.status,
            String::from_utf8_lossy(&output.stderr)
        );
        let text = std::str::from_utf8(&output.stdout).expect("z3 output must be UTF-8");
        match text.lines().find_map(|line| line.strip_prefix("s ")) {
            Some("UNSATISFIABLE") => None,
            Some("SATISFIABLE") => {
                let mut model = vec![false; vars + 1];
                for word in text
                    .lines()
                    .filter_map(|line| line.strip_prefix("v "))
                    .flat_map(str::split_whitespace)
                {
                    let id: i32 = word.parse().expect("a model literal must be an integer");
                    if id == 0 {
                        return Some(model);
                    }
                    model[id.unsigned_abs() as usize] = id > 0;
                }
                panic!("z3 must terminate its model with zero")
            }
            Some("UNKNOWN") => panic!("sat solver returned unknown"),
            _ => panic!("z3 must report a DIMACS result: {}", text.trim()),
        }
    }
}
