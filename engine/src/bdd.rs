//! Reduced ordered binary decision diagrams over numbered variables, ordered by number.
//!
//! One store owns every node; a node is an index into it, so equal functions are equal
//! indices. Operations are memoized in one table for the store's lifetime.

use std::collections::HashMap;

/// A function in a [`Bdd`] store.
pub type Node = u32;

pub const FALSE: Node = 0;
pub const TRUE: Node = 1;

const LEAF: u32 = u32::MAX;

#[derive(Clone, Copy, PartialEq, Eq, Hash)]
enum Op {
    And,
    Or,
    Xor,
    Exists,
    Restrict(bool),
}

/// A node store with its unique table and operation memo.
pub struct Bdd {
    /// `(var, lo, hi)` per node; the terminals have var `LEAF`.
    nodes: Vec<(u32, Node, Node)>,
    unique: HashMap<(u32, Node, Node), Node>,
    memo: HashMap<(Op, Node, Node), Node>,
}

impl Default for Bdd {
    fn default() -> Self {
        Bdd { nodes: vec![(LEAF, FALSE, FALSE), (LEAF, TRUE, TRUE)], unique: HashMap::new(), memo: HashMap::new() }
    }
}

impl Bdd {
    /// The number of nodes ever created, terminals included.
    pub fn size(&self) -> usize {
        self.nodes.len()
    }

    /// The variable level and both children of a decision node.
    pub fn decision(&self, f: Node) -> Option<(u32, Node, Node)> {
        (f > TRUE).then(|| self.nodes[f as usize])
    }

    fn var_of(&self, f: Node) -> u32 {
        self.nodes[f as usize].0
    }

    fn mk(&mut self, v: u32, lo: Node, hi: Node) -> Node {
        if lo == hi {
            return lo;
        }
        if let Some(&n) = self.unique.get(&(v, lo, hi)) {
            return n;
        }
        let n = self.nodes.len() as Node;
        self.nodes.push((v, lo, hi));
        self.unique.insert((v, lo, hi), n);
        n
    }

    /// The literal `v` or `!v`.
    pub fn lit(&mut self, v: u32, positive: bool) -> Node {
        if positive { self.mk(v, FALSE, TRUE) } else { self.mk(v, TRUE, FALSE) }
    }

    /// The conjunction of literals.
    pub fn cube(&mut self, lits: &[(u32, bool)]) -> Node {
        let mut sorted = lits.to_vec();
        sorted.sort_unstable();
        sorted.iter().rev().fold(TRUE, |f, &(v, b)| if b { self.mk(v, FALSE, f) } else { self.mk(v, f, FALSE) })
    }

    /// The cofactors of `f` with respect to variable `v`.
    fn split(&self, f: Node, v: u32) -> (Node, Node) {
        let (u, lo, hi) = self.nodes[f as usize];
        if u == v { (lo, hi) } else { (f, f) }
    }

    fn apply(&mut self, op: Op, a: Node, b: Node) -> Node {
        let (a, b) = (a.min(b), a.max(b));
        match op {
            Op::And if a == FALSE => return FALSE,
            Op::And if a == TRUE || a == b => return b,
            Op::Or if a == FALSE || a == b => return b,
            Op::Or if a == TRUE => return TRUE,
            Op::Xor if a == b => return FALSE,
            Op::Xor if a == FALSE => return b,
            Op::Xor if a == TRUE && b == TRUE => return FALSE,
            _ => {}
        }
        if let Some(&n) = self.memo.get(&(op, a, b)) {
            return n;
        }
        let v = self.var_of(a).min(self.var_of(b));
        let (al, ah) = self.split(a, v);
        let (bl, bh) = self.split(b, v);
        let lo = self.apply(op, al, bl);
        let hi = self.apply(op, ah, bh);
        let n = self.mk(v, lo, hi);
        self.memo.insert((op, a, b), n);
        n
    }

    pub fn and(&mut self, a: Node, b: Node) -> Node {
        self.apply(Op::And, a, b)
    }

    pub fn or(&mut self, a: Node, b: Node) -> Node {
        self.apply(Op::Or, a, b)
    }

    pub fn not(&mut self, a: Node) -> Node {
        self.apply(Op::Xor, a, TRUE)
    }

    /// `a` and not `b`.
    pub fn diff(&mut self, a: Node, b: Node) -> Node {
        let nb = self.not(b);
        self.and(a, nb)
    }

    /// Existential quantification of the variables of the positive cube `vars`.
    pub fn exists(&mut self, f: Node, vars: Node) -> Node {
        let v = self.var_of(f);
        let mut vars = vars;
        while vars != TRUE && self.var_of(vars) < v {
            vars = self.nodes[vars as usize].2;
        }
        if v == LEAF || vars == TRUE {
            return f;
        }
        if let Some(&n) = self.memo.get(&(Op::Exists, f, vars)) {
            return n;
        }
        let (_, lo, hi) = self.nodes[f as usize];
        let n = if self.var_of(vars) == v {
            let rest = self.nodes[vars as usize].2;
            let l = self.exists(lo, rest);
            let h = self.exists(hi, rest);
            self.or(l, h)
        } else {
            let l = self.exists(lo, vars);
            let h = self.exists(hi, vars);
            self.mk(v, l, h)
        };
        self.memo.insert((Op::Exists, f, vars), n);
        n
    }

    /// Universal quantification of the variables of the positive cube `vars`.
    pub fn forall(&mut self, f: Node, vars: Node) -> Node {
        let nf = self.not(f);
        let e = self.exists(nf, vars);
        self.not(e)
    }

    /// `f` with variable `v` fixed to `value`.
    pub fn restrict(&mut self, f: Node, v: u32, value: bool) -> Node {
        let u = self.var_of(f);
        if u == LEAF || u > v {
            return f;
        }
        let (_, lo, hi) = self.nodes[f as usize];
        if u == v {
            return if value { hi } else { lo };
        }
        if let Some(&n) = self.memo.get(&(Op::Restrict(value), f, v)) {
            return n;
        }
        let l = self.restrict(lo, v, value);
        let h = self.restrict(hi, v, value);
        let n = self.mk(u, l, h);
        self.memo.insert((Op::Restrict(value), f, v), n);
        n
    }

    /// The value of `f` under an assignment of every variable.
    pub fn eval(&self, f: Node, value: impl Fn(u32) -> bool) -> bool {
        let mut f = f;
        while f > TRUE {
            let (v, lo, hi) = self.nodes[f as usize];
            f = if value(v) { hi } else { lo };
        }
        f == TRUE
    }

    /// The fraction of all assignments that satisfy `f`.
    pub fn density(&self, f: Node) -> f64 {
        fn go(bdd: &Bdd, f: Node, memo: &mut HashMap<Node, f64>) -> f64 {
            if f <= TRUE {
                return f as f64;
            }
            if let Some(&p) = memo.get(&f) {
                return p;
            }
            let (_, lo, hi) = bdd.nodes[f as usize];
            let p = (go(bdd, lo, memo) + go(bdd, hi, memo)) / 2.0;
            memo.insert(f, p);
            p
        }
        go(self, f, &mut HashMap::new())
    }

    /// Some satisfying partial assignment of `f`, as literals, or `None` for `FALSE`.
    pub fn witness(&self, f: Node) -> Option<Vec<(u32, bool)>> {
        let mut lits = Vec::new();
        let mut f = f;
        while f > TRUE {
            let (v, lo, hi) = self.nodes[f as usize];
            lits.push((v, lo == FALSE));
            f = if lo == FALSE { hi } else { lo };
        }
        (f == TRUE).then_some(lits)
    }

    /// The conjunction of "at most `k` of `vars` are false".
    pub fn at_most_false(&mut self, vars: &[u32], k: usize) -> Node {
        let mut sorted = vars.to_vec();
        sorted.sort_unstable();
        // `row[c]` is the function of the remaining variables given `c` false so far.
        let mut row = vec![TRUE; k + 1];
        for &v in sorted.iter().rev() {
            row = (0..=k).map(|c| {
                let lo = if c < k { row[c + 1] } else { FALSE };
                self.mk(v, lo, row[c])
            }).collect();
        }
        row[0]
    }
}
