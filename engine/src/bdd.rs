//! Reduced ordered binary decision diagrams over numbered variables, ordered by number.
//!
//! One store owns every node; a node is an index into it, so equal functions are equal
//! indices. Operations are memoized in a lossy table that grows with the store.

use std::collections::{HashMap, HashSet};
use std::hash::{BuildHasherDefault, Hash, Hasher};
use std::io::{self, Write};

/// A multiplicative hasher for the store's small integer keys, which SipHash would make the
/// dominant cost of every operation.
#[derive(Default)]
pub struct Mix(u64);

impl Hasher for Mix {
    fn finish(&self) -> u64 {
        self.0
    }

    fn write(&mut self, bytes: &[u8]) {
        bytes.iter().for_each(|&b| self.write_u64(b as u64));
    }

    fn write_u8(&mut self, n: u8) {
        self.write_u64(n as u64);
    }

    fn write_usize(&mut self, n: usize) {
        self.write_u64(n as u64);
    }

    fn write_u32(&mut self, n: u32) {
        self.write_u64(n as u64);
    }

    fn write_u64(&mut self, n: u64) {
        self.0 = (self.0.rotate_left(5) ^ n).wrapping_mul(0x51_7c_c1_b7_27_22_0a_95);
    }
}

/// A hash map with [`Mix`] hashing, for maps keyed by small integers or short vectors of them.
pub type Mixed<K, V> = HashMap<K, V, BuildHasherDefault<Mix>>;

type Map<K> = Mixed<K, Node>;

/// The stack of a thread running operations over `vars` variables, since the operations
/// recurse once per variable, at a bound on the bytes one level takes.
pub fn stack(vars: usize) -> usize {
    (vars * 2048).max(2 << 20)
}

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
    Diff,
    Exists,
    Restrict(bool),
}

/// The largest number of memo slots. A slot holds one result and is overwritten by the next
/// operation hashing to it, so results stay correct and only recomputation cost changes.
const MEMO_MAX: usize = 1 << 24;

/// An empty memo slot; no operand is ever `LEAF`.
const EMPTY: (Op, Node, Node, Node) = (Op::And, LEAF, LEAF, FALSE);

/// Compaction is worthwhile once the store has doubled since the last one and holds at least
/// this many nodes.
const COMPACT_MIN: usize = 1 << 20;

/// A node store with its unique table and operation memo.
pub struct Bdd {
    /// `(var, lo, hi)` per node; the terminals have var `LEAF`.
    nodes: Vec<(u32, Node, Node)>,
    unique: Map<(u32, Node, Node)>,
    /// Per slot, an operation, its operands, and its result. It doubles whenever the store
    /// holds more than half as many nodes as it has slots, up to `MEMO_MAX`.
    memo: Vec<(Op, Node, Node, Node)>,
    /// The largest node count reached.
    pub peak: usize,
    /// The node count after the last compaction.
    pub kept: usize,
    pub compactions: usize,
    pub memo_clears: usize,
}

impl Default for Bdd {
    fn default() -> Self {
        Bdd {
            nodes: vec![(LEAF, FALSE, FALSE), (LEAF, TRUE, TRUE)],
            unique: Map::default(),
            memo: vec![EMPTY; 1 << 16],
            peak: 2,
            kept: 2,
            compactions: 0,
            memo_clears: 0,
        }
    }
}

impl Bdd {
    /// The number of nodes in the store, terminals included.
    pub fn size(&self) -> usize {
        self.nodes.len()
    }

    /// Writes a DIMACS conjunction of `roots`, reserving IDs 1 through `levels` for levels.
    ///
    /// Each reachable decision node gets one Tseitin variable shared by all the roots.
    /// Two unit variables represent the terminals.
    pub fn dimacs(&self, roots: &[Node], levels: u32, out: &mut impl Write) -> io::Result<(usize, usize)> {
        let levels = i64::from(levels);
        let mut ids = Mixed::default();
        ids.insert(FALSE, levels + 1);
        ids.insert(TRUE, levels + 2);
        let mut stack = roots.to_vec();
        let mut nodes = Vec::new();
        while let Some(f) = stack.pop() {
            if ids.contains_key(&f) {
                continue;
            }
            let (_, lo, hi) = self.nodes[f as usize];
            ids.insert(f, levels + 3 + nodes.len() as i64);
            nodes.push(f);
            stack.extend([lo, hi]);
        }
        let vars = levels as usize + ids.len();
        let clauses = 2 + roots.len() + 4 * nodes.len();
        writeln!(out, "p cnf {vars} {clauses}")?;
        writeln!(out, "-{} 0\n{} 0", ids[&FALSE], ids[&TRUE])?;
        for f in nodes {
            let (v, lo, hi) = self.nodes[f as usize];
            let (x, y, lo, hi) = (i64::from(v) + 1, ids[&f], ids[&lo], ids[&hi]);
            // The two pairs enforce y = hi at x and y = lo at !x.
            writeln!(out, "{x} {lo} -{y} 0\n{x} -{lo} {y} 0\n-{x} {hi} -{y} 0\n-{x} -{hi} {y} 0")?;
        }
        for f in roots {
            writeln!(out, "{} 0", ids[f])?;
        }
        Ok((vars, clauses))
    }

    // Children have higher levels. Nodes on one level can share a simultaneous
    // let, keeping the nesting depth bounded by the number of levels.
    fn lets(&self, roots: &[Node], seen: &mut HashSet<Node>, out: &mut impl Write) -> io::Result<usize> {
        let mut stack = roots.to_vec();
        let mut nodes = Vec::new();
        while let Some(f) = stack.pop() {
            if f > TRUE && seen.insert(f) {
                let (_, lo, hi) = self.nodes[f as usize];
                stack.extend([lo, hi]);
                nodes.push(f);
            }
        }
        nodes.sort_unstable_by_key(|&f| std::cmp::Reverse(self.var_of(f)));
        let mut depth = 0;
        for group in nodes.chunk_by(|&a, &b| self.var_of(a) == self.var_of(b)) {
            write!(out, "(let (")?;
            for &f in group {
                let (v, lo, hi) = self.nodes[f as usize];
                writeln!(out, "(n{f} (ite b{v} n{hi} n{lo}))")?;
            }
            writeln!(out, ")")?;
            depth += 1;
        }
        Ok(depth)
    }

    /// Writes one SMT-LIB check for an admitted environment without a model.
    ///
    /// The admission nodes are in the outer scope. All other reachable nodes
    /// are bound inside the universal quantifier and may use its variables.
    pub fn smt2(&self, admitted: Node, factors: &[Node], env: &[u32],
        internal: std::ops::Range<u32>, out: &mut impl Write) -> io::Result<()> {
        writeln!(out, "(set-option :produce-models true)")?;
        for v in env {
            writeln!(out, "(declare-const b{v} Bool)")?;
        }
        writeln!(out, "(assert (let ((n0 false) (n1 true))")?;
        let mut seen = HashSet::new();
        // The assertion, terminal bindings, and outer conjunction stay open.
        let mut depth = 3 + self.lets(&[admitted], &mut seen, out)?;
        writeln!(out, "(and n{admitted}")?;
        if !internal.is_empty() {
            write!(out, "(forall (")?;
            for v in internal {
                write!(out, "(b{v} Bool)")?;
            }
            writeln!(out, ")")?;
            depth += 1;
        }
        depth += self.lets(factors, &mut seen, out)?;
        write!(out, "(not (and true")?;
        for f in factors {
            write!(out, " n{f}")?;
        }
        writeln!(out, ")){}", ")".repeat(depth))?;
        writeln!(out, "(check-sat)")
    }

    /// Whether the store has grown enough since the last compaction to compact it.
    pub fn crowded(&self) -> bool {
        self.nodes.len() > (2 * self.kept).max(COMPACT_MIN)
    }

    /// Keeps only the nodes reachable from `roots`, and returns the new node of each old one
    /// (dead nodes map to `FALSE`). Every node held outside the store must be remapped.
    pub fn compact(&mut self, roots: &[Node]) -> Vec<Node> {
        let mut live = vec![false; self.nodes.len()];
        let mut stack = roots.to_vec();
        while let Some(f) = stack.pop() {
            if f > TRUE && !live[f as usize] {
                live[f as usize] = true;
                let (_, lo, hi) = self.nodes[f as usize];
                stack.extend([lo, hi]);
            }
        }
        // Children precede their parents, so one pass in index order remaps both.
        let mut map = vec![FALSE; self.nodes.len()];
        map[TRUE as usize] = TRUE;
        let mut nodes = vec![self.nodes[0], self.nodes[1]];
        for (i, &(v, lo, hi)) in self.nodes.iter().enumerate().skip(2) {
            if live[i] {
                map[i] = nodes.len() as Node;
                nodes.push((v, map[lo as usize], map[hi as usize]));
            }
        }
        self.unique = nodes.iter().enumerate().skip(2).map(|(i, &n)| (n, i as Node)).collect();
        self.nodes = nodes;
        self.memo.fill(EMPTY);
        self.kept = self.nodes.len();
        self.compactions += 1;
        map
    }

    /// The memo slot of `key`.
    fn slot(&self, key: (Op, Node, Node)) -> usize {
        let mut h = Mix::default();
        key.hash(&mut h);
        (h.finish() >> 40) as usize & (self.memo.len() - 1)
    }

    fn recall(&self, key: (Op, Node, Node)) -> Option<Node> {
        let (op, a, b, n) = self.memo[self.slot(key)];
        ((op, a, b) == key).then_some(n)
    }

    fn remember(&mut self, key: (Op, Node, Node), n: Node) {
        if 2 * self.nodes.len() > self.memo.len() && self.memo.len() < MEMO_MAX {
            self.memo = vec![EMPTY; 2 * self.memo.len()];
            self.memo_clears += 1;
        }
        let i = self.slot(key);
        self.memo[i] = (key.0, key.1, key.2, n);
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
        self.peak = self.peak.max(self.nodes.len());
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
        sorted.dedup();
        // A variable required both ways makes the cube empty.
        if sorted.windows(2).any(|w| w[0].0 == w[1].0) {
            return FALSE;
        }
        sorted.iter().rev().fold(TRUE, |f, &(v, b)| if b { self.mk(v, FALSE, f) } else { self.mk(v, f, FALSE) })
    }

    /// The cofactors of `f` with respect to variable `v`.
    fn split(&self, f: Node, v: u32) -> (Node, Node) {
        let (u, lo, hi) = self.nodes[f as usize];
        if u == v { (lo, hi) } else { (f, f) }
    }

    fn apply(&mut self, op: Op, a: Node, b: Node) -> Node {
        // Every operation but difference commutes, so its operands are ordered for the memo.
        let (a, b) = if op == Op::Diff { (a, b) } else { (a.min(b), a.max(b)) };
        match op {
            Op::And if a == FALSE => return FALSE,
            Op::And if a == TRUE || a == b => return b,
            Op::Or if a == FALSE || a == b => return b,
            Op::Or if a == TRUE => return TRUE,
            Op::Xor if a == b => return FALSE,
            Op::Xor if a == FALSE => return b,
            Op::Xor if a == TRUE && b == TRUE => return FALSE,
            Op::Diff if a == FALSE || b == TRUE || a == b => return FALSE,
            Op::Diff if b == FALSE => return a,
            _ => {}
        }
        if let Some(n) = self.recall((op, a, b)) {
            return n;
        }
        let v = self.var_of(a).min(self.var_of(b));
        let (al, ah) = self.split(a, v);
        let (bl, bh) = self.split(b, v);
        let lo = self.apply(op, al, bl);
        let hi = self.apply(op, ah, bh);
        let n = self.mk(v, lo, hi);
        self.remember((op, a, b), n);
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

    /// `a` or `b` but not both.
    pub fn xor(&mut self, a: Node, b: Node) -> Node {
        self.apply(Op::Xor, a, b)
    }

    /// `a` and not `b`.
    pub fn diff(&mut self, a: Node, b: Node) -> Node {
        self.apply(Op::Diff, a, b)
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
        if let Some(n) = self.recall((Op::Exists, f, vars)) {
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
        self.remember((Op::Exists, f, vars), n);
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
        if let Some(n) = self.recall((Op::Restrict(value), f, v)) {
            return n;
        }
        let l = self.restrict(lo, v, value);
        let h = self.restrict(hi, v, value);
        let n = self.mk(u, l, h);
        self.remember((Op::Restrict(value), f, v), n);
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

    /// The cofactor after fixing all levels below `end`.
    pub fn prefix(&self, mut f: Node, end: u32, value: impl Fn(u32) -> bool) -> Node {
        while self.var_of(f) < end {
            let (v, lo, hi) = self.nodes[f as usize];
            f = if value(v) { hi } else { lo };
        }
        f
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

    /// The variables `f` depends on, in increasing order.
    pub fn support(&self, f: Node) -> Vec<u32> {
        let (mut seen, mut stack, mut vars) = (Mixed::<Node, ()>::default(), vec![f], Vec::new());
        while let Some(g) = stack.pop() {
            if g > TRUE && seen.insert(g, ()).is_none() {
                let (v, lo, hi) = self.nodes[g as usize];
                vars.push(v);
                stack.extend([lo, hi]);
            }
        }
        vars.sort_unstable();
        vars.dedup();
        vars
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
