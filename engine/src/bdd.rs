//! Reduced ordered binary decision diagrams over numbered variables, ordered by number.
//!
//! One store owns every node; a node is an index into it, so equal functions are equal
//! indices. Operations are memoized in a lossy table that grows with the store.

use std::collections::HashMap;
use std::hash::{BuildHasherDefault, Hash, Hasher};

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
    /// Conjunction with the variables of a cube quantified.
    Prod(Node),
    Simplify,
    /// Agreement of two functions inside a care set.
    Agree(Node),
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
    /// Per care set and variable, the set with its variables above that one quantified.
    below: std::collections::HashMap<(Node, u32), Node>,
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
            below: Default::default(),
        }
    }
}

impl Bdd {
    /// The number of nodes in the store, terminals included.
    pub fn size(&self) -> usize {
        self.nodes.len()
    }

    /// The variable level and low and high children of a decision node.
    pub fn decision(&self, f: Node) -> Option<(u32, Node, Node)> {
        (f > TRUE).then(|| self.nodes[f as usize])
    }

    /// Whether the store has grown enough since the last compaction to compact it.
    pub fn crowded(&self) -> bool {
        self.nodes.len() > (2 * self.kept).max(COMPACT_MIN)
    }

    /// Keeps only the nodes reachable from `roots`, and returns the new node of each old one
    /// (dead nodes map to `FALSE`). Every node held outside the store must be remapped.
    pub fn compact(&mut self, roots: &[Node]) -> Vec<Node> {
        self.below.clear();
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
    /// `f` with every variable `v` renamed to `map(v)`, for a renaming that keeps the order
    /// of the variables of `f`.
    pub fn relabel(&mut self, f: Node, map: &dyn Fn(u32) -> u32) -> Node {
        fn go(bdd: &mut Bdd, f: Node, map: &dyn Fn(u32) -> u32, memo: &mut Mixed<Node, Node>) -> Node {
            if f <= TRUE {
                return f;
            }
            if let Some(&n) = memo.get(&f) {
                return n;
            }
            let (v, lo, hi) = bdd.nodes[f as usize];
            let (l, h) = (go(bdd, lo, map, memo), go(bdd, hi, map, memo));
            let n = bdd.mk(map(v), l, h);
            memo.insert(f, n);
            n
        }
        go(self, f, map, &mut Mixed::default())
    }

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

    /// `care` with its variables above `v` quantified. A care set over many variables is
    /// consulted at the few a small function tests, so the walk between them is kept.
    fn skip(&mut self, care: Node, v: u32) -> Node {
        if self.var_of(care) >= v {
            return care;
        }
        if let Some(&c) = self.below.get(&(care, v)) {
            return c;
        }
        let (_, cl, ch) = self.nodes[care as usize];
        let c = self.or(cl, ch);
        let c = self.skip(c, v);
        self.below.insert((care, v), c);
        c
    }

    /// A function that agrees with `f` wherever `care` holds, chosen small: where one
    /// branch of a decision lies outside `care`, the other branch stands for both.
    pub fn simplify(&mut self, f: Node, care: Node) -> Node {
        if care == FALSE {
            return FALSE;
        }
        if f <= TRUE || care == TRUE {
            return f;
        }
        if let Some(n) = self.recall((Op::Simplify, f, care)) {
            return n;
        }
        let (v, lo, hi) = self.nodes[f as usize];
        let n = if self.var_of(care) < v {
            let c = self.skip(care, v);
            self.simplify(f, c)
        } else {
            match self.split(care, v) {
                (FALSE, ch) => self.simplify(hi, ch),
                (cl, FALSE) => self.simplify(lo, cl),
                (cl, ch) => {
                    let l = self.simplify(lo, cl);
                    let h = self.simplify(hi, ch);
                    self.mk(v, l, h)
                }
            }
        };
        self.remember((Op::Simplify, f, care), n);
        n
    }

    /// Whether `a` and `b` agree wherever `care` holds; builds no node.
    pub fn agree(&mut self, a: Node, b: Node, care: Node) -> bool {
        if a == b || care == FALSE {
            return true;
        }
        if a <= TRUE && b <= TRUE {
            return false;
        }
        let (a, b) = (a.min(b), a.max(b));
        if let Some(n) = self.recall((Op::Agree(care), a, b)) {
            return n == TRUE;
        }
        let v = self.var_of(a).min(self.var_of(b));
        let same = if self.var_of(care) < v {
            let c = self.skip(care, v);
            self.agree(a, b, c)
        } else {
            let ((al, ah), (bl, bh), (cl, ch)) = (self.split(a, v), self.split(b, v), self.split(care, v));
            self.agree(al, bl, cl) && self.agree(ah, bh, ch)
        };
        self.remember((Op::Agree(care), a, b), if same { TRUE } else { FALSE });
        same
    }

    /// `exists vars. a and b` in one pass, without building the conjunction.
    pub fn and_exists(&mut self, a: Node, b: Node, vars: Node) -> Node {
        if a == FALSE || b == FALSE {
            return FALSE;
        }
        let v = self.var_of(a).min(self.var_of(b));
        let mut vars = vars;
        while vars != TRUE && self.var_of(vars) < v {
            vars = self.nodes[vars as usize].2;
        }
        if vars == TRUE {
            return self.and(a, b);
        }
        if a == TRUE || a == b {
            return self.exists(b, vars);
        }
        if b == TRUE {
            return self.exists(a, vars);
        }
        let (a, b) = (a.min(b), a.max(b));
        if let Some(n) = self.recall((Op::Prod(vars), a, b)) {
            return n;
        }
        let (al, ah) = self.split(a, v);
        let (bl, bh) = self.split(b, v);
        let n = if self.var_of(vars) == v {
            let rest = self.nodes[vars as usize].2;
            match self.and_exists(al, bl, rest) {
                TRUE => TRUE,
                l => {
                    let h = self.and_exists(ah, bh, rest);
                    self.or(l, h)
                }
            }
        } else {
            let l = self.and_exists(al, bl, vars);
            let h = self.and_exists(ah, bh, vars);
            self.mk(v, l, h)
        };
        self.remember((Op::Prod(vars), a, b), n);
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
    /// The fraction of assignments satisfying `f` as `m * 2^e`, which stays exact where
    /// the fraction itself is below the smallest float.
    pub fn scaled(&self, f: Node) -> (f64, i64) {
        fn go(bdd: &Bdd, f: Node, memo: &mut HashMap<Node, (f64, i64)>) -> (f64, i64) {
            if f <= TRUE {
                return (f as f64, 0);
            }
            if let Some(&p) = memo.get(&f) {
                return p;
            }
            let (_, lo, hi) = bdd.nodes[f as usize];
            let ((a, i), (b, j)) = (go(bdd, lo, memo), go(bdd, hi, memo));
            // The sum at the larger exponent, renormalized to a mantissa in [1, 2).
            let e = if a == 0.0 { j } else if b == 0.0 { i } else { i.max(j) };
            let at = |x: f64, k: i64| if x == 0.0 { 0.0 } else { x * ((k - e) as f64).exp2() };
            let m = at(a, i) + at(b, j);
            let shift = if m == 0.0 { 0 } else { m.log2().floor() as i64 };
            let p = (m / (shift as f64).exp2(), e + shift - 1);
            memo.insert(f, p);
            p
        }
        go(self, f, &mut HashMap::new())
    }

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
