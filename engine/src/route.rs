//! Route operations written once over any Boolean algebra: guard tests, policy updates,
//! lexicographic preference, and best-route selection over symbolic records.
//!
//! A record is a vector of Boolean values: the valid bit, then every field's bits LSB first
//! (see [`Schema`]). An invalid record has every bit false, so equality of records is plain
//! bitwise equality.

use crate::bdd::{Bdd, FALSE, Mixed, Node, TRUE};
use crate::expr::{Expr, Store};
use crate::net::{Case, Cmp, Guard, Net, Origin, Schema, Test, Upd, Val};

/// Variable level of route bit 0 in predicates over routes. Bit `i` of the route in block
/// `b` is at `ROUTE + BLOCKS * i + b`, so comparisons between the same bits of the routes
/// and key parameters a predicate relates stay small. Environment bits are below `ROUTE`
/// unless [`place`] moves them.
pub const ROUTE: u32 = 1 << 24;

/// The number of route blocks: block 0 is the route a predicate is about.
pub const BLOCKS: u32 = 8192;

/// The first block given to placed environment bits; routes and keys use the blocks below.
pub const PLACED: u32 = 4096;

/// With [`place`], the level of each environment bit and the bit of each such level.
static LEVELS: std::sync::OnceLock<(Vec<u32>, Mixed<u32, u32>)> = std::sync::OnceLock::new();

/// Fixes the levels of the environment bits, once, before any predicate is built.
///
/// With `beside`, every environment bit that an origin binds to a key bit gets a level
/// beside that bit's route variables, so that "the key is this input" is a small relation,
/// and the other environment bits keep their number as level, below every route variable.
/// Otherwise every environment bit gets a level above every route variable (in the placed
/// blocks of record positions past the record), so that a predicate branches on keys first
/// and holds one function of the environment per key.
pub fn place(net: &Net, beside: bool) {
    let s = &net.schema;
    let key: Vec<usize> = s.key.iter().flat_map(|&(f, _)| (0..s.widths[f]).map(move |i| s.bit(f, i))).collect();
    let per = BLOCKS - PLACED - 2;
    let mut level: Vec<u32> = (0..net.env).map(|n| if beside { n } else { ROUTE + BLOCKS * (s.width + n / per) + PLACED + n % per }).collect();
    let mut slots = vec![0u32; s.width as usize];
    for o in net.origins.iter().filter(|_| beside) {
        for (i, v) in o.bits.iter().enumerate() {
            let Val::Env(n, _) = *v else { continue };
            if key.contains(&(i + 1)) && level[n as usize] == n {
                level[n as usize] = ROUTE + BLOCKS * (i as u32 + 1) + PLACED + slots[i + 1];
                slots[i + 1] += 1;
            }
        }
    }
    assert!(slots.iter().all(|&n| n < per), "too many environment bits on one key bit");
    let bits = level.iter().enumerate().map(|(n, &l)| (l, n as u32)).collect();
    LEVELS.set((level, bits)).expect("levels are fixed once");
}

/// The level of environment bit `v`.
pub fn level(v: u32) -> u32 {
    LEVELS.get().map_or(v, |l| l.0[v as usize])
}

/// The environment bit at `level`.
pub fn bit(level: u32) -> u32 {
    env_at(level).expect("the level of an environment bit")
}

/// The environment bit at `level`, or `None` for a route variable.
pub fn env_at(level: u32) -> Option<u32> {
    match LEVELS.get() {
        Some(l) => l.1.get(&level).copied(),
        None => (level < ROUTE).then_some(level),
    }
}

/// The record whose bits are the predicate variables of block `block`.
pub fn vars(bdd: &mut Bdd, s: &Schema, block: u32) -> Vec<Node> {
    (0..s.width).map(|i| bdd.lit(ROUTE + BLOCKS * i + block, true)).collect()
}

/// The decision nodes of predicate `p`, children before parents.
pub fn graph(bdd: &Bdd, p: Node) -> Vec<(Node, u32, Node, Node)> {
    let (mut out, mut seen, mut stack) = (Vec::new(), Mixed::<Node, ()>::default(), vec![(p, false)]);
    while let Some((f, done)) = stack.pop() {
        let Some((v, lo, hi)) = bdd.decision(f) else { continue };
        if done {
            out.push((f, v, lo, hi));
        } else if seen.insert(f, ()).is_none() {
            stack.extend([(f, true), (hi, false), (lo, false)]);
        }
    }
    out
}

/// Predicate `root` (with decision nodes `g` from [`graph`]) on record `r`: route variables of
/// either block read bits of `r`, environment variables stay variables. This is preimage
/// under a record of functions, membership of a computed route, or renaming of a block.
pub fn apply<A: Alg>(a: &mut A, g: &[(Node, u32, Node, Node)], root: Node, r: &[A::T]) -> A::T {
    let mut val = Mixed::<Node, A::T>::default();
    for &(f, v, lo, hi) in g {
        let x = match env_at(v) {
            Some(n) => a.env(n),
            None => r[((v - ROUTE) / BLOCKS) as usize],
        };
        let [l, h] = [lo, hi].map(|c| if c <= TRUE { a.konst(c == TRUE) } else { val[&c] });
        let y = a.ite(x, h, l);
        val.insert(f, y);
    }
    if root <= TRUE { a.konst(root == TRUE) } else { val[&root] }
}

/// A Boolean algebra over environment variables.
pub trait Alg {
    type T: Copy + PartialEq;
    fn konst(&mut self, b: bool) -> Self::T;
    fn env(&mut self, v: u32) -> Self::T;
    fn and(&mut self, a: Self::T, b: Self::T) -> Self::T;
    fn not(&mut self, a: Self::T) -> Self::T;

    fn or(&mut self, a: Self::T, b: Self::T) -> Self::T {
        let (na, nb) = (self.not(a), self.not(b));
        let n = self.and(na, nb);
        self.not(n)
    }

    fn ite(&mut self, c: Self::T, a: Self::T, b: Self::T) -> Self::T {
        let x = self.and(c, a);
        let nc = self.not(c);
        let y = self.and(nc, b);
        self.or(x, y)
    }

    fn xnor(&mut self, a: Self::T, b: Self::T) -> Self::T {
        let na = self.not(a);
        self.ite(b, a, na)
    }

    /// `x` inside `care`: conjoined with it, or with `HYBRID_FWD_MIN` any small function
    /// that agrees with `x` there.
    fn within(&mut self, x: Self::T, care: Self::T) -> Self::T {
        self.and(x, care)
    }

    /// `x` made small given that only `care` matters; the identity unless `HYBRID_FWD_MIN`.
    fn small(&mut self, x: Self::T, _care: Self::T) -> Self::T {
        x
    }

    /// Whether records `x` and `y` are the same where it matters.
    fn settled(&mut self, x: &[Self::T], y: &[Self::T], _care: Self::T) -> bool {
        x == y
    }

    fn lit(&mut self, v: u32, pos: bool) -> Self::T {
        let x = self.env(v);
        if pos { x } else { self.not(x) }
    }

    fn all(&mut self, xs: impl IntoIterator<Item = Self::T>) -> Self::T {
        let mut acc = self.konst(true);
        for x in xs {
            acc = self.and(acc, x);
        }
        acc
    }

    fn any(&mut self, xs: impl IntoIterator<Item = Self::T>) -> Self::T {
        let mut acc = self.konst(false);
        for x in xs {
            acc = self.or(acc, x);
        }
        acc
    }
}

/// BDDs whose variables `0..env` are the environment bits.
pub struct Bdds<'a>(pub &'a mut Bdd);

impl Alg for Bdds<'_> {
    type T = Node;
    fn konst(&mut self, b: bool) -> Node {
        if b { TRUE } else { FALSE }
    }
    fn env(&mut self, v: u32) -> Node {
        self.0.lit(level(v), true)
    }
    fn and(&mut self, a: Node, b: Node) -> Node {
        self.0.and(a, b)
    }
    fn not(&mut self, a: Node) -> Node {
        self.0.not(a)
    }
    fn or(&mut self, a: Node, b: Node) -> Node {
        self.0.or(a, b)
    }
    fn within(&mut self, x: Node, care: Node) -> Node {
        if fwd_min() { self.0.simplify(x, care) } else { self.0.and(x, care) }
    }
    fn small(&mut self, x: Node, care: Node) -> Node {
        if fwd_min() { self.0.simplify(x, care) } else { x }
    }
    fn settled(&mut self, x: &[Node], y: &[Node], care: Node) -> bool {
        if fwd_min() { x.iter().zip(y).all(|(&p, &q)| self.0.agree(p, q, care)) } else { x == y }
    }
}

/// Whether the forward engine treats its care set as don't-cares (`HYBRID_FWD_MIN`), as
/// the backward engine's `min` does.
pub fn fwd_min() -> bool {
    static ON: std::sync::OnceLock<bool> = std::sync::OnceLock::new();
    *ON.get_or_init(|| std::env::var("HYBRID_FWD_MIN").is_ok())
}

/// Shared Boolean circuits whose environment-only parts stay BDDs.
pub struct Exprs<'a> {
    pub bdd: &'a mut Bdd,
    pub store: &'a mut Store,
}

impl Alg for Exprs<'_> {
    type T = Expr;
    fn konst(&mut self, b: bool) -> Expr {
        Expr::Env(if b { TRUE } else { FALSE })
    }
    fn env(&mut self, v: u32) -> Expr {
        Expr::Env(self.bdd.lit(v, true))
    }
    fn and(&mut self, a: Expr, b: Expr) -> Expr {
        self.store.and(self.bdd, [a, b])
    }
    fn not(&mut self, a: Expr) -> Expr {
        a.not(self.bdd)
    }
}

/// Concrete evaluation under one environment.
pub struct Conc<'a>(pub &'a [bool]);

impl Alg for Conc<'_> {
    type T = bool;
    fn konst(&mut self, b: bool) -> bool {
        b
    }
    fn env(&mut self, v: u32) -> bool {
        self.0[v as usize]
    }
    fn and(&mut self, a: bool, b: bool) -> bool {
        a && b
    }
    fn not(&mut self, a: bool) -> bool {
        !a
    }
}

/// Kleene three-valued evaluation under a partial environment: `None` is unknown, and an
/// operation is known whenever every completion of its unknown inputs agrees.
pub struct Tern<'a>(pub &'a [Option<bool>]);

impl Alg for Tern<'_> {
    type T = Option<bool>;
    fn konst(&mut self, b: bool) -> Option<bool> {
        Some(b)
    }
    fn env(&mut self, v: u32) -> Option<bool> {
        self.0[v as usize]
    }
    fn and(&mut self, a: Option<bool>, b: Option<bool>) -> Option<bool> {
        match (a, b) {
            (Some(false), _) | (_, Some(false)) => Some(false),
            (Some(true), Some(true)) => Some(true),
            _ => None,
        }
    }
    fn not(&mut self, a: Option<bool>) -> Option<bool> {
        a.map(|x| !x)
    }
    fn ite(&mut self, c: Option<bool>, a: Option<bool>, b: Option<bool>) -> Option<bool> {
        match c {
            Some(true) => a,
            Some(false) => b,
            None if a == b => a,
            None => None,
        }
    }
}

/// The bits of field `f` of record `r`, LSB first.
fn field<'r, T>(s: &Schema, r: &'r [T], f: usize) -> &'r [T] {
    let o = s.offs[f] as usize;
    &r[o..o + s.widths[f] as usize]
}

/// Whether `x < y` and whether `x == y`, for bit-vectors LSB first.
fn less<A: Alg>(a: &mut A, x: &[A::T], y: &[A::T]) -> (A::T, A::T) {
    let (mut lt, mut eq) = (a.konst(false), a.konst(true));
    for i in (0..x.len()).rev() {
        let (nx, ny) = (a.not(x[i]), a.not(y[i]));
        let here = a.and(nx, y[i]);
        let step = a.and(eq, here);
        lt = a.or(lt, step);
        let same = a.ite(x[i], y[i], ny);
        eq = a.and(eq, same);
    }
    (lt, eq)
}

/// Whether bit-vector `x` (LSB first) is below the constant `k`, and whether it equals it.
fn less_k<A: Alg>(a: &mut A, x: &[A::T], k: u64) -> (A::T, A::T) {
    let y: Vec<_> = (0..x.len()).map(|i| a.konst(k >> i & 1 == 1)).collect();
    if k >> x.len() != 0 {
        let t = a.konst(true);
        let f = a.konst(false);
        return (t, f);
    }
    less(a, x, &y)
}

pub fn test<A: Alg>(a: &mut A, s: &Schema, r: &[A::T], t: &Test) -> A::T {
    match *t {
        Test::Env(v, b) => a.lit(v, b),
        Test::Bit(f, i, b) => {
            let x = r[s.bit(f, i)];
            if b { x } else { a.not(x) }
        }
        Test::Cmp(f, cmp, k) => {
            let (lt, eq) = less_k(a, field(s, r, f), k);
            match cmp {
                Cmp::Eq => eq,
                Cmp::Ne => a.not(eq),
                Cmp::Lt => lt,
                Cmp::Ge => a.not(lt),
            }
        }
    }
}

pub fn guard<A: Alg>(a: &mut A, s: &Schema, r: &[A::T], g: &Guard) -> A::T {
    let mut any = a.konst(false);
    for term in g {
        let mut all = a.konst(true);
        for t in term {
            let x = test(a, s, r, t);
            all = a.and(all, x);
        }
        any = a.or(any, all);
    }
    any
}

/// The record with `upds` applied, and whether no addition overflowed.
fn update<A: Alg>(a: &mut A, s: &Schema, r: &[A::T], upds: &[Upd]) -> (Vec<A::T>, A::T) {
    let mut out = r.to_vec();
    let mut ok = a.konst(true);
    for u in upds {
        match *u {
            Upd::Set(f, k) => {
                for i in 0..s.widths[f] {
                    out[s.bit(f, i)] = a.konst(k >> i & 1 == 1);
                }
            }
            Upd::Bit(f, i, b) => out[s.bit(f, i)] = a.konst(b),
            Upd::Add(f, k) => {
                let mut carry = a.konst(false);
                for i in 0..s.widths[f] {
                    let p = s.bit(f, i);
                    let kb = a.konst(k >> i & 1 == 1);
                    let x = out[p];
                    let nk = a.not(kb);
                    let xk = a.ite(x, nk, kb);
                    let nxk = a.not(xk);
                    out[p] = a.ite(carry, nxk, xk);
                    let both = a.and(x, kb);
                    let one = a.or(x, kb);
                    let c1 = a.and(carry, one);
                    carry = a.or(both, c1);
                }
                let wide = a.konst(k >> s.widths[f] != 0);
                let over = a.or(carry, wide);
                let fine = a.not(over);
                ok = a.and(ok, fine);
            }
        }
    }
    (out, ok)
}

/// The record with every bit false: no route.
pub fn none<A: Alg>(a: &mut A, s: &Schema) -> Vec<A::T> {
    (0..s.width).map(|_| a.konst(false)).collect()
}

fn mux<A: Alg>(a: &mut A, c: A::T, x: &[A::T], y: &[A::T]) -> Vec<A::T> {
    x.iter().zip(y).map(|(&p, &q)| a.ite(c, p, q)).collect()
}

/// The offer an edge makes from the sender's record: its first matching case applied.
pub fn transfer<A: Alg>(a: &mut A, s: &Schema, r: &[A::T], cases: &[Case]) -> Vec<A::T> {
    let mut out = none(a, s);
    let mut rest = r[0];
    for c in cases {
        let g = guard(a, s, r, &c.guard);
        let hit = a.and(rest, g);
        let ng = a.not(g);
        rest = a.and(rest, ng);
        if let Some(upds) = &c.action {
            let (mut rec, ok) = update(a, s, r, upds);
            let take = a.and(hit, ok);
            rec[0] = a.konst(true);
            out = mux(a, take, &rec, &out);
        }
    }
    out
}

pub fn origin<A: Alg>(a: &mut A, s: &Schema, o: &Origin) -> Vec<A::T> {
    let empty = none(a, s);
    let g = guard(a, s, &empty, &o.guard);
    let mut rec = vec![g];
    for &v in &o.bits {
        let x = match v {
            Val::Const(b) => a.konst(b),
            Val::Env(v, b) => a.lit(v, b),
        };
        rec.push(a.and(g, x));
    }
    rec
}

/// Whether valid record `x` is strictly preferred to valid record `y`.
pub fn better<A: Alg>(a: &mut A, s: &Schema, x: &[A::T], y: &[A::T]) -> A::T {
    let (mut res, mut eq) = (a.konst(false), a.konst(true));
    for &(f, high) in &s.key {
        let (fx, fy) = (field(s, x, f), field(s, y, f));
        let (lt, same) = if high { less(a, fy, fx) } else { less(a, fx, fy) };
        let here = a.and(eq, lt);
        res = a.or(res, here);
        eq = a.and(eq, same);
    }
    res
}

/// The best of `offers`, earlier offers winning equal keys.
pub fn select<A: Alg>(a: &mut A, s: &Schema, offers: &[Vec<A::T>]) -> Vec<A::T> {
    let mut best = match offers.first() {
        Some(o) => o.clone(),
        None => return none(a, s),
    };
    for o in &offers[1..] {
        let b = better(a, s, o, &best);
        let nv = a.not(best[0]);
        let win = a.or(nv, b);
        let take = a.and(o[0], win);
        best = mux(a, take, o, &best);
    }
    best
}

/// Router `v`'s offers given every router's record.
pub fn offers<A: Alg>(a: &mut A, net: &Net, v: usize, state: &[Vec<A::T>]) -> Vec<Vec<A::T>> {
    let (os, es) = net.sources(v);
    let mut out: Vec<_> = os.into_iter().map(|o| origin(a, &net.schema, o)).collect();
    for e in es {
        out.push(transfer(a, &net.schema, &state[e.src], &e.cases));
    }
    out
}

/// Whether router `v`'s record satisfies a conjunction of tests (and is a route).
pub fn holds<A: Alg>(a: &mut A, s: &Schema, r: &[A::T], tests: &[Test]) -> A::T {
    let mut all = r[0];
    for t in tests {
        let x = test(a, s, r, t);
        all = a.and(all, x);
    }
    all
}

pub fn eq<A: Alg>(a: &mut A, x: &[A::T], y: &[A::T]) -> A::T {
    let mut all = a.konst(true);
    for (&p, &q) in x.iter().zip(y) {
        let e = a.xnor(p, q);
        all = a.and(all, e);
    }
    all
}

/// The admitted environments: every `assume` line and, under a budget, at most `k` of the
/// failure bits false.
pub fn admitted(bdd: &mut Bdd, net: &Net, budget: Option<usize>) -> Node {
    let mut h = TRUE;
    let empty = vec![FALSE; net.schema.width as usize];
    for g in &net.assume {
        let x = guard(&mut Bdds(bdd), &net.schema, &empty, g);
        h = bdd.and(h, x);
    }
    if let Some(k) = budget {
        let b = bdd.at_most_false(&net.fail.iter().map(|&v| level(v)).collect::<Vec<_>>(), k);
        h = bdd.and(h, b);
    }
    h
}

/// Concrete check of one state: every router holds its best offer (on `routers`), and the
/// query's DNF holds.
pub fn stable(net: &Net, env: &[bool], state: &[Vec<bool>], routers: &[usize]) -> bool {
    let mut a = Conc(env);
    routers.iter().all(|&v| {
        let o = offers(&mut a, net, v, state);
        select(&mut a, &net.schema, &o) == state[v]
    })
}
