//! Rank-free network specifications: routes are records of symbolic bit-vector fields.
//!
//! A route is a record of named fields. Preference is the lexicographic order of a list of
//! key fields, each preferring higher or lower values; equal keys are broken by the order of
//! a router's offers (origins first, then incoming edges in declaration order), so a router
//! never has two equally preferred offers. Every input that the network does not fix is an
//! environment bit: link and advertisement availability, community bits, AS-path length bits,
//! and AS-membership bits of external advertisements. `assume` constrains them jointly, which
//! is how correlations between those inputs are stated.
//!
//! Temporary restrictions of this prototype, stated so that results are not read beyond them:
//! the AS path is a length field plus membership bits for a fixed set of tracked ASes (enough
//! for loop prevention among tracked ASes and for "path contains AS X" filters, not general
//! regular expressions or path contents); adding to a field drops the route on overflow (a
//! bound on path length); MED, when used, is compared unconditionally like any key field.
//!
//! The text format, one item per line, `#` comments:
//!
//! ```text
//! env 12
//! fields lp:8 len:4 comm:4 seen:2
//! key -lp +len
//! routers 3
//! assume e0 | !e1            # DNF over environment bits; several lines conjoin
//! fail e4 e5                 # bits counted by a failure budget
//! origin 0 e0 : lp=100 len=[e1 e2 0 0] comm=[e3 0 0 0]
//! edge 0 1
//! case comm.0 : lp=200 len+=1 seen.0=1
//! case !seen.1 : len+=1
//! query q some 1{lp=200,comm.0} | !2{}
//! ```
//!
//! Guards are DNFs (`|` between terms, spaces between literals, `true` for the empty term)
//! over `eK`, `!eK`, and sender-route tests `f.i`, `!f.i`, `f=K`, `f!=K`, `f<K`, `f>=K`.
//! Cases are first-match; a route matching no case is not offered. Updates are `f=K`,
//! `f+=K`, `f.i=0|1`, or `drop`. Origin field values are integers or LSB-first bit lists of
//! `0`, `1`, `eK`, `!eK`. A query atom `R{tests}` holds when router `R` has a route passing
//! the comma-separated tests (`R{}`: any route), and `!R{...}` negates it.

use std::fmt;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Cmp {
    Eq,
    Ne,
    Lt,
    Ge,
}

/// A literal over the environment and the tested route.
#[derive(Clone, Debug, PartialEq)]
pub enum Test {
    Env(u32, bool),
    Bit(usize, u32, bool),
    Cmp(usize, Cmp, u64),
}

/// A disjunction of conjunctions.
pub type Guard = Vec<Vec<Test>>;

#[derive(Clone, Debug, PartialEq)]
pub enum Upd {
    Set(usize, u64),
    Add(usize, u64),
    Bit(usize, u32, bool),
}

#[derive(Clone, Debug, PartialEq)]
pub struct Case {
    pub guard: Guard,
    /// `None` drops the route.
    pub action: Option<Vec<Upd>>,
}

#[derive(Clone, Debug)]
pub struct Edge {
    pub src: usize,
    pub dst: usize,
    pub cases: Vec<Case>,
}

/// One input bit of an origin route.
#[derive(Clone, Copy, Debug, PartialEq)]
pub enum Val {
    Const(bool),
    Env(u32, bool),
}

#[derive(Clone, Debug, PartialEq)]
pub struct Origin {
    pub router: usize,
    pub guard: Guard,
    /// Per field bit, in record order (the valid bit excluded).
    pub bits: Vec<Val>,
}

#[derive(Clone, Debug)]
pub struct Atom {
    pub router: usize,
    pub tests: Vec<Test>,
    pub holds: bool,
}

#[derive(Clone, Debug)]
pub struct Query {
    pub name: String,
    /// Asks for the environments with no satisfying stable state.
    pub no: bool,
    pub dnf: Vec<Vec<Atom>>,
}

/// Field layout. A record is a valid bit followed by every field's bits, LSB first.
#[derive(Clone, Debug, Default, PartialEq)]
pub struct Schema {
    pub names: Vec<String>,
    pub widths: Vec<u32>,
    pub offs: Vec<u32>,
    /// Record width including the valid bit.
    pub width: u32,
    /// Key fields in order, with `true` when higher values are preferred.
    pub key: Vec<(usize, bool)>,
}

impl Schema {
    pub fn field(&self, name: &str) -> usize {
        self.names.iter().position(|n| n == name).unwrap_or_else(|| panic!("unknown field {name}"))
    }

    /// The record position of bit `i` of field `f`.
    pub fn bit(&self, f: usize, i: u32) -> usize {
        assert!(i < self.widths[f], "bit {i} outside field {}", self.names[f]);
        (self.offs[f] + i) as usize
    }
}

#[derive(Clone, Debug, Default)]
pub struct Net {
    pub env: u32,
    pub schema: Schema,
    pub routers: usize,
    pub assume: Vec<Guard>,
    pub fail: Vec<u32>,
    pub origins: Vec<Origin>,
    pub edges: Vec<Edge>,
    pub queries: Vec<Query>,
    /// Per router, the indices of its origins, incoming edges, and outgoing edges, in
    /// declaration order.
    pub born: Vec<Vec<usize>>,
    pub into: Vec<Vec<usize>>,
    pub out: Vec<Vec<usize>>,
}

#[derive(Debug)]
pub struct ParseError(pub usize, pub String);

impl fmt::Display for ParseError {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        write!(f, "line {}: {}", self.0, self.1)
    }
}

fn num(s: &str) -> u64 {
    s.parse().unwrap_or_else(|_| panic!("not a number: {s}"))
}

fn env_lit(s: &str) -> Option<(u32, bool)> {
    let (pos, rest) = s.strip_prefix('!').map_or((true, s), |r| (false, r));
    rest.strip_prefix('e').and_then(|n| n.parse().ok()).map(|n| (n, pos))
}

impl Net {
    fn test(&self, s: &str) -> Test {
        if let Some((v, b)) = env_lit(s) {
            assert!(v < self.env, "environment bit {v} out of range");
            return Test::Env(v, b);
        }
        let (pos, body) = s.strip_prefix('!').map_or((true, s), |r| (false, r));
        if let Some((f, i)) = body.split_once('.') {
            let f = self.schema.field(f);
            let i: u32 = i.parse().expect("bit index");
            self.schema.bit(f, i);
            return Test::Bit(f, i, pos);
        }
        assert!(pos, "negate comparisons with != or >=: {s}");
        for (op, cmp) in [("!=", Cmp::Ne), (">=", Cmp::Ge), ("=", Cmp::Eq), ("<", Cmp::Lt)] {
            if let Some((f, k)) = body.split_once(op) {
                return Test::Cmp(self.schema.field(f), cmp, num(k));
            }
        }
        panic!("bad test {s}")
    }

    fn guard(&self, s: &str) -> Guard {
        s.split('|')
            .map(|t| t.split_whitespace().filter(|w| *w != "true").map(|w| self.test(w)).collect())
            .collect()
    }

    fn atom(&self, s: &str) -> Atom {
        let (holds, body) = s.strip_prefix('!').map_or((true, s), |r| (false, r));
        let (r, rest) = body.split_once('{').expect("atom R{tests}");
        let tests = rest.strip_suffix('}').expect("atom closes with }");
        let tests = tests.split(',').filter(|t| !t.is_empty()).map(|t| self.test(t)).collect();
        let router: usize = r.parse().expect("router");
        assert!(router < self.routers, "router {router} out of range");
        Atom { router, tests, holds }
    }

    pub fn parse(text: &str) -> Net {
        let mut net = Net::default();
        net.read(text);
        net.born = vec![Vec::new(); net.routers];
        net.into = vec![Vec::new(); net.routers];
        net.out = vec![Vec::new(); net.routers];
        net.origins.iter().enumerate().for_each(|(k, o)| net.born[o.router].push(k));
        for (k, e) in net.edges.iter().enumerate() {
            net.into[e.dst].push(k);
            net.out[e.src].push(k);
        }
        net
    }

    /// The origins and edges of `text` (`origin`, `edge`, and `case` lines) read against
    /// this network's schema, routers, and environment, in the order written.
    pub fn fragment(&self, text: &str) -> (Vec<Origin>, Vec<Edge>) {
        let mut net = Net { env: self.env, routers: self.routers, schema: self.schema.clone(), ..Net::default() };
        net.read(text);
        (net.origins, net.edges)
    }

    /// The edges whose cases and the origins that differ in `next`, each with its index.
    ///
    /// # Panics
    ///
    /// Panics unless `next` has this network's routers, environment, schema, assumptions,
    /// and failure bits, and its origins and edges at the same routers in the same order.
    pub fn diff(&self, next: &Net) -> (Vec<(usize, Vec<Case>)>, Vec<(usize, Origin)>) {
        let frame = |n: &Net| (n.routers, n.env, n.schema.clone(), n.assume.clone(), n.fail.clone());
        assert!(frame(self) == frame(next), "an edit keeps the routers, environment, schema, assumptions, and failure bits");
        let ends = |n: &Net| (n.origins.iter().map(|o| o.router).collect::<Vec<_>>(), n.edges.iter().map(|e| (e.src, e.dst)).collect::<Vec<_>>());
        assert!(ends(self) == ends(next), "an edit keeps every origin's router and every edge's endpoints");
        let edges = self.edges.iter().zip(&next.edges).enumerate().filter(|(_, (a, b))| a.cases != b.cases).map(|(k, (_, b))| (k, b.cases.clone())).collect();
        let origins = self.origins.iter().zip(&next.origins).enumerate().filter(|(_, (a, b))| a != b).map(|(o, (_, b))| (o, b.clone())).collect();
        (edges, origins)
    }

    fn read(&mut self, text: &str) {
        let net = self;
        for (n, raw) in text.lines().enumerate() {
            let line = raw.split('#').next().unwrap().trim();
            let Some((head, rest)) = line.split_once(char::is_whitespace).or((!line.is_empty()).then_some((line, ""))) else {
                continue;
            };
            let rest = rest.trim();
            let ctx = |msg: &str| format!("line {}: {msg}: {raw}", n + 1);
            match head {
                "env" => net.env = num(rest) as u32,
                "routers" => net.routers = num(rest) as usize,
                "fields" => {
                    let mut off = 1;
                    for w in rest.split_whitespace() {
                        let (name, width) = w.split_once(':').expect("name:width");
                        let width = num(width) as u32;
                        assert!((1..=63).contains(&width), "{}", ctx("field width 1..63"));
                        net.schema.names.push(name.into());
                        net.schema.widths.push(width);
                        net.schema.offs.push(off);
                        off += width;
                    }
                    net.schema.width = off;
                }
                "key" => {
                    for w in rest.split_whitespace() {
                        let (high, name) = match w.split_at(1) {
                            ("-", n) => (true, n),
                            ("+", n) => (false, n),
                            _ => panic!("{}", ctx("key fields start with - (higher) or + (lower)")),
                        };
                        net.schema.key.push((net.schema.field(name), high));
                    }
                }
                "assume" => {
                    let g = net.guard(rest);
                    net.assume.push(g);
                }
                "fail" => net.fail = rest.split_whitespace().map(|w| env_lit(w).expect("eK").0).collect(),
                "origin" => {
                    let (lhs, rhs) = rest.split_once(':').expect("origin R guard : fields");
                    let (r, g) = lhs.trim().split_once(char::is_whitespace).unwrap_or((lhs.trim(), "true"));
                    let router = num(r) as usize;
                    let guard = net.guard(g);
                    assert!(guard.iter().flatten().all(|t| matches!(t, Test::Env(..))), "{}", ctx("origin guards read env only"));
                    let mut bits = vec![Val::Const(false); net.schema.width as usize - 1];
                    let mut rhs = rhs.trim();
                    while !rhs.is_empty() {
                        let (name, after) = rhs.split_once('=').expect("field=value");
                        let f = net.schema.field(name.trim());
                        let (value, next) = if let Some(list) = after.strip_prefix('[') {
                            let (inner, next) = list.split_once(']').expect("closing ]");
                            let vals: Vec<Val> = inner
                                .split_whitespace()
                                .map(|w| match w {
                                    "0" => Val::Const(false),
                                    "1" => Val::Const(true),
                                    _ => {
                                        let (v, b) = env_lit(w).expect("0, 1, eK, or !eK");
                                        Val::Env(v, b)
                                    }
                                })
                                .collect();
                            assert_eq!(vals.len() as u32, net.schema.widths[f], "{}", ctx("bit list width"));
                            (vals, next)
                        } else {
                            let (k, next) = after.split_once(char::is_whitespace).unwrap_or((after, ""));
                            let k = num(k);
                            assert!(k >> net.schema.widths[f] == 0, "{}", ctx("constant too wide"));
                            ((0..net.schema.widths[f]).map(|i| Val::Const(k >> i & 1 == 1)).collect(), next)
                        };
                        for (i, v) in value.into_iter().enumerate() {
                            bits[net.schema.offs[f] as usize - 1 + i] = v;
                        }
                        rhs = next.trim();
                    }
                    net.origins.push(Origin { router, guard, bits });
                }
                "edge" => {
                    let mut it = rest.split_whitespace().map(|w| num(w) as usize);
                    let (src, dst) = (it.next().unwrap(), it.next().unwrap());
                    assert!(src < net.routers && dst < net.routers, "{}", ctx("router out of range"));
                    net.edges.push(Edge { src, dst, cases: Vec::new() });
                }
                "case" => {
                    let (g, a) = rest.split_once(':').expect("case guard : updates");
                    let guard = net.guard(g);
                    let action = (a.trim() != "drop").then(|| {
                        a.split_whitespace()
                            .map(|u| {
                                if let Some((f, k)) = u.split_once("+=") {
                                    Upd::Add(net.schema.field(f), num(k))
                                } else {
                                    let (lhs, k) = u.split_once('=').expect("update f=K");
                                    match lhs.split_once('.') {
                                        Some((f, i)) => {
                                            let f = net.schema.field(f);
                                            let i = num(i) as u32;
                                            net.schema.bit(f, i);
                                            Upd::Bit(f, i, num(k) == 1)
                                        }
                                        None => {
                                            let f = net.schema.field(lhs);
                                            let k = num(k);
                                            assert!(k >> net.schema.widths[f] == 0, "constant too wide");
                                            Upd::Set(f, k)
                                        }
                                    }
                                }
                            })
                            .collect()
                    });
                    net.edges.last_mut().expect("case after edge").cases.push(Case { guard, action });
                }
                "query" => {
                    let mut it = rest.splitn(3, char::is_whitespace);
                    let name = it.next().unwrap().to_string();
                    let no = match it.next().unwrap() {
                        "some" => false,
                        "no" => true,
                        k => panic!("{}", ctx(&format!("query kind {k}"))),
                    };
                    let body = it.next().unwrap_or("true");
                    let dnf = body
                        .split('|')
                        .map(|t| t.split_whitespace().filter(|w| *w != "true").map(|w| net.atom(w)).collect())
                        .collect();
                    net.queries.push(Query { name, no, dnf });
                }
                _ => panic!("{}", ctx("unknown item")),
            }
        }
    }

    /// The offers of router `v`: its origins, then its incoming edges.
    pub fn sources(&self, v: usize) -> (Vec<&Origin>, Vec<&Edge>) {
        (self.born[v].iter().map(|&k| &self.origins[k]).collect(), self.into[v].iter().map(|&k| &self.edges[k]).collect())
    }
}
