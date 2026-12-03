//! Stable-routing specs over symbolic environments: the data model, the text format, the
//! concrete checker, and the classes of predicate values.

use std::collections::HashMap;

use crate::bdd::{Bdd, FALSE, Node, TRUE};
use crate::scenario;

/// A variable and its required value.
pub type Lit = (u32, bool);

/// A conjunction of environment literals `env`, literals `attr` over the sender's attribute
/// bits, literals `pred` over the spec's named predicates, and literals `sel` over the spec's
/// selection atoms ([`Spec::sels`]), which read other routers' selections.
#[derive(Clone, Debug, Default, PartialEq, Eq, Hash)]
pub struct Term {
    pub env: Vec<Lit>,
    pub attr: Vec<Lit>,
    pub pred: Vec<Lit>,
    pub sel: Vec<Lit>,
}

impl Term {
    /// Whether the term holds for a sender route with attribute bits `attr` in `env` and
    /// `state` of `spec`, given each predicate's value `preds` in `env`.
    pub fn holds(&self, spec: &Spec, env: &[bool], attr: &[bool], preds: &[bool], state: &[(usize, Vec<bool>)]) -> bool {
        self.env.iter().all(|&(i, b)| env[i as usize] == b)
            && self.attr.iter().all(|&(j, b)| attr[j as usize] == b)
            && self.pred.iter().all(|&(p, b)| preds[p as usize] == b)
            && self.sel.iter().all(|&(k, b)| spec.sels[k as usize].holds(state, spec.top) == b)
    }
}

/// One guarded case of an edge: its guard (a disjunction of terms) and its rank table, stored
/// sparsely: per sender rank it maps to a route, sorted by sender rank, the offered rank and the
/// attribute bits written. Every other sender rank is offered `top`.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct Case {
    pub guard: Vec<Term>,
    pub entries: Vec<(usize, usize, Vec<Lit>)>,
}

impl Case {
    /// The case with a dense rank table and per-rank writes (writes for `top` are dropped).
    pub fn new(guard: Vec<Term>, table: &[usize], write: &[Vec<Lit>], top: usize) -> Case {
        let entries = (0..top).filter(|&x| table[x] < top).map(|x| (x, table[x], write[x].clone())).collect();
        Case { guard, entries }
    }

    /// The index in `entries` of sender rank `x`, if the case maps it to a route.
    pub fn find(&self, x: usize) -> Option<usize> {
        self.entries.binary_search_by_key(&x, |e| e.0).ok()
    }

    /// The rank offered for sender rank `x`.
    pub fn target(&self, x: usize, top: usize) -> usize {
        self.find(x).map_or(top, |i| self.entries[i].1)
    }
}

/// One directed edge with pairwise disjoint cases; a sender state no case matches offers `top`.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct Edge {
    pub src: usize,
    pub dst: usize,
    pub cases: Vec<Case>,
}

/// Router `v` selects one of `bad`, with attribute bits satisfying `attr`.
#[derive(Clone, Debug)]
pub struct Atom {
    pub v: usize,
    pub bad: Vec<usize>,
    pub attr: Vec<Lit>,
}

impl Atom {
    /// Parses `v r.. [: lit..]`, router `v` selecting one of ranks `r` with attribute
    /// literals `a<j>` or `!a<j>`.
    pub fn parse(w: &[&str]) -> Atom {
        let c = w.iter().position(|&x| x == ":").unwrap_or(w.len());
        let lit = |x: &&str| {
            let (y, b) = x.strip_prefix('!').map_or((*x, true), |y| (y, false));
            (y[1..].parse().unwrap(), b)
        };
        Atom { v: w[0].parse().unwrap(), bad: w[1..c].iter().map(|x| x.parse().unwrap()).collect(), attr: w.get(c + 1..).unwrap_or(&[]).iter().map(lit).collect() }
    }

    /// The atom in the format of [`Atom::parse`].
    pub fn text(&self) -> String {
        let words = std::iter::once(self.v).chain(self.bad.iter().copied()).map(|x| x.to_string());
        let colon = (!self.attr.is_empty()).then(|| ":".to_string());
        let attr = self.attr.iter().map(|&(j, b)| format!("{}a{j}", if b { "" } else { "!" }));
        words.chain(colon).chain(attr).collect::<Vec<_>>().join(" ")
    }

    /// Whether `state` satisfies the atom; attribute literals apply only to a route.
    pub fn holds(&self, state: &[(usize, Vec<bool>)], top: usize) -> bool {
        let (x, a) = &state[self.v];
        self.bad.contains(x) && (*x == top || self.attr.iter().all(|&(j, b)| a[j as usize] == b))
    }
}

/// A question about the stable states: whether some admitted environment has a stable state
/// satisfying the formula `terms`, or with `no`, has none. The formula is a disjunction of
/// terms, each a conjunction of atoms required to hold (paired with `true`) or to fail. An
/// empty term holds, so `no` with one empty term asks for an environment without a stable
/// state, and "every admitted environment has a stable state satisfying the formula" is the
/// negated answer of `no`.
///
/// One stable state satisfies the whole formula: atoms about different routers are joint.
#[derive(Clone, Debug)]
pub struct Query {
    pub name: String,
    pub no: bool,
    pub terms: Vec<Vec<(Atom, bool)>>,
}

impl Query {
    /// The query that some stable state satisfies `atom`.
    pub fn one(name: String, atom: Atom) -> Query {
        Query { name, no: false, terms: vec![vec![(atom, true)]] }
    }

    /// The atom of a query that some stable state satisfies one atom, which the screen and the
    /// backward check bound.
    pub fn atom(&self) -> Option<&Atom> {
        match (&self.terms[..], self.no) {
            ([t], false) => match &t[..] {
                [(a, true)] => Some(a),
                _ => None,
            },
            _ => None,
        }
    }

    /// Parses the words of a `query` line after `query` ([`Spec::parse`]).
    pub fn parse(w: &[&str]) -> Query {
        let no = w.get(1) == Some(&"no");
        let atom = |a: &[&str]| {
            let (v, b) = a[0].strip_prefix('!').map_or((a[0], true), |y| (y, false));
            (Atom::parse(&[&[v], &a[1..]].concat()), b)
        };
        let terms = w[1 + no as usize..].split(|&x| x == "|").map(|t| t.split(|&x| x == "&").filter(|a| !a.is_empty()).map(atom).collect()).collect();
        Query { name: w[0].to_string(), no, terms }
    }

    /// Whether `state` satisfies the formula.
    pub fn holds(&self, state: &[(usize, Vec<bool>)], top: usize) -> bool {
        self.terms.iter().any(|t| t.iter().all(|(a, b)| a.holds(state, top) == *b))
    }
}

/// A network over `bits` environment bits and `attrs` attribute bits.
#[derive(Clone, Debug)]
pub struct Spec {
    pub bits: u32,
    pub attrs: u32,
    pub top: usize,
    pub origin: Vec<usize>,
    /// Per router, pairs `(attribute bit, environment bit)`: the origin route's attribute bit
    /// equals that environment bit. Other attribute bits of an origin route are clear.
    pub inject: Vec<Vec<(u32, u32)>>,
    /// The environment bits a failure budget counts, failed when clear.
    pub fail: Vec<u32>,
    /// The number of attribute groups. A route's attribute bits are variables of its rank's
    /// group, so routes with independent attributes (such as routes from different external
    /// actors) can sit in different parts of the variable order. Transfers keep a route in its
    /// group.
    pub groups: u32,
    /// The group of each rank.
    pub group: Vec<u32>,
    /// The BDD level of each environment bit, followed by that of each group's attribute bits.
    pub order: Vec<u32>,
    /// A disjunction of environment terms every admitted environment satisfies (no constraint
    /// when empty), such as the canonical form of a symbolic prefix.
    pub assume: Vec<Vec<Lit>>,
    /// Named predicates over environment bits, each a disjunction of terms, which guard terms
    /// may use (such as membership of a symbolic prefix in a prefix list).
    pub preds: Vec<Vec<Vec<Lit>>>,
    /// Selection atoms, numbered in order, which guard terms may read: a guard literal on
    /// atom `k` holds when the stable state satisfies `sels[k]` (or fails it), as a route
    /// computed by one protocol may be advertised by another only while it is selected.
    pub sels: Vec<Atom>,
    pub edges: Vec<Edge>,
}

impl Spec {
    /// The same network with explicit environment cubes as literal guards and no attributes.
    pub fn from_scenario(spec: &scenario::Spec) -> Spec {
        let lits = |c: scenario::Cube| (0..64).filter(|i| c.mask >> i & 1 == 1).map(|i| (i, c.bits >> i & 1 == 1)).collect();
        Spec {
            bits: spec.bits,
            attrs: 0,
            top: spec.top,
            origin: spec.origin.clone(),
            inject: vec![Vec::new(); spec.origin.len()],
            fail: (0..spec.bits).collect(),
            groups: 1,
            group: vec![0; spec.top + 1],
            order: (0..spec.bits).collect(),
            assume: Vec::new(),
            preds: Vec::new(),
            sels: Vec::new(),
            edges: spec
                .edges
                .iter()
                .map(|e| Edge {
                    src: e.src,
                    dst: e.dst,
                    cases: e.cases.iter().map(|(c, t)| Case::new(vec![Term { env: lits(*c), ..Term::default() }], t, &vec![Vec::new(); t.len()], spec.top)).collect(),
                })
                .collect(),
        }
    }

    /// Parses either the explicit format of [`scenario::Spec::parse`] or the symbolic format:
    /// `sym bits B attrs K top T`, `origin o..`, `inject v a e ..` (pairs), `fail i..`,
    /// `groups G`, `group g0..gT`, `order l..`, `assume lit.. | lit.. ..`, `pred lit.. | lit.. ..` (predicates numbered in
    /// order), `edge src dst n` followed by `n` lines `case lit.. | lit.. : x>t..` (a
    /// disjunction of terms, and per sender rank `x` the case maps to a route, its offered rank
    /// `t`), and `query name [no] atom & atom | atom ..` (a [`Query`]; an atom `v r.. [: lit..]`
    /// or `!v r.. [: lit..]`, router `v` selecting one of ranks `r` with attribute literals,
    /// or not), and `sel v r.. [: lit..]` (a selection atom, numbered in order). A literal is
    /// `p<k>` or `!p<k>` for predicate `k`, `e<i>` or `!e<i>` for an environment bit, `a<j>` or
    /// `!a<j>` for a sender attribute bit, `s<k>` or `!s<k>` for selection atom `k`.
    /// An entry may carry the bits written for that sender rank, as `x>t;a<j>=0;a<k>=1`.
    pub fn parse(text: &str) -> (Spec, Vec<Query>) {
        if !text.starts_with("sym") {
            let (rest, asked): (Vec<&str>, Vec<&str>) = text.lines().partition(|l| !l.starts_with("query "));
            let (spec, _) = scenario::Spec::parse(&rest.join("\n"));
            let queries = asked.iter().map(|l| Query::parse(&l.split_whitespace().collect::<Vec<_>>()[1..])).collect();
            return (Spec::from_scenario(&spec), queries);
        }
        let mut spec = Spec {
            bits: 0,
            attrs: 0,
            top: 0,
            origin: Vec::new(),
            inject: Vec::new(),
            fail: Vec::new(),
            groups: 1,
            group: Vec::new(),
            order: Vec::new(),
            assume: Vec::new(),
            preds: Vec::new(),
            sels: Vec::new(),
            edges: Vec::new(),
        };
        let (mut fail, mut order) = (None, None);
        let mut queries = Vec::new();
        let lit = |w: &str| -> Lit {
            let (neg, w) = w.strip_prefix('!').map_or((false, w), |w| (true, w));
            (w[1..].parse().unwrap(), !neg)
        };
        let terms = |ws: &[&str]| -> Vec<Term> {
            ws.split(|&x| x == "|")
                .map(|t| {
                    let kinds = ['e', 'a', 'p', 's'];
                    assert!(t.iter().all(|x| x.trim_start_matches('!').starts_with(kinds)), "a guard literal is none of e, a, p, and s");
                    let of = |k: char| t.iter().filter(|x| x.trim_start_matches('!').starts_with(k)).map(|x| lit(x)).collect();
                    Term { env: of('e'), attr: of('a'), pred: of('p'), sel: of('s') }
                })
                .collect()
        };
        for line in text.lines() {
            let w: Vec<&str> = line.split_whitespace().collect();
            let nums = |ws: &[&str]| -> Vec<usize> { ws.iter().map(|x| x.parse().unwrap()).collect() };
            let colon = w.iter().position(|&x| x == ":");
            match w[0] {
                "sym" => (spec.bits, spec.attrs, spec.top) = (w[2].parse().unwrap(), w[4].parse().unwrap(), w[6].parse().unwrap()),
                "origin" => {
                    spec.origin = nums(&w[1..]);
                    spec.inject = vec![Vec::new(); spec.origin.len()];
                }
                "inject" => {
                    let xs = nums(&w[1..]);
                    spec.inject[xs[0]] = xs[1..].chunks(2).map(|p| (p[0] as u32, p[1] as u32)).collect();
                    let inj = &spec.inject[xs[0]];
                    assert!((0..inj.len()).all(|i| inj[..i].iter().all(|p| p.0 != inj[i].0)), "an inject line names an attribute bit twice");
                }
                "fail" => fail = Some(nums(&w[1..]).into_iter().map(|i| i as u32).collect()),
                "groups" => spec.groups = w[1].parse().unwrap(),
                "group" => spec.group = nums(&w[1..]).into_iter().map(|g| g as u32).collect(),
                "order" => order = Some(nums(&w[1..]).into_iter().map(|i| i as u32).collect()),
                "assume" => spec.assume.extend(terms(&w[1..]).into_iter().map(|t| t.env)),
                "pred" => spec.preds.push(terms(&w[1..]).into_iter().map(|t| t.env).collect()),
                "sel" => spec.sels.push(Atom::parse(&w[1..])),
                "edge" => spec.edges.push(Edge { src: w[1].parse().unwrap(), dst: w[2].parse().unwrap(), cases: Vec::new() }),
                "case" => {
                    let c = colon.unwrap();
                    let write = |e: std::str::Split<'_, char>| -> Vec<Lit> { e.map(|x| x.split_once('=').map(|(a, b)| (a[1..].parse().unwrap(), b == "1")).unwrap()).collect() };
                    // Entries `x>t;writes` list only the sender ranks the case maps to a route.
                    let mut entries: Vec<(usize, usize, Vec<Lit>)> = w[c + 1..]
                        .iter()
                        .map(|e| {
                            let (x, rest) = e.split_once('>').unwrap();
                            let mut parts = rest.split(';');
                            (x.parse().unwrap(), parts.next().unwrap().parse().unwrap(), write(parts))
                        })
                        .collect();
                    entries.sort_unstable_by_key(|e| e.0);
                    assert!(entries.iter().all(|e| e.0 < spec.top && e.1 < spec.top), "an entry names the no-route rank");
                    assert!(entries.windows(2).all(|p| p[0].0 < p[1].0), "a case maps one sender rank twice");
                    assert!(entries.iter().all(|e| (0..e.2.len()).all(|i| e.2[..i].iter().all(|l| l.0 != e.2[i].0))), "an entry writes an attribute bit twice");
                    let case = Case { guard: terms(&w[1..c]), entries };
                    spec.edges.last_mut().unwrap().cases.push(case);
                }
                "query" => queries.push(Query::parse(&w[1..])),
                k => panic!("unknown spec line {k}"),
            }
        }
        spec.fail = fail.unwrap_or_else(|| (0..spec.bits).collect());
        if spec.group.is_empty() {
            spec.group = vec![0; spec.top + 1];
        }
        spec.order = order.unwrap_or_else(|| (0..spec.bits + spec.groups * spec.attrs).collect());
        let read = spec.edges.iter().flat_map(|e| &e.cases).flat_map(|c| &c.guard).flat_map(|t| &t.sel);
        assert!(read.into_iter().all(|l| (l.0 as usize) < spec.sels.len()), "a guard reads an undeclared selection atom");
        if let Some((e, a, b)) = spec.overlap() {
            panic!("cases {a} and {b} of edge {e} both hold in some admitted environment");
        }
        (spec, queries)
    }

    /// The first edge with two cases whose guards both hold for some sender route in some
    /// admitted environment, with those cases. The symbolic engines offer the route of every
    /// case that holds and [`Spec::offer`] that of the first, which agree when no edge has
    /// such cases.
    pub fn overlap(&self) -> Option<(usize, usize, usize)> {
        let mut bdd = Bdd::default();
        let cube = |bdd: &mut Bdd, t: &[Lit]| bdd.cube(&t.iter().map(|&(i, b)| (self.order[i as usize], b)).collect::<Vec<_>>());
        let dnf = |bdd: &mut Bdd, ts: &[Vec<Lit>]| {
            ts.iter().fold(FALSE, |f, t| {
                let c = cube(bdd, t);
                bdd.or(f, c)
            })
        };
        let preds: Vec<Node> = self.preds.iter().map(|p| dnf(&mut bdd, p)).collect();
        let domain = if self.assume.is_empty() { TRUE } else { dnf(&mut bdd, &self.assume) };
        // A sender route's attribute bits are read at the levels of group 0, after the
        // environment bits, whatever its group.
        let attr = |j: u32| self.order[(self.bits + j) as usize];
        // A selection literal is read as a variable of its own after the spec's levels, which
        // finds every overlap some selections allow.
        let sel = |k: u32| self.bits + self.groups * self.attrs + k;
        // Translated guards repeat a few conjunctions of predicates.
        let mut conj: HashMap<&[Lit], Node> = HashMap::new();
        for (e, edge) in self.edges.iter().enumerate() {
            let mut seen = FALSE;
            let mut guards = Vec::new();
            for case in &edge.cases {
                let g = case.guard.iter().fold(FALSE, |f, t| {
                    let lits: Vec<Lit> = t.env.iter().map(|&(i, b)| (self.order[i as usize], b)).chain(t.attr.iter().map(|&(j, b)| (attr(j), b))).chain(t.sel.iter().map(|&(k, b)| (sel(k), b))).collect();
                    let c = bdd.cube(&lits);
                    let p = *conj.entry(&t.pred).or_insert_with(|| {
                        t.pred.iter().fold(domain, |c, &(k, b)| {
                            let p = if b { preds[k as usize] } else { bdd.not(preds[k as usize]) };
                            bdd.and(c, p)
                        })
                    });
                    let c = bdd.and(c, p);
                    bdd.or(f, c)
                });
                if bdd.and(seen, g) != FALSE {
                    let a = guards.iter().position(|&h| bdd.and(h, g) != FALSE).unwrap();
                    return Some((e, a, guards.len()));
                }
                seen = bdd.or(seen, g);
                guards.push(g);
            }
        }
        None
    }

    /// The spec and queries in the symbolic format of [`Spec::parse`].
    pub fn text(&self, queries: &[Query]) -> String {
        let join = |xs: &mut dyn Iterator<Item = String>| xs.collect::<Vec<_>>().join(" ");
        let lit = |p: &str, &(v, b): &Lit| format!("{}{p}{v}", if b { "" } else { "!" });
        let mut out = format!("sym bits {} attrs {} top {}\n", self.bits, self.attrs, self.top);
        out += &format!("origin {}\n", join(&mut self.origin.iter().map(usize::to_string)));
        for (v, pairs) in self.inject.iter().enumerate().filter(|(_, p)| !p.is_empty()) {
            out += &format!("inject {v} {}\n", join(&mut pairs.iter().map(|(a, e)| format!("{a} {e}"))));
        }
        out += &format!("fail {}\n", join(&mut self.fail.iter().map(u32::to_string)));
        if self.groups > 1 {
            out += &format!("groups {}\ngroup {}\n", self.groups, join(&mut self.group.iter().map(u32::to_string)));
        }
        out += &format!("order {}\n", join(&mut self.order.iter().map(u32::to_string)));
        if !self.assume.is_empty() {
            let terms: Vec<String> = self.assume.iter().map(|t| join(&mut t.iter().map(|l| lit("e", l)))).collect();
            out += &format!("assume {}\n", terms.join(" | "));
        }
        for p in &self.preds {
            let terms: Vec<String> = p.iter().map(|t| join(&mut t.iter().map(|l| lit("e", l)))).collect();
            out += &format!("pred {}\n", terms.join(" | "));
        }
        for a in &self.sels {
            out += &format!("sel {}\n", a.text());
        }
        for e in &self.edges {
            out += &format!("edge {} {} {}\n", e.src, e.dst, e.cases.len());
            for c in &e.cases {
                let terms: Vec<String> = c
                    .guard
                    .iter()
                    .map(|t| {
                        join(&mut t.pred.iter().map(|l| lit("p", l)).chain(t.env.iter().map(|l| lit("e", l))).chain(t.attr.iter().map(|l| lit("a", l))).chain(t.sel.iter().map(|l| lit("s", l))))
                    })
                    .collect();
                let entries = c.entries.iter().map(|(x, t, w)| w.iter().fold(format!("{x}>{t}"), |s, &(a, b)| format!("{s};a{a}={}", b as u8)));
                out += &format!("case {} : {}\n", terms.join(" | "), join(&mut entries.into_iter()));
            }
        }
        for q in queries {
            let atom = |(a, b): &(Atom, bool)| format!("{}{}", if *b { "" } else { "!" }, a.text());
            let terms: Vec<String> = q.terms.iter().map(|t| t.iter().map(atom).collect::<Vec<_>>().join(" & ")).collect();
            out += &format!("query {}{} {}\n", q.name, if q.no { " no" } else { "" }, terms.join(" | "));
        }
        out
    }

    /// Whether some order of the routes, a router with a rank below `top`, is strictly worsened
    /// by every case and agrees with each router's preference among the ranks it can be
    /// offered, so each environment has one stable state in rank. A rank is compared only with
    /// the ranks of the same router, so rank numbers may be shared or interleaved across
    /// routers. Such an order exists exactly when the dependencies of [`Spec::cut`] have no
    /// cycle, so that it cuts nothing.
    pub fn increasing(&self) -> bool {
        self.cut().iter().all(Vec::is_empty)
    }

    /// Per router, the ranks whose selection backward questions read as an assumption instead
    /// of computing it, chosen so that the computed selections depend on each other without a
    /// cycle; ascending.
    ///
    /// A router's selection of a rank depends on the routes delivered at that rank and at
    /// every better candidate rank (its origin and the targets on its incoming edges), and a
    /// delivered route depends on the sender's selection. The graph has a node per router and
    /// candidate rank for the selection, and one for delivery at that rank or a better one,
    /// which chains a router's ranks in order without an arc per pair. Selecting `top` is the
    /// last node of the chain. A case whose guard reads a selection atom delivers depending on
    /// the atom's router selecting the atom's ranks, `top` included. Every cycle passes a
    /// selection, and `top` may be cut. Each strongly connected component is cut a router at a time: the router
    /// whose selections in the component have the most arcs inside it gives all of them, and
    /// what remains is cut again until no cycle is left. A router selects one rank, so its cut
    /// ranks cost the bits of one index among them.
    pub fn cut(&self) -> Vec<Vec<usize>> {
        let (n, top) = (self.origin.len(), self.top);
        let mut ranks: Vec<Vec<usize>> = self.origin.iter().map(|&x| vec![x]).collect();
        for e in &self.edges {
            ranks[e.dst].extend(e.cases.iter().flat_map(|c| &c.entries).map(|x| x.1));
        }
        for r in &mut ranks {
            r.retain(|&x| x < top);
            r.sort_unstable();
            r.dedup();
        }
        // Router `v`'s `i`-th candidate rank has selection node `2 * (base[v] + i)` and
        // delivery node one more. After its candidates comes `top`, whose selection depends on
        // delivery at every candidate rank.
        let mut base = vec![0; n + 1];
        for v in 0..n {
            base[v + 1] = base[v] + ranks[v].len() + 1;
        }
        let mut arcs: Vec<Vec<usize>> = vec![Vec::new(); 2 * base[n]];
        for e in &self.edges {
            for &(x, t, _) in e.cases.iter().flat_map(|c| &c.entries) {
                // A rank the sender is never offered is never selected.
                let (Ok(i), Ok(j)) = (ranks[e.src].binary_search(&x), ranks[e.dst].binary_search(&t)) else { continue };
                let (s, d) = (2 * (base[e.src] + i), 2 * (base[e.dst] + j));
                arcs[s].extend([d, d + 1]);
            }
        }
        for v in 0..n {
            for i in 1..=ranks[v].len() {
                let p = 2 * (base[v] + i) - 1;
                arcs[p].extend([p + 1, p + 2]);
            }
        }
        for e in &self.edges {
            for c in &e.cases {
                let mut read = Vec::new();
                for &(k, _) in c.guard.iter().flat_map(|t| &t.sel) {
                    let (a, r) = (&self.sels[k as usize], &ranks[self.sels[k as usize].v]);
                    read.extend(a.bad.iter().filter_map(|x| r.binary_search(x).ok()).map(|i| 2 * (base[a.v] + i)));
                    if a.bad.contains(&top) {
                        read.push(2 * (base[a.v] + r.len()));
                    }
                }
                for &(_, t, _) in c.entries.iter().filter(|_| !read.is_empty()) {
                    let Ok(j) = ranks[e.dst].binary_search(&t) else { continue };
                    let d = 2 * (base[e.dst] + j);
                    read.iter().for_each(|&s| arcs[s].extend([d, d + 1]));
                }
            }
        }
        let mut alive = vec![true; arcs.len()];
        let mut cut = vec![Vec::new(); n];
        loop {
            let comps = cycles(&arcs, &alive);
            if comps.is_empty() {
                break;
            }
            let mut comp = vec![usize::MAX; arcs.len()];
            for (k, c) in comps.iter().enumerate() {
                c.iter().for_each(|&a| comp[a] = k);
            }
            for (k, c) in comps.iter().enumerate() {
                let mut score = HashMap::new();
                let owner = |a: usize| base.partition_point(|&b| b <= a / 2) - 1;
                for &a in c.iter().filter(|&&a| a % 2 == 0) {
                    *score.entry(owner(a)).or_insert(0) += arcs[a].iter().filter(|&&b| alive[b] && comp[b] == k).count();
                }
                let (w, _) = score.into_iter().max_by_key(|&(v, count)| (count, std::cmp::Reverse(v))).unwrap();
                for &a in c.iter().filter(|&&a| a % 2 == 0 && owner(a) == w) {
                    alive[a] = false;
                    cut[w].push(ranks[w].get(a / 2 - base[w]).copied().unwrap_or(top));
                }
            }
        }
        for c in &mut cut {
            c.sort_unstable();
        }
        cut
    }

    /// Whether a prefix-class witness can be overlaid on an independent network environment.
    pub fn independent_prefix(&self) -> bool {
        let inner: std::collections::HashSet<_> = self.preds.iter().chain([&self.assume])
            .flatten().flatten().map(|l| l.0).collect();
        let guards = self.edges.iter().flat_map(|e| &e.cases).flat_map(|c| &c.guard)
            .flat_map(|t| &t.env).map(|l| l.0);
        guards.chain(self.inject.iter().flatten().map(|p| p.1)).chain(self.fail.iter().copied())
            .all(|i| !inner.contains(&i))
    }

    /// The same network with the predicates given a value in `values` fixed to it, as by
    /// [`Spec::fix`], and `preds` and `assume` emptied. In every environment whose predicates
    /// take `values` (one realizable signature, see [`classes`]), both specs have the same
    /// stable states, so deciding each class separately decides the whole spec.
    ///
    /// The result reads no bit that a predicate or `assume` reads, so any of its environments
    /// combined with one of the class's own (as [`classes`] gives) is an admitted environment
    /// of `self` with the same stable states.
    ///
    /// # Panics
    ///
    /// Panics when an edge reads a predicate without a value, or when a guard, an injection, or
    /// the failure budget reads an environment bit that a predicate or the `assume` constraint
    /// also reads: those bits would then couple the predicates to the rest of the network,
    /// which realizability over predicate values alone does not express.
    pub fn specialize(&self, values: &[Option<bool>]) -> Spec {
        assert!(self.independent_prefix(), "a predicate reads an environment bit that the network also reads");
        let mut spec = self.fix(values);
        assert!(spec.edges.iter().flat_map(|e| &e.cases).flat_map(|c| &c.guard).all(|t| t.pred.is_empty()), "an edge reads a predicate without a value");
        spec.preds.clear();
        spec.assume.clear();
        spec
    }

    /// The same network with the predicates given a value in `values` fixed to it: terms
    /// contradicting a fixed value are dropped and fixed literals removed. Unfixed predicates,
    /// `preds`, and `assume` are kept.
    pub fn fix(&self, values: &[Option<bool>]) -> Spec {
        let mut spec = self.clone();
        for c in spec.edges.iter_mut().flat_map(|e| e.cases.iter_mut()) {
            c.guard.retain(|t| t.pred.iter().all(|&(k, b)| values[k as usize].is_none_or(|v| v == b)));
            c.guard.iter_mut().for_each(|t| t.pred.retain(|&(k, _)| values[k as usize].is_none()));
        }
        spec
    }

    /// Per predicate, the number of edges whose guards read it.
    pub fn readers(&self) -> Vec<usize> {
        let mut readers = vec![Vec::new(); self.preds.len()];
        for (e, edge) in self.edges.iter().enumerate() {
            for &(k, _) in edge.cases.iter().flat_map(|c| &c.guard).flat_map(|t| &t.pred) {
                if !readers[k as usize].contains(&e) {
                    readers[k as usize].push(e);
                }
            }
        }
        readers.iter().map(Vec::len).collect()
    }

    /// The value of each named predicate in environment `env`.
    pub fn pred_values(&self, env: &[bool]) -> Vec<bool> {
        self.preds.iter().map(|p| p.iter().any(|t| t.iter().all(|&(i, b)| env[i as usize] == b))).collect()
    }

    /// Whether environment `env` satisfies the `assume` constraint.
    pub fn admits(&self, env: &[bool]) -> bool {
        self.assume.is_empty() || self.assume.iter().any(|t| t.iter().all(|&(i, b)| env[i as usize] == b))
    }

    /// Whether `state` (a rank and attribute bits per router; attributes are ignored at `top`)
    /// is stable in `env`: every router selects a best offer among its origin and its edges.
    pub fn stable(&self, env: &[bool], state: &[(usize, Vec<bool>)]) -> bool {
        let offers = self.offers(env, state);
        (0..self.origin.len()).all(|v| {
            let best = offers[v].iter().map(|o| o.0).min().unwrap();
            let (x, a) = &state[v];
            *x == best && (best == self.top || offers[v].iter().any(|o| o.0 == best && o.1 == *a))
        })
    }

    /// A stable state of `env` reached by synchronous rounds from every router holding `top`,
    /// each router taking its first best offer, or `None` when the rounds do not settle. On an
    /// increasing spec they settle, and the state is the environment's only one in rank.
    pub fn settle(&self, env: &[bool]) -> Option<Vec<(usize, Vec<bool>)>> {
        let n = self.origin.len();
        let mut state: Vec<(usize, Vec<bool>)> = vec![(self.top, vec![false; self.attrs as usize]); n];
        for _ in 0..n * (self.top + 1) + 2 {
            let offers = self.offers(env, &state);
            let next: Vec<(usize, Vec<bool>)> = offers.into_iter().map(|o| o.into_iter().min_by_key(|o| o.0).unwrap()).map(|(x, a)| if x == self.top { (x, vec![false; self.attrs as usize]) } else { (x, a) }).collect();
            if next == state {
                return Some(state);
            }
            state = next;
        }
        None
    }

    /// Per router, its offers in `env` given `state`: its origin first, then one per edge.
    pub fn offers(&self, env: &[bool], state: &[(usize, Vec<bool>)]) -> Vec<Vec<(usize, Vec<bool>)>> {
        let preds = self.pred_values(env);
        let mut offers: Vec<Vec<(usize, Vec<bool>)>> = (0..self.origin.len()).map(|v| vec![self.own(v, env)]).collect();
        for e in &self.edges {
            offers[e.dst].push(self.offer(e, env, &preds, state));
        }
        offers
    }

    /// Router `v`'s origin route in `env`: its injected attribute bits equal their environment
    /// bits and every other bit is clear.
    pub fn own(&self, v: usize, env: &[bool]) -> (usize, Vec<bool>) {
        let mut a = vec![false; self.attrs as usize];
        for &(j, i) in &self.inject[v] {
            a[j as usize] = env[i as usize];
        }
        (self.origin[v], a)
    }

    /// The route `e` delivers in `env` given `state`, where `preds` are the predicate values
    /// of `env`: its receiver's offer from its sender.
    pub fn offer(&self, e: &Edge, env: &[bool], preds: &[bool], state: &[(usize, Vec<bool>)]) -> (usize, Vec<bool>) {
        let (x, a) = &state[e.src];
        let case = (*x < self.top).then(|| e.cases.iter().find(|c| c.guard.iter().any(|t| t.holds(self, env, a, preds, state))));
        match case.flatten().and_then(|c| c.find(*x).map(|i| &c.entries[i])) {
            Some((_, t, w)) => {
                let mut b = a.clone();
                for &(j, val) in w {
                    b[j as usize] = val;
                }
                (*t, b)
            }
            None => (self.top, a.clone()),
        }
    }
}

/// The strongly connected components of the graph `arcs` restricted to the `alive` nodes that
/// contain a cycle, by Tarjan's algorithm with an explicit stack.
fn cycles(arcs: &[Vec<usize>], alive: &[bool]) -> Vec<Vec<usize>> {
    const NONE: usize = usize::MAX;
    let n = arcs.len();
    let (mut index, mut low, mut on) = (vec![NONE; n], vec![0; n], vec![false; n]);
    let (mut stack, mut comps, mut next) = (Vec::new(), Vec::new(), 0);
    for root in (0..n).filter(|&a| alive[a]) {
        if index[root] != NONE {
            continue;
        }
        // Each frame is a node and the position of its next arc.
        let mut frames = vec![(root, 0)];
        index[root] = next;
        low[root] = next;
        next += 1;
        stack.push(root);
        on[root] = true;
        while let Some(&mut (a, ref mut k)) = frames.last_mut() {
            if let Some(&b) = arcs[a].get(*k) {
                *k += 1;
                if !alive[b] {
                    continue;
                }
                if index[b] == NONE {
                    index[b] = next;
                    low[b] = next;
                    next += 1;
                    stack.push(b);
                    on[b] = true;
                    frames.push((b, 0));
                } else if on[b] {
                    low[a] = low[a].min(index[b]);
                }
                continue;
            }
            frames.pop();
            if let Some(&(p, _)) = frames.last() {
                low[p] = low[p].min(low[a]);
            }
            if low[a] == index[a] {
                let mut comp = Vec::new();
                while let Some(b) = stack.pop() {
                    on[b] = false;
                    comp.push(b);
                    if b == a {
                        break;
                    }
                }
                if comp.len() > 1 || arcs[a].contains(&a) {
                    comps.push(comp);
                }
            }
        }
    }
    comps
}

/// Every realizable signature of the spec's predicates within its `assume` constraint: the
/// classes of environments (such as prefix classes) on which [`Spec::specialize`] applies.
/// Each comes with an environment of its class, as literals over the bits its predicates and
/// `assume` read (any value for the rest).
pub fn classes(spec: &Spec) -> Vec<(Vec<bool>, Vec<Lit>)> {
    let mut bdd = Bdd::default();
    let cube = |bdd: &mut Bdd, t: &[Lit]| bdd.cube(&t.iter().map(|&(i, b)| (spec.order[i as usize], b)).collect::<Vec<_>>());
    let preds: Vec<Node> = spec
        .preds
        .iter()
        .map(|p| {
            p.iter().fold(FALSE, |f, t| {
                let c = cube(&mut bdd, t);
                bdd.or(f, c)
            })
        })
        .collect();
    let domain = if spec.assume.is_empty() {
        TRUE
    } else {
        spec.assume.iter().fold(FALSE, |f, t| {
            let c = cube(&mut bdd, t);
            bdd.or(f, c)
        })
    };
    // Split the domain on each predicate in turn, keeping the nonempty halves.
    let mut open = vec![(domain, Vec::new())];
    for &p in &preds {
        let mut next = Vec::new();
        for (f, sig) in open {
            for b in [false, true] {
                let lit = if b { p } else { bdd.not(p) };
                let g = bdd.and(f, lit);
                if g != FALSE {
                    next.push((g, [sig.clone(), vec![b]].concat()));
                }
            }
        }
        open = next;
    }
    let mut bit = vec![0; spec.order.len()];
    for (i, &l) in spec.order.iter().enumerate() {
        bit[l as usize] = i as u32;
    }
    open.into_iter().map(|(f, sig)| (sig, bdd.witness(f).unwrap().into_iter().map(|(l, b)| (bit[l as usize], b)).collect())).collect()
}
