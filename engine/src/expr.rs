//! Shared Boolean expressions with environment BDD leaves and recursive selection equations.

use crate::bdd::{Bdd, FALSE, Mixed, Node, TRUE};

#[derive(Clone, Copy, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub enum Expr {
    Env(Node),
    Wire(i32),
}

impl Expr {
    pub fn not(self, bdd: &mut Bdd) -> Self {
        match self {
            Self::Env(f) => Self::Env(bdd.not(f)),
            Self::Wire(x) => Self::Wire(-x),
        }
    }
}

#[derive(Debug)]
pub enum Def {
    Selection(Option<Expr>),
    And(Vec<Expr>),
}

#[derive(Default)]
pub struct Store {
    pub defs: Vec<Def>,
    gates: Mixed<Vec<Expr>, i32>,
    known: Vec<Option<Node>>,
    pub reserved: usize,
    pub determined: usize,
}

impl Store {
    fn push(&mut self, def: Def) -> i32 {
        self.defs.push(def);
        self.known.push(None);
        self.defs.len() as i32
    }

    pub fn reserve(&mut self) -> i32 {
        self.reserved += 1;
        self.push(Def::Selection(None))
    }

    pub fn define(&mut self, id: i32, rhs: Expr) {
        self.defs[id as usize - 1] = Def::Selection(Some(rhs));
        if let Expr::Env(f) = rhs {
            self.known[id as usize - 1] = Some(f);
            self.determined += 1;
        }
    }

    pub fn resolve(&self, bdd: &mut Bdd, e: Expr) -> Expr {
        if let Expr::Wire(x) = e
            && let Some(f) = self.known[x.unsigned_abs() as usize - 1]
        {
            return Expr::Env(if x > 0 { f } else { bdd.not(f) });
        }
        e
    }

    /// Interns a conjunction, collecting its pure operands into one environment BDD.
    pub fn and(&mut self, bdd: &mut Bdd, terms: impl IntoIterator<Item = Expr>) -> Expr {
        let mut env = TRUE;
        let mut args = Vec::new();
        for term in terms {
            match self.resolve(bdd, term) {
                Expr::Env(f) => {
                    env = bdd.and(env, f);
                    if env == FALSE {
                        return Expr::Env(FALSE);
                    }
                }
                wire => args.push(wire),
            }
        }
        if args.is_empty() {
            return Expr::Env(env);
        }
        args.sort_unstable_by_key(|x| match x {
            Expr::Wire(id) => id.unsigned_abs(),
            _ => unreachable!(),
        });
        args.dedup();
        if args.windows(2).any(|w| w[0] == w[1].not(bdd)) {
            return Expr::Env(FALSE);
        }
        if env != TRUE {
            args.push(Expr::Env(env));
        }
        if args.len() == 1 {
            return args[0];
        }
        if let Some(&id) = self.gates.get(&args) {
            return Expr::Wire(id);
        }
        let id = self.push(Def::And(args.clone()));
        self.gates.insert(args, id);
        Expr::Wire(id)
    }

    pub fn or(&mut self, bdd: &mut Bdd, terms: Vec<Expr>) -> Expr {
        let neg: Vec<_> = terms.into_iter().map(|e| e.not(bdd)).collect();
        self.and(bdd, neg).not(bdd)
    }

    /// Propagates newly determined selections through earlier back-references.
    pub fn settle(&mut self, bdd: &mut Bdd) {
        let mut uses = vec![Vec::new(); self.defs.len()];
        let mut queue = Vec::new();
        for (i, def) in self.defs.iter().enumerate() {
            if self.known[i].is_some() {
                queue.push(i);
                continue;
            }
            let args = match def {
                Def::Selection(rhs) => rhs.as_slice(),
                Def::And(args) => args,
            };
            for &arg in args {
                if let Expr::Wire(x) = arg {
                    uses[x.unsigned_abs() as usize - 1].push(i);
                }
            }
        }
        while let Some(child) = queue.pop() {
            for &i in &uses[child] {
                if self.known[i].is_some() {
                    continue;
                }
                let f = match &self.defs[i] {
                    Def::Selection(rhs) => {
                        self.resolve(bdd, rhs.expect("a reserved rank must have a definition"))
                    }
                    Def::And(args) => {
                        let mut value = TRUE;
                        let mut complete = true;
                        for &arg in args {
                            match self.resolve(bdd, arg) {
                                Expr::Env(f) => value = bdd.and(value, f),
                                Expr::Wire(_) => complete = false,
                            }
                        }
                        if !complete && value != FALSE {
                            continue;
                        }
                        Expr::Env(value)
                    }
                };
                if let Expr::Env(value) = f {
                    self.known[i] = Some(value);
                    self.determined += usize::from(matches!(self.defs[i], Def::Selection(_)));
                    queue.push(i);
                }
            }
        }
    }
}

impl Store {
    pub fn visit_env(&mut self, mut visit: impl FnMut(&mut Node)) {
        for def in &mut self.defs {
            let args = match def {
                Def::Selection(rhs) => rhs.as_mut_slice(),
                Def::And(args) => args.as_mut_slice(),
            };
            for e in args {
                if let Expr::Env(f) = e {
                    visit(f);
                }
            }
        }
        self.known.iter_mut().flatten().for_each(visit);
    }

    pub fn reindex(&mut self) {
        self.gates.clear();
        for (i, def) in self.defs.iter().enumerate() {
            if let Def::And(args) = def {
                self.gates.insert(args.clone(), i as i32 + 1);
            }
        }
    }
}
