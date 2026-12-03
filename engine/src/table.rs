//! Finite stable-routing search with joint forward and backward propagation.
//!
//! Copied unchanged from `routing-search` 690818a (src/lib.rs sha256 20d8e2fa) as the baseline
//! table engine: the environment is one enumerated variable.

/// A deterministic edge transfer indexed by environment and source route.
#[derive(Clone, Debug)]
pub struct Edge {
    pub src: usize,
    pub dst: usize,
    pub transfer: Vec<Vec<usize>>,
}

/// A finite routing network with smaller route ranks preferred.
///
/// Each origin is indexed by environment. The largest rank can represent
/// no-route, with its transfer behavior supplied explicitly in each edge.
#[derive(Clone, Debug)]
pub struct Network {
    pub routes: usize,
    pub origins: Vec<Vec<usize>>,
    pub edges: Vec<Edge>,
}

/// A finite relation over distinct variables and its allowed rows.
///
/// Variable zero is the shared environment. Variable `v + 1` is router `v`.
/// Every row has one value per variable, in the order given by `vars`.
#[derive(Clone, Debug)]
pub struct Factor {
    pub vars: Vec<usize>,
    pub rows: Vec<Vec<usize>>,
}

fn pair(a: usize, b: usize) -> Vec<usize> {
    let mut values = Vec::new();
    values.push(a);
    values.push(b);
    values
}

impl Factor {
    fn supports(&self, j: usize, value: usize, domains: &[Vec<usize>]) -> bool {
        let mut k = 0;
        let mut found = false;
        while k < self.rows.len() && !found {
            let row = &self.rows[k];
            let mut compatible = row[j] == value;
            let mut m = 0;
            while m < self.vars.len() && compatible {
                let domain = &domains[self.vars[m]];
                let mut n = 0;
                let mut present = false;
                while n < domain.len() && !present {
                    present = domain[n] == row[m];
                    n += 1;
                }
                compatible = present;
                m += 1;
            }
            found = compatible;
            k += 1;
        }
        found
    }

    fn filtered(&self, j: usize, domains: &[Vec<usize>]) -> Vec<usize> {
        let domain = &domains[self.vars[j]];
        let mut values = Vec::new();
        let mut k = 0;
        while k < domain.len() {
            if self.supports(j, domain[k], domains) {
                values.push(domain[k]);
            }
            k += 1;
        }
        values
    }

    fn revise(&self, domains: &mut [Vec<usize>]) -> Option<bool> {
        // An empty relation can also have an empty scope.
        if self.rows.len() == 0 {
            return None;
        }
        let mut changed = false;
        let mut j = 0;
        while j < self.vars.len() {
            let values = self.filtered(j, domains);
            if values.len() == 0 {
                return None;
            }
            let i = self.vars[j];
            changed |= values.len() != domains[i].len();
            domains[i] = values;
            j += 1;
        }
        Some(changed)
    }
}

/// A complete environment and route assignment.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Witness {
    pub environment: usize,
    pub routes: Vec<usize>,
}

/// Search work counted independently of elapsed time.
///
/// Counters saturate so instrumentation overflow cannot interrupt the search.
#[derive(Debug, Default)]
pub struct Stats {
    pub winner_branches: usize,
    pub value_branches: usize,
    pub factor_revisions: usize,
    pub pruned: usize,
}

/// The first stable witness, or exhaustive rejection, and the search work.
#[derive(Debug)]
pub struct Search {
    pub witness: Option<Witness>,
    pub stats: Stats,
}

#[derive(Clone)]
struct State {
    domains: Vec<Vec<usize>>,
    factors: Vec<Factor>,
    remaining: Vec<usize>,
    // One pending flag per factor. A clear flag means the factor is closed
    // under the current domains, so propagation can skip it.
    dirty: Vec<bool>,
}

impl State {
    fn add_factor(&mut self, factor: Factor) {
        self.factors.push(factor);
        self.dirty.push(true);
    }

    // Marks every factor whose scope contains `var` pending. Closure of the
    // other factors depends only on domains this update leaves unchanged.
    fn mark(&mut self, var: usize) {
        let mut f = 0;
        while f < self.factors.len() {
            let mut j = 0;
            while j < self.factors[f].vars.len() {
                if self.factors[f].vars[j] == var {
                    self.dirty[f] = true;
                }
                j += 1;
            }
            f += 1;
        }
    }

    // Domains are projections used for pruning. Retained factors carry the
    // correlations, so nonempty domains alone never establish satisfiability.
    fn propagate(&mut self, stats: &mut Stats) -> bool {
        let mut incident = Vec::new();
        let mut i = 0;
        while i < self.domains.len() {
            incident.push(Vec::new());
            i += 1;
        }
        // Only pending factors are seeded. Every other factor is already closed.
        let mut stack = vec![0; self.factors.len()];
        let mut top = 0;
        let mut f = 0;
        while f < self.factors.len() {
            if self.dirty[f] {
                stack[top] = f;
                top += 1;
            }
            let mut j = 0;
            while j < self.factors[f].vars.len() {
                incident[self.factors[f].vars[j]].push(f);
                j += 1;
            }
            f += 1;
        }
        // Only the active prefix is pending. Duplicate suppression keeps it
        // within the fixed storage, including when a factor queues itself.
        while top > 0 {
            top -= 1;
            let f = stack[top];
            self.dirty[f] = false;
            stats.factor_revisions = stats.factor_revisions.saturating_add(1);
            match self.factors[f].revise(&mut self.domains) {
                None => return false,
                Some(false) => {}
                Some(true) => {
                    let mut j = 0;
                    while j < self.factors[f].vars.len() {
                        let i = self.factors[f].vars[j];
                        let mut k = 0;
                        while k < incident[i].len() {
                            let other = incident[i][k];
                            if !self.dirty[other] {
                                stack[top] = other;
                                top += 1;
                                self.dirty[other] = true;
                            }
                            k += 1;
                        }
                        j += 1;
                    }
                }
            }
        }
        true
    }
}

impl Network {
    fn sizes(&self, query: &[Factor]) -> Vec<usize> {
        assert!(self.routes > 0, "route carrier must be nonempty");
        assert!(self.origins.len() > 0, "network must contain a router");
        let environments = self.origins[0].len();
        assert!(environments > 0, "environment carrier must be nonempty");
        let mut v = 0;
        while v < self.origins.len() {
            assert_eq!(
                self.origins[v].len(),
                environments,
                "origin environment count must match"
            );
            let mut i = 0;
            while i < environments {
                assert!(
                    self.origins[v][i] < self.routes,
                    "origin must be in the route carrier"
                );
                i += 1;
            }
            v += 1;
        }
        let mut e = 0;
        while e < self.edges.len() {
            let edge = &self.edges[e];
            assert!(
                edge.src < self.origins.len() && edge.dst < self.origins.len(),
                "edge endpoints must be routers"
            );
            assert_eq!(
                edge.transfer.len(),
                environments,
                "transfer environment count must match"
            );
            let mut i = 0;
            while i < environments {
                assert_eq!(
                    edge.transfer[i].len(),
                    self.routes,
                    "transfer must cover the route carrier"
                );
                let mut r = 0;
                while r < self.routes {
                    assert!(
                        edge.transfer[i][r] < self.routes,
                        "transfer output must be in the route carrier"
                    );
                    r += 1;
                }
                i += 1;
            }
            e += 1;
        }
        let mut sizes = vec![self.routes; self.origins.len() + 1];
        sizes[0] = environments;
        let mut f = 0;
        while f < query.len() {
            let factor = &query[f];
            let mut j = 0;
            while j < factor.vars.len() {
                let i = factor.vars[j];
                assert!(i < sizes.len(), "query variable must be in the network");
                let mut k = 0;
                while k < j {
                    assert!(factor.vars[k] != i, "factor variables must be distinct");
                    k += 1;
                }
                j += 1;
            }
            let mut k = 0;
            while k < factor.rows.len() {
                assert_eq!(
                    factor.rows[k].len(),
                    factor.vars.len(),
                    "factor row width must match its scope"
                );
                let mut j = 0;
                while j < factor.vars.len() {
                    assert!(
                        factor.rows[k][j] < sizes[factor.vars[j]],
                        "factor value must be in its carrier"
                    );
                    j += 1;
                }
                k += 1;
            }
            f += 1;
        }
        sizes
    }

    fn origin_factor(&self, v: usize, equal: bool) -> Factor {
        let mut rows = Vec::new();
        let mut i = 0;
        while i < self.origins[v].len() {
            let mut r = 0;
            while r < self.routes {
                let candidate = self.origins[v][i];
                if (equal && r == candidate) || (!equal && r <= candidate) {
                    rows.push(pair(i, r));
                }
                r += 1;
            }
            i += 1;
        }
        Factor {
            vars: pair(0, v + 1),
            rows,
        }
    }

    fn edge_factor(&self, edge: &Edge, equal: bool) -> Factor {
        let mut vars = pair(0, edge.src + 1);
        if edge.src != edge.dst {
            vars.push(edge.dst + 1);
        }
        let mut rows = Vec::new();
        let mut i = 0;
        while i < edge.transfer.len() {
            let mut a = 0;
            while a < self.routes {
                let mut b = 0;
                while b < self.routes {
                    let candidate = edge.transfer[i][a];
                    if ((equal && b == candidate) || (!equal && b <= candidate))
                        && (edge.src != edge.dst || a == b)
                    {
                        let mut row = pair(i, a);
                        if edge.src != edge.dst {
                            row.push(b);
                        }
                        rows.push(row);
                    }
                    b += 1;
                }
                a += 1;
            }
            i += 1;
        }
        Factor { vars, rows }
    }

    fn visit(&self, mut state: State, stats: &mut Stats) -> Option<Witness> {
        if !state.propagate(stats) {
            stats.pruned = stats.pruned.saturating_add(1);
            return None;
        }
        if state.remaining.len() > 0 {
            let mut chosen = 0;
            let mut j = 1;
            while j < state.remaining.len() {
                if state.domains[state.remaining[j] + 1].len()
                    < state.domains[state.remaining[chosen] + 1].len()
                {
                    chosen = j;
                }
                j += 1;
            }
            let v = state.remaining[chosen];
            let mut remaining = Vec::new();
            let mut k = 0;
            while k < state.remaining.len() {
                if k != chosen {
                    remaining.push(state.remaining[k]);
                }
                k += 1;
            }
            state.remaining = remaining;
            // Every winner must survive all competitors, including the origin.
            state.add_factor(self.origin_factor(v, false));
            let mut incoming = Vec::new();
            let mut e = 0;
            while e < self.edges.len() {
                if self.edges[e].dst == v {
                    incoming.push(e);
                    state.add_factor(self.edge_factor(&self.edges[e], false));
                }
                e += 1;
            }
            // The origin and every incoming edge are all legal winner cases.
            let mut j = 0;
            while j <= incoming.len() {
                stats.winner_branches = stats.winner_branches.saturating_add(1);
                let mut child = state.clone();
                let factor = if j == 0 {
                    self.origin_factor(v, true)
                } else {
                    self.edge_factor(&self.edges[incoming[j - 1]], true)
                };
                child.add_factor(factor);
                if let Some(witness) = self.visit(child, stats) {
                    return Some(witness);
                }
                j += 1;
            }
            return None;
        }
        // Arc consistency is incomplete on cycles. Partition the remaining
        // finite domains until a joint assignment exists or every case fails.
        let mut split = None;
        let mut i = 0;
        while i < state.domains.len() {
            if state.domains[i].len() > 1 {
                split = match split {
                    None => Some(i),
                    Some(k) => {
                        if state.domains[i].len() < state.domains[k].len() {
                            Some(i)
                        } else {
                            Some(k)
                        }
                    }
                };
            }
            i += 1;
        }
        if let Some(i) = split {
            let mut j = 0;
            while j < state.domains[i].len() {
                stats.value_branches = stats.value_branches.saturating_add(1);
                let mut child = state.clone();
                let mut domain = Vec::new();
                domain.push(state.domains[i][j]);
                child.domains[i] = domain;
                child.mark(i);
                if let Some(witness) = self.visit(child, stats) {
                    return Some(witness);
                }
                j += 1;
            }
            return None;
        }
        let mut routes = Vec::new();
        let mut i = 1;
        while i < state.domains.len() {
            routes.push(state.domains[i][0]);
            i += 1;
        }
        Some(Witness {
            environment: state.domains[0][0],
            routes,
        })
    }

    /// Searches for a joint stable assignment satisfying every query factor.
    ///
    /// The search covers all stable assignments in the declared finite carrier.
    /// Forward and backward factor propagation only prune unsupported values.
    ///
    /// # Panics
    ///
    /// Panics if the model or query contains malformed tables or carrier values.
    pub fn solve(&self, query: &[Factor]) -> Search {
        let sizes = self.sizes(query);
        let mut stats = Stats::default();
        let mut domains = Vec::new();
        let mut i = 0;
        while i < sizes.len() {
            let mut domain = Vec::new();
            let mut r = 0;
            while r < sizes[i] {
                domain.push(r);
                r += 1;
            }
            domains.push(domain);
            i += 1;
        }
        let mut remaining = Vec::new();
        let mut v = 0;
        while v < self.origins.len() {
            remaining.push(v);
            v += 1;
        }
        let witness = self.visit(
            State {
                domains,
                factors: query.to_vec(),
                remaining,
                dirty: vec![true; query.len()],
            },
            &mut stats,
        );
        Search { witness, stats }
    }

    /// Checks a complete witness against the original selection equations.
    ///
    /// This checker evaluates candidate minima directly, independently of the
    /// search's winner factors and propagation. It is not yet verified in Lean.
    ///
    /// # Panics
    ///
    /// Panics if the model or query contains malformed tables or carrier values.
    pub fn check(&self, query: &[Factor], witness: &Witness) -> bool {
        let sizes = self.sizes(query);
        if witness.routes.len() != self.origins.len() || witness.environment >= sizes[0] {
            return false;
        }
        let mut values = Vec::new();
        values.push(witness.environment);
        let mut v = 0;
        while v < witness.routes.len() {
            if witness.routes[v] >= self.routes {
                return false;
            }
            values.push(witness.routes[v]);
            v += 1;
        }
        let mut f = 0;
        let mut valid = true;
        while f < query.len() && valid {
            let factor = &query[f];
            let mut matched = false;
            let mut k = 0;
            while k < factor.rows.len() && !matched {
                let mut equal = true;
                let mut j = 0;
                while j < factor.vars.len() && equal {
                    let i = factor.vars[j];
                    equal = values[i] == factor.rows[k][j];
                    j += 1;
                }
                matched = equal;
                k += 1;
            }
            valid = matched;
            f += 1;
        }
        let mut v = 0;
        while v < self.origins.len() && valid {
            let mut selected = self.origins[v][witness.environment];
            let mut e = 0;
            while e < self.edges.len() {
                let edge = &self.edges[e];
                if edge.dst == v {
                    let candidate = edge.transfer[witness.environment][witness.routes[edge.src]];
                    selected = selected.min(candidate);
                }
                e += 1;
            }
            valid = witness.routes[v] == selected;
            v += 1;
        }
        valid
    }
}
