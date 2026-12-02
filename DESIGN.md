# Hybrid stable-routing search: design, correctness, and lessons

This document is the standing description of the `hybrid-search` prototype: what it decides,
how each engine works, why it is correct, which optimizations mattered and which did not, how
general it is, and where it should go next. The dated measurements behind every number here
are in the [README's Results log](README.md#results-log); the decisions are summarized in
[design/log.md](../design/log.md). Written 2026-11-26 from Claude session
`830e8cb0-41c8-4dce-8501-1737d43a3795`, which built the prototype between 2026-11-24T23:47Z
and 2026-11-26T23:30Z; section 3 was rewritten that evening when the backward question
became the answer path. Updated through 2026-11-28 in the same session: the backward check
(3.5a), the library flow (3.6), the translator (8), the external comparison (9), the
hypotheses tested (7a), and a reviewer's list of limitations (8).

## 1. Problem

A **spec** is a network of routers and directed edges over a symbolic input universe.

- The **environment** is a vector of Boolean bits: link or session availability, an external
  actor's presence and the communities it sends, and, with a symbolic prefix, 38 bits of
  destination prefix (32 address, 6 length) restricted to canonical prefixes by an `assume`
  constraint. A failure budget may bound how many availability bits are clear.
- A **route** is a concrete rank (a precomputed position in the BGP decision order, smaller is
  better, `top` is no route) plus **attribute bits** that policies match and rewrite without
  changing preference, such as communities.
- Each **edge** has disjoint **cases**: a guard (disjunction of terms over environment bits,
  the sender's attribute bits, and named predicates such as "the prefix is in this prefix
  list"), a sparse table from sender rank to offered rank, and per-entry attribute writes.
- A **stable state** for an environment has every router select the best route it is offered
  (its origin or an edge's offer), with ties allowed only between equal ranks.
- A **query** is a formula over **atoms**, a disjunction of conjunctions of signed atoms. An
  atom says that a given router selects one of a set of bad ranks with given attribute
  literals. A query asks whether, in some admitted environment, some stable state satisfies
  the formula, or, with the kind `no`, no stable state does. The engines return the set of
  environments where it holds (or, in first-witness mode, a nonempty part of it).

The semantics is "some environment, some stable state", the same as Minesweeper-style SMT and
deliberately different from forward simulation, which sees one converged state per environment
and misses violations that need another stable state (DISAGREE, README 2026-11-25).

### 1.1 Semantic core

- **Stable state.** Every router selects the best of its offers in the environment; nothing
  requires the state to be reached by convergence or grounded in an origin. A support cycle
  that passes a route around without an origin is stable, and whether a spec has such states
  is a property of the instance, not something the engine assumes away (Step 0 tests).
- **Environments with several stable states or none** are answered as the definition says: an
  environment with none satisfies no `some` query and every `no` query.
- **Projection scope.** An answer is a function of the environment and of the assumption and
  priority bits that name a stable state. The whole formula is evaluated over those bits
  first, and only then are they quantified away. Quantifying each atom alone would let
  different stable states of one environment satisfy different atoms (DISAGREE: either router
  may prefer its neighbor, never both at once).
- **Kinds.** `some` asks for an environment with a satisfying stable state; `no` for an
  environment where no stable state satisfies the formula. `no` with the empty formula asks
  for an environment without a stable state, and "every admitted environment has a satisfying
  stable state" is the negated answer of `no`. Both are one subtraction from the admitted
  environments, where a constraint solver needs a quantifier alternation (`smt.py` enumerates
  the environments for `no`).

## 2. Philosophy

These were set by the user during the session or distilled from what worked.

1. **Prototype the algorithm outside SRA** first, as an independent Rust crate, rather than as
   an SRA search procedure; `/repos/routing-search` stays the untouched verified seed.
2. **One-world search over a genuinely symbolic universe.** Inputs stay symbolic and
   correlated (one prefix, each actor's availability, and its exact community set are bound in
   one environment), so every witness is one concrete input. This is a harder problem than
   Expresso's, which keeps communities and AS paths uncorrelated with prefix and advertiser.
3. **Property-driven, cheapest sound step first.** The A229 lesson (section 6): the exact
   engine computed every router's stable state in all 786 prefix classes while the property
   needed almost none of it. Cheap sound bounds come first, exact work only on what they leave
   open, stopping at the first witness.
4. **Generality over overfitting.** Every pruning rule is a relaxation of the stable-state
   equations (selected = best offered), not a property- or network-specific trick, and each is
   checked against brute force on random specs, including non-increasing ones and gadgets.
5. **Measure where it loses.** Results report losing regimes (small universes, fat trees under
   failures, per-core cost) alongside wins; evaluation is framed by what a reviewer would find
   missing (README, "What a reviewer would still find missing").
6. **Honest baselines.** Say what an SMT baseline encodes, report translation separately, and
   compare per core as well as wall clock.
7. **Bounded experiments.** Runs over 5 minutes count as timeouts; nobody waits more than 30
   minutes without reporting; heavy runs go to a spot host, micro benchmarks stay local.

## 3. The algorithm: one question, asked backward

Since 2026-11-26 the answer path is one recursive question (`engine/src/goal.rs`): **in which
of these environments does router v select route r?**

1. **Pull back.** A router selects `r` only where a link delivers it. For v's origin and each
   link into v, find the sender routes the link turns into `r` (the preimage through the
   link's cases) and ask the sender the same question about them, in the same environments.
2. **Nothing beats it.** Where `r` is delivered, ask the same way about each better route of
   v, best first, until `r` stands nowhere. Remove the environments where one is delivered.
3. **Remember.** The answer is recorded per router and route with the environments it was
   asked for; a later question computes only what is new.

**Layers.** A case's guard may read another router's selection, as BGP resolves a next hop
over the IGP: `sel v r.. [: lits]` declares a selection atom and `s<k>` or `!s<k>` reads it.
Pulling back through such a case asks the atom's router the same question in the same
region and conjoins its answer, or its complement there, with the case's other literals.
`Spec::cut` records the read as a dependency from the atom's selections, `top` included, to
the delivery, so a cycle through the layers is cut like any other. Guards without selection
literals stay the fast fragment.

Two shortcuts come first: **cheap bounds** (the screen, 3.5: a route that cannot exist, or
that an always-delivered better route beats, is never asked about), and **small questions**
(a "does it ever happen" query is asked in a small region before all environments: everything
failable down, then everything up, then the same around the query's first candidate).

A query "v selects a bad route" is this question for each bad route the bounds leave possible.

Rules about environments, each learned by measurement. Laziness pays in which routes are
asked about, not in slicing environments:

- A question keeps its environment set unchanged all the way back, and the sets used are only
  the few small regions and all admitted environments. Narrowing a sub-question to "where the
  route still stands", or a query to the environments its screen facts allow, makes every
  question a different one: remembered answers fragment and work repeats (fat6 with one
  failure: 22 s and 18 s under those two rules, 2 ms without them).
- A region only partly known is computed whole. Computing just the unknown part, such as
  "everything but two environments", conjoins a long chain into every answer (fixed A229 with
  one failure: 9.9 s, against 3.9 s computed whole).
- A small region fixes only the failure bits when everything else is down, since no other bit
  is then read; a cube over all 7786 bits makes every operation walk it (the same questions:
  1.2 s against 0.1 s).
- A query's own small region is new, so it costs a walk of the query's cone. It is tried only
  while such walks have cost less than one walk of the network; after that the query is asked
  everywhere, once, and every later query reads the remembered answers (route-leak matrix,
  1075 queries on fixed A229: 111 s with unlimited small questions, 2.6 s with the limit).
- Each router keeps, per region, the running union of its better routes' deliveries, so a
  route is subtracted once rather than once per worse route.

**Exactness and the one limit.** "Selects `r` where it is delivered and nothing better is" is
a rule with negation. When routes admit an order every transfer worsens (`Spec::increasing()`,
3.3), a question only asks about earlier routes, so the recursion ends and its answers are the
stable state, restricted to what was asked. That state is unique unless two links deliver one
rank with different attribute bits: preference never reads attribute bits, so the router may
hold either route, and a priority bit per link ranges over the choices. Otherwise (a dispute wheel: DISAGREE, BAD
GADGET, Gao-Rexford with leaks) the recursion would re-enter an open question; the routers on
that cycle have several stable states or none. Since 2026-11-28 (plan step 2) the recursion
reads such selections as assumptions instead. `Spec::cut` picks a static feedback set of
selections over the graph of selection and delivery dependencies (Tarjan, then a greedy
router at a time), and each cut router gets an index over its cut ranks (0 meaning any other)
plus copies of its attribute bits, allocated after the spec's levels. A question that reaches
a cut selection returns its assumption cube. Per region, the assumptions must agree with what
they assume: for every cut selection, either its assumed route is selected under the
assumptions, or the index names another rank and the router selects none of its cut ranks
(`free`). Agreements that share no assumption or priority bit, by their BDD support, stay
apart in blocks (`Goals::consistent`). An answer is the query's formula joined with the
blocks it shares bits with, those bits quantified away, and the environments where each
other block agrees (`Goals::ask`). A block keeps its agreements as separate factors, and both
are computed by quantifying one bit at a time: conjoin the factors that read the bit whose
joint support is smallest, then quantify it, with the query's own bits last (since
2026-11-29), so a chain of cycles never builds its whole block. So a query holds in an environment exactly when some
stable state of it satisfies the query, and independent cycles cost the sum of their blocks
rather than the product. The formula is built over the assumption and priority bits before
that projection, so its atoms are joint; a `no` query is the admitted environments minus the
projection. Environments with no
stable state have no consistent valuation, so the `no` query with the empty formula finds
them. Where two links deliver one rank with
different attributes, a router may hold either; a priority bit per further offer of that rank,
allocated on first use, picks one, so every valuation gives each router one route and every
stable state is reached by some valuation. A witness reads the environment, assumption and
priority bits off one satisfying path and settles the routers from them (`Goals::state`).
Answers keep only environments, so the bits are recovered at the witness environment, block
by block (`Goals::valuation`). `pilot` checks the state with `Spec::stable` and
`Query::holds`. A block of more than `goal::CUT = 32` bits panics with a clear message:
the consistency of a block is one function of all its bits.

**What it merged.**

| before | now |
|---|---|
| forward rounds over the whole network | the same computation, only for routes a question reaches |
| probes | a question asked in a one-environment region |
| screen | the cheap bounds consulted before an exact question |
| must facts that could not depend on the environment | exact answers carry their environments |
| root propagation and search | removed (2026-11-28, section 7a); cycles and ties are assumption and priority bits of the one question |
| class splitting | unchanged: questions run per candidate prefix class |

Measured against whole forward runs on the same host (questions alone, then forward rounds,
final batch): fixed A229 0.08 s against 3.6 s, and 3.7 s against 16.0 s with two failures;
fat12 valley-free with two failures 0.13 s against 0.64 s; fat8 valley-free with every link
free 4 ms against 8.3 s. Of 109 spec-and-budget cases, 103 agree with the unscreened engines,
2 are finished only by the questions, and 4 (shortest-path fat trees with every link free) by
no engine, as with the final screened version before them; no query is left to the global
search. With many queries the remembered answers do the work: the route-leak matrix on fixed
A229 asks 3,619 of 4,256 router-rank pairs once for 1,075 queries (3.0 s; SMT 88 s).

## 3a. Engines

All engines share one semantics and are cross-checked on every benchmark's answer string.

| engine | file | idea |
|---|---|---|
| `table` | `engine/src/table.rs` | routing-search's finite joint forward/backward propagation, environment enumerated (unchanged baseline) |
| `bits`, `bits-*` | `engine/src/search.rs` | winner branching with generalized arc consistency over environment bits: root bounds, selection propagator, failure-budget counter, intensional bound propagator, conflict-directed backjumping |
| `fwd`, `fwd-all` | `engine/examples/pilot.rs` | enumerate environments, synchronous forward simulation (Batfish-style baseline; one stable state each) |
| `smt-all` | `baselines/smt.py` | Z3, bit-vector ranks (`QF_BV`), one check per query over the same translated spec |
| `sym-all` | `engine/src/solve.rs` over `spec.rs`, `sym.rs` | the flow of section 3.6 over the lifted engine (below) |
| questions | `engine/src/goal.rs` | the recursive question above; the answer path of `sym-all` |
| screen | `engine/src/screen.rs`, `baselines/screen.py` | may/must bounds ahead of any exact engine (section 3.5) |

### 3.1 Lifted engine (`sym.rs`, `bdd.rs`)

Each edge case becomes a **guard**: a BDD over environment bits and the sender's attribute
bits, the environments (and attributes) in which the case applies. Restricted to one
environment, the guards are the explicit engine's case tables, so one question decides every
environment at once. The store is what the questions of section 3 read.

- **Removed global engine** (2026-11-28, section 7a): forward rounds from every router at
  `top`, query-free root propagation of every router's guards, winner and rank splits over
  them, and the hybrid answer combining the three ran over the same store. README entries
  before that date describe and measure them.
- **Attribute groups**: a route's attribute bits are variables of its origin actor's group
  (provenance never changes in transfer), ordered actor-major with each actor's availability
  and input bits. One shared set of attribute bits cannot keep both couplings local (A229 at
  8.8.8.0/24 passed 54 GB). Quantification uses the rank's own group cube (175 s to 10.7 s).

### 3.2 Splitting by prefix class (`spec::classes`, `Spec::specialize`)

One joint BDD over the prefix bits grows 4x to 7x per added actor (forward rounds 3.4 s at
A11, over 300 s at A14), because every actor's import accepts different prefix classes and
"every better route is absent" couples them. The realizable signatures of the prefix-list
predicates are enumerated (83 classes at A11, 1374 at A229); each class specializes the spec
(predicates become constants) and is solved as a fixed-prefix problem, in parallel. Classes with
equal specialized edges have equal answers and are solved once (786 distinct of 1374 at A229).

**Predicates as local variables (2026-11-27, tried).** `Spec::free` turns each predicate into
a Boolean of its own next to its readers, and `sym-all` groups realizable signatures by the
widely read predicates, freeing the rest, with a node budget that splits a group further.
Exact and tested, and 2x faster on one thread at A64 for a query the screen cannot refute, but
several times slower at A229, where realizable signatures are 1,374 of 2^168 combinations and
the questions carry all the unrealizable ones. It ran switched off (`LOCAL = 0`: every read
predicate fixed, so groups are exactly the classes) and was removed with its node budget and
splitting on 2026-11-28 (plan Step E). Details in the README entries of those dates.

`Spec::specialize` takes the values of the predicates some edge reads (`None` for the rest),
and asserts that no bit a predicate or `assume` reads is one the network reads (guards,
injections, failures). That disjointness is what lets a class's answer, a function of the
network bits, be completed by any environment of the class from `classes`.

### 3.3 Uniqueness: when forward rounds decide misses too

`Spec::increasing()` holds when some global order on routes (a router with a rank) exists that
every transfer strictly worsens and that agrees with every router's own preference. It is
tested as acyclicity (Kahn's algorithm) of a precedence graph over (router, rank) pairs: an
arc from the sender's pair to the receiver's per case entry, plus each router's candidate ranks
chained in index order. Ranks are compared only within a router, so numbering may be shared
across routers (the hijack and i2-a18 specs, which a rank-only test rejected until
2026-11-26). Then a converged, tie-free forward state is the
**only** stable state of its environment (`Engine::decided`): if another stable state differs,
take the differing selection earliest in the order; it comes from a neighbor holding an earlier
route, on which both states agree, so both see the same offer, and the other state would have
to select something earlier still (impossible) or the same rank from another candidate (a tie,
which the rounds flag).

The first version demanded `t > x` for every entry, but the translator numbers ranks router by
router, so 47 of 104 edges in a11-bte-sym looked non-increasing and root propagation ran on
every Internet2 spec (28 of 39 s on fixed-prefix A229). The generalized test holds on every
Internet2 spec.

### 3.4 Small questions: cheap witnesses (`Goals::answer`)

The mirror image of the screen. A first-witness query is asked in a few single environments
before all of them: every bit a guard, injection, or the failure budget reads set all clear,
then all set, and the same around the first candidate fact's environment cube. BDDs there are
trivial and the answer is exact. (Until 2026-11-26 this was a separate `probe` running whole
forward rounds per environment.) The exact recursion leaves out cases a group's fixed
predicates emptied, whose guards have no term (since 2026-11-28; pairs asked at A18 variants
budget 0 8,533 to 2,565).

### 3.5 Screen: cheap sound refutation (`screen.rs`)

Two relaxations of "every router selects the best route it is offered", iterated to a fixpoint:

- **may**: a selected route is offered, so it has a derivation from an origin through edge
  cases. Each derivation is a **fact**: router, rank, and cubes of attribute, predicate, and
  environment literals its guards required and its cases wrote, with its parent (the chain is
  a candidate witness).
- **must**: a rank offered in every environment bounds the router's selection; facts at worse
  ranks are never selected and never extended. The origin rank is one; so is the sure
  delivery from a sender that always selects one rank (it is always offered and no fact is
  better): the least target whose cases, over all edges from the sender to the receiver,
  with targets up to it cover every fact of that rank (a BDD tautology check over the few
  variables involved, treating attribute, predicate, and environment literals as
  independent, which only loses must facts). The cover is per pair of routers, the same one
  the backward check uses (3.5a): variant specs carry parallel edges each guarded by one
  valuation of two bits, and no one of them covers alone.

A query no fact matches is refuted; a no-route query is refuted when the router has a must
rank. The predicate cubes of an open query's facts select the prefix classes worth solving.
Beyond 256 facts per router and rank, further ones are joined into the literals they share,
which covers them all (fat trees have one derivation per path: 385k facts on fat8 without it).

**Shared cubes.** A fact's cubes are ids in one hash-consed store: each node is a literal
and the cube of the literals on lower variables, so equal cubes have one id and a fact is
four words. A route along a path keeps the cube of the route it extends below the bits its
links add. Meets, joins, and the overwrite of an entry's attribute bits walk two cubes down
from their highest variables until they share a node, and copy only the nodes above it; the
meets and overwrites are memoized on their operands, since facts share few attribute and
predicate cubes and each round of the fixpoint repeats the merges of the last. A line of
20,000 routers, whose flat cubes held n^2/2 literals (1.6 GB), screens in 13 ms, and the
whole run at budget none peaks at 128 MB (contract plan Step 6).

**Gate.** The may closure needs well-founded derivations: a route that supports itself around
a cycle of transfers has no derivation from an origin. The screen applies when the transfer
arcs over (router, rank) pairs are acyclic. That is weaker than `increasing()`: it holds on
DISAGREE and BAD GADGET and on the hijack specs (whose rank numbering is shared across routers
and fails a rank-only test). A two-router cycle passing rank 0 to each other fails it.

### 3.5a Backward check (`screen::Backward`)

The mirror of the screen's may rule, per query: assume the bad event, keep per router the
routes it could still select, and remove routes no edge can deliver from a still-possible
sender route, and sender routes whose sure delivery beats everything left at the receiver.
A router with nothing left refutes the query in every environment. It needs no grounding and
decides the "something always arrives or wins" queries the forward screen leaves open (every
hijack `none` query; 72 fat-tree queries). Tested against brute force on cyclic specs too.
A sure delivery is a bound: the least `t` whose cases with targets up to `t` cover the sender
route's states (the cases of one edge being disjoint), so imports that pick a rank by
community count. It is per pair of routers, over the cases of every parallel edge between
them, since the receiver is offered the best of them (until 2026-11-28 it was per edge, so
variant specs, whose parallel edges each read one valuation of two bits, had none). Both rules
narrow in both directions: a sender route whose sure delivery beats everything left at the
receiver goes, and when every route left at a sender has a sure delivery, the receiver keeps
no route worse than the worst of them. The fixpoint without a query is computed once per
check and every query starts from it. The check takes an assumed environment cube (every
failure bit set under a budget of 0) and is a worklist fixpoint. Its starting sets come from
the forward screen, which bounds every environment, while sure deliveries are computed over
every sender state (restricting them to the screen's facts decided one row more of 98 and
cost twice the stage time at A64, so it was removed). Per group there is one way in:
`Backward::refit` of the whole spec's check, which recomputes sure deliveries only for pairs
reading a fixed predicate (shared across groups by the pair and the values of the
predicates it reads), support from the cases still live, and the fixpoint from the whole
spec's. Each pair's coverage checks use a store of their own, so `Backward::new` builds them
on the thread pool. In the forward screen's cover, a route with many facts uses their join;
otherwise each fact cube is checked against the growing guard on its own: a union is covered
exactly when each of its cubes is, and the union of path-shaped facts was the whole cost of
building the check on shortest-path fat trees (fat8 1.4 of 1.5 s; fat10 over 30 s, now 0.1 s).

### 3.6 Flow (`sym-all` = `solve::solve`)

`solve::solve` (in the library since 2026-11-27; `pilot.rs` is a thin wrapper): parse, then
the forward screen and the backward check on the whole spec, then for each query still open
the question of section 3, in groups of prefix classes (a group is one class: every
predicate an edge reads is fixed, and predicates no edge reads are left out). In each group, small regions come
first, then the group's backward check (refitted lazily from the whole spec's, reusing its
sure deliveries for pairs reading no fixed predicate and other groups' for pairs whose
predicates they fixed alike), then the exact question; a query stops at its first witness,
which is recorded at once. Equal specialized groups are recognized by comparing their
specialized edges. Specs with cyclic preferences and ties take the same flow (since
2026-11-28): the screen and backward check apply where their gates hold, and the question
carries the assumption and priority bits of section 3. Class splitting in the driver
(`sym-split-all`, over `solve::hybrid`) was the last other flow; it was deleted on 2026-11-28
once an ablation explained its lead (section 7a). The other global-engine modes (`sym-fwd-all`,
`sym-search-all`, `sym-hybrid-all`, `sym-sets-all`, single-query `sym*`) were removed earlier
that day.

## 4. Correctness

What is established, and by what:

- **Brute force on small domains** (`cargo test --release`): the explicit engine against the
  table engine and enumeration (`tests/table.rs`, `tests/scenario.rs`); the BDD kernel against
  truth tables; the environment sets of backward questions, in both modes, against every
  environment and every state (`agree`), on 119 random attribute specs (half increasing, a
  quarter renumbered within routers, so the generalized `increasing()` is exercised where
  `t > x` fails), explicit families, and the ring gadgets; specialized classes against the
  unspecialized spec.
- **Questions** (`tests/sym.rs::goals_match_brute_force`, a stable-state oracle since
  2026-11-28): on 199 random specs (half not increasing, a quarter renumbered, a third with a
  budget of 1) and 100 layered ones (two random selection atoms that the guards read), the self-supporting cycle, a reviewer's six-router spec, rings of 2 to 4
  routers, a ring beside an isolated router, and DISAGREE, every router's answer for every
  rank is asked first within half the environments and then all, in scrambled order. Each
  part equals the whole restricted to its region; consistency agrees inside the region; per
  admitted environment, each router's options are disjoint and cover its routes; decoding
  every consistent valuation gives exactly the stable states found by enumeration; random
  queries in both modes equal brute force over every stable state, one-atom and joint
  (Boolean combinations of signed atoms, of kind `some` or `no`); and `no` with the empty
  formula holds exactly where no stable state exists. The run covers 3,100 decided
  environments, 1,484 with a stable state, 43 with none, 321 with several, and 191 on cyclic
  specs, among them DISAGREE gadgets apart, chained, and beside BAD GADGET
  (`scenario::ring_gadgets`); each witness of a `some` answer is checked stable and
  satisfying. Gadgets apart keep blocks of their own and chained ones share one. Five mutations of
  `goal.rs` each fail it: no priority bits, no "selects none" alternative, no consistency
  conjunction, attribute copies ignored, and the later link always preferred. Computing
  consistency over all environments instead of the region passes, as it agrees inside the
  region.
- **Layers by hand** (`tests/sym.rs::layers_over_a_diamond`): a BGP route resolved over an
  IGP diamond is selected at rank 5 where the IGP reaches its egress at distance 2, at rank 6
  at distance 3, and nowhere without an IGP route; a second spec feeding the BGP selection
  back into the IGP has no stable state where both IGP paths are up. Both equal brute force
  and the tables written by hand, and `smt.py` gives the same tables.
- **Screen soundness** (`tests/sym.rs::screen_bounds`): on 399 random specs (increasing and
  not, attribute groups, the join forced to 1 or 2 facts on a third) and the ring gadgets,
  every route of every stable state lies in a selectable fact, no router selects beyond its
  must bound, and no stable state's query is refuted; the self-supporting cycle fails the gate.
- **Cross-engine agreement**: every benchmark answer string agrees across the engines that
  finish (`bits-all`, `fwd-all`, `smt-all`, `sym-*`). The final check: screened `sym-all`
  against unscreened `sym-search-all`/`sym-fwd-all` on 23 specs at failure budgets none, 0, 1,
  2: 80 of 82 agree, the other 2 finish in no engine. Per-query violating-class counts of
  `sym-split-all` were unchanged by every optimization before the screen. With the other
  lifted flows deleted (2026-11-28), the checks at scale are the graph oracle on the suite,
  SMT, and the stored host answers of the tr2 panels (`pilot/regress-tr2.sh`).
- **Reference implementation**: `baselines/screen.py` (z3 for coverage and prefix
  feasibility) gives the same refuted/open sets as the Rust screen on the BTE and hijack specs.
- **Translation fidelity**: `translate/crosscheck.py` and `communities.py --check` compare
  against symbolic-bgp's synchronous simulation in 100 to 200 sampled environments; engine
  witnesses are replayed in symbolic-bgp. Replay found a real translator bug (equal
  advertisements at different egresses shared one rank, hiding three violations at A64) that
  sampling missed. Results agree with symbolic-bgp: RouteHijack A11 as-is SAT, hardened UNSAT;
  BlockToExternal violated exactly at the 4 CHIC egresses. All-egress BTE (2026-11-27) at A229
  equals symbolic-bgp's classifier egress for egress (222 safe, 4 unsafe of 226), at budgets
  none, 0, 1; SMT agrees at A11 and A64.
- **Translator rewrites**: a new translator must give the stored specs' engine answers on
  every panel and budget; lazy branching did on 24 panels (A11 to A229), and its condition
  helpers (`feasible`, `cubes`) match brute force on 20,000 random condition sets.

- **Self-edges** (Step 0 of the 2026-11-28 contract plan): an edge from a router to itself
  made `Backward::narrow` filter the router's routes against a domain it had already
  emptied, so the check refuted a satisfiable query (on one router with a self-edge and its
  origin at top, `sym-all` answered no where both states are stable). The rules now read the
  domain as it was before the update. Random specs draw self-edges on a third of their
  routers, and the self-edge case, the cycle, the six-router spec, rings, and DISAGREE run
  through `Goals`, the screen, `Backward`, and `solve` against brute force; with the fix
  reverted three tests fail.

- **Graph oracle** (Step 1 of the contract plan): `baselines/graph.py` answers the generated
  shortest-path specs (fat trees, ten Zoo graphs, random graphs) from the link list `gen`
  writes beside them, by a shortest-path search per failure set; it shares neither the rank
  tables nor the case encoding. `pilot/suite.sh` compares against it: 73 of 76 rows agree,
  none differ, 3 finish in no reference at budget 3. It agrees with `oracle.py` wherever both
  finish (70 rows). Over all 263 Topology Zoo graphs at budgets 0 to 3 (contract plan Step 7):
  1,045 of 1,050 cases agree, none differ, 4 finish in no reference at budget 3, and the one
  failure, Kdl at budget 1, was the suite's 2 GB address-space cap; uncapped, Kdl agrees at
  budgets 1 and 2.

Limits of that evidence: brute force covers tiny domains only; the synchronous cross-check sees
one stable state per environment; for the Internet2 panels and the Gao-Rexford specs, SMT is
over the same translated spec, so it does not check that translation (the graph oracle does,
for the hop-count families only).

## 5. Optimizations and what they bought

In order of introduction; each kept change left every stored answer string unchanged.

| change | effect (measured) |
|---|---|
| intensional bound propagator replacing O(r^2) bound relations | same search work, about 100x less construction |
| conflict-directed backjumping | removed every Gao-Rexford leak timeout |
| bit-vector ranks in the SMT baseline | 20x to 50x faster than integer ranks (the fair baseline) |
| lifted BDD engine, hybrid answer | 64-bit environment limit gone; pure lifted search was the losing variant (28M nodes) |
| bounded memo, store compaction, incremental offers, sparse case tables | A229 fixed prefix stopped dying at 5.6 GB; dense tables cost 5 GB per spec copy |
| attribute groups, per-group quantification | A229 8.8.8.0/24 from over 54 GB to 2.5 GB; forward 175 s to 10.7 s |
| root without backward bounds | A11 hybrid 200 s to 12.4 s |
| split by prefix class | A12 87 s unsplit to 18.5 s (8 threads), 0.5M peak nodes |
| generalized `increasing()` | fixed A229 39 s to 9.8 s; A64 split 96 s to 24.9 s |
| ties only on ranks two candidates can offer; class dedup | A64 to 16.9 s (230 of 511 distinct) |
| multiplicative hasher for the BDD tables (was SipHash) | about 2x on every run |
| lossy memo of 2x node count | a12 unsplit 17.3 s to 10.9 s |
| native BDD difference (was `and(a, not b)`, copying `b`) | selection 1.95 to 1.38 s, peak 8.1M to 6.3M nodes |
| convergence by node identity; changed set only after the last round | comparison 0.78 s to 0; peak to 4.9M |
| `hits` reads only the query router; `increasing` computed once | A229 answering about 1 s to 0.08 s per class |
| parallel dedup, distinct count printed early | a12 classing 154 to 33 ms |
| screen + probes + lazy classes | A229 split 222 s (16 threads) to 10.3 s on one thread |
| backward questions replacing forward rounds and probes | fixed A229 3.6 s to 0.08 s (questions alone); hijack and i2-a18 specs decided without the global search |
| environment handling in the questions (section 3 rules) | route-leak matrix on fixed A229 111 s to 2.6 s |
| translator: branch lazily on tested atoms instead of enumerating assignments (section 8) | A11 BTE translation 76 to 13 s; A11 with variants 227 to 16 s |
| translator: index leaves by tested cube in `build` | A11 all-egress over 20 min to 290 s |
| translator: branch on tested conditions (the atoms one match accepts) | A11 all-egress 290 to 43 s, 1.6 GB to 218 MB; A229 BTE 19 min to 65 s, with variants 84 min to 11 min; A229 all-egress 586 s |
| translator: memoize community-set validation | A11 all-egress 43 to 37 s |
| witnesses from one realizing environment per class; refits shared by predicate values; parallel `Backward::new`; lazy origin routes | A64 all-egress groups 16.0 to 3.8 s at budget 0, 6.6 to 0.27 s with none; A229 all-egress at budget 0 133.5 to 49.9 s on the host, which includes the earlier `Shared::example` change |

**Tried and dropped** (do not re-propose without new evidence):

- Warm start, each class's forward rounds from the previous class's state: a changed edge
  cascades and intermediate BDDs were larger than a cold start's.
- One BDD store per worker across classes so equal operations hit the memo: A64 slower (13.4
  against 9.6 s), forward rounds included; classes share too little at the operation level.
- Keeping memo entries across compaction: neutral.
- Offering `top` directly for sender ranks an edge never carries: no gain.
- A shared symbolic prefix in one engine instead of splitting: a12 35 s unsplit against 0.4 s.
- Freeing predicates into local variables, with or without splitting on widely read ones
  and adaptive splitting under a node budget: at A229 slower than class splitting for both
  the hard query (177 s against 62 s on 16 threads) and the route-leak matrix (232 s against
  16 s); kept switched off, then removed (2026-11-28).
- Narrowing a question's environments, to where a route still stands or to what the screen's
  facts allow: fragments the remembered answers (fat6 with one failure 22 s and 18 s against
  2 ms).
- Variable reordering with `translate/reorder.py`: the translator's actor-major group order is
  already the designed one.
- Sure deliveries as functions of the predicates, in one store over predicate variables, so
  groups read them instead of refitting: the backward stage at A64 all-egress 1.8 to 37 s
  and more, 52.5 s in total against 19.3 s.
- Cone-limited `refutes`, starting at the query's router: refuted nothing at A64 all-egress
  budget 0, since refutation runs through narrowing far from the query's cone.

## 6. Why A229 was hard, and what solved it

With the exact engine alone, A229 BTE with a symbolic prefix cost about 3300 core-seconds
(222 s on 16 threads) against SMT's 214 s on one thread. Reasons, in order of weight:

1. Total work grew about quadratically: prefix classes grow with actors (83 at A11, 1374 at
   A229), and each class's cost grows with network size.
2. The engine computed every router's full stable state per class, while the 26 queries need
   one fact each; SAT queries hold in every class, so the first class already answers them.
3. The router's selection is a priority chain whose BDD grows with the number of competing
   routes (4 to 6M nodes per class); SMT's encoding of the same constraint is linear and lazy.
4. Dedup was exact; classes differing only far from a query still counted as distinct.

What the property actually needed: one edge in the whole network can set the BTE tag, and 15
of 9561 ranks can carry it. The screen refutes all 9 UNSAT queries (8 by tag flow, one because
its only chain needs two prefix predicates no class has), small questions in one class witness
the 17 SAT ones, and no class is solved exactly, at every panel size from A11 to A229.

## 7. Results summary

Host `m8a.4xlarge` (16 cores, no SMT, 61 GiB); SMT is `smt.py` on one thread; all answers agree.

| symbolic prefix, BTE | classes | exact engine, start of 2026-11-26 (16 thr) | screened (16 thr) | screened (1 thr) | SMT (1 thr) |
|---|---|---|---|---|---|
| A11 | 83 | 0.25 s | 0.08 s | | 8.3 s |
| A18 | 202 | 0.93 s | 0.25 s | | 15.9 s |
| A64 | 511 | 4.8 s | 1.35 s | 1.25 s | 46.5 s |
| A229 | 1374 | 222 s | 10.1 s | 9.7 s | 214 s |

(Screened columns: the final questions-based batch; 11.4 s and 10.3 s with the earlier probes.)
At A229 on one thread: parse 8.3 s (815 MB spec), screen 1.05 s (67k facts), questions about
0.4 s, 0.84 GB; with a failure budget of 1, 10.8 s. Fixed-prefix A229 8.8.8.0/24: 39 s at the
start, 1.1 s now end to end, SMT 21 s.

Route-leak matrix (every actor and egress; `translate/leaks.py`), SAT counts equal to SMT's
where SMT finishes: A229 fixed prefix 1,075 queries in 3.0 s (SMT 88 s); A18 symbolic prefix
218 in 0.32 s (SMT 53 s); A64 symbolic prefix 771 in 2.2 s and A229 2,812 in 32 s on one
thread, 16 s on 16 (SMT over 300 s for both). SMT is one call per query on the translated
spec; an incremental SMT baseline has not been tried.

Screen coverage across families (queries summed over failure budgets): hijack hardened 320 of
320 refuted; hijack as-is 168 of 320 refuted, 72 left after small witness checks; i2-a18 variants and
DISAGREE 1900 of 2228 refuted; BTE fixed prefix 114 of 260 refuted, 33 left; fat-tree
valley-free 460 of 1000, 417 left; fat-tree shortest-path 12 of 750, 738 left.

**Since 2026-11-27** (README entries of 2026-11-27; 16 threads unless noted, translation
excluded):

| workload | ours | independent check |
|---|---|---|
| hijack, symbolic prefix, A229 as-is / hardened | 4.5 s (3.6 s on 1 thread) / 1.9 s | SMT 121 s agrees; symbolic-bgp hardened safe in 2382 s, as-is unknown in 30 min |
| BTE, symbolic prefix, A229, failure budget 0 (rare witnesses) | 26 s (231 s on 1 thread) | SMT 153 s agrees |
| with advertisement variants, A229 hijack as-is / hardened / BTE | 17.1 / 8.1 / 9.5 s | symbolic-bgp hardened safe; SMT killed above 52 GB |
| all-egress BTE, A229 (452 queries, 91,321 routes; 14 threads) | 63 s; budget 0 147 s | symbolic-bgp: same 222 safe / 4 unsafe, egress for egress, in 26 s |
| route-leak, symbolic prefix, A229 (2,812 queries) | 19.0 s (class split 8.3 s) | none at A229; SMT agrees at A64 |

How queries are decided (sums over budgets): on hijack every query is decided by the screen,
the backward check, or a small region; on BTE and route-leak with a symbolic prefix the exact
question runs in some group for 15 and 76 percent of queries; no query reaches the global
search except 8 on cyclic specs.

## 7a. Hypotheses tested

The core design's hypotheses, how each was tested, and the verdict. Falsified ones are kept
here so they are not re-proposed without new evidence (see also 5, "Tried and dropped").

| hypothesis | test | verdict |
|---|---|---|
| A fully lifted symbolic search beats enumerating environments | lifted engine alone on Internet2 (2026-11-25) | falsified (28M nodes); hybrid answer kept |
| The exact engine per prefix class is enough at A229 | A229 BTE, symbolic prefix | falsified (222 s on 16 threads); property-driven screen kept (10 s on 1) |
| Pulling the property back over links can replace whole-network forward rounds | questions against forward rounds, 109 cases | kept (fixed A229 0.08 s against 3.6 s; equal answers) |
| Narrowing a question's environments makes it lazier | fat6 one failure | falsified (22 s and 18 s against 2 ms): remembered answers fragment |
| One proof over all predicate combinations replaces one proof per class | predicates freed into variables (`Spec::free`) | falsified at A229 (1,374 realizable signatures of 2^168; timeouts, 32 to 63 GB); removed (plan Step E) |
| An exact proof touches little of its query's cone, so proofs could be reused | cone fraction per proof; predicate dependence at A64 budget 0 | falsified (36 to 68 percent of the cone; proofs read 94 of 95 predicates) |
| A removal-only backward check decides "something always arrives or wins" | hijack `none`, fat trees, budget-0 BTE; brute force | kept (every hijack `none` query; budget-0 A229 112 s to 26 s) |
| The unified flow costs no more than class splitting | route-leak sets, easy panels; host profile of A229 route-leak (2026-11-28, eighth part) | not established: after Steps B and C 1.43x at A229 route-leak excluding parse (8.4 s against 5.8 s; totals 12.0 and 9.5 s with the dense format's 3.6 s parse) and 1.18x at A64 in total; answers equal. 83 percent of `sym-all` samples are in the groups' exact recursion (`Goals` selection 42 percent, BDD apply 44 percent inclusive), 15 percent rebuilding the two shared small-region cubes per query, since cached: after Step E (camp15) the groups stage 6.0 to 5.1 s and the gap 1.55x excluding parse (7.4 s against 4.8 s, parse 0.08 s with sparse specs, host load 1.7 and 2.9), so the cache did not close it. `sym-split-all` and `solve::hybrid` kept; explained by the next row |
| The remaining gap is the price of bounds and certified witnesses, not of the recursion (contract plan Step 2a) | temporary switches turning off the whole-spec refute, the group refit, small regions, and witness extraction, one at a time and together, on A18 and A64 route-leak; refute on and off on the A64 tr2 panels (2026-11-28, eleventh part; local, load 1 to 4) | kept: A64 `sym-all` 1.36 to 1.49 s against `sym-split-all` 0.88 to 0.99 s; with all four off 1.11 to 1.28 s, the rest the store's drop inside `sym-all`'s timer (about 0.1 s) and the classes stage `sym-split-all` does not time, within scatter; groups asked 47 to 52 in both; answers equal in every variant. The refute pays (off, `hijack-as-is` asks 230 groups instead of 8: 0.27 to 0.80 s, with variants 0.62 to 2.2 s; neutral elsewhere) and stays eager. `sym-split-all`, `solve::hybrid`, and the global engine deleted. Not rerun at A229 |
| Near-first variable order is why lines grow quadratically; far-first links share suffixes (contract plan Step 2b) | the `order` line rewritten to far-first on 18 `sym` specs (suite, wide fat trees) at budgets 0 to 3 and on lines of 1,000 to 5,000 (2026-11-28, twelfth part; local) | falsified: answers equal; lines quadratic at k=1 under both orders (n^2/2 nodes, 1.37 GB at 5,000) and linear without a budget under both; far-first up to 1.8x slower with 2x the peak on fat trees with every link free, within scatter on the Zoo graphs. gen.rs and the translators keep near-first |
| The budget conjoined at the end of a question, or each sender asked in the caller's region narrowed to its cone, keeps routes small (same step) | temporary switches in `goal.rs`, same specs, budgets 1 to 3, and lines with links one way and both ways (same entry) | rejected: answers equal; the late budget hits the 6 GB cap on 30 of 57 mesh rows and is 15 to 250x slower on most others; cone narrowing is a no-op on meshes and on lines with links both ways, and linear only on one-directional lines with far-first order. The line's cost is a global budget over per-link bits (a distinct function per router), not order or placement. Switches removed |
| The cyclic front stages still cost 5 to 50x against the global engines (contract plan Step 2c) | the 14 cyclic specs at budgets none, 0, and 1, `sym-all` against `smt.py` and the stored third-part times (2026-11-28, thirteenth part; local) | falsified as a priority: 42 of 42 rows equal to SMT, 776 witnesses checked; `sym-all` 2 to 3x faster than its third-part times (7 to 24 ms at 64 ASes), 3 to 19x behind the deleted global engine's stored times under a budget and 2.6 to 6x ahead of it on leaks with no budget; SMT 20 to 51x slower at 64 ASes. No spec nears the cut cap, so Step 4 needs its own families |
| Exact environment sets answer `no` queries and joint atoms at the cost of one-atom `some` queries, where a solver needs one call per admitted environment (contract plan Step 3) | `no` and joint (`&`, `& !`) forms of every query on the 14 cyclic specs at budgets none, 0, and 1, `sym-all` against `smt.py` (2026-11-28, fourteenth part; local) | kept: 80 of 80 compared rows equal, no unknowns, every witness checked; `sym-all` 1.3 to 13 ms on `no` against SMT 11 ms to 6.9 s (9x on rings, 500 to 1,400x at 64 ASes under a budget of 1, where SMT enumerates 435 to 1,251 environments), 1.4 to 16 ms on joint queries against 7 ms to 1.6 s (5 to 120x). Without a budget, `no` on the four 64-AS specs is engine-only (2^16 and more environments) |
| Agreement blocks quantified apart make independent cycles cost their sum, without slowing connected ones (contract plan Step 4) | `specs/families/` from `pilot/fam.py` (one ring of 2 to 32 routers; 1 to 32 DISAGREE gadgets apart or chained; each with and without a BAD GADGET beside) at budgets none and 1, old engine against new against `smt.py`, and the old-against-new gate on the stored cyclic, suite, and tr2 specs (2026-11-28, fifteenth part; spot host) | kept: gadgets apart without a budget 2.0 to 22 ms from 20 to 67 bits, where the old engine grew about 10x per two gadgets (45.8 s and 4.3 GB at 32 bits, past 60 s and 8 GB at 35); chained gadgets unchanged or up to 2x faster, and from 41 bits without a budget beyond 300 s in both; every compared row equal, no old-new difference; stored specs 158 of 158 equal, 63 of 63 equal to the host answers, 1.06x total |
| Guards reading other selections answer BGP over an IGP exactly, at the cost of the routes they read, and leave unlayered specs as they were (contract plan Step 5) | Internet2 A11 and A18 translated in `links` mode (IS-IS copies per next-hop owner, 16 link failure bits, distances as selection atoms) at budgets none, 0, 1, and 2 against `smt.py`; the two diamonds; the Step 4 gate's 158 stored rows, Step 4 engine against Step 5 (2026-11-28, sixteenth part; spot host) | kept: 16 of 16 layered rows equal `smt.py`, every witness checked, 22 to 31 ms against 1.2 to 1.7 s; stored rows all equal, 0.97x |
| Hash-consed cubes in the screen lift the line's memory wall without slowing the screen (contract plan Step 6) | Microbenchmark of shared nodes (lines, ten Zoo specs, Cogentco, A64 all-egress); lines of 5,000, 20,000, and 50,000 at budgets none, 0, and 1; A64 all-egress three alternating runs against Step 5; the 158 stored rows, Step 5 against Step 6 (2026-11-28, seventeenth part; spot host) | kept: 20,000 line at budget none 128 MB against 2.45 GB, A64 screen 1.37 s against 1.91 s (0.72x), stored rows all equal; budget 1 at 20,000 still outgrows the groups stage's store (over 10 GB) |
| The ten Zoo graphs of the suite represent the Zoo (contract plan Step 7) | all 263 `*_topo.apk` graphs, shortest paths with every link failable, budgets 0 to 3, against `graph.py` (2026-11-28, eighteenth part; spot host) | holds for agreement and the median: 1,045 of 1,050 cases agree, none differ, 4 lack a reference; median 4 to 7 ms. Kdl (754 routers, 895 links) is the outlier the ten lacked: a 3.7 s screen at every budget and 6.3 GB at budget 3 |
| Gao-Rexford on measured AS relationships needs no engine change (contract plan Step 7) | balls of 12, 20, 100, and 1,000 ASes around AS 1103 and AS 680 in CAIDA's relationships, every session failable, budgets 0 to 2, against `smt.py` (2026-11-28, eighteenth part; local and spot host) | holds for answers: equal wherever `smt.py` finishes, 42 to 83x faster. A budget of 0 at 78,062 failable sessions exposed a quadratic assumption cube in the backward check (57.9 s, now 1.6 s); budgets 1 and 2 at 1,000 ASes exceed 180 s in both engines |
| In an increasing spec whose guards read failure bits only positively, failing only the bits the current state's deliveries use reaches every state within a budget, so a search over those sets replaces enumerating failures (contract plan Stage 3) | `baselines/prune.py` against `oracle.py` on stored specs at budgets 0 to 2 and against `sym-all` on the 158 rows; visited sets and times on lines of 5,000 and 20,000, Kdl, the CAIDA balls of 1,000, and fat8 to fat12 at budgets 1 to 3, against `sym-all` and `smt.py` (2026-11-29, twentieth part; spot host) | kept: 89 rows equal `oracle.py` and 50 equal `sym-all`, none differ (19 capped, 498 refused by the parser or as not strictly increasing). The used bits are n - 1 on every row, so sets grow as n^k / k!; CAIDA at budget 1 in 1.4 and 2.0 s where `sym-all` and Z3 exceed 120 s, while the engine is faster from budget 2 on lines, Kdl at 3, and fat trees at 3. A candidate for the engine (Stage 4) |
| Translation cost is inherent in evaluating policies | profile, then lazy branching | falsified: it was atom enumeration (A229 19 min to 65 s) |
| Branching on tested atoms is enough | seat-re1 regex exports | falsified (13,714 leaves for 5 outcomes); conditions kept (A11 all-egress 290 s to 43 s) |
| Preference depending on symbolic inputs needs engine changes | `--variants` | falsified: none needed; answers unchanged on every panel |
| The three fat-tree cases only the global engine finished (fat10-sp k0, k1; fat12-sp k0) need step 2 (cycles, ties) | stage timers (2026-11-28, second session) | falsified: increasing, no attributes; a regression from the 2026-11-27 backward check, whose coverage built unions of path-shaped facts; per-cube checks restore them (fat10-sp k0 0.31 s, fat12-sp k0 0.81 s, answers equal the 2026-11-26 host runs) |
| Assumption bits over a static cut set solve cyclic and tied specs inside the recursion, at most 2x the global engines (plan step 2) | stable-state oracle (824 environments, 13 with no stable state, 136 with several; five mutations killed); generated cyclic set (DISAGREE, rings 2 to 6, Gao-Rexford with leaks to 64 ASes) against `sym-hybrid-all` (2026-11-28, third part) | exactness kept: answers equal on every case, every witness passes `Spec::stable`, no query left to the global engines. Speed partly falsified: Gao-Rexford with leaks within 2x at 16 ASes and 1.6 to 3.1x faster from 32, but rings and DISAGREE take about 2 ms against 0.3 to 1 ms (the groups stage's fixed cost, about 2 ms in the old flow too); SMT (z3 4.16.0) agrees on all 42 rows at budgets none, 0, and 1. Under a budget `sym-all` is 7 to 50x slower than `sym-hybrid-all` on Gao-Rexford from 32 ASes, in the backward check, `refutes`, and groups (plan step 4) |
| Witness extraction is cheap next to answering (plan step 1) | host campaign: A229 hijack as-is against the 04:16Z and 06:03Z engines; temporary timers (2026-11-28, fourth part) | falsified: 1.75 s before step 1, 5.0 s after; 8 parallel groups extracted 80 witnesses for 10 queries, each meeting the answer with every predicate in turn (30.9 s of thread time against 11.0 s answering). Building the member region first and skipping recorded witnesses: 6.6 s to 2.7 s locally (2.2 s before step 1); all-egress BTE at A229 budget 1 still 31.8 s against 24.6 s in the groups on the host before the change, not re-measured |
| The all-egress front stage is the backward check | stage timers (2026-11-28) | falsified: the forward screen (75 percent at A64), from rederiving every fact per round with allocating cube merges; linear merges and origin-seeded bounds cut it 5x |
| The groups stage at A64 all-egress is per-group refits of the backward check, removed by sure deliveries as functions of the predicates or by a cone-limited `refutes` (plan step 4) | timers by group; base against new on the host (2026-11-28, fifth part) | partly falsified: first the cost was witness extraction (groups 16.0 to 9.6 s at budget 0), then refits (workers waiting on the screenless check, recomputing sure deliveries other groups had computed) and every router's origin route per group. Covers over predicate variables made the backward stage 20x slower; cone-limited `refutes` refuted nothing. Refits shared by predicate values, a parallel `Backward::new`, and lazy origin routes: groups 9.6 to 3.8 s; on the host A229 all-egress at budget 0 100.2 to 50.1 s, answers equal on 224 of 228 rows (4 timed out on both), no query refuted in fewer groups. A229 BTE with variants at budget 0 unchanged (293 s, groups) |
| The forward screen's per-router work is worth the thread pool (plan step 4) | screen timers at A64 all-egress budget 0 (2026-11-28, fifth part) | not applicable: one round of derivation (567k facts, 6.7 s) is the stage; the must checks take 3 ms |
| The class check stops refuting with variants because its covers are per edge, not missing search (plan B1) | sure entries on variant source edges; A64 BTE with variants at budget 0 (2026-11-28, sixth part) | kept: covers per router pair, both directions, one base fixpoint; locally A64 exact refutations 243 to 0, groups 4.2 to 1.1 s; on the host A229 with variants 275 to 9.9 s (exact-refuted classes 1,775 to 0, 18.4 to 7.9 GB), answers equal on every panel. All-egress groups only 1.3x faster: their time is not refutation |
| Class-by-class refutations repeat one argument on the candidate fact's cube (plan B2) | candidate facts of queries asked in more than 10 classes, A18 variants and A64 BTE at budget 0 | falsified: those are all `none:` queries, which have no candidate facts |
| The exact recursion asks pairs a group's predicates excluded (plan B3) | `Goals::work` before and after, budget 0 | kept for dead cases (A18 variants 8,533 to 2,565 pairs); reading the guard before the sender's selection removed nothing more and doubled peak memory, dropped |
| Sure deliveries over the forward screen's facts buy refutations over every sender route (plan B4) | 47 specs at budgets 0 and none | falsified: one row of 98; twice the backward stage. One check refitted per group from the screened one |
| The screen's 12 microseconds per fact and the per-group setup are data-structure costs, not search (plan Step C) | `perf` on the host at A64 all-egress, budget 0; step-B engine against the changed one (2026-11-28, seventh part) | kept: meets allocated before finding the usual contradiction, facts hashed two words per literal, full slots rejoined unchanged facts, and SipHash in the screen's and the recursion's maps. Screen 4.17 to 1.93 s (2.2x), A229 all-egress 36.8 to 20.1 s and 7.1 to 4.0 GB, answers equal on every panel |
| The BDD store's lookup time on long lines is collisions from the multiplicative hash's weak low bits | rotated `Mix::finish`, chain of 20,000 routers and 5,000 at budget 1 | falsified: groups 4.95 against 5.0 s and 4.37 against 4.39 s; reverted |
| Line topologies of 20,000 routers fit in 2 GB (plan Step C) | generated lines, every link failable, on the host | falsified, from the representation: at budget none 5.8 s and 2.45 GB (4.0 GB before facts were kept once), since each router's fact lists every link before it, n^2/2 literals in all; at budget 1 the store outgrows 12 GB. Lines of 20,000 first overflowed the 2 MB worker stack (the store recurses once per variable); workers now take 512 bytes per variable |
| Our engine is faster than a policy-level tool on the same property | symbolic-bgp on hijack and all-egress BTE | holds for hijack (17 s against 2382 s or no verdict); fails for all-egress BTE end to end (586 s + 63 s against 26 s) |

## 8. Generality and limits

**What generalizes.** The screen's two rules hold for any spec passing the gate, are
preference-aware (hijack hardened is decided by "the local route is always offered and
preferred", not by reachability), and need no knowledge of the property beyond the query.
Small questions are exact for any spec with ordered preferences. Splitting applies to any
predicate family.

**What the screen cannot do.** Must facts are unconditional. Properties needing "some route
always arrives, whichever links fail" (fat-tree fault tolerance, hijack as-is `none` queries,
BTE `none` queries under a failure budget) stay open after it. The backward check (3.5a,
2026-11-27) now refutes the unsatisfiable ones among them cheaply (every hijack `none`
query), and the questions of section 3 answer the rest exactly; on shortest-path fat trees
the screen is pure overhead (58 ms on fat8 against 7 to 13 ms of questions).

**How the translator evaluates policies.** It runs symbolic-bgp's concrete transfer on each
route at the sender and prefix-class representative, and branches only where a community
match tests a condition the branch has not assigned. A condition is the set of atoms one match
accepts, true when one of them is present; branches no community set meets are skipped. Two
runs per leaf, every atom present and every atom absent, give each atom's fate (kept, set,
cleared) and must give the same route shape, so a transfer that reads communities anywhere
but its matches fails clearly. Each leaf's conditions become atom cubes when its case is
written. The cost follows the conditions a transfer actually tests along each path, not the
atoms its policies mention: a regex over many atoms is one branch. Python evaluation still
dominates (A229 all-egress 586 s; profiled at A18, three quarters of the time is inside
symbolic-bgp's concrete evaluator).

**Translator assumptions** (`translate/communities.py`, `internet2.py`), roughly by risk:

1. Preference is one total order of precomputed ranks; the translator refuses ties between
   different sessions and MED comparisons across neighbor ASes. Internet2 passes; a network
   where cross-AS MED matters would need another encoding (MED makes preference depend on
   which other routes are present).
2. Internet2 wiring is constant: symbolic-bgp's default-VRF loader, the BTE panel's 13
   egresses or (`bte-all`) every resolvable one of the 226, the BTE community, the chic-re1
   local origin.
3. Full-mesh iBGP with next-hop-self and a fixed IGP; no route reflection in queries, no
   aggregation or default routes, one VRF, each prefix independent (no longest-prefix match).
4. Each actor's AS path, origin, MED, and next hop are its baseline values; policy branches on
   them are evaluated correctly but on one input each. With `--variants` (2026-11-27) each
   actor chooses among four advertisements (baseline, AS path prepended once or twice, origin
   IGP), so preference depends on symbolic inputs; MED and next hop stay fixed and AS paths
   stay finite, where symbolic-bgp keeps all of them symbolic.

**Engine assumptions.** Within the admitted environments, at most one case of an edge holds
for any sender route: the concrete semantics takes the first case that holds and the
symbolic engines the union, which agree only then. `Spec::parse` checks it exactly, with the
guards as BDDs (0.43 s at A229 with variants, 66,287 cases), and rejects literal kinds other
than `e`, `a`, `p`, and `s`. It reads each selection literal as a variable of its own, so
cases of one edge that read selections must be disjoint whatever those selections are. Attribute bits never affect preference; the uniqueness argument needs
`increasing()`, and other specs carry assumption bits over a cut set, each block of
interacting cycles limited to `goal::CUT` bits; the screen needs the gate. The screen and the backward check bound only a query of
one positive atom of kind `some` (`Query::atom`); other queries go to the exact questions
with small regions first.

### Limitations a reviewer would raise (audit of 2026-11-28)

Earlier audits (2026-11-27T04:47Z and 22:04Z, in the session transcript) found about 25
limitations; this list is their current state plus what later work added.

*Claims and model.*
- The route model is narrow: preference is a precomputed total order; MED and next hop are
  fixed; AS paths are four finite variants per actor, where symbolic-bgp keeps them unbounded.
  Agreement with symbolic-bgp's verdicts is evidence on these workloads, not equivalence of
  the two models; its RouteHijack runner also checks fixed points within a convergence bound
  of 20, where we check every stable state.
- Queries are Boolean combinations of per-router selections, of kind `some` or `no` (since
  2026-11-28, contract plan Step 3). No path properties beyond what ranks encode, and no
  convergence questions. Joint and `no` queries get no screen or backward bound.
- Failures are availability bits on sessions or actors, and "failure budget" counts absent
  actors, an artificial property; physical link failures with IGP re-resolution are designed
  (README) but not built.
- Cyclic preferences (DISAGREE, Gao-Rexford with leaks) and ties stay in the backward
  recursion since 2026-11-28, but the evidence is generated specs of up to 64 ASes and the
  oracle's small ones (SMT agrees on all of them at budgets none, 0, and 1); no Internet2
  benchmark has a cycle or a tie. A block of interacting cycles needing more than 32 assumption and priority
  bits is refused.

*Evaluation.*
- One network snapshot (Internet2), panels that are nested actor subsets of it, and synthetic
  fat trees. No second real network, no route reflection, one VRF.
- BTE is structurally easy (one edge sets the tag); the hard cases are budget-0 BTE, hijack
  with a symbolic prefix, and the route-leak matrix, all on that one network.
- The SMT baseline solves our translated spec, so it shares the translator and cannot detect
  translation errors; it is single-threaded and one query per check (incremental through
  push/pop). Since 2026-11-28 (Step 0) each check stops after 300 s and an unknown result is
  reported as `?`, not as a negative answer, and every satisfying model is checked against a
  stability function written in the script with first-match cases. Minesweeper and Expresso were not run; symbolic-bgp was, on two properties.
- Translation fidelity rests on symbolic-bgp's own evaluator, the two-run assertion, and
  sampled `--check` environments, which rarely hit violations (20 samples at A11 all-egress
  saw no BTE violation); the agreement of all 226 all-egress verdicts with symbolic-bgp is the
  strongest check. The route-leak derivation (attribute group = actor) was never compared with
  symbolic-bgp's provenance queries.
- Brute force covers tiny specs only; at scale the evidence is cross-engine agreement on one
  semantics. Measurements are single fresh-process runs on a spot host, some under load (the
  re-translation ran 12 jobs on 16 vCPUs); no medians.
- Translation is excluded from engine times. With it, symbolic-bgp is faster end to end on
  all-egress BTE.

*Performance.*
- Translation is Python and still the long pole at scale (A229 with variants 11 min,
  all-egress 586 s); it depends on monkeypatching symbolic-bgp internals in-process
  (`_match_holds`, `PrefixSpace.contains`, `_communities`), which a change there could break.
- The engine at all-egress scale (63 s, 147 s at budget 0, 4.9 to 7.4 GB) is not broken down.
- Rare witnesses under budget 0 still enumerate prefix classes (786 at A229); with variants
  that case times out at A229 in every flow.
- Shortest-path fat trees with every link free finish in no engine (10 cases).
- The BDD package has a static variable order and no reordering.

*Design.*
- One flow: since 2026-11-28 every query takes `solve::solve`. The ablation that explained
  the class-splitting driver's lead ran at A18 and A64 only (section 7a), not at A229.
- Tuned constants, each set from one benchmark's failure: `WIDE = 256` and `SPREAD = 64`
  fact joins, `COVER = 2^20` coverage store, worker stacks of 2,048 bytes per variable
  (`bdd::stack`), and the small-region "one network walk" limit. Past them the checks weaken but stay sound; how strong they are
  depends on the workload.
- The budget assumption helps only at budget 0 (a known environment cube).
- Exact answers never strengthen the bounds (no PDR-style learning), and remembered answers
  are never evicted.

## 9. Baselines and fair comparison

- `smt-all` solves the translated spec: routes enumerated, preference precomputed into ranks,
  policies as lookup tables. It measures "solve stable states once policies are compiled", not
  policy-level SMT. Z3's own check is a small part (A229 115.114.246.16/29: 0.2 s of check for
  26 queries); the instance stays small because symbolic inputs only select among concrete
  routes, transfers factor per edge (at most 12 atoms and 69 prefix classes per policy), and
  correlation is variable sharing, which costs no formula size.
- Minesweeper* (Expresso's Table 4: 2282 s and 45 GB on BTE) encodes a symbolic prefix with a
  longest-prefix-match data plane, symbolic advertisement fields, policies as formulas, and the
  IGP; symbolic-bgp's policy-level stable-state SMT takes 79 s at A18 to 659 s at A128.
- Expresso models prefix, advertisement, communities, and optionally AS paths symbolically but
  uncorrelated: an over-approximation of the input space. Ours keeps correlations.
- Translation is excluded from engine times by agreement; it does the policy work Expresso
  does inside its 338 to 655 s. With condition branching (2026-11-27) it is 65 s at A229 with
  a symbolic prefix (17 min and 4.3 GB when it enumerated atom assignments), 11 min with
  variants, 586 s for all-egress BTE.
- Report per-core cost: before the screen, A229 split was about 15x SMT's work; with it, 9.7 s
  on one core.
- symbolic-bgp's RouteHijack runner (2026-11-27) on the same configs and actor order, with
  every route field symbolic: as-is 17.9 s to 1332 s from A11 to A128 and unknown at A229
  (30 minute query cap), hardened 23.7 s to 2382 s from A11 to A229, verdicts equal to ours;
  ours with variants 0.4 to 17 s from A11 to A229 (A229 as-is: 14.8 s on one thread, where
  symbolic-bgp gave no verdict), translation excluded (README entry of that date). Its BTE
  classifier covers all 226 egresses in 26 s by policy-preimage decomposition; ours now gives
  the same 222 / 4 verdicts egress for egress at A229, in 586 s of translation plus 63 s of
  engine (14 threads), and also at failure budgets 0 and 1. On that workload symbolic-bgp is
  faster end to end.

## 10. Infrastructure

`remote/ec2.sh` (push, provision, run, probe, stop, pull, ssh) drives a spot host per
[the workflow doc](../design/ec2-spot-benchmarking-workflow-2026-09-16.md); `remote/memguard.sh`
kills the largest engine above 52 GB. Lessons: stopping a job must kill the script's session
inside the container (killing tmux leaves it running, and `timeout` gives the engine its own
process group); `push` uses `rsync --update` so it never replaces host-regenerated specs;
`spotctl ssh` must be rerun after every relaunch; a reclaimed host comes back from the
interruption handler's image with its disk intact; watchers distinguish DONE, RUNNING, and
NORUNNER by output and ask `spotctl status` after repeated ssh failures; teardown is `rm`, wait
for the AMI, `delete --yes`, and confirming `corella`. perf is not permitted in the container,
so profiling uses in-code timers (`Solution::ms`, the stage laps `pilot` prints).
| The chain wall is the conjunction of a whole block before quantification, not the agreements or the cut | agreement supports, join and `exists` times, and a probe that eliminates one assumption bit at a time, chain8 to chain128 (2026-11-29, nineteenth part) | kept: supports are 2 bits; chain12 12.1 s to 2.4 ms, chain128 in 0.11 s with links ordered beside their gadgets (4.2 s in family order); 140 stored rows equal |
| The budget counter over every failable bit is the common cause of the line, Kdl, and CAIDA walls | `whole` with and without the budget on lines and Kdl; CAIDA ball of 1,000 with 1, 10, and 100% failable (2026-11-29, nineteenth part) | falsified: the line peaks the same without a budget, Kdl is far worse without one, and CAIDA does not ease with fewer counted bits |

## 11. Next directions

First written in the order recommended on 2026-11-26T23:30Z; revised 2026-11-28 (items 4 and
9 updated or added; the variants and external-comparison items were done on 2026-11-27).
For a paper, the reviewer's list in section 8 suggests weighting items 6 and 9 (breadth of
model and data) above further engine speed.

1. **The unified flow's remaining overhead** on many-query sets: done 2026-11-28 (section
   7a): the gap is the bounds and certified witnesses; `sym-split-all` deleted.
2. **Rare witnesses across prefix classes** (budget 0: 112 s down to 26 s at A229; two A64
   queries still need 24 exact classes). After the backward check no real query in the
   suite needs an exact proof in many classes; the remaining hard case is a satisfiable query
   whose witness exists in few classes under a budget of 0 (BTE `none` at CHIC: 112 s at
   A229). Freeing predicates (3.2) and skipping classes by proof dependence (94 of 95
   predicates read) were measured and do not help. Next: a per-class conditional backward
   check to skip witness-free classes cheaply, or ordering classes by reachability.
3. **Cycles inside the recursion** (Stage 2): done 2026-11-28 by assumption bits over a static
   cut set instead of winner branching (section 3); every spec takes the one path. The "no
   stable state" query is the `no` kind with the empty formula (contract plan Step 3). Independent
   cycles are quantified in blocks of their own, so the 32-bit cap bounds one interacting
   block (contract plan Step 4). Open: interacting cycles past that cap, and chained gadgets
   without a budget past 41 bits, exponential in both engines. The front stages and groups take 7 to
   24 ms at 64 ASes after Steps B, C, and E (README entry of 2026-11-28, thirteenth part),
   2 to 3x below the third part's 25 to 70 ms and 20 to 51x below SMT; against the deleted
   global engine's stored times that is 3 to 19x behind under a budget and 2.6 to 6x ahead
   on leaks with no budget, and not a priority. SMT agrees on the whole cyclic set, locally
   and on the host.
0. **The approved plan of 2026-11-28** (README entry of that date): one search over a lifted
   selection system, in six steps: certify (done: stage timers and witnesses checked against
   the concrete semantics), cycles and ties by assumption variables over a static cut set,
   guards reading other nodes' selections (layers, for BGP over IGP; done 2026-11-28,
   contract plan Step 5), bounds on demand
   (screen part done), deletion of the global engines and class splitting (done 2026-11-28),
   and instances with independent oracles (shortest paths under link failures, Gao-Rexford,
   gadgets, BGP over IGP). The items below remain its inputs.
4. **All-egress scale** (the translator part was done 2026-11-27: branching on tested
   conditions, section 8; A229 all-egress equals symbolic-bgp's 222 / 4). What remains is
   cost at 91k routes: translation 586 s, dominated by Python evaluation of every route
   shape at every egress, and the engine 63 s on 14 threads (147 s at budget 0) against
   symbolic-bgp's 26 s, not yet broken down. After the 2026-11-28 screen changes the engine
   takes 28.7 s on 16 cores (133.5 s at budget 0, 52.5 s at budget 1), and BTE with variants
   at budget 0, which timed out before, 284 s in 19.9 GB, almost all in the groups stage
   (README entry of 2026-11-28, fourth part). After the groups changes of the fifth part:
   17.4 s, 49.9 s at budget 0, 28.1 s at budget 1; BTE with variants at budget 0 unchanged
   at 293 s in the groups. Candidates, to measure first: translating only
   the shapes a question reaches (backward from the queried egresses), and sharing a leaf
   tree across shapes whose tested conditions agree (they did on every shape sampled at the
   heaviest seat-re1 egresses).
5. **Fair SMT comparisons**: an incremental SMT baseline on the route-leak sets; SMT given only
   the open queries; the SMT ladder from the translated encoding toward symbolic-bgp's
   policy-level encoding to find what makes SMT slow.
6. **Translation fidelity**: compare violating sets with symbolic-bgp's stable-state SMT on
   small panels, bias sampling toward guard boundaries, try other networks (ESnet and connector
   slices), and route reflection or eBGP-only synthetic networks if gaps appear.
7. **More property kinds** on Internet2 (internal prefixes as guarded local origins for
   RouteHijackFree; symbolic AS paths later), so the suite covers flow, dominance, conditional
   availability, and multiple stable states.
8. **Shortest-path fat trees with every link free** finish in no engine (only the first
   screened version, before facts were joined, answered fat6 and fat8 there, in 0.9 and 14 s).
   Worth a look once Stage 2 settles the path.
9. **Model breadth**: physical link failures with IGP re-resolution (designed in the README,
   not built), a second real network, and symbolic MED or unbounded AS paths where
   symbolic-bgp has them. These address the reviewer's first objections (section 8) rather
   than any measured cost.
10. **Budgeted sets on long paths** (section 7a, Step 2b): at k of 1 or more a line's store is
   n^2/2 nodes under any order or placement of the budget, since each router's routes with
   "at most k failed anywhere" are a distinct function. Zero-suppressed diagrams over failed
   links represent such families in about n nodes; untried, and a second representation
   would need the one-path rule's bar (section 8).
11. **Breadth** (contract plan Step 7): the Zoo sweep and Gao-Rexford on CAIDA balls are done
   (section 7a). Open: the Kdl screen (3.7 s at 754 routers against Cogentco's 0.24 s at 197),
   budgets 1 and 2 on CAIDA balls of 1,000 ASes (over 180 s in both engines, 51,000 to 78,000
   failable sessions), weighted shortest paths on Rocketfuel, widest paths, and BSI.
12. **Agreement by early quantification** (section 7a, 2026-11-29): keep a block's
   agreements as factors and quantify an assumption bit once the factors reading it are
   joined. A probe on `Goals::ask` took chains from a wall at 12 gadgets to 128. Open:
   witnesses, which still build the whole block, and where link bits sit in the order.
   Item 10's zero-suppressed diagrams lost their motive on lines: the store there is the
   same size with no budget.

## 12. File map

- `engine/src/`: `bdd.rs` (store, lossy memo, multiplicative hasher, native difference,
  compaction), `spec.rs` (`Spec`, its text format with sparse case entries, the concrete
  checker, `classes`, `specialize`, `fix`, `increasing`, `cut`), `sym.rs` (the spec compiled
  into one BDD store: guards, writes, predicates, origin routes), `goal.rs` (the recursive question:
  `small`, `whole`, `answer`), `screen.rs` (forward screen and `Backward`), `solve.rs` (the
  flow: screens, groups of prefix classes, questions), `search.rs`,
  `table.rs`, `scenario.rs` (explicit format, generators, oracles).
- `engine/examples/pilot.rs` (every engine entry point), `gen.rs`
  (shortest-path, valley-free, and Gao-Rexford specs on fat trees, Zoo, random, and CAIDA
  graphs). `engine/tests/{sym,table,scenario}.rs`.
- `baselines/smt.py`, `baselines/screen.py`; `translate/{internet2,communities,crosscheck,
  reorder,leaks}.py` (`communities.py` mode `bte-all` builds every resolvable egress; `leaks.py`
  turns a `bte` spec's queries into the route-leak matrix); `remote/ec2.sh`,
  `remote/memguard.sh`.
- `specs/` (translated inputs; the large Internet2 ones are regenerated with
  `communities.py <actors> <out> symbolic bte`; `specs/cyclic/` is the generated cyclic set
  of plan step 2), `results/` (every run's raw output).
- Archives: `backups/hybrid-search/` in the workspace root.
