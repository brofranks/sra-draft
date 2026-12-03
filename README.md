# Hybrid routing search: one-world search over a symbolic input universe

- Started: 2026-11-24
- Session: `830e8cb0-41c8-4dce-8501-1737d43a3795` (Claude Code, Opus 5.5)
- Working directory: `/repos/workspaces/symbolic-relational-algebra`
- Status: home base for the investigation; results are appended to the log at the end.

This directory holds private notes and prototype code for continuing the goal-directed
(backward winner/preimage) stable-routing search independently of SRA. It may be split into its
own repository later.

## Prompts (lightly edited)

All prompts are from session `830e8cb0-41c8-4dce-8501-1737d43a3795`, 2026-11-24.

1. Investigate the hybrid (forward/backward) simulation idea we had in this workspace repo and
   others. Originally we wanted to get SRA done and implement it as a search procedure on SRA; I
   think we should continue prototyping this algorithm independently, however.
2. Download the MonoSAT paper to our references and see whether it has any relevant ideas.
3. My goal would be: one-world search with a symbolic input universe (for example, we can
   symbolically model link failures or peer advertisements; it does not need to be both
   simultaneously). spotctl may be used for more compute if useful. Look for network benchmarks,
   for example from the ETH group, <https://github.com/batfish/test-networks>, or others on
   GitHub; we can potentially build our own generator too, so that we can assess different
   scenarios. (Export-to-external on Internet2 was particularly favourable; we should test a
   breadth of different scenarios.) Perhaps it makes sense to continue piloting the
   prototype/method as is on different scenarios and benchmarks; that can serve as a baseline.
   Then we can look into more advanced PDR/IC3/CHC-type techniques. Fundamentally, ours differs by
   being more graph-based, perhaps like MonoSAT. Start simple with the key ideas of the search
   procedure, then go to more complex engineering and search techniques. Form a plan to start
   ramping up this investigation and prototyping, reporting intermediate results.
4. Create a Markdown document that records my prompts in more or less lightly edited detail,
   mentioning the date, this session ID, and so on. We'll use it as a home base for logging our
   results.

5. (2026-11-25) Explain what the goal target was. Do we have more sophisticated benchmarks or
   invariants?
6. (2026-11-25) First, critically evaluate the gaps in the prior plan (not gaps, but things not
   done yet): in the eyes of a paper reviewer, what makes this technique more interesting? Then
   form a plan to work on that: more implementation, evaluation (datasets and invariants), or
   techniques. Even evaluations that show where the technique is worse than, for example,
   forward simulation are useful.

Decisions given in answers during planning:

- Keep this workspace as the place for private diaries and notes for now, in a subdirectory; we
  may split later.
- Prototype freely; Lean is not in scope for this work.

## Background

### Three meanings of "hybrid"

The term has drifted across repositories:

1. **ODBR memo (2026-07-31)**: meet-in-the-middle in the style of fbPDR, CAR, and Spacer, with
   an online direction scheduler and backward steps through merges restricted by sibling
   feasibility.
2. **Corella design (2026-06-01)**: change-driven edge-delta cuts plus one backward summary
   preimage per affected merge; pre- and post-states share one environment.
3. **routing-search**: forward and backward arc consistency inside one world. Branch on each
   router's winner (origin or an incoming edge), require support plus non-displacement, and check
   everything under one shared environment (the shared-witness invariant).

This investigation continues meaning 3 and adds a symbolic environment.

### Existing artifacts

| Artifact | What it is | Relevance |
|---|---|---|
| `/repos/routing-search` | Finite CSP over joint factor tables, winner branching, value splitting, incident-factor worklist; Lean-verified via Aeneas | Seed of the prototype. The environment is an enumerated table index, so factors are linear in the number of environments |
| `experiments/forward-simulation-2026-10-10/src/spec.rs` | Guarded-case network model (`Guard`, guarded edge cases), `sync_oracle`, `derivable_oracle`, toy scenarios (`hop_count`, `diamond`, `bgp_env`) | Scenario model and forward oracles |
| `/repos/BGP-state-iterator` (ETH, ICNP'25) | Backtracking search over all BGP stable states with symbolic external routes and k link failures | Closest published comparator; needs `bgpsim`, which is not available offline here |
| Corella goal-directed `Pre*(Bad)` | Decides the cyclic Internet2 LP-220 slice in about 37 s | Prior one-world backward result on Internet2 |
| `/repos/symbolic-bgp/main/benchmarks/internet2_as_path/` | Internet2 native compiler, nested panels A18..A229, BTE and RouteHijack | Internet2 source; A229 BTE classification 41 s, raw CHC A18 292 s |
| `/repos/expresso/main/networks/internet2/` | Expresso Internet2 with 266 ISPs | Symbolic-peer comparator, about 53-61 s symbolic simulation |

### MonoSAT (`papers/SAT-Modulo-Monotonic-Theories.pdf`)

Ideas that transfer:

- Run a concrete algorithm on the under completion (undecided bits off) and the over completion
  (undecided bits on) to bound every theory atom, and propagate when the bounds agree.
- Learn clauses from the algorithm's witnesses (a path, a cut) rather than from the full
  assignment.
- Put the environment bits in the solver's search space instead of enumerating them.
- Recompute bounds incrementally with dynamic algorithms.

Limits for routing:

- Bounds require monotonicity. For isotone routing algebras the selected rank should be
  antitone in enabled links and origins (unproved; argued by induction on synchronous rounds).
  Non-isotone policy must be refused clearly rather than bounded unsoundly.
- Forward simulation computes one (derivable) solution, while the search decides existence over
  all stable states, including self-supported cycles. The two coincide only under conditions to
  be stated, so `Derivable` is an explicit mode.
- Inputs must be Boolean, which fits link-up bits and peer-presence bits.

## Plan

Code lives in `hybrid-search/engine/`, seeded from a copy of the routing-search library and its
brute-force oracle test. `/repos/routing-search` stays untouched as the verified baseline.

Scenario families, each with a symbolic input universe of one kind:

1. External-peer WAN: Internet2, env = peer presence or attributes; export-to-external,
   NoMartians, route leak and hijack.
2. Datacenter eBGP fat trees: env = k link failures; reach, path length, valley-free.
3. iBGP with route reflectors on Topology Zoo graphs: env = external advertisements or link
   failures.
4. Gao-Rexford inter-domain (CAIDA subgraphs or random): no-transit, valley-free, route leak.
5. Adversarial gadgets (DISAGREE, BAD GADGET, GOOD GADGET) embedded in larger networks.

Ramp-up order: our own generator first (small, exact oracle), then an Internet2 translator from
symbolic-bgp's native slices (A18 first), then NV fault-tolerance fat trees.

Phases:

1. **Baseline pilot as is**: translate guarded-case scenarios to the unchanged table engine
   (environment enumerated) and sweep environment bits and network size until it breaks.
2. **Symbolic environment**: environment bits become ordinary {0,1} search variables; factors
   range only over the bits their guards read.
3. **Forward bounds (MonoSAT-style)**: under and over completion forward simulation narrows
   route domains, gated on isotone policy.
4. **Learning**: witness-derived clauses over environment bits.
5. **Later**: direction scheduling, PDR/IC3/CHC comparisons, spot-host campaigns.

Every phase is checked by `cargo test` against the independent enumeration oracle on small
domains, and benchmark answers are cross-checked across engines.

## What a reviewer would still find missing (2026-11-25)

1. External baselines: environment enumeration with forward simulation (Batfish style) and a
   Minesweeper-style SMT encoding of stable states over a symbolic environment, the closest prior
   art with the same "some environment, some stable state" semantics.
2. A complete independent check of UNSAT answers at scale (the synchronous oracle sees one stable
   state per environment; brute force covers only tiny cases). The SMT encoding serves as both.
3. Standard universes: physical link failures with IGP re-resolution, fully symbolic attributes,
   and more than one real network size.
4. Evidence for the mechanism: propagator ablations, the share of answers decided at the root,
   and scaling curves rather than point timings.
5. Measured losing regimes: small universes, many queries per network, large route universes,
   free failure bits without env-first, non-isotone policies.
6. A demonstration that the all-stable-states semantics matters (networks with several stable
   states), and a statement of what cannot be asked (whether some environment has no stable
   state).
7. The planned techniques (learning over environment bits, forward bounds, PDR/IC3 comparison).

Work order: baselines (`fwd`, `fwd-all`, `baselines/smt.py`), ablations and scaling sweeps,
multi-query answering from one root propagation (`bits-all`), standard datasets (fat-tree
properties under failures, Internet2 RouteHijack, embedded gadgets, a design note on physical link
failures), then learning.

## Results log

Each entry records: scenario, input snapshot, engine state, host and load, measurement
boundaries, agreement with the oracle, and ballpark timings (single fresh-process runs, no
warm-up, unless a precision pass is agreed).

### 2026-11-25: Phase 1 baseline (table engine, environment enumerated)

- Input: `pilot/sweep.sh`, generator seed 1; results in `results/phase1-20261125T001103Z/`.
- Engine: `table.rs`, routing-search 690818a unchanged, fed by `Spec::to_table` (environment
  is one enumerated variable; every factor has about 2^B * R^2 rows).
- Host: this container, 8 cores, 11 GB, load about 1 to 2.5. One fresh process per case, 60 s
  timeout, 4 GB address-space cap. Times include construction and search, excluding the oracle.
- Agreement: every answered case matched the synchronous oracle (hop, gr) or brute force (rings);
  `gr-leak` has no oracle because leaked transfers are not strictly increasing.
- 78 cases: 45 answered, 27 timeouts, 6 out of memory.

| Family | Largest answered | Fails at |
|---|---|---|
| ring (DISAGREE, BAD GADGET, n-rings) | n = 7, 2.8 ms | none in range |
| `hop 8` (UNSAT) | B = 10, 20 s | B = 12 timeout |
| `hop 16` (SAT) | B = 8, 1.3 s | B = 10 OOM |
| `hop 32` (SAT) | B = 4, 1.1 s | B = 6 OOM |
| `fat 4` | none | B = 1 timeout |
| `gr 6` | B = 8, 8.1 s | B = 10 |
| `gr 16` | B = 4, 9.2 s | B = 6 |
| `gr 32` | none | B = 1 |
| `gr-leak 16` | B = 6 (SAT), 28 s | B = 8 |
| `gr-leak 32` | B = 1, 0.15 s | B = 2 |

Reading: time grows roughly 4x to 8x per two environment bits at fixed size, as the enumerated
factors predict; branching counts stay small (tens to about 1.7k winner branches), so the
baseline is dominated by factor size, then by the missing root bounds (fat trees time out even
with one bit). This is the baseline for Phase 2; the bit-environment engine with root bounds and
selection decides `gr 64 16` in 6.7 ms.

### 2026-11-25: engine ablation and propagation findings (Phase 2, partial)

- Engine: `engine/` with `table.rs` = routing-search `src/lib.rs` at 690818a (unchanged
  baseline) and `search.rs` (new). Scenarios from `scenario.rs` generators, seed 1.
- Host: this container, 8 cores, 11 GB, load about 2 to 2.5 (the Phase 1 sweep runs
  concurrently). Single fresh-process runs, release build; `total_ms` covers problem
  construction plus search, excluding the oracle.
- Correctness: `cargo test --release` passes (13 tests). The scenario suite checks the table
  engine and both environment encodings against an independent brute-force oracle (all admitted
  environments times all router assignments) on hop-count under failures (budgets 0 to 3), random
  Gao-Rexford no-transit with and without a leak, and DISAGREE / BAD GADGET rings. Every pilot run
  also checks its answer against the synchronous oracle (strictly increasing transfers) or brute
  force where feasible, and validates witnesses.

Ablation on `hop 8 4` (UNSAT, identical search trees, 831 winner branches): table engine 496 ms,
enumerated-env new engine 14 ms, bit-env new engine 2.6 ms.

Propagation changes, in order:

1. **All bound factors at the root.** Every stable state is no worse than every offer, whichever
   candidate wins, so bounds hold before branching. Fat trees with 0 to 4 bits and `hop 64 64`
   (UNSAT, 117 ms) now close with 0 branches. Fat trees with many free failure bits still time out:
   propagation cannot reason about the cardinality budget.
2. **Environment-first splitting** (`-env-first`): `fat 4 32` 1.4 ms, `fat 6 64` 2.6 ms, which
   amounts to enumerating the 33 admitted environments. `gr 32 4` still timed out (about 13k
   winner branches with the environment fixed).
3. **Selection propagator** (constructive disjunction over each router's candidate supports,
   keeping a value only if some candidate can still produce it):

| Case | Engine | Answer | ms | Winner branches |
|---|---|---|---|---|
| `gr 32 2` | bits | UNSAT | 2.9 | 0 |
| `gr 32 8` | bits | UNSAT | 3.0 | 0 |
| `gr 64 16` | bits | UNSAT | 6.7 | 0 |
| `gr-leak 16 4` | bits | UNSAT (no oracle) | 1.4 | 6 |
| `gr-leak 16 4` | bits-env-first | UNSAT (no oracle) | 4.2 | 661 |
| `fat 4 32` | bits | timeout (30 s) | | |
| `fat 8 64` | bits | timeout (30 s) | | |
| `fat 4 32` | bits-env-first | UNSAT | 1.8 | 0 |
| `fat 8 64` | bits-env-first | UNSAT | 4.5 | 0 |
| `hop 64 64` | either | UNSAT | about 110 | 0 |

Observations:

- Gao-Rexford no-transit is decided at the root once selection is propagated: the query is a
  local export property and the bounds plus selection pin the relevant ranks.
- Free failure bits under a budget are the weak case: arc consistency sees no cardinality
  reasoning, so either enumerate bits first or add budget-aware propagation or learning (Phase 3
  and 4 candidates).
- The Gao-Rexford rank encoding `class * (len_max + 1) + len` is strictly increasing but not
  isotone (local preference over path length with a cap), so MonoSAT-style monotone bounds would be
  unsound for it. Phase 3 needs an isotonicity gate.

### 2026-11-25: Phase 2 comparison (four engines, 279 runs)

- Input: `pilot/compare.sh`, seed 1, failure budget 1; full table in
  `results/phase2-20261125T004215Z/summary.md`.
- Engines: `table` (baseline), `enum` (new engine, environment enumerated), `bits` (new engine,
  one variable per bit, root bounds and selection), `bits-env-first` (bits split before winners).
  `table` and `enum` are skipped beyond 12 bits.
- Host and boundaries as for Phase 1; load about 1.2 at start and 3.1 at the end (other probes
  ran alongside).
- Agreement: no engine disagreed with another or with an oracle in any answered case; witnesses
  were validated. `gr-leak` and `gr * 32` have no oracle.

Highlights (ms):

| case | table | enum | bits | bits-env-first |
|---|---|---|---|---|
| `hop 8 12` | T/O | 7533 | 13 | 0.4 |
| `hop 32 8` | OOM | 2195 | 8.1 | 8.3 |
| `hop 32 32` | - | - | 24 | 27 |
| `fat 4 8` | T/O | T/O | T/O | 0.6 |
| `fat 6 64` | - | - | T/O | 3.5 |
| `gr 64 8` | OOM | 2988 | 7.0 | 7.2 |
| `gr 64 32` | - | - | 9.6 | 8.7 |
| `gr-leak 32 8` | KILL | 1878 | 4.9 | 3.9 |
| `gr-leak 64 8` | T/O | 3426 | 6.2 | T/O |
| `gr-leak 64 16` | - | - | T/O | 17 |
| `gr-leak 64 32` | - | - | 20 | 7056 |

Reading:

- The bit encoding removes the exponential factor size: every family except `gr-leak` is
  decided in milliseconds up to 64 routers and 32 to 64 bits.
- No split order dominates on `gr-leak`: each of `bits` and `bits-env-first` has a timeout or a
  multi-second outlier at 64 routers where the other takes milliseconds. This family (SAT and
  UNSAT mixed, non-increasing leaked transfers) is the current frontier, along with free failure
  bits without env-first on fat trees.
- A follow-up probe (failure budgets 1 to 3 on `hop` 16 to 64 and `fat` 4 to 8, three seeds)
  found env-first answering every case in at most about 130 ms with few value branches, while
  `bits` and the lazy order (split the bits a chosen winner reads) timed out on the UNSAT cases at
  budget 2 and above.

### 2026-11-25: Internet2 A18 translation (first real instance, trivial universe)

- Translator: `translate/internet2.py` (symbolic-bgp's native compiler, raw configs from the
  symrib `native-re1-current-20260724-r2` baseline, prefix 115.114.246.16/29, BTE query per
  egress). Output: `specs/i2-a18.spec`, generated in about 14 s.
- Encoding: one presence bit per actor (18 bits); 11 routers and 10 routes, because only the
  TATA actor's baseline candidate exists for this prefix. Per-router BGP decision orders
  concatenate into one global rank order (every route records its arrival session); the
  translator refuses cross-session ties and cross-AS MED comparisons.
- Result: `bits` and `bits-env-first` answer the four CHIC egress queries SAT (BTE violated)
  and the TATA egress UNSAT in under 1 ms (21 winner branches), matching the known answer
  (4 CHIC egresses unsafe). The table engine did not finish within minutes at 18 bits.
- Caveats: the universe is presence-only with baseline inputs, so the instance is easy. The
  translation is not yet cross-validated against symbolic-bgp's concrete simulation.

### 2026-11-25: Internet2 A18 with advertisement variants

- Translator: `translate/internet2.py` now gives each actor one of four advertisements (absent,
  baseline, AS path prepended twice, origin IGP) in 2 bits per actor, so A18 has 36 bits.
  Queries: BlockToExternal per egress, plus provenance per egress and actor (the egress exports a
  route learned from that actor); 95 queries per prefix.
- Translation check: `translate/crosscheck.py` runs symbolic-bgp's `_simulate_compiled` on
  sampled environments and compares every query with a synchronous evaluation of the spec.
  41 environments x 95 queries agree for both prefixes (224 and 160 violations observed).
- Instances: 115.114.246.16/29 (TATA prefix; 11 routers, 30 routes) and 8.8.8.0/24
  (16 routers, 180 routes, 6 accepted actors).
- Sweep: `results/i2v-20261125T012100Z/`, every query with a nonempty bad set (8 and 24), engines
  `bits`, `bits-env-first`, `bits-lazy`, 60 s cap; load about 0.9. 96 runs, all answered.

| prefix | queries | answer | total ms | build ms | branches (winner / value / pruned) |
|---|---|---|---|---|---|
| 115.114.246.16/29 | 8 | all SAT | 1.0 to 1.8 | about 0.6 | 21 / about 35 / about 10 |
| 8.8.8.0/24 | 24 | all SAT | 131 to 241 | about 80 | 46 / 25 to 33 / about 30 |

Reading:

- Every query whose bad set is nonempty is SAT, and the remaining 63 and 71 queries per prefix
  have empty bad sets: the egress's export policy alone excludes them, so the translator decides
  them with no search. The instances therefore exercise only easy SAT search with little
  backtracking. Split order matters little (`bits-lazy` is fastest by up to about 35 %, within
  container scatter for some cases).
- On 8.8.8.0/24 about 40 % of the time is building the factors (180 routes, so rank tables of
  181 entries per edge case); search revisions are 0.7k to 1.8k.
- To get globally decided UNSAT queries, the next instances must couple the environment to the
  query: for example, "the egress exports actor A's route while actor B announces its baseline",
  or a failure budget over iBGP sessions, so that selection elsewhere must rule a violation out.

### 2026-11-25: Internet2 A18 under iBGP session failures

- Translator: `translate/internet2.py ... failures` keeps every actor at its baseline and gives
  each pair of routers joined by an iBGP session one bit (set while up; IGP resolution is
  unchanged, so these are session failures rather than physical link failures). A18 has 45
  bits (full mesh of 10 cores). A no-route query per egress joins the BTE and provenance queries.
  The pilot's `file:` family now takes an optional failure budget.
- Translation check: `translate/crosscheck.py ... failures` removes failed sessions from the
  compiled network's incoming lists and runs `_simulate_compiled`; 62 environments (up to three
  failures) x 100 queries agree for both prefixes.
- Sweep: `results/i2f-20261125T012355Z/`; load about 0.7.
  - No-route queries, budgets 1 to 3, three bit engines (90 runs, all answered). TATA prefix:
    the four CHIC egresses lose their route with one failure (SAT, about 20 winner branches,
    0.5 ms); the NEWY egress cannot (UNSAT at the root, 0.2 ms). 8.8.8.0/24: no egress can
    lose its route (UNSAT at the root, 27 ms of which 21 ms is factor construction).
  - Provenance queries on 8.8.8.0/24, budgets 0 to 3, `bits-lazy`: answers do not depend on the
    budget. Only the actor local to CHIC that CHIC prefers (64.57.20.229) is exported (SAT, about
    30 winner branches, 30 to 40 ms); the rest are UNSAT at the root.
  - Check: a synchronous simulation of every environment with at most two failures finds exactly
    the SAT provenance queries and no no-route violation, consistent with every engine answer.
    (Synchronous simulation finds one stable state per environment, so it can refute an UNSAT
    claim but not prove it.)

Reading: the BTE panel's egresses are all at routers with local actors (CHIC, NEWY), so iBGP
session failures cannot change their selection, and root propagation decides almost every query.
Harder failure instances need egresses at routers that learn the prefix only over iBGP, or
selection that depends on IGP cost under physical link failures.

### 2026-11-25: Internet2 A18 session failures, one egress per core

- Translator: egresses are now the BlockToExternal panel plus the first resolvable egress at
  every other core (13 egresses, 260 queries for 8.8.8.0/24). Cross-check against
  `_simulate_compiled`: 42 environments x 260 queries agree.
- Sweep: `results/i2f-all-20261125T012532Z/`, the 13 no-route queries and 69 nonempty
  provenance queries, budgets 1 to 3, `bits-env-first` and `bits-lazy`; 492 runs, all answered
  (load about 0.8).
- Answers: no egress can lose its route within 3 failures. Provenance now depends on the budget
  at cores without the preferred local actor: for example, atla exporting the salt-learned route
  is UNSAT at budget 1 and SAT at 2, and atla exporting the losa-learned route becomes SAT only
  at 3; similar thresholds at clev, hous, seat, and wash.
- Check: synchronous simulation of every environment with at most 3 failures (about 15k)
  reproduces all 492 answers exactly.
- Cost: every UNSAT answer, including those that hold at budget 1 or 2 and fail at the next
  budget, is decided at the root by propagation (0 branches) in 26 to 30 ms, of which about
  21 ms is factor construction. SAT answers take 29 to 36 winner branches and 0 to 12 value
  branches, 28 to 45 ms. Env-first is slightly faster than lazy on SAT (fewer value branches).

Reading: root propagation (bounds, selection, and the failure-budget counter) is strong enough to
prove budget-dependent UNSAT results on this instance without search, so the Internet2 export
questions remain in the favorable regime. Hard instances for this engine so far are the
synthetic `gr-leak` family and fat trees without env-first; the next Internet2 step that could
change this is physical link failures (IGP cost changes reorder routes).

Note: `specs/i2-a18f-8_8_8_0_24.spec` was regenerated with the wider egress set, so the query
indices in `results/i2f-20261125T012355Z/` refer to its earlier 100-query version (BTE panel
egresses only); `translate/internet2.py ... 8.8.8.0/24 failures` with `EGRESSES` alone
reproduces it.

### 2026-11-25: bound propagator replaces extensional bound relations

- Change: a candidate's bound (the selection is at most its offer) was an explicit relation with
  one row per (environment case, source rank, selection <= offer), O(r^2) rows per case. It is
  now `Prop::Bound` in `engine/src/search.rs`, revised to the same generalized arc consistency
  directly from the support rows `(env.., src, offer)`: a row is supported when its prefix is
  consistent and the offer is at least the selection's minimum, and the selection keeps values up
  to the largest supported offer. `Candidate.bound` is gone; the support factor is the only
  per-candidate relation.
- Check: winner, value, and revision counts are identical before and after on every case
  compared (for example RouteHijack A32 as-is: 46 / 65 / 914), as expected for the same
  consistency level; `cargo test --release` passes, including a new check that the query-free
  root domains contain every brute-force stable state (the soundness `bits-all` relies on).
- Effect (single fresh-process runs, load about 2.5 on 8 cores with a sweep running):

| instance | routes | before (total / build ms) | after (total / build ms) |
|---|---|---|---|
| RouteHijack A32 hardened, one query | 310 | 599 / 427 | about 4 / 2 |
| RouteHijack A32 as-is, `bits-all` (20 queries) | 310 | 2486 | 32 to 41 |
| A18 session failures, `bits-all` (260 queries), k = 1 to 8 | 180 | 167 to 221 | 13 to 22 |

Reading: on the larger Internet2 route universes the factor construction, not the search, was
the losing regime; it is linear in r per case now. Results below and the reruns of
`results/baselines-*` use the new engine; `results/baselines-20261125T024852Z/` used the old one.

### 2026-11-25: SMT baseline encoding (Int versus bit vectors)

- `baselines/smt.py` first used Int ranks in Z3's default solver. On `fat4-sp` at budget 2
  (40 queries) that took 8 to 16 s depending on load; bit-vector ranks in the default solver
  took 9.9 s, and bit-vector ranks with `SolverFor("QF_BV")` (bit-blasting to SAT) took 0.31 s,
  all with identical answers. The baseline now uses QF_BV; on Internet2 specs it is 4x to 10x
  faster than the Int version. Earlier Int timings (including `results/baselines-20261125T024852Z/`)
  understate SMT.
- The encoding is ours, in the spirit of Minesweeper (one rank per router, stability as "at most
  every offer and equal to one"); Minesweeper itself encodes per-attribute records and was not
  run.

### 2026-11-25: Internet2 RouteHijack (symbolic-bgp's workload), as-is and hardened

- Translator: `translate/internet2.py <actors> <out> 8.8.8.0/24 variants <as-is|hardened>` adds
  symbolic-bgp's RouteHijack local origin at chic-re1 (IGP origin, no MED, local preference 100
  or 1100), built as symbolic-bgp's `_next_route` builds a local candidate. Queries per core:
  `none` (no route) and `foreign` (selects a route not from the local origin), the presence and
  provenance conjuncts of `_post_conjuncts`. Specs: `specs/i2-rh-a{11,18,32}-*.spec`.
- Translation check: `translate/crosscheck.py ... variants <arm>` (local input added to the
  simulated inputs) agrees on 32 environments x 20 queries for A11, A32, and A64, both arms.
- Universe difference: symbolic-bgp's prefix and actor attributes are fully symbolic; ours is one
  fixed prefix and the four advertisement variants per actor. Our SAT answers are therefore
  genuine counterexamples, and our UNSAT answers hold only within the variant universe.
  A64 needs 128 bits and exceeds the 64-bit environment.
- Results (one run each, load about 2.8 on 8 cores with two sweeps running):

| panel | arm | `bits-all` ms (searched) | `smt-all` ms | answer | symbolic-bgp |
|---|---|---|---|---|---|
| A11 | as-is | 1.0 (0) | 37 | 0/20 SAT | unsafe (SAT) |
| A11 | hardened | 0.9 (0) | 42 | 0/20 SAT | safe, 20/20 UNSAT |
| A18 | as-is | 1.1 (0) | 44 | 0/20 SAT | not recorded |
| A18 | hardened | 1.3 (0) | 34 | 0/20 SAT | not recorded |
| A32 | as-is | 32 (10) | 63 | 10/20 SAT (every `foreign`) | not recorded |
| A32 | hardened | 2.6 (0) | 58 | 0/20 SAT | not recorded |

  `fwd-all` on A11 (4^11 environments) takes 1.7 s; A18 and A32 have 2^36 and 2^64
  environments and were not run.
- Agreement: `bits-all` and `smt-all` agree on all 120 answers. symbolic-bgp's A64 as-is
  counterexample controls are "exact global key tie" and "policy-raised local preference"; the
  A32 SAT answers here are the second mechanism (an actor whose import policy raises local
  preference above 100). A11 as-is is SAT in symbolic-bgp but UNSAT here: its counterexample
  needs attribute values (a tie with the empty local AS path) outside the variant universe.
- Ablation on one A32 hardened query (`bits-env-first`): without root bounds or without the selection propagator
  the search did not finish in 60 s; with both it is about 4 ms.

### 2026-11-25: DISAGREE, where forward simulation misses a violation

- `specs/disagree.spec`: the two-node ring gadget with both imports up (budget 0), which has two
  stable states, [0, 1] and [1, 0]. Queries `pref:0` and `pref:1` ask whether node 0 (node 1)
  selects its preferred route.
- `fwd-all` (asynchronous simulation in router order from the origins) reaches one stable state
  and answers `10`; `bits-all` and `smt-all` answer `11`. A Batfish-style simulation therefore
  certifies `pref:1` as unreachable although a stable state violates it; the all-stable-states
  semantics is what closes that gap. (The ring family's own query in `pilot` is SAT for `fwd`
  too, because some other environment disables an import.)
- Limitation: neither engine can ask whether some environment has no stable state (BAD GADGET
  with every import on is UNSAT for every query rather than reported as divergent); `fwd`
  observes divergence only per simulated environment and schedule.

### Design note: physical link failures with IGP re-resolution (not implemented)

Under physical link failures, a router's IGP cost to each BGP next hop depends on the
environment, and the cost is a BGP tie-breaker, so the per-router decision order varies with the
environment and the current single global rank order cannot express it. Proposed encoding:

- An IGP layer inside the same spec: one variable per (router, next-hop router) pair holding its
  shortest-path cost class, defined by a hop-count (or weighted) subproblem over the link bits.
  That subproblem is increasing and does not depend on BGP, so root propagation solves most of it.
- BGP ranks become (route, cost class) pairs in decision-key order, so a router's rank order is
  again one fixed order. A session's transfer then reads the receiver's IGP variable for the
  route's next hop: its cases are guarded by that variable as well as by environment cubes. The
  engine needs no change (supports are factors over arbitrary variables); `Spec` edges would gain
  guards over router variables.
- Size: route ranks grow by the number of distinct cost classes per next hop; Internet2's core
  topology has few enough physical links for the 64-bit environment.

Decide between this and enumerating IGP cost vectors per failure class before implementing.

### 2026-11-25: external baselines on synthetic families and Internet2 session failures

- Snapshot: engine with the bound propagator, `pilot` release build; `baselines/smt.py` with
  QF_BV. Script `pilot/baselines.sh`, output `results/baselines-20261125T030902Z/`. One fresh
  process per run, 60 s timeout, 4 GB address-space cap; load 1.3 at start and 2.3 at end on 8
  cores (the fat-tree sweep ran concurrently), so differences under about 2x are unadjudicated.
  Times are whole-process `total_ms` as each tool prints it; SMT includes Python encoding, and
  its process startup (about 100 ms of Z3 import) is outside `total_ms`.
- Engines: `bits` (winner branching, free order), `bits-env-first`, `fwd` (enumerate admitted
  environments, synchronous simulation, stop at the first violation), `smt` (one Z3 query).
  `fwd-all`, `bits-all`, and `smt-all` answer all 260 queries of the A18 session-failure spec.
- Agreement: every finished run agrees on every answer (single-query SAT bits, and the
  260-bit answer strings at every budget).

Single query, one case each (ms; T = timeout at 60 s):

| case | `bits` | `bits-env-first` | `fwd` | `smt` |
|---|---|---|---|---|
| hop 32, k = 1 to 6 (all SAT) | 2.1 to 2.6 | 2.5 to 3.2 | 0.0 to 5.3 | 205 to 603 |
| fat 6, k = 1, 2 (UNSAT) | T | 1.6, 3.9 | 0.1, 4.1 | 129, 113 |
| fat 8, k = 1, 2, 3 (UNSAT) | T | 2.5, 2.2, 2.5 | 0.3, 9.1, 184 | 224, 256, 262 |
| fat 6 / 8, k = 3 to 5 (SAT) | 1.7 to 4.9 | 2.3 to 5.5 | 0.2 to 45 | 152 to 328 |
| gr 64, 8 to 32 policy bits (UNSAT) | 0.7 to 0.9 | 0.7 to 1.1 | 0.9, 243, T, T | 168 to 191 |
| gr-leak 64, 8 bits (UNSAT) | 1.1 | T | 74 | 196 |
| gr-leak 64, 16 bits (SAT) | T | 5.5 | 172 | 262 |
| gr-leak 64, 24 bits (SAT) | 7.7 | T | 207 | 295 |
| gr-leak 64, 32 bits (SAT) | 7.3 | 5282 | 226 | 273 |

All 260 A18 session-failure queries at once (ms):

| k | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 |
|---|---|---|---|---|---|---|---|---|
| `fwd-all` | 0.0 | 0.7 | 10.6 | 113 | 964 | 6488 | 37673 (431 MB) | out of memory at 2 GB |
| `bits-all` | 11.7 | 13.7 | 16.1 | 18.2 | 18.7 | 19.2 | 20.2 | 20.4 |
| `smt-all` | 49 | 38 | 37 | 47 | 39 | 36 | 35 | 65 |

Readings:

- Forward enumeration wins whenever the admitted environments number in the thousands: hop at
  every budget, fat trees at k <= 2, A18 at k <= 3, and gr-leak at 8 bits. Its cost is the
  environment count; the crossover with `bits-all` on A18 is k = 3 to 4. `fwd-all` memory grows
  with the environment count because `Query::envs` materializes them.
- On policy universes (gr) the environment count is 2^16 and up, and forward enumeration times
  out at 24 bits while the search decides at the root in under 1 ms.
- SMT (QF_BV) never times out and is flat in k, but costs 35 to 600 ms per run, 2x to 3x
  `bits-all` on A18 and 50x to 200x a single-query `bits` run on synthetic cases. On fat trees at
  large budgets, `smt-all` grows steeply (next entry).
- The search's weak spot is the split order, not propagation: free order times out on every
  UNSAT fat tree (it branches on winners before the failure bits that decide them), and on
  gr-leak neither order dominates (env-first times out at 8 and 24 bits, free order at 16).
  This is the target of learning over environment bits (plan step 5).

### 2026-11-25: fat-tree fault tolerance, all queries at once

- Snapshot: frozen `pilot` and `gen` builds with the bound propagator (before backjumping);
  `baselines/smt.py` with QF_BV. Script `pilot/ft.sh`, output `results/ft-20261125T030850Z/`.
  One fresh process per run, 300 s cap; load 1.2 at start and 1.9 at end on 8 cores, with the
  synthetic baseline sweep running for part of it.
- Specs (`engine/examples/gen.rs`): fat-tree k = 4, 6, 8 (20, 45, 80 routers); the destination
  is edge switch 0; failure bits on the 64 links nearest it (all 32 links for k = 4); rank =
  hop count up to 7 plus a down tag. `sp` is shortest-path; `vf` drops tagged routes arriving
  from below, so every path is valley-free (Timepiece's ValleyFreedom policy). Queries per router: `reach` (no route) and `len` (a path longer than
  the failure-free shortest one), 2 per router. Budget k is the maximum number of failed links.
- Agreement: `bits-all`, `fwd-all`, and `smt-all` agree on every answer string they produced.
- Results (ms; T = no answer within 300 s; `-` = not run):

| spec | engine | k=1 | k=2 | k=3 | k=4 | k=5 | k=6 |
|---|---|---|---|---|---|---|---|
| fat4 sp | `bits-all` | 27 | 26 | 28 | 28 | 28 | 27 |
| | `fwd-all` | 0.0 | 0.4 | 4.7 | 35 | 213 | 1037 |
| | `smt-all` | 122 | 358 | 1481 | 3887 | - | - |
| fat4 vf | `bits-all` | 11 | 6.9 | 7.3 | 7.5 | 7.8 | 8.2 |
| | `fwd-all` | 0.0 | 0.4 | 4.6 | 35 | 198 | 931 |
| | `smt-all` | 96 | 95 | 105 | 109 | - | - |
| fat6 sp | `bits-all` | 219 | 340 | 386 | 860 | 1332 | 1002 |
| | `fwd-all` | 0.2 | 4.5 | 96 | 1485 | 18721 | 186282 (653 MB) |
| | `smt-all` | 765 | 1066 | 3019 | 26353 | - | - |
| fat6 vf | `bits-all` | 72 | 116 | 58 | 58 | 60 | 61 |
| | `fwd-all` | 0.1 | 4.5 | 106 | 1507 | 18507 | 186204 |
| | `smt-all` | 499 | 473 | 385 | 399 | - | - |
| fat8 sp | `bits-all` | 634 | 893 | 1625 | 1933 | 5310 | 18389 |
| | `fwd-all` | 0.3 | 11 | 234 | 3568 | 44369 | T |
| | `smt-all` | 2723 | 4966 | 6026 | 24747 | - | - |
| fat8 vf | `bits-all` | 340 | 340 | 483 | 229 | 228 | 235 |
| | `fwd-all` | 0.4 | 11 | 229 | 3595 | 45526 | T |
| | `smt-all` | 1523 | 1411 | 1242 | 1009 | - | - |

Readings:

- Forward enumeration wins by 100x to 2000x at k <= 2 and still wins at k = 3; the crossover
  with `bits-all` is k = 3 to 4 on every size, where the admitted environments reach about
  10^5 to 10^6. Beyond it forward enumeration grows by about 10x per failure.
- `bits-all` cost grows with fat-tree size much more than with k (except fat8 sp at k >= 5,
  where more queries leave the root undecided and are searched). On valley-free specs it is flat
  or falling in k: more failures make more queries SAT at the root bound and fewer need search.
- SMT is 3x to 30x slower than `bits-all` on shortest-path specs and grows steeply in k;
  valley-free specs are easier for it as well. At k <= 3 it never beats forward enumeration.
- Not compared: Timepiece and NV FaultTolerance publish fat12 to fat20 with per-node
  invariants and modular checking. Our 64-bit environment limits failures to 64 links, so these
  sizes are not comparable yet.

### 2026-11-25: conflict-directed backjumping (plan step 5, first part)

- Change (`engine/src/search.rs`): every variable carries the set of decisions its removed
  values depend on. A revision that removes values adds the decisions of the factor (the winner
  branch that added it) and of every variable in its scope. A wipeout fails with the wiped
  variable's set. A branching node whose child fails without its own decision fails at once
  with the child's set; otherwise it fails with the union of its children's sets minus its own
  decision (plus, for a value split, what removed the values it does not cover). Both branchings
  are exhaustive (some candidate supplies every stable selection; a split covers the remaining
  values), so a failure independent of the branching decision fails every sibling as well. No
  nogoods are stored yet.
- Check: `cargo test --release` passes (brute-force agreement suites and root soundness);
  `bits-all` answer strings are identical to the previous engine on RouteHijack A32 as-is, A18
  failures at k = 8, and fat6 sp at k = 4.
- Single query, previous engine versus backjumping (ms, one run each, load 1.9 to 2.0 on 8
  cores; T = 20 s timeout; winner branches in parentheses):

| case | order | before | after |
|---|---|---|---|
| gr-leak 64, 8 bits | env-first | T | 124 (4652) |
| gr-leak 64, 16 bits | free | T | 27 (328) |
| gr-leak 64, 16 bits | lazy | T | 30 (328) |
| gr-leak 64, 24 bits | env-first | T | 86 (2533) |
| gr-leak 64, 32 bits | env-first | 5006 (419186) | 21 (417) |
| fat 6 k=1, fat 8 k=2 (UNSAT) | free, lazy | T | T |
| cases with unchanged search work | all | 0.8 to 7.0 | 0.8 to 16.7 |

- `bits-all` overhead where the search does not change: A32 as-is 36 to 42 ms, A18 k = 8 21 to
  31 ms, fat6 sp k = 4 870 to 1077 ms.

Readings:

- Every gr-leak timeout is gone in every split order: thrashing on non-isotone policies came
  from retrying winners of routers unrelated to the conflict. The cost is the per-node copy of
  the decision sets, about 1.2x to 2.5x on runs where nothing is skipped.
- Free and lazy orders still time out on UNSAT fat trees. There every conflict passes through
  the failure-budget counter, whose scope holds every failure bit, so the conflict set holds
  every decision and nothing is skipped. Fixing that needs finer explanations than whole
  variables (for example, a counter conflict explained only by the bits actually cleared, as in
  lazy clause generation), and then stored nogoods so the explanation is reused across branches.

### 2026-11-25: lifted engine over BDD guards (symbolic plan step 1)

- Design (`engine/src/bdd.rs`, `engine/src/sym.rs`): each router's domain entry for rank `x`
  becomes a guard, a BDD over the environment bits and the router's own attribute bits, giving
  the environments (with the attributes of the router's route) in which the router may still
  select `x`. Restricted to one environment, a state and every propagator (selection, both
  bound directions, winner support) are the explicit engine's, so one search decides all
  environments together and returns the set of environments with a violating stable state.
  The failure budget is one BDD over the environment conjoined at the root, so the counter chain
  and the 64-bit limit are gone. Attribute bits (for communities, next step) are matched and
  written by edge cases and are irrelevant at `top`.
- The answer of `sym-all` is a hybrid of three parts. Converged symbolic synchronous rounds
  without ties reach a stable state, so their hits are answers (an under-approximation). The
  query-free root propagation contains every stable state, so environments outside its hits are
  not (an over-approximation). The search decides only the environments between the two, and
  none on an increasing spec without attribute bits, where rounds reach the one stable state.
  `sym-fwd-all` is the rounds alone (exact on increasing specs; one schedule otherwise) and
  `sym-search-all` is root propagation plus search without rounds.
- BDD kernel: a small dependency-free store (hash-consed nodes, one memo for and, or, xor,
  exists, restrict), no garbage collection or reordering; variable order is given by the spec.
- Spec format: `sym::Spec::parse` reads the explicit format unchanged and a symbolic format
  (`sym bits B attrs K top T`, literal guards, `inject`, `fail`, `order`). `gen` writes it when
  more than 64 links can fail; `baselines/smt.py` reads both.
- Checks: `cargo test --release --test sym` checks the kernel against truth tables (exists,
  restrict, density, witness, at-most-k-false), and the lifted engine's full environment set,
  first-leaf mode, hybrid answer with and without rounds, and root soundness against brute force
  over every environment and every state, on hop, Gao-Rexford (with and without leaks), ring
  gadgets, and 119 random specs with attribute bits, writes, and random variable orders. With
  `SYM_DUMP`, the random specs went to `smt.py`, which agreed on all 119.
- Results: `results/sym-ft-20261125T051749Z/` (script `pilot/sym-sweep.sh`, frozen binary,
  one run each, load 0.9 to 1.9 on 8 cores). Agreement: all 96 stored answer strings
  (fat-tree specs at k = 1 to 6, A18 session failures at k = 1 to 8) match; on all-links fat
  trees, `sym-all`, `sym-fwd-all`, and `smt-all` (k <= 2, k <= 8) agree on every string.

Stored 64-bit specs, all queries (ms; previous engines from the 2026-11-25 fat-tree and baseline
entries):

| spec | k | `fwd-all` | `bits-all` | `smt-all` | `sym-fwd-all` | `sym-all` |
|---|---|---|---|---|---|---|
| fat6 sp | 4 | 1485 | 860 | 26353 | 61 | 112 |
| fat6 sp | 6 | 186282 | 1002 | - | 266 | 458 |
| fat8 sp | 4 | 3568 | 1933 | 24747 | 49 | 90 |
| fat8 sp | 6 | T (300 s) | 18389 | - | 257 | 418 |
| fat8 vf | 6 | T | 235 | - | 74 | 142 |
| A18 failures | 4 | 113 | 18 | 47 | 3.9 | 15 |
| A18 failures | 8 | out of memory | 20 | 65 | 8.0 | 27 |

All-links fat trees (every link failable; ms / peak RSS / BDD nodes created):

| spec | links | k=1 `sym-all` | k=3 `sym-all` | k=3 `sym-fwd-all` | `smt-all` k=1, 2 |
|---|---|---|---|---|---|
| fat6 sp | 108 | 18 / 6 MB | 195 / 33 MB | 108 | 716, 1841 |
| fat8 sp | 256 | 103 / 20 MB | 344 / 67 MB | 149 | 2569, 8189 |
| fat10 sp | 500 | 355 / 77 MB | 1503 / 258 MB / 1.7M | 730 | - |
| fat12 sp | 864 | 1329 / 257 MB | 6505 / 521 MB / 4.9M | 3734 | - |
| fat12 vf | 864 | 1287 / 255 MB | 5087 / 523 MB / 4.7M | 2492 | - |

Readings:

- On increasing specs the symbolic rounds are the whole answer: `sym-fwd-all` is 2x to 70x
  faster than `bits-all` and far beyond enumeration, and `sym-all` adds only the root
  propagation (about 2x). Fat12 with all 864 links failable and up to 3 failures is answered,
  all 360 queries, in 2.5 to 6.5 s; this is the size range Timepiece and NV FaultTolerance
  publish (protocol differences: their properties are per-node invariants checked modularly,
  ours are exact reachability and path-length violations over all stable states).
- Pure lifted search without rounds is the losing variant: on the stored fat trees it took up
  to 69 s and 28M nodes (fat6 sp k = 6; `results/sym-ft-20261125T051749Z/pure-search.txt`,
  an earlier binary), and `sym-search-all` is 9x to 18x slower than the hybrid on A18. Most
  queries are SAT, and the search pays per query to find what one forward run finds for all.
- Memory is the BDD store without garbage collection; it is the limit at fat12 k = 3 (521 MB).
- Not yet shown: where the search part of the hybrid earns its cost. Increasing specs never
  reach it. Gao-Rexford with leaks (non-increasing, single query): `sym` 15 to 353 ms against
  1 to 124 ms for the explicit engine with backjumping (depending on split order), and `sym-set` (every violating
  environment) times out at 16 bits and more, because enumerating all leaves revisits every
  winner combination.

### 2026-11-25: Internet2 with symbolic input communities (symbolic plan step 2)

- Translator `translate/communities.py <actors> <out> <prefix> <bte|hijack-as-is|hijack-hardened>`.
  Environment: per actor an availability bit and one input bit per community atom of
  symbolic-bgp's compiled domain (26 to 34 atoms); the actor advertises its baseline AS path,
  origin, MED, and next hop with exactly the atoms whose bits are set. Under `bte` the
  BlockToExternal input assumption leaves 11537:888 out of every input. Route communities are the
  spec's attribute bits; the other attributes are concrete ranks as before. A229 has 7786
  environment bits.
- Transfers: policies read communities only through `_apply_policy`, and a policy reads at most
  12 atoms here (iBGP sessions read none). For each edge the translator runs symbolic-bgp's own
  concrete transfer on every sender route under every assignment of the atoms read, records each
  atom as kept, set, or cleared (per sender route), and merges equal outcomes into disjoint
  cubes. Each external egress is a router whose one candidate is the export to it, so queries
  read exported advertisements. This needed one engine change: writes are per case and sender
  rank (`t;a3=1`), since a policy may write differently per route; the tests and `smt.py` were
  updated and re-checked (119 random specs, 563 per-rank writes).
- Cross-check (`communities.py ... --check N`): synchronous rounds of the spec against
  symbolic-bgp's `_simulate_compiled` in random environments (90% of actors present, each input
  atom present with probability 0.3), every query compared. 100 environments per spec agree on
  A11 as-is and hardened, A18, A64, and A229, with violations exercised (A64: 128 `bte`, A229:
  32 `bte`, A11 as-is: 750 `foreign`).
- A translation bug found by the A64 witness and fixed: exported advertisements were ranked by
  value alone, so equal advertisements at different egresses shared one egress's rank and three
  of the four CHIC egress queries had empty bad sets (answering UNSAT for real violations). The
  witness replayed in symbolic-bgp exported BTE at all four; after the fix the engines agree and
  every spec above was regenerated and re-checked.
- Results: `results/comm-20261125T053730Z/` (`pilot/comm.sh`, frozen binary, one run each, load
  2.1 to 2.4 on 8 cores). Every engine agrees on every answer string.

| spec | bits | routes | `sym-fwd-all` | `sym-all` | `smt-all` | answer |
|---|---|---|---|---|---|---|
| A11 RouteHijack as-is, 8.8.8.0/24 | 297 | 230 | 40 ms | 147 ms | 850 ms | 10/10 `foreign` SAT |
| A11 RouteHijack hardened | 297 | 230 | 31 ms | 68 ms | 824 ms | all 20 UNSAT |
| A18 BTE, 8.8.8.0/24 | 576 | 292 | 529 ms | 1767 ms | 1295 ms | all 13 `bte` UNSAT |
| A64 BTE, 115.114.246.16/29 | 2112 | 144 | 72 ms | 104 ms | 617 ms | 4/13 `bte` SAT |
| A229 BTE, 115.114.246.16/29 | 7786 | 185 | 231 ms | 377 ms | 1194 ms | 4/13 `bte` SAT |

The `sym-sets-all` report (`sets.txt`) answers the correlated questions per violated query:

| spec, query | violating environments | availability scenarios where some input violates | where every input violates | witness |
|---|---|---|---|---|
| A11 as-is, `foreign` at every core | 76% | 96.9% | 0 | only SALT (AS 22284) present, sending 11537:160 |
| A64, `bte` at the 4 CHIC collectors | 21% | 50% | 6.3% | only NEWY/TATA (AS 4755) present, no communities |
| A229, `bte` at the 4 CHIC collectors | 13% | 50% | 3.1% | only NEWY/TATA present, no communities |

Readings:

- Against symbolic-bgp: RouteHijack A11 as-is is now SAT, as symbolic-bgp reports, where the
  4-variant universe gave UNSAT; the witness is its "policy-raised local preference" mechanism
  (SALT's import maps 11537:160 to local preference 160 > 100; replayed in symbolic-bgp, the
  cores select SALT's route with it and the local route without it). Hardened is UNSAT on all 20
  queries, as in symbolic-bgp. BlockToExternal on A229 with 115.114.246.16/29 gives exactly the 4
  CHIC collector egresses symbolic-bgp's replay finds, here proven over all 2^7786
  environments of our universe (every availability scenario and input community set), and safe
  at the other 9 egresses of our panel (symbolic-bgp checks 226 egresses over all prefixes; we
  check 13 for one prefix). The "50%" says the violation exists exactly when the producer actor
  is present.
- Universe differences that remain: one prefix; each actor's AS path, origin, MED, and next hop
  are its baseline values, where symbolic-bgp leaves them symbolic; 13 egresses, not 226.
- Cost: under a second for every panel, A229 included; SMT is 3x to 12x slower except on A18
  (8.8.8.0/24, 292 routes), where the hybrid's root propagation costs 1.8 s and SMT 1.3 s.
  Forward rounds alone are faster than SMT everywhere. The search part of the hybrid never ran:
  every query was decided by rounds or root.
