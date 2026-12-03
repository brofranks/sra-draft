"""Minesweeper-style SMT baseline: some admitted environment has a stable state violating the query.

Reads the spec text of `hybrid_search::scenario::Spec::parse` / `Spec::text`. Environment bits are
Booleans and each router's selected rank is a bit vector in 0..=top, solved by Z3's QF_BV
(bit-blasting) solver, which was over 20x faster than integer ranks on the fat-tree specs. Stability says the selection is
the minimum of the router's origin and every incoming offer, where an offer is the rank table of the
edge case whose guard holds (top when none does). A failure budget bounds the clear bits.

The symbolic format of `hybrid_search::sym::Spec::parse` adds attribute bits: each router's route
carries a bit vector of `attrs` bits, edge cases are guarded by literals over environment bits, named
predicates (`pred` lines), and the sender's attribute bits and write attribute bits per sender rank (`t;a3=1`), origin routes bind attribute bits to
environment bits (`inject`), and queries may constrain the selected route's attribute bits. A
selection must equal one best offer in rank and, below top, in attributes.

A query is a disjunction (`|`) of conjunctions (`&`) of atoms, each `[!]v r.. [: a..]`: router `v`
selects one of the ranks with the attribute literals, or with `!` does not. It asks whether some
admitted environment has a stable state satisfying it, or with `no` after the name, some admitted
environment has no stable state satisfying it. A `no` query enumerates the admitted environments with
a second solver and checks each under assumptions, so it suits small specs and budgets; `no` with
an empty formula asks for an environment without a stable state.

Usage: smt.py <spec> [query|all] [budget] [--forall]
`query` indexes the spec's named `query` lines (default 0); `all` answers every named query in one
incremental solver with push/pop. A spec with `rel`/`row` lines (written by `pilot` with `DUMP`)
carries its own single query and budget.

With --forall, a no query binds all state variables in one quantified check. A
satisfying environment is printed in bit-index order. The concrete checker tries
every rank and attribute assignment when there are at most 4096 such states.

Each check stops after `TIMEOUT_MS`; an answer the solver leaves unknown prints as `?` and
counts in `unknown=`. Every satisfying model is checked by `stable` and `admitted`, written
from the spec text with first-match edge cases, before it counts.
"""

from itertools import product
import sys
import time

import z3

if __package__:
    from .concrete import admitted, holds, parse, stable
else:
    from concrete import admitted, holds, parse, stable

TIMEOUT_MS = 300_000


def encode(spec, budget):
    """The solver with the stable-state constraints, the bit, rank, and attribute variables."""
    top, n, k = spec["top"], len(spec["origin"]), spec["attrs"]
    w = top.bit_length()
    bit = [z3.Bool(f"b{i}") for i in range(spec["bits"])]
    sel = [z3.BitVec(f"r{v}", w) for v in range(n)]
    att = [z3.BitVec(f"c{v}", max(k, 1)) for v in range(n)]
    s = z3.SolverFor("QF_BV")
    s.set("timeout", TIMEOUT_MS)
    for v in range(n):
        s.add(z3.ULE(sel[v], top))

    def has(vec, j):
        return z3.Extract(j, j, vec) == 1

    preds = [z3.Or([z3.And([bit[i] if b else z3.Not(bit[i]) for i, b in t]) for t in p])
             for p in spec["preds"]]

    # Offers as (rank, attributes) pairs: the origin, then each edge's case table.
    offers = [[] for _ in range(n)]
    for v in range(n):
        a = z3.BitVecVal(0, max(k, 1))
        for j, e in spec["inject"].get(v, []):
            a = a | z3.If(bit[e], z3.BitVecVal(1 << j, max(k, 1)), z3.BitVecVal(0, max(k, 1)))
        offers[v].append((z3.BitVecVal(spec["origin"][v], w), a))
    for src, dst, cases in spec["edges"]:
        rank, attrs = z3.BitVecVal(top, w), att[src]
        for terms, table, write in reversed(cases):
            val = z3.BitVecVal(top, w)
            for r, t in enumerate(table):
                if t != top:
                    val = z3.If(sel[src] == r, z3.BitVecVal(t, w), val)
            guard = z3.Or([z3.And([bit[i] if b else z3.Not(bit[i]) for i, b in env]
                                  + [has(att[src], j) if b else z3.Not(has(att[src], j)) for j, b in attr]
                                  + [preds[k] if b else z3.Not(preds[k]) for k, b in pred]
                                  + [chosen(spec, sel, att, *spec["sels"][k]) == b for k, b in sels])
                           for env, attr, pred, sels in terms])
            out = att[src]
            for r, ws in enumerate(write):
                if ws:
                    new = att[src]
                    for j, b in ws:
                        m = 1 << j
                        new = new | m if b else new & ~z3.BitVecVal(m, max(k, 1))
                    out = z3.If(sel[src] == r, new, out)
            rank, attrs = z3.If(guard, val, rank), z3.If(guard, out, attrs)
        offers[dst].append((rank, attrs))
    for v in range(n):
        s.add([z3.ULE(sel[v], r) for r, _ in offers[v]])
        s.add(z3.Or([z3.And(sel[v] == r, z3.Or(sel[v] == top, att[v] == a)) for r, a in offers[v]]))
    adm = []
    if spec["assume"]:
        adm.append(z3.Or([z3.And([bit[i] if b else z3.Not(bit[i]) for i, b in t]) for t in spec["assume"]]))
    if budget is not None and spec["fail"]:
        adm.append(z3.AtMost(*[z3.Not(bit[i]) for i in spec["fail"]], budget))
    return s, bit, sel, att, adm


def chosen(spec, sel, att, v, bad, lits):
    """The atom `selects` over the rank and attribute variables."""
    return z3.And(z3.Or([sel[v] == r for r in bad]),
                  z3.Or([sel[v] == spec["top"]] + [z3.And([(z3.Extract(j, j, att[v]) == 1) == b for j, b in lits])]))


def formula(spec, sel, att, terms):
    """The query formula `terms` over the rank and attribute variables."""
    return z3.Or([z3.And([chosen(spec, sel, att, *a) if b else z3.Not(chosen(spec, sel, att, *a)) for a, b in t]) for t in terms])


def check_absence(spec, env, terms):
    """Checks every concrete state at this environment when the state space fits."""
    n, width = len(spec["origin"]), spec["attrs"]
    if width * n > 12:
        return "skipped"
    choices = (spec["top"] + 1) << width
    count = 1
    for _ in range(n):
        count *= choices
        if count > 4096:
            return "skipped"
    mask = (1 << width) - 1
    for state in product(range(choices), repeat=n):
        rank, attr = [x >> width for x in state], [x & mask for x in state]
        assert not (holds(spec, rank, attr, terms) and stable(spec, env, rank, attr)), "counterexample has a satisfying stable state"
    return "checked"


def main():
    args = sys.argv[1:]
    forall = args[-1:] == ["--forall"]
    if forall:
        args.pop()
    path = args[0]
    which = args[1] if len(args) > 1 else "0"
    spec = parse(open(path).read())
    budget = int(args[2]) if len(args) > 2 else spec["budget"]
    start = time.perf_counter()
    s, bit, sel, att, adm = encode(spec, budget)
    stability = z3.And(*s.assertions()) if forall else None
    s.add(adm)
    built = time.perf_counter() - start

    def certify(m, what, terms):
        env = [z3.is_true(m.eval(b, True)) for b in bit]
        rank = [m.eval(x, True).as_long() for x in sel]
        attr = [m.eval(x, True).as_long() for x in att]
        assert stable(spec, env, rank, attr) and admitted(spec, env, budget), f"{what}: the model is no admitted stable state"
        assert terms is None or holds(spec, rank, attr, terms), f"{what}: the model fails the query"

    if spec["rels"]:
        goals = [("rel", False, None, z3.And([z3.Or([z3.And([sel[v] == r for v, r in zip(vs, row)])
                                                    for row in rows]) for vs, rows in spec["rels"]]))]
    else:
        named = spec["queries"] if which == "all" else [spec["queries"][int(which)]]
        goals = [(name, no, terms, formula(spec, sel, att, terms)) for name, no, terms in named]
    answers, envs = [], 0
    for name, no, terms, goal in goals:
        if no and forall:
            solver = z3.Solver()
            solver.set("timeout", TIMEOUT_MS)
            solver.add(adm)
            absent = z3.Not(z3.And(stability, goal))
            solver.add(z3.ForAll(sel + att, absent) if sel else absent)
            r = solver.check()
            if r == z3.sat:
                model = solver.model()
                env = [z3.is_true(model.eval(b, model_completion=True)) for b in bit]
                assert admitted(spec, env, budget), "counterexample environment is not admitted"
                checked = check_absence(spec, env, terms)
                print(f"query={name} witness_env={''.join(str(int(b)) for b in env)} state_check={checked}")
            answers.append("1" if r == z3.sat else "0" if r == z3.unsat else "?")
            continue
        s.push()
        s.add(goal)
        if not no:
            r = s.check()
            if r == z3.sat:
                certify(s.model(), f"query {name}", terms)
            answers.append("1" if r == z3.sat else "0" if r == z3.unsat else "?")
        else:
            # The first admitted environment where no stable state satisfies the formula answers
            # yes.
            pick = z3.Solver()
            pick.add(adm)
            found = "0"
            while found != "1" and (left := pick.check()) == z3.sat:
                m = pick.model()
                lits = [b if z3.is_true(m.eval(b, True)) else z3.Not(b) for b in bit]
                envs += 1
                r = s.check(lits)
                if r == z3.sat:
                    certify(s.model(), f"query {name} at environment {envs}", terms)
                found = "1" if r == z3.unsat else "?" if r == z3.unknown else found
                pick.add(z3.Not(z3.And(lits)))
            answers.append("?" if found == "0" and left == z3.unknown else found)
        s.pop()
    total = time.perf_counter() - start
    engine = "smt-forall" if forall else "smt"
    if len(goals) == 1:
        sat = {"1": "true", "0": "false", "?": "unknown"}[answers[0]]
        print(f"file={path} query={goals[0][0]} engine={engine} sat={sat} envs={envs} "
              f"build_ms={built * 1e3:.1f} total_ms={total * 1e3:.1f}")
    else:
        print(f"file={path} engine={engine}-all queries={len(goals)} sat={answers.count('1')} "
              f"unknown={answers.count('?')} envs={envs} total_ms={total * 1e3:.1f} answers={''.join(answers)}")


if __name__ == "__main__":
    main()
