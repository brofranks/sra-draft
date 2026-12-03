"""Flat SMT projection for a single support-family query, using complete model blocking.

Usage: project_smt.py SPEC none|1. The support family has natural environment
order, all bits are failable and there is no additional admission predicate.
"""

from pathlib import Path
import sys

import z3

from concrete import admitted, holds, parse, stable
from projection import Diagram
from smt import encode, formula


def main():
    spec = parse(Path(sys.argv[1]).read_text())
    budget = {"none": None, "1": 1}[sys.argv[2]]
    bits = spec["bits"]
    order = list(range(bits))
    assert not spec["attrs"] and not spec["assume"] and spec["fail"] == order and spec.get("order", order) == order
    (name, no, terms), = spec["queries"]
    solver, bit, sel, att, domain = encode(spec, budget)
    solver.add(domain)
    solver.add(formula(spec, sel, att, terms))
    masks = []
    while (status := solver.check()) == z3.sat:
        model = solver.model()
        env = [z3.is_true(model.eval(b, model_completion=True)) for b in bit]
        rank = [model.eval(r, model_completion=True).as_long() for r in sel]
        attr = [0] * len(sel)
        assert admitted(spec, env, budget) and stable(spec, env, rank, attr) and holds(spec, rank, attr, terms), \
            "projection witness fails the concrete check"
        masks.append(sum(1 << i for i, up in enumerate(env) if up))
        solver.add(z3.Or([z3.Not(b) if up else b for b, up in zip(bit, env)]))
        if len(masks) == 1:
            print("projection_model", flush=True)
    if status != z3.unsat:
        print("sat=unknown", flush=True)
        return

    dag = Diagram(bits)
    hit = dag.points(masks)
    count = len(masks)
    if no:
        hit = dag.within(dag.budget(budget), hit, True)
        count = ((1 << bits) if budget is None else bits + 1) - count
    if hasattr(sys, "set_int_max_str_digits"):
        sys.set_int_max_str_digits(0)
    print(f"projection=0 query={name} count={count} hash={dag.digest(hit)}")


if __name__ == "__main__":
    main()
