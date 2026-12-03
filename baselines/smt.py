"""Minesweeper-style SMT baseline: some admitted environment has a stable state violating the query.

Reads the spec text of `hybrid_search::scenario::Spec::parse` / `Spec::text`. Environment bits are
Booleans and each router's selected rank is a bit vector in 0..=top, solved by Z3's QF_BV
(bit-blasting) solver, which was over 20x faster than integer ranks on the fat-tree specs. Stability says the selection is
the minimum of the router's origin and every incoming offer, where an offer is the rank table of the
edge case whose guard holds (top when none does). A failure budget bounds the clear bits.

The symbolic format of `hybrid_search::sym::Spec::parse` adds attribute bits: each router's route
carries a bit vector of `attrs` bits, edge cases are guarded by literals over environment bits and
the sender's attribute bits and write attribute bits per sender rank (`t;a3=1`), origin routes bind attribute bits to
environment bits (`inject`), and queries may constrain the selected route's attribute bits. A
selection must equal one best offer in rank and, below top, in attributes.

Usage: smt.py <spec> [query|all] [budget]
`query` indexes the spec's named `query` lines (default 0); `all` answers every named query in one
incremental solver with push/pop. A spec with `rel`/`row` lines (written by `pilot` with `DUMP`)
carries its own single query and budget.
"""

import sys
import time

import z3


def lit(w):
    """A literal `e3`, `!a1`, ... as (kind, index, value)."""
    neg = w.startswith("!")
    w = w.lstrip("!")
    return w[0], int(w[1:]), not neg


def parse(text):
    spec = {"edges": [], "queries": [], "rels": [], "budget": None, "attrs": 0, "inject": {},
            "fail": None}
    sym = text.startswith("sym")
    for line in text.splitlines():
        w = line.split()
        nums = [int(x) for x in w[1:] if x.lstrip("-").isdigit()]
        match w[0]:
            case "sym":
                spec["bits"], spec["attrs"], spec["top"] = int(w[2]), int(w[4]), int(w[6])
            case "bits":
                spec["bits"], spec["top"] = int(w[1]), int(w[3])
            case "origin":
                spec["origin"] = nums
            case "inject":
                spec["inject"][nums[0]] = list(zip(nums[1::2], nums[2::2]))
            case "fail":
                spec["fail"] = nums
            case "order":
                pass
            case "edge":
                spec["edges"].append((nums[0], nums[1], []))
            case "case" if sym:
                c = w.index(":")
                env, attr = [], []
                for x in w[1:c]:
                    k, i, v = lit(x)
                    (env if k == "e" else attr).append((i, v))
                entries = [x.split(";") for x in w[c + 1:]]
                write = [[(int(a[1:]), v == "1") for a, v in (y.split("=") for y in e[1:])]
                         for e in entries]
                spec["edges"][-1][2].append((env, attr, [int(e[0]) for e in entries], write))
            case "case":
                mask, bits = nums[0], nums[1]
                env = [(i, bool(bits >> i & 1)) for i in range(64) if mask >> i & 1]
                spec["edges"][-1][2].append((env, [], nums[2:], [[] for _ in nums[2:]]))
            case "query":
                c = w.index(":") if ":" in w else len(w)
                attr = [lit(x)[1:] for x in w[c + 1:]]
                spec["queries"].append((w[1], int(w[2]), [int(x) for x in w[3:c]], attr))
            case "budget":
                spec["budget"] = nums[0]
            case "rel":
                spec["rels"].append((nums, []))
            case "row":
                spec["rels"][-1][1].append(nums)
            case k:
                raise ValueError(f"unknown spec line {k}")
    if spec["fail"] is None:
        spec["fail"] = list(range(spec["bits"]))
    return spec


def encode(spec, budget):
    """The solver with the stable-state constraints, the bit, rank, and attribute variables."""
    top, n, k = spec["top"], len(spec["origin"]), spec["attrs"]
    w = top.bit_length()
    bit = [z3.Bool(f"b{i}") for i in range(spec["bits"])]
    sel = [z3.BitVec(f"r{v}", w) for v in range(n)]
    att = [z3.BitVec(f"c{v}", max(k, 1)) for v in range(n)]
    s = z3.SolverFor("QF_BV")
    for v in range(n):
        s.add(z3.ULE(sel[v], top))

    def has(vec, j):
        return z3.Extract(j, j, vec) == 1

    # Offers as (rank, attributes) pairs: the origin, then each edge's case table.
    offers = [[] for _ in range(n)]
    for v in range(n):
        a = z3.BitVecVal(0, max(k, 1))
        for j, e in spec["inject"].get(v, []):
            a = a | z3.If(bit[e], z3.BitVecVal(1 << j, max(k, 1)), z3.BitVecVal(0, max(k, 1)))
        offers[v].append((z3.BitVecVal(spec["origin"][v], w), a))
    for src, dst, cases in spec["edges"]:
        rank, attrs = z3.BitVecVal(top, w), att[src]
        for env, attr, table, write in reversed(cases):
            val = z3.BitVecVal(top, w)
            for r, t in enumerate(table):
                if t != top:
                    val = z3.If(sel[src] == r, z3.BitVecVal(t, w), val)
            guard = z3.And([bit[i] if b else z3.Not(bit[i]) for i, b in env]
                           + [has(att[src], j) if b else z3.Not(has(att[src], j)) for j, b in attr])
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
    if budget is not None and spec["fail"]:
        s.add(z3.AtMost(*[z3.Not(bit[i]) for i in spec["fail"]], budget))
    return s, bit, sel, att


def main():
    path = sys.argv[1]
    which = sys.argv[2] if len(sys.argv) > 2 else "0"
    spec = parse(open(path).read())
    budget = int(sys.argv[3]) if len(sys.argv) > 3 else spec["budget"]
    start = time.perf_counter()
    s, bit, sel, att = encode(spec, budget)
    built = time.perf_counter() - start
    if spec["rels"]:
        goals = [("rel", z3.And([z3.Or([z3.And([sel[v] == r for v, r in zip(vs, row)])
                                         for row in rows]) for vs, rows in spec["rels"]]))]
    else:
        named = spec["queries"] if which == "all" else [spec["queries"][int(which)]]
        top = spec["top"]
        goals = [(name, z3.And(z3.Or([sel[v] == r for r in bad]),
                               z3.Or([sel[v] == top] + [z3.And([(z3.Extract(j, j, att[v]) == 1) == b
                                                                 for j, b in attr])])))
                 for name, v, bad, attr in named]
    answers = []
    for name, goal in goals:
        s.push()
        s.add(goal)
        answers.append(s.check() == z3.sat)
        s.pop()
    total = time.perf_counter() - start
    if len(goals) == 1:
        print(f"file={path} query={goals[0][0]} engine=smt sat={str(answers[0]).lower()} "
              f"build_ms={built * 1e3:.1f} total_ms={total * 1e3:.1f}")
    else:
        bits = "".join("1" if a else "0" for a in answers)
        print(f"file={path} engine=smt-all queries={len(goals)} sat={sum(answers)} "
              f"total_ms={total * 1e3:.1f} answers={bits}")


if __name__ == "__main__":
    main()
