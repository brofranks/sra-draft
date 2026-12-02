"""Answers the queries of a `pilot/fam.py` family of DISAGREE gadgets by dynamic programming
along the gadgets, independent of both engines and of the spec file.

Usage: `python3 chain.py <apart|chain> <size> <odd 0|1> <budget|none>`. A router holds rank 0
when a live import offers its sender's direct route, and rank 1, its direct route, otherwise.
Per gadget and per rank of the previous gadget's first router, every choice of the gadget's
failures is tried, and the fewest failures reaching each rank of its first router carry to the
next gadget. BAD GADGET has a stable state exactly when one of its three imports is down, so
beside it every `some` query takes one more failure and `stuck` holds with none. Prints `ms=`
and `answers=` in the family's query order.
"""

import sys
import time

kind, m, odd, budget = sys.argv[1], int(sys.argv[2]), int(sys.argv[3]), sys.argv[4]
start = time.time()


def gadget(into):
    """The rank of the first router and the failures of each stable state of a gadget whose
    first router is offered rank 0 by its link exactly when `into`."""
    out = []
    for da in (0, 1):
        for db in (0, 1):
            states = [(ra, rb) for ra in (0, 1) for rb in (0, 1)
                      if (ra == 0) == (into or (not da and rb == 1)) and (rb == 0) == (not db and ra == 1)]
            assert states, "a gadget without a stable state"
            out += [(ra, da + db) for ra, rb in states]
    return out


def cheapest(want):
    """The fewest failures of a stable state where each gadget in `want` has its first router
    at the rank it maps to."""
    best = {None: 0}
    for g in range(m):
        links = [(True, 0), (False, 1)] if kind == "chain" and g > 0 else [(False, 0)]
        nxt = {}
        for prev, c in best.items():
            for up, down in links:
                for ra, f in gadget(up and prev == 1):
                    if want.get(g, ra) == ra:
                        nxt[ra] = min(nxt.get(ra, float("inf")), c + f + down)
        best = nxt
    return min(best.values(), default=float("inf")) + odd


costs = [cheapest({g: 0}) for g in range(m)] + [cheapest({0: 0, m - 1: 1}), 0 if odd else float("inf")]
k = sys.maxsize if budget == "none" else int(budget)
ms = (time.time() - start) * 1e3
print("ms=%.0f answers=%s" % (ms, "".join("1" if c <= k else "0" for c in costs)))
