"""Independent layer DP for the support family.

Usage: support.py L K independent|shared SPLICE none|1 decision|projection [QUERY ...].
A signal entering a layer can continue through any enabled offer. Once lost,
it cannot reappear: at the splice only the rank supplied by upstream can
continue. The two-router truth table retains both choices on the same state.
"""

import sys

from projection import Diagram


def outcomes(k, shared, splice, middle, query):
    width = k + shared
    bits = width + 2 * splice
    good = []
    for mask in range(1 << bits):
        links = mask & ((1 << width) - 1)
        up = bool(links & (links >> 1)) if shared else bool(links)
        if not splice:
            good.append(up and not (middle and query == "joint_miss"))
            continue
        forward, back = mask & (1 << width), mask & (2 << width)
        # A has an upstream offer of rank 1 exactly when up. B originates 1.
        # Each can offer 0 for its neighbor's direct selection.
        stable = [(a, b) for a in (0, 1, 2) for b in (0, 1)
                  if a == min(1 if up else 2, 0 if back and b == 1 else 2)
                  and b == (0 if forward and a == 1 else 1)]
        good.append(any(a == 1 and (query != "joint" or b == 0)
                        and (query != "joint_miss" or a == 0) for a, b in stable))
    return bits, good


def signature(layers, k, shared, splice, query, budget, project):
    ordinary = outcomes(k, shared, False, False, query)
    middle = outcomes(k, shared, splice, True, query)
    bits = (layers - 1) * ordinary[0] + middle[0]
    no = query == "absent"

    # An accepting path needs a pass at each layer. A rejecting path needs a
    # miss at any one. These minima decide even very wide rows without hashing.
    def cost(block, passing):
        width, cells = block
        return min((width - m.bit_count() for m, hit in enumerate(cells) if hit == passing),
                   default=float("inf"))

    required = (min(cost(ordinary, False), cost(middle, False)) if no else
                (layers - 1) * cost(ordinary, True) + cost(middle, True))
    decision = int(required < float("inf") and (budget is None or required <= budget))
    if not project:
        return f"decision={decision}"

    if not decision:
        return f"decision=0 count=0 hash={Diagram(bits).digest(0)}"

    # Count paths by the number of failed bits. Budget one admits all-up and
    # exactly one failure. All other layers must pass at all-up in that term.
    n = layers - 1
    w, a = ordinary
    v, b = middle
    if budget is None:
        count = sum(a) ** n * sum(b)
        total = 1 << bits
    else:
        one_a = sum(a[-1 - (1 << j)] for j in range(w))
        one_b = sum(b[-1 - (1 << j)] for j in range(v))
        count = a[-1] ** n * (b[-1] + one_b) + n * a[-1] ** (n - 1) * one_a * b[-1]
        total = 1 + bits
    if no:
        count = total - count

    dag = Diagram(bits)
    suffix, end = 1, bits
    for layer in range(layers, 0, -1):
        width, table = middle if layer == layers // 2 else ordinary
        start = end - width
        cells = [suffix if passed else 0 for passed in table]
        for bit in reversed(range(start, end)):
            half = len(cells) // 2
            cells = [dag.node(bit, lo, hi) for lo, hi in zip(cells[:half], cells[half:])]
        suffix, end = cells[0], start
    root = dag.within(dag.budget(budget), suffix, no)
    assert (count != 0) == bool(decision) == (root != 0)
    return f"decision={decision} count={count} hash={dag.digest(root)}"


def main():
    layers, k, overlap, splice, budget, mode, *queries = sys.argv[1:]
    assert int(layers) >= 2 and int(k) in (2, 3, 4) and overlap in ("independent", "shared")
    assert splice in ("0", "1") and budget in ("none", "1") and mode in ("decision", "projection")
    if hasattr(sys, "set_int_max_str_digits"):
        sys.set_int_max_str_digits(0)
    names = ("sink", "absent", "joint", "joint_miss")
    for query in queries or names:
        assert query in names
        result = signature(int(layers), int(k), overlap == "shared", splice == "1", query,
                           None if budget == "none" else 1, mode == "projection")
        print(f"query={query} {result}", flush=True)


if __name__ == "__main__":
    main()
