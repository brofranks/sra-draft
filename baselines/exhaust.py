"""Exhaustive environment projection for named routing queries.

Usage: python3 exhaust.py SPEC [none|BUDGET]. The limit is 64 environment bits
and 262144 environment/state pairs before applying assume. Exit 3 reports this
limit. Every admitted environment is crossed with every rank and attribute
assignment, even after finding a witness. Only the text parser and the concrete
model checker are shared with the SMT baseline. No solver is used.
"""

from itertools import combinations, product
from math import comb
from pathlib import Path
import sys

if __package__:
    from .concrete import admitted, holds, parse, stable
else:
    from concrete import admitted, holds, parse, stable


LIMIT = 1 << 18


def fingerprint(masks, order):
    """Serializes the reduced decision tree of a set of logical masks."""
    words = [len(order)]
    ids = {}

    def visit(values, depth):
        if not values:
            return 0
        if len(values) == 1 << (len(order) - depth):
            return 1
        bit = order[depth]
        low, high = [], []
        for mask in values:
            (high if mask & (1 << bit) else low).append(mask)
        lo, hi = visit(low, depth + 1), visit(high, depth + 1)
        if lo == hi:
            return lo
        node = (bit, lo, hi)
        if node not in ids:
            ids[node] = len(ids) + 2
            words.extend(node)
        return ids[node]

    root = visit(masks, 0)
    words.append(root)
    digest = 0x6c62272e07bb014262b821756295c58d
    for word in words:
        for byte in word.to_bytes(4, "little"):
            digest = ((digest ^ byte) * 0x1000000000000000000013b) % (1 << 128)
    return f"{digest:032x}"


def environments(bits, failures, k):
    """All masks with at most k failed links, including all nonfailure bits."""
    free = sorted(set(range(bits)) - set(failures))
    live = sum(1 << i for i in failures)
    for n in range(k + 1):
        for down in combinations(failures, n):
            up = live - sum(1 << i for i in down)
            for values in product((0, 1), repeat=len(free)):
                yield up | sum(v << i for i, v in zip(free, values))


def main():
    text = Path(sys.argv[1]).read_text()
    spec = parse(text)
    if spec["rels"] or spec["budget"] is not None:
        raise ValueError("exhaust requires named queries and a command-line budget")
    budget = None if sys.argv[2:] in ([], ["none"]) else int(sys.argv[2])
    bits, width, top = (spec[key] for key in ("bits", "attrs", "top"))
    fails = sorted(set(spec["fail"]))
    k = len(fails) if budget is None else min(budget, len(fails))
    routers = len(spec["origin"])
    too_large = bits > 64 or (routers and width > 18)
    if not too_large:
        pairs = (1 << (bits - len(fails))) * sum(comb(len(fails), i) for i in range(k + 1))
        choices = (top + 1) << width
        for _ in range(routers):
            pairs *= choices
            if pairs > LIMIT:
                break
        too_large = pairs > LIMIT
    if too_large:
        print("oracle_limit: at most 64 environment bits and 262144 environment/state pairs", file=sys.stderr)
        return 3

    # Named legacy specs lift only finite sender ranks to symbolic transfers.
    if text.startswith("bits"):
        for _, _, cases in spec["edges"]:
            for _, table, writes in cases:
                table[top:] = [top]
                writes[top:] = [[]]
    answers = [[] for _ in spec["queries"]]
    for mask in environments(bits, fails, k):
        env = [bool(mask & (1 << i)) for i in range(bits)]
        if not admitted(spec, env, budget):
            continue
        found = [False] * len(answers)
        for state in product(range(choices), repeat=routers):
            ranks = [x >> width for x in state]
            attrs = [x & ((1 << width) - 1) for x in state]
            if stable(spec, env, ranks, attrs):
                for i, (_, _, terms) in enumerate(spec["queries"]):
                    found[i] |= holds(spec, ranks, attrs, terms)
        for i, (_, no, _) in enumerate(spec["queries"]):
            if found[i] != no:
                answers[i].append(mask)

    levels = spec.get("order", range(bits))
    order = sorted(range(bits), key=levels.__getitem__)
    for i, ((name, _, _), masks) in enumerate(zip(spec["queries"], answers)):
        print(f"projection={i} query={name} count={len(masks)} hash={fingerprint(masks, order)}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
