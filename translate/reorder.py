"""Rewrites a symbolic spec's variable order to actor-major, for ordering experiments.

The order `communities.py` writes is availability bits, then per community atom its attribute bit
and every actor's input bit for it, then prefix bits. Actor-major instead places, per actor (the
`fail` bits, in order), its availability bit followed by its input bits (read from the `inject`
lines), then the attribute bits, then every remaining environment bit (prefix bits).

Usage: reorder.py <in> <out>
"""

import sys


def main():
    lines = open(sys.argv[1]).read().split("\n")
    head = lines[0].split()
    bits, attrs = int(head[2]), int(head[4])
    fail, inject = [], {}
    for l in lines:
        w = l.split()
        if w and w[0] == "fail":
            fail = [int(x) for x in w[1:]]
        elif w and w[0] == "inject":
            xs = [int(x) for x in w[1:]]
            inject[xs[0]] = xs[2::2]
    sources = sorted(inject)
    # Source nodes follow the cores in actor order, as `communities.py` numbers them.
    seq = []
    for a, avail in enumerate(fail):
        seq.append(("e", avail))
        if a < len(sources):
            seq.extend(("e", e) for e in inject[sources[a]])
    seq.extend(("a", j) for j in range(attrs))
    placed = {e for k, e in seq if k == "e"}
    seq.extend(("e", i) for i in range(bits) if i not in placed)
    level = {key: n for n, key in enumerate(seq)}
    order = [level["e", i] for i in range(bits)] + [level["a", j] for j in range(attrs)]
    for i, l in enumerate(lines):
        if l.startswith("order "):
            lines[i] = "order " + " ".join(map(str, order))
    open(sys.argv[2], "w").write("\n".join(lines))


if __name__ == "__main__":
    main()
