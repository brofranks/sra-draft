"""Step 4 families in the sym format: ring gadgets (each router has a direct route of rank 1
and prefers its successor's, rank 0), m of them disjoint or chained, optionally beside one
unrelated BAD GADGET (ring of 3). Every import edge has its own failure bit.

Usage: fam.py <ring|apart|chain|clique|grid|diamond> <size> <odd 0|1> <out> [joint-miss]
  ring n: one ring of n routers. apart m / chain m: m DISAGREE gadgets (rings of 2);
  chain adds gadget i router 0 -> gadget i+1 router 0, which offers rank 0 for the
  sender's direct route.
  clique m / grid n: bidirectional imports between the first routers of adjacent
  gadgets, in a complete graph of m gadgets or an n-by-n square grid.
  diamond n: n serial two-arm diamonds with fixed-length routes and no odd gadget.
  joint-miss adds a known-unsatisfiable joint some query for the exact solver.
"""
import itertools
import sys


def diamond(size, miss):
    """One rank per layer and one origin, with a failure bit per edge."""
    end = 3 * size
    top = 2 * size + 1
    lines = [f"sym bits {4 * size} attrs 0 top {top}",
             "origin " + " ".join(["0"] + [str(top)] * end)]
    for g in range(size):
        for j, (src, dst) in enumerate(((0, 1), (0, 2), (1, 3), (2, 3))):
            rank = 2 * g + (src != 0)
            lines += [f"edge {3 * g + src} {3 * g + dst} 1",
                      f"case e{4 * g + j} : {rank}>{rank + 1}"]
    lines += [f"query joint {end} {2 * size} & 1 1",
              f"query disconnected {end} {top}", "query stuck no"]
    if miss:
        lines.append(f"query joint_miss {end} {2 * size} & 0 {top}")
    return lines


kind, size, odd, out = sys.argv[1], int(sys.argv[2]), sys.argv[3] == "1", sys.argv[4]
miss = sys.argv[5:] == ["joint-miss"]
assert size > 0 and (not sys.argv[5:] or miss)
if kind == "diamond":
    assert not odd, "diamond has no odd gadget"
    open(out, "w").write("\n".join(diamond(size, miss)) + "\n")
    sys.exit()

m = size * size if kind == "grid" else size
rings = [size] if kind == "ring" else [2] * m
if odd:
    rings.append(3)
edges, first, n = [], [], 0
for r in rings:
    first.append(n)
    for i in range(r):
        edges.append((n + (i + 1) % r, n + i, "1>0"))
    n += r
if kind == "chain":
    for g in range(size - 1):
        edges.append((first[g], first[g + 1], "1>0"))
if kind in ("clique", "grid"):
    for a, b in itertools.combinations(range(m), 2):
        if kind == "grid":
            ar, ac = divmod(a, size)
            br, bc = divmod(b, size)
            if abs(ar - br) + abs(ac - bc) != 1:
                continue
        edges.extend([(first[a], first[b], "1>0"), (first[b], first[a], "1>0")])
lines = [f"sym bits {len(edges)} attrs 0 top 2", "origin " + " ".join(["1"] * n)]
if kind == "chain":
    # Each link sits in the variable order between the ring bits of the gadgets it joins.
    seq = [b for g, r in enumerate(rings) for b in [*range(first[g], first[g] + r)] + ([n + g] if g < size - 1 else [])]
    order = [0] * len(seq)
    for lvl, b in enumerate(seq):
        order[b] = lvl
    lines.append("order " + " ".join(map(str, order)))
for b, (s, d, t) in enumerate(edges):
    lines += [f"edge {s} {d} 1", f"case e{b} : {t}"]
gs = range(m) if kind != "ring" else [0]
for g in gs:
    v = first[g]
    lines.append(f"query best:{v} {v} 0")
lines.append(f"query joint {first[0]} 0 & {first[gs[-1]]} 1")
lines.append("query stuck no")
if miss:
    # Rank 0 at the first router's ring neighbor needs another router's rank 1.
    # The first ring edge prevents its two endpoints from both taking rank 0.
    other = "1 0" if rings[0] > 1 else "0 1"
    lines.append(f"query joint_miss 0 0 & {other}")
open(out, "w").write("\n".join(lines) + "\n")
