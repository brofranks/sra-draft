"""Step 4 families in the sym format: ring gadgets (each router has a direct route of rank 1
and prefers its successor's, rank 0), m of them disjoint or chained, optionally beside one
unrelated BAD GADGET (ring of 3). Every import edge has its own failure bit.

Usage: fam.py <ring|apart|chain> <size> <odd 0|1> <out>
  ring n: one ring of n routers. apart m / chain m: m DISAGREE gadgets (rings of 2);
  chain adds gadget i router 0 -> gadget i+1 router 0, which offers rank 0 for the
  sender's direct route.
"""
import sys

kind, size, odd, out = sys.argv[1], int(sys.argv[2]), sys.argv[3] == "1", sys.argv[4]
rings = [size] if kind == "ring" else [2] * size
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
gs = range(size) if kind != "ring" else [0]
for g in gs:
    v = first[g]
    lines.append(f"query best:{v} {v} 0")
lines.append(f"query joint {first[0]} 0 & {first[gs[-1]]} 1")
lines.append("query stuck no")
open(out, "w").write("\n".join(lines) + "\n")
