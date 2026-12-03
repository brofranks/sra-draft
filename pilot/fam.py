"""Step 4 families in the sym format: ring gadgets (each router has a direct route of rank 1
and prefers its successor's, rank 0), m of them disjoint or chained, optionally beside one
unrelated BAD GADGET (ring of 3). Every import edge has its own failure bit.

Usage: fam.py <family> <size> <odd 0|1> <out> [joint-miss|legacy]
  fam.py support L SPLICE OUT K independent|shared: L layers of K parallel
  imports. SPLICE=1 inserts a two-router DISAGREE choice at the middle.
  ring n: one ring of n routers. apart m / chain m: m DISAGREE gadgets (rings of 2);
  chain adds gadget i router 0 -> gadget i+1 router 0, which offers rank 0 for the
  sender's direct route.
  clique m / grid n: bidirectional imports between the first routers of adjacent
  gadgets, in a complete graph of m gadgets or an n-by-n square grid.
  mixed n: a clique of five gadgets with n acyclic routers feeding the
  last gadget. Size zero gives the original clique.
  diamond n: n serial two-arm diamonds with fixed-length routes and no odd gadget.
  attrs n / attrs-constant n: one DISAGREE gadget with n attribute bits, with
  symbolic or constant origins and the same rewrites. Use n >= 2.
  exclusive n / exclusive-shared n: a selector enables one of n DISAGREE
  gadgets. Shared gadgets overlap along a path of n+1 routers.
  exclusive-shared n 0 OUT joint-miss J enables J consecutive pairs. Valid
  selectors start a sliding window, clamped at the last complete window.
  joint-miss adds a known-unsatisfiable joint some query for the exact solver.
  legacy emits numeric cubes and dense rank tables for an unbudgeted run on
  at most 64 environment bits. The only query is the first atom of joint.
"""
import itertools
import sys


def support(layers, k, overlap, splice):
    """The sink imports the source's route through one live offer at every layer."""
    if layers < 2 or k not in (2, 3, 4) or overlap not in ("independent", "shared"):
        raise ValueError("support needs L >= 2, K in 2..4 and independent or shared guards")
    mid = layers // 2
    partner = layers + 1
    top = 2 if splice else 1
    width = k + (overlap == "shared")
    bits = layers * width + 2 * splice
    origins = [0] + [top] * layers + ([1] if splice else [])
    yield f"sym bits {bits} attrs 0 top {top}"
    yield "origin " + " ".join(map(str, origins))
    bit = 0
    for v in range(1, layers + 1):
        src = int(splice and v == mid + 1)
        dst = int(splice and v == mid)
        for j in range(k):
            guard = f"e{bit + j}"
            if overlap == "shared":
                guard += f" e{bit + j + 1}"
            yield f"edge {v - 1} {v} 1"
            yield f"case {guard} : {src}>{dst}"
        bit += width
        if splice and v == mid:
            # The incoming signal supplies A's direct rank 1. Only that rank
            # continues down the chain. B always has its own direct route.
            yield f"edge {v} {partner} 1"
            yield f"case e{bit} : 1>0"
            yield f"edge {partner} {v} 1"
            yield f"case e{bit + 1} : 1>0"
            bit += 2
    yield f"query sink {layers} 0"
    yield f"query absent no {layers} 0"
    yield f"query joint {layers} 0 & {partner if splice else mid} 0"
    yield f"query joint_miss {layers} 0 & {mid} {0 if splice else top}"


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


def attributes(width, constant, miss):
    """Rewrites one bit and passes the remaining attributes through either import."""
    a, b = width, width + 1
    # Interleave the injected bits with their attributes. The cut copies keep the engine's order.
    order = [*range(0, 2 * width, 2), 2 * width, 2 * width + 1, *range(1, 2 * width, 2)]
    lines = [f"sym bits {width + 2} attrs {width} top 2", "origin 1 1",
             f"fail {a} {b}", "order " + " ".join(map(str, order))]
    if not constant:
        inject = " ".join(f"{i} {i}" for i in range(width))
        lines += [f"inject 0 {inject}", f"inject 1 {inject}"]
    last = width - 1
    lines += ["edge 1 0 1", f"case e{a} : 1>0;a0=1",
              "edge 0 1 1", f"case e{b} : 1>0;a0=0",
              f"query joint 0 0 : a0 !a{last} & 1 1 : !a{last}", "query stuck no"]
    if miss:
        lines.append(f"query joint_miss 0 0 : a0 !a{last} & 1 1 : a{last}")
    return lines


def exclusive(size, shared, miss, window=1):
    """Enables a window of neighboring gadgets, with two shared failure bits."""
    assert 1 <= window <= size
    bits = (size - 1).bit_length()
    n = size + 1 if shared else 2 * size
    lines = [f"sym bits {bits + 2} attrs 0 top 2", "origin " + " ".join(["1"] * n),
             f"fail {bits} {bits + 1}"]
    codes = [[] for _ in range(size)]
    for selector in range(size):
        start = min(selector, size - window)
        code = " ".join(f"{'' if selector >> j & 1 else '!'}e{j}" for j in range(bits))
        for i in range(start, start + window):
            codes[i].append(code)
    for i, active in enumerate(codes):
        a = i if shared else 2 * i
        b = a + 1
        for src, dst, link in ((b, a, bits), (a, b, bits + 1)):
            guard = " | ".join(f"e{link} {code}" for code in active)
            lines += [f"edge {src} {dst} 1", f"case {guard} : 1>0"]
    lines += ["query joint 0 0 & 1 1", "query stuck no"]
    if miss:
        lines.append("query joint_miss 0 0 & 1 0")
    return lines


def legacy(lines):
    """The generated attribute-free cases in the legacy pilot's unbudgeted format."""
    header = lines[0].split()
    bits, attrs, top = map(int, header[2::2])
    if bits > 64 or attrs:
        raise ValueError("legacy needs at most 64 environment bits and no attributes")
    yield f"bits {bits} top {top}"
    for line in lines[1:]:
        w = line.split()
        if w[0] in ("origin", "edge"):
            yield line
        elif w[0] == "case":
            colon = w.index(":")
            mask = value = 0
            for lit in w[1:colon]:
                bit = 1 << int(lit.lstrip("!")[1:])
                mask |= bit
                if lit[0] != "!":
                    value |= bit
            table = [str(top)] * (top + 1)
            for entry in w[colon + 1:]:
                src, dst = entry.split(">")
                table[int(src)] = dst
            yield f"case {mask} {value} " + " ".join(table)
        elif w[:2] == ["query", "joint"]:
            yield f"query best:{w[2]} {w[2]} {w[3]}"
        # Variable order and the choice of failable bits have no effect on an unbudgeted answer.


def emit(lines):
    if sys.argv[5:] == ["legacy"]:
        lines = legacy(lines)
    with open(out, "w") as f:
        f.writelines(line + "\n" for line in lines)


kind, size, odd, out = sys.argv[1], int(sys.argv[2]), sys.argv[3] == "1", sys.argv[4]
if kind == "support":
    if sys.argv[3] not in ("0", "1") or len(sys.argv) != 7:
        raise ValueError("usage: fam.py support L SPLICE OUT K independent|shared")
    emit(support(size, int(sys.argv[5]), sys.argv[6], odd))
    sys.exit()
if kind == "exclusive-shared" and sys.argv[5:6] == ["joint-miss"] and len(sys.argv) == 7:
    assert not odd
    emit(exclusive(size, True, True, int(sys.argv[6])))
    sys.exit()
miss = sys.argv[5:] == ["joint-miss"]
assert (size > 0 or kind == "mixed" and size == 0) and sys.argv[5:] in ([], ["joint-miss"], ["legacy"])
if kind in ("diamond", "attrs", "attrs-constant", "exclusive", "exclusive-shared"):
    assert not odd, f"{kind} has no odd gadget"
    if kind == "diamond":
        lines = diamond(size, miss)
    elif kind.startswith("attrs"):
        assert size >= 2
        lines = attributes(size, kind == "attrs-constant", miss)
    else:
        lines = exclusive(size, kind == "exclusive-shared", miss)
    emit(lines)
    sys.exit()

m = size * size if kind == "grid" else size
if kind == "mixed":
    assert not odd
    m = 5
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
if kind in ("clique", "mixed", "grid"):
    pairs = (itertools.combinations(range(m), 2) if kind != "grid" else
             ((a, b) for a in range(m) for b in (a + 1, a + size)
              if (b == a + 1 and b // size == a // size) or (b == a + size and b < m)))
    for a, b in pairs:
        edges.extend([(first[a], first[b], "1>0"), (first[b], first[a], "1>0")])
origins = ["1"] * n
if kind == "mixed" and size:
    # A live path carries the source's rank 0 past each local rank 1.
    # The last gadget can hold its direct route only if this path breaks.
    origins.extend(["0"] + ["1"] * (size - 1))
    edges.extend((v, v + 1, "0>0") for v in range(n, n + size - 1))
    edges.append((n + size - 1, first[-1], "0>0"))
lines = [f"sym bits {len(edges)} attrs 0 top 2", "origin " + " ".join(origins)]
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
emit(lines)
