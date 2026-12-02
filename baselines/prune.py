"""Answers every query of an increasing spec by failing, one bit at a time, only failure bits
that the current stable state uses.

Usage: `python3 prune.py <spec> <budget|none>`. Reads what `oracle.py` reads, with its parser.
Let `s` be the stable state of an environment and `U` the failure bits read by one delivery
per router that its selection uses (none for a router its origin serves). Failing bits
outside `U` removes no used delivery, and since guards read failure bits only positively it
adds no offer, so `s` stays stable and, the spec being increasing, stays the state. Every
environment within the budget thus has the state of a failure set reached from the empty set
by failing a bit of `U` at a time, and only those are visited, a size at a time and the sets
of one size in parallel. Refuses specs whose transfers are not strictly increasing, whose
guards read a failure bit negatively, or that read a bit other than a failure bit. Prints a
line `at settled= envs= ms=` per 10,000 sets settled, then `envs=` (the sets visited),
`ms=`, `answers=` in query order, and `u=`, the largest `U` of a set expanded.
"""

import heapq
import multiprocessing
import sys
import time

from oracle import holds, parse

path, budget = sys.argv[1], sys.argv[2]
bits, top, origin, fail, edges, queries = parse(open(path).read())
lits = [l for _, _, cases in edges for g, _ in cases for term in g for l in term]
assert all(t[top] == top and all(t[x] > x for x in range(top)) for _, _, cases in edges for _, t in cases), "a transfer is not strictly increasing"
assert all(b for _, b in lits), "a guard reads a failure bit negatively"
assert {i for i, _ in lits} <= set(fail), "a guard reads a bit other than a failure bit"
k = len(fail) if budget == "none" else int(budget)
out = [[] for _ in origin]
into = [[] for _ in origin]
for s, d, cases in edges:
    for g, t in cases:
        out[s].append((d, g, t))
        into[d].append((s, g, t))


def expand(down):
    """The queries that hold with the bits of `down` failed, and `U` there when `down` is
    below the budget.

    An offer is worse than its sender's rank, so the least rank left is final, and routers
    settle in order of rank."""
    env = [i not in down for i in range(bits)]
    rank, done = list(origin), [False] * len(origin)
    heap = [(r, v) for v, r in enumerate(origin) if r < top]
    heapq.heapify(heap)
    while heap:
        r, v = heapq.heappop(heap)
        if done[v]:
            continue
        done[v] = True
        for d, g, t in out[v]:
            if not done[d] and t[r] < rank[d] and holds(g, env):
                rank[d] = t[r]
                heapq.heappush(heap, (t[r], d))
    hits = [j for j, (v, bad) in enumerate(queries) if rank[v] in bad]
    if len(down) == k:
        return hits, None
    u = set()
    for v, r in enumerate(rank):
        if r not in (origin[v], top):
            u |= next({i for i, _ in term} for s, g, t in into[v] if t[rank[s]] == r for term in g if all(env[i] for i, _ in term))
    return hits, u


start = time.time()
hit = [False] * len(queries)
level, seen, wide, settled = [frozenset()], {frozenset()}, 0, 0
with multiprocessing.get_context("fork").Pool() as pool:
    while level:
        nxt = []
        for down, (hits, u) in zip(level, pool.imap(expand, level, chunksize=16)):
            for j in hits:
                hit[j] = True
            for d in (down | {i} for i in u or ()):
                if d not in seen:
                    seen.add(d)
                    nxt.append(d)
            wide = max(wide, len(u or ()))
            settled += 1
            if settled % 10000 == 0:
                print("at settled=%d envs=%d ms=%.0f" % (settled, len(seen), (time.time() - start) * 1e3), flush=True)
        level = nxt
ms = (time.time() - start) * 1e3
print("envs=%d ms=%.0f answers=%s u=%d" % (len(seen), ms, "".join("1" if h else "0" for h in hit), wide))
