"""Answers the fault-tolerance queries of a `gen` spec on its topology, without its rank tables.

Usage: `python3 graph.py <spec> <budget|none>`. Reads the `.links` file `gen` writes beside
the spec (routers, their fat-tree levels, links, which links can fail, the policy) and only
the query names of the spec. Per failure set of at most `budget` failable links, it computes
every router's route to router 0 under the policy, as described in `gen`:

- `sp`: the shortest path by hop count, dropped beyond three hops past the farthest
  failure-free distance (the cap);
- `vf`: valley-free routing on a fat tree. A route sent to a lower level is tagged, a tagged
  route is not sent to a higher level, and a router prefers the shorter route, then the
  untagged one.

Each router selects its best route from its neighbors' selections, and every hop lengthens a
route, so the selections are settled in order of preference (Dijkstra). `reach:v` holds when
`v` has no route and `len:v` when its route is longer than without failures. Prints `envs=`,
`ms=`, and `answers=` in the spec's query order.
"""

import heapq
import itertools
import sys
import time


def parse(path):
    """The router count, policy, levels, links as (a, b, failable), and query names."""
    n, policy, level, links = None, None, None, []
    for line in open(path.rsplit(".", 1)[0] + ".links"):
        w = line.split()
        if w[0] == "routers":
            n = int(w[1])
        elif w[0] == "policy":
            policy = w[1]
        elif w[0] == "level":
            level = [int(x) for x in w[1:]]
        elif w[0] == "link":
            links.append((int(w[1]), int(w[2]), w[3] == "1"))
        else:
            raise ValueError("unsupported line " + w[0])
    names = [l.split()[1] for l in open(path) if l.startswith("query ")]
    return n, policy, level, links, names


def routes(n, policy, level, links, cap):
    """Per router, its selected route as (length, tagged), or None, over the given links."""
    adj = [[] for _ in range(n)]
    for a, b in links:
        adj[a].append(b)
        adj[b].append(a)
    best = [None] * n
    heap = [(0, False, 0)]
    while heap:
        d, tag, v = heapq.heappop(heap)
        if best[v] is not None:
            continue
        best[v] = (d, tag)
        for u in adj[v]:
            down = level[v] > level[u]
            if d + 1 > cap or policy == "vf" and tag and not down:
                continue
            if best[u] is None:
                heapq.heappush(heap, (d + 1, tag or policy == "vf" and down, u))
    return best


def main():
    path, budget = sys.argv[1], sys.argv[2]
    n, policy, level, links, names = parse(path)
    # The cap: three hops past the farthest router reachable without failures, by hop count.
    hops = routes(n, "sp", level, [(a, b) for a, b, _ in links], n)
    cap = max(r[0] for r in hops if r is not None) + 3
    free = routes(n, policy, level, [(a, b) for a, b, _ in links], cap)
    start = time.time()
    fail = [i for i, l in enumerate(links) if l[2]]
    k = len(fail) if budget == "none" else int(budget)
    hit = dict.fromkeys(names, False)
    envs = 0
    for m in range(k + 1):
        for down in itertools.combinations(fail, m):
            gone = set(down)
            best = routes(n, policy, level, [(a, b) for i, (a, b, _) in enumerate(links) if i not in gone], cap)
            envs += 1
            for v in range(n):
                if best[v] is None:
                    hit[f"reach:{v}"] = True
                elif free[v] is not None and best[v][0] > free[v][0]:
                    hit[f"len:{v}"] = True
    ms = (time.time() - start) * 1e3
    print("envs=%d ms=%.0f answers=%s" % (envs, ms, "".join("1" if hit[q] else "0" for q in names)))


main()
