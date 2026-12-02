"""Independent answers for clique sizes 2 and 3, grid side 2, and any diamond size.

Usage: families.py <clique|grid|diamond> <size> <odd 0|1> <budget|none> [joint-miss]
Answers follow the generator's query order. The coupled reference enumerates link
failures and first-router ranks. The second-router rank is determined by those.
"""

from itertools import combinations, product
import sys


def coupled(kind, size, odd, budget):
    cells = list(product(range(size), repeat=2)) if kind == "grid" else [(0, j) for j in range(size)]
    n = len(cells)
    links = [(a, b) for a, (ra, ca) in enumerate(cells) for b, (rb, cb) in enumerate(cells)
             if a != b and (kind == "clique" or abs(ra - rb) + abs(ca - cb) == 1)]
    count = 2 * n + len(links)
    neighbors = [[(src, 2 * n + i) for i, (src, dst) in enumerate(links) if dst == v]
                 for v in range(n)]
    hit = [False] * (n + 1)
    stuck = odd
    # The optional disjoint odd ring needs one failure to admit any stable state.
    limit = count if budget == "none" else int(budget) - odd
    for failures in range(min(limit, count) + 1):
        for down in combinations(range(count), failures):
            failed = set(down)
            stable = False
            for first in product((False, True), repeat=n):
                # True means rank 1. A first router keeps that direct route
                # exactly when neither its partner nor a neighbor improves it.
                if any(first[v] == (
                    (2 * v not in failed and (2 * v + 1 in failed or not first[v]))
                    or any(first[u] and link not in failed for u, link in neighbors[v])
                ) for v in range(n)):
                    continue
                stable = True
                for v in range(n):
                    hit[v] |= not first[v]
                hit[n] |= not first[0] and first[-1]
            stuck |= not stable
    return hit + [stuck]


kind, size, odd, budget = sys.argv[1], int(sys.argv[2]), sys.argv[3] == "1", sys.argv[4]
if kind == "diamond":
    assert size > 0 and not odd
    # All links up witnesses joint reachability. Cutting both arms at any one
    # diamond takes two failures. Every environment has a unique stable state.
    answers = [True, budget == "none" or int(budget) >= 2, False]
else:
    assert (kind, size) in {("clique", 2), ("clique", 3), ("grid", 2)}
    answers = coupled(kind, size, odd, budget)
if sys.argv[5:] == ["joint-miss"]:
    answers.append(False)
print("answers=" + "".join(str(int(x)) for x in answers))
