"""Independent answers for the synthetic routing families.

Usage: families.py <family> <size> <odd 0|1> <budget|none> [joint-miss|sweep|best]
With exclusive-shared N 0 B window J, print the exact six named projections.
Answers follow the generator's query order. The coupled reference enumerates link
failures and first-router ranks. The second-router rank is determined by those.
Full coupled references cover cliques of size 2 and 3 and a grid of side 2.
The attribute reference enumerates up to width 8. The sweep mode prints named
answers and leaves an answer absent when there is no independent reference.
"""

from itertools import combinations, product
import sys


def coupled(kind, size, odd, budget, tail=0):
    cells = list(product(range(size), repeat=2)) if kind == "grid" else [(0, j) for j in range(size)]
    n = len(cells)
    links = [(a, b) for a, (ra, ca) in enumerate(cells) for b, (rb, cb) in enumerate(cells)
             if a != b and (kind != "grid" or abs(ra - rb) + abs(ca - cb) == 1)]
    count = 2 * n + len(links)
    neighbors = [[(src, 2 * n + i) for i, (src, dst) in enumerate(links) if dst == v]
                 for v in range(n)]
    hit = [False] * (n + 1)
    stuck = odd
    # The optional disjoint odd ring needs one failure to admit any stable state.
    # With a tail, evaluate all links up and one link down in forward order.
    # Further failures after the first break propagate the same direct ranks.
    feeds = {False: 0}
    if tail:
        feeds = {}
        for down in (None, 0):
            rank = 0
            for i in range(tail):
                rank = 0 if rank == 0 and i != down else 1
            feeds[rank == 0] = int(down is not None)
    for fed, cost in feeds.items():
        limit = count if budget == "none" else int(budget) - odd - cost
        if kind == "mixed" and budget == "none":
            # All links up admits each best atom and the joint when the feed is
            # down. Isolating a directed odd cycle witnesses stuck. Check both
            # concrete core environments with the same local equations below.
            triangle = {i + 2 * n for i, link in enumerate(links) if link in {(0, 1), (1, 2), (2, 0)}}
            masks = ((), set(range(count)) - triangle)
        else:
            masks = (down for k in range(min(limit, count) + 1) for down in combinations(range(count), k))
        for down in masks:
            failed = set(down)
            stable = False
            for first in product((False, True), repeat=n):
                # True means rank 1. A first router keeps that direct route
                # exactly when neither its partner nor a neighbor improves it.
                if any(first[v] == (
                    (fed and v == n - 1)
                    or (2 * v not in failed and (2 * v + 1 in failed or not first[v]))
                    or any(first[u] and link not in failed for u, link in neighbors[v])
                ) for v in range(n)):
                    continue
                stable = True
                for v in range(n):
                    hit[v] |= not first[v]
                hit[n] |= not first[0] and first[-1]
            stuck |= not stable
    if kind == "mixed" and budget == "none":
        assert all(hit) and stuck, "the two core environments must witness every positive answer"
    return hit + [stuck]


def attributes(width, constant, budget):
    """Enumerates direct attributes and choices, applying rewrites to imported routes."""
    hit = [False, False, False]
    last = 1 << (width - 1)
    for live in product((False, True), repeat=2):
        if budget != "none" and live.count(False) > int(budget):
            continue
        for direct in range(1 if constant else 1 << width):
            stable = False
            for a, b in product((0, 1), repeat=2):
                if a != 1 - (live[0] and b == 1) or b != 1 - (live[1] and a == 1):
                    continue
                stable = True
                if (a, b) == (0, 1):
                    imported = direct | 1
                    hit[0] |= bool(imported & 1) and not (imported & last or direct & last)
                    hit[2] |= bool(imported & 1) and not imported & last and bool(direct & last)
            hit[1] |= not stable
    return hit


kind, size, odd, budget = sys.argv[1], int(sys.argv[2]), sys.argv[3] == "1", sys.argv[4]
if kind == "exclusive-shared" and sys.argv[5:6] == ["window"]:
    from exhaust import fingerprint

    j = int(sys.argv[6])
    assert 1 <= j <= size and not odd
    bits = (size - 1).bit_length()
    admitted, joint = set(), set()
    for selector in range(1 << bits):
        for left, right in product((0, 1), repeat=2):
            if budget != "none" and 2 - left - right > int(budget):
                continue
            mask = selector | left << bits | right << (bits + 1)
            admitted.add(mask)
            # Router 0 imports only its neighbor's direct route. With both
            # directions live choose an alternating state with router 1 direct.
            # With only leftward imports the rightmost router is direct, so
            # router 1 is direct exactly when the path has odd length.
            starts_at_zero = selector < size and (selector == 0 or size == j)
            if starts_at_zero and left and (right or j % 2):
                joint.add(mask)
    # Every directed path has a stable state, as does its bidirectional form.
    # Neighbor 1 cannot be indirect in any state that feeds router 0.
    for name, rows in (("joint", joint), ("no_joint", admitted - joint),
                       ("joint_miss", set()), ("no_joint_miss", admitted),
                       ("stable", admitted), ("stuck", set())):
        print(f"query={name} count={len(rows)} hash={fingerprint(rows, range(bits + 2))}")
    sys.exit()
if sys.argv[5:] == ["best"]:
    assert kind in ("chain", "apart", "clique", "exclusive") and size > 0 and not odd and budget == "none"
    # In the all-up environment, choose rank 0 on every first router and its
    # partner's direct route on every second. Couplings then offer nothing.
    # For exclusive, select pair zero and let the inactive routers take their origins.
    print("best=1")
    sys.exit()
sweep = sys.argv[5:] == ["sweep"]
joint = stuck = None
miss = False
if kind == "diamond":
    assert size > 0 and not odd
    # All links up witnesses joint reachability. Cutting both arms at any one
    # diamond takes two failures. Every environment has a unique stable state.
    answers = [True, budget == "none" or int(budget) >= 2, False]
    joint, stuck = answers[0], answers[-1]
elif kind == "mixed":
    assert size >= 0 and not odd
    answers = coupled(kind, 5, odd, budget, tail=size)
    joint, stuck = answers[-2:]
elif (kind, size) in {("clique", 2), ("clique", 3), ("grid", 2)}:
    answers = coupled(kind, size, odd, budget)
    joint, stuck = answers[-2:]
elif kind in ("attrs", "attrs-constant") and 2 <= size <= 8:
    assert not odd
    joint, stuck, miss = attributes(size, kind == "attrs-constant", budget)
    answers = [joint, stuck]
elif kind in ("exclusive", "exclusive-shared"):
    assert size > 0 and not odd
    # At most one pair imports. The all-up first pair can take ranks 0 and 1,
    # and a pair with either link down still has a stable state.
    joint, stuck = True, False
    answers = [joint, stuck]
elif sweep and kind in ("chain", "apart"):
    assert size >= 2 and not odd
    # Each gadget has a stable state for any input. With all links up choose
    # rank 0 at the first router of each gadget except the last, which can take 1.
    joint, stuck = True, False
elif not sweep or kind not in ("clique", "grid", "attrs", "attrs-constant"):
    raise ValueError(f"no reference for {kind} size {size}")

if sweep:
    # The joint miss conflicts with a single import or a preserved attribute.
    print(" ".join(f"{name}={int(answer)}" for name, answer in
                   (("joint", joint), ("joint_miss", miss), ("stuck", stuck)) if answer is not None))
    sys.exit()
if sys.argv[5:] == ["joint-miss"]:
    answers.append(miss)
print("answers=" + "".join(str(int(x)) for x in answers))
