"""Reference screen: cheap may/must bounds on a symbolic spec, ahead of any exact engine.

A stable state has every router select the best route it is offered. Two relaxations of that
equation are iterated to a fixpoint, each a necessary condition of any stable state:

- may: a router selects only a route it is offered, so every selected route is derived from an
  origin through edge cases. Each derivation is a fact: a router, a rank, and cubes over the
  attribute, predicate, and environment literals its guards required and its cases wrote.
- must: a rank some candidate offers in every environment bounds the router's selection, so
  facts at worse ranks are never selected and are not extended. A router's origin rank is such
  a rank; so is the target of an edge whose sender always selects one rank and whose cases
  mapping it to that target cover every fact of that rank.

A query (router, bad ranks, attribute literals) is refuted when no fact matches it, or, for the
no-route rank, when the router has a must rank. The backward check (`backward`) assumes a query
and narrows the routes each router could select; a router left with none refutes it. A matching fact whose predicate cube no admitted
environment satisfies is dropped. Open queries print their candidate derivations.

The may closure assumes derivations are well-founded, so the spec's transfer arcs, from a
sender's (router, rank) to the receiver's, must be acyclic; the script asserts it.

Usage: screen.py <spec> [0]   (0: a failure budget of 0, every failure bit assumed set)
"""

import collections
import sys

import z3


def lit(x):
    neg = x.startswith("!")
    x = x.lstrip("!")
    assert x[0] in "eaps", f"a guard literal {x} is none of e, a, p, and s"
    return x[0], int(x[1:]), not neg


def terms_of(words):
    terms, cur = [], []
    for x in words:
        if x == "|":
            terms.append(cur)
            cur = []
        else:
            cur.append(lit(x))
    return terms + [cur]


def parse(path):
    s = dict(origin=[], edges=[], queries=[], inject={}, preds=[], assume=[])
    for line in open(path):
        w = line.split()
        k = w[0]
        if k == "sym":
            s["attrs"], s["top"] = int(w[4]), int(w[6])
        elif k == "origin":
            s["origin"] = list(map(int, w[1:]))
        elif k == "inject":
            s["inject"][int(w[1])] = set(map(int, w[2::2]))
        elif k == "pred":
            s["preds"].append(terms_of(w[1:]))
        elif k == "fail":
            s["fail"] = list(map(int, w[1:]))
        elif k == "assume":
            s["assume"] = terms_of(w[1:])
        elif k == "edge":
            s["edges"].append((int(w[1]), int(w[2]), []))
        elif k == "case":
            c = w.index(":")
            entries = {}
            for e in w[c + 1 :]:
                x, e = e.split(">", 1)
                x = int(x)
                p = e.split(";")
                entries[x] = (int(p[0]), {int(z[1 : z.index("=")]): z[-1] == "1" for z in p[1:]})
            s["edges"][-1][2].append((terms_of(w[1:c]), entries))
        elif k == "query":
            assert not {"no", "&", "|"} & set(w[2:]) and w[2][0] != "!", "only one positive atom is supported"
            c = w.index(":") if ":" in w else len(w)
            s["queries"].append((w[1], int(w[2]), set(map(int, w[3:c])), [lit(x) for x in w[c + 1 :]]))
    return s


def grounded(s):
    """Whether the transfer arcs, from a sender's (router, rank) to the receiver's, are acyclic."""
    arcs = collections.defaultdict(set)
    indegree = collections.Counter()
    for src, dst, cases in s["edges"]:
        for _, entries in cases:
            for x, (t, _) in entries.items():
                if (dst, t) not in arcs[src, x]:
                    arcs[src, x].add((dst, t))
                    indegree[dst, t] += 1
    nodes = set(arcs) | set(indegree)
    ready = [n for n in nodes if indegree[n] == 0]
    placed = 0
    while ready:
        placed += 1
        for m in arcs.get(ready.pop(), ()):
            indegree[m] -= 1
            if indegree[m] == 0:
                ready.append(m)
    return placed == len(nodes)


def extend(fact, term, write):
    """The fact a case term and entry derive from `fact`, or None when the cubes conflict."""
    cubes = {"a": dict(fact[1]), "p": dict(fact[2]), "e": dict(fact[3])}
    # A selection literal is dropped: the derived fact covers the term wherever it holds.
    for kind, i, b in (x for x in term if x[0] != "s"):
        if cubes[kind].setdefault(i, b) != b:
            return None
    cubes["a"].update(write)
    return tuple(frozenset(cubes[k].items()) for k in "ape")


def screen(s):
    top, origin, edges = s["top"], s["origin"], s["edges"]
    out = collections.defaultdict(list)
    for e, (src, _, _) in enumerate(edges):
        out[src].append(e)
    var = lambda kind, i: z3.Bool(f"{kind}{i}")
    cube = lambda f: z3.And([var(k, i) == b for k, part in zip("ape", f[1:4]) for i, b in part])
    best = [None] * len(origin)
    while True:
        may = collections.defaultdict(dict)
        work = []
        for v, x in enumerate(origin):
            if x < top:
                clear = frozenset((j, False) for j in range(s["attrs"]) if j not in s["inject"].get(v, ()))
                fact = (x, clear, frozenset(), frozenset())
                may[v][fact] = None
                work.append((v, fact))
        while work:
            v, fact = work.pop()
            if best[v] is not None and fact[0] > best[v]:
                continue
            for e in out[v]:
                _, dst, cases = edges[e]
                for terms, entries in cases:
                    if fact[0] not in entries:
                        continue
                    t, write = entries[fact[0]]
                    for term in terms:
                        cubes = extend(fact, term, write)
                        if cubes is not None and (t, *cubes) not in may[dst]:
                            may[dst][(t, *cubes)] = (v, fact, e)
                            work.append((dst, (t, *cubes)))
        new = [x if x < top else None for x in origin]
        for src, dst, cases in edges:
            x = best[src]
            if x is None or any(f[0] < x for f in may[src]):
                continue
            facts = [f for f in may[src] if f[0] == x]
            for t in {c[1][x][0] for c in cases if x in c[1]}:
                if new[dst] is not None and new[dst] <= t:
                    continue
                guard = z3.Or([z3.And([var(k, i) == b for k, i, b in term]) for terms, entries in cases if x in entries and entries[x][0] == t for term in terms if all(k != "s" for k, _, _ in term)])
                solver = z3.Solver()
                solver.add(z3.Or([cube(f) for f in facts]), z3.Not(guard))
                if solver.check() == z3.unsat:
                    new[dst] = t
        if new == best:
            return may, best
        best = new


def backward(s, may, best, assumed=()):
    """Per query, whether assuming it leaves some router no route it could select.

    Start: a router's facts' ranks up to its must bound, and no route only when it has no
    bound. Rules, to a fixpoint: a route other than the origin needs some entry of a live case,
    one with a guard term the `assumed` environment literals allow, from a route still possible
    at the sender. A sender route's sure bound toward a receiver is the least `t` whose cases,
    over all edges between the two, with targets up to `t` cover all its facts within the
    `assumed` literals; the sender route is impossible when everything left at the receiver is
    worse than it, and when every route left at the sender has one, the receiver's routes worse
    than the worst of them are impossible.
    """
    top, origin, edges = s["top"], s["origin"], s["edges"]
    var = lambda kind, i: z3.Bool(f"{kind}{i}")
    cube = lambda f: z3.And([var(k, i) == b for k, part in zip("ape", f[1:4]) for i, b in part])
    fixed = dict(assumed)
    live = lambda terms: any(all(k != "e" or fixed.get(i, b) == b for k, i, b in term) for term in terms)
    support = collections.defaultdict(list)
    for src, dst, cases in edges:
        for terms, entries in cases:
            for x, (t, _) in entries.items() if live(terms) else ():
                support[dst, t].append((src, x))
    pairs = collections.defaultdict(list)
    for src, dst, cases in edges:
        pairs[src, dst] += cases
    sure = {}
    for (src, dst), cases in pairs.items():
        found = {}
        for x in {x for _, entries in cases for x in entries}:
            facts = [f for f in may[src] if f[0] == x]
            for t in sorted({entries[x][0] for _, entries in cases if x in entries}):
                guard = z3.Or([z3.And([var(k, i) == b for k, i, b in term]) for terms, entries in cases if x in entries and entries[x][0] <= t for term in terms if all(k != "s" for k, _, _ in term)])
                solver = z3.Solver()
                solver.add(z3.Or([cube(f) for f in facts]) if facts else z3.BoolVal(False), z3.Not(guard), *[var("e", i) == b for i, b in assumed])
                if solver.check() == z3.unsat:
                    found[x] = t
                    break
        sure[src, dst] = found
    start = []
    for v in range(len(origin)):
        ranks = {f[0] for f in may[v] if best[v] is None or f[0] <= best[v]}
        start.append(ranks | ({top} if best[v] is None else set()))
    out = ""
    for name, qv, bad, attr in s["queries"]:
        clash = any(i == j and b != c for _, i, b in attr for _, j, c in attr)
        d = [set(r) for r in start]
        d[qv] = {x for x in d[qv] if x in bad and (x == top or not clash)}
        changed = True
        while changed and all(d):
            changed = False
            for v in range(len(d)):
                keep = {x for x in d[v] if x in (top, origin[v]) or any(y in d[u] for u, y in support[v, x])}
                changed |= keep != d[v]
                d[v] = keep
            for (src, dst), found in sure.items():
                low = min(d[dst], default=None)
                keep = {x for x in d[src] if x not in found or (low is not None and low <= found[x])}
                changed |= keep != d[src]
                d[src] = keep
                if all(x in found for x in d[src]):
                    keep = {x for x in d[dst] if x <= max((found[x] for x in d[src]), default=top)}
                    changed |= keep != d[dst]
                    d[dst] = keep
        out += "0" if not all(d) else "1"
    return out


def main():
    s = parse(sys.argv[1])
    assert grounded(s), "the transfer arcs have a cycle"
    may, best = screen(s)
    env = lambda i: z3.Bool(f"e{i}")
    dnf = lambda terms: z3.Or([z3.And([env(i) == b for _, i, b in t]) for t in terms])
    admitted = dnf(s["assume"]) if s["assume"] else z3.BoolVal(True)

    def feasible(fact):
        solver = z3.Solver()
        solver.add(admitted, *[dnf(s["preds"][i]) == b for i, b in fact[2]])
        return solver.check() == z3.sat

    answers = ""
    for name, v, bad, attr in s["queries"]:
        if bad == {s["top"]}:
            answers += "0" if best[v] is not None else "1"
            continue
        selectable = [f for f in may[v] if best[v] is None or f[0] <= best[v]]
        hits = [f for f in selectable if f[0] in bad and all(dict(f[1]).get(i, b) == b for _, i, b in attr) and feasible(f)]
        answers += "1" if hits else "0"
        for f in hits:
            chain, at, cur = [], v, f
            while may[at][cur] is not None:
                at, cur, e = may[at][cur]
                chain.append(s["edges"][e][:2])
            print(f"open {name}: rank {f[0]} preds {sorted(f[2])} env {sorted(f[3])} chain {chain[::-1]}")
    print(f"facts={sum(len(m) for m in may.values())} must={sum(b is not None for b in best)}/{len(best)} open={answers}")
    assumed = [(i, True) for i in s.get("fail", [])] if sys.argv[2:] == ["0"] else []
    print(f"backward={backward(s, may, best, assumed)}")


main()
