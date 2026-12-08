#!/usr/bin/env python3
"""Decides the queries of a hop-count record spec with MonoSAT's graph theory.

Accepts specs from `pilot/sym2rec.py` over shortest-path ranks: one field `rank`, one origin
at rank 0, and every edge a single case `eI rank<B : rank+=C` (link `eI` up, the route
dropped past bound `B`). A router's stable rank is then `C` times its hop distance from the
origin when that distance is at most `H = (B-1)//C + 1`, and no route otherwise, so an atom
over ranks is a hop-distance interval: `distance_leq` predicates of MonoSAT's theory.
The failure budget is a pseudo-Boolean constraint over the link variables.

  rec_monosat.py SPEC BUDGET [QUERY]   prints name, kind, monosat, sat/unsat, milliseconds

MonoSAT's solver is one per process and keeps every graph and constraint asserted so far,
so time a query alone with QUERY: without it, each query also carries the earlier ones.
"""
import re, sys, time
from monosat import Graph, Var, Not, And, Or, Assert, AssertLessEqPB, Solve

spec, budget = sys.argv[1], int(sys.argv[2])
only = sys.argv[3] if len(sys.argv) > 3 else None
lines = [l.split() for l in open(spec) if l.strip() and not l.startswith('#')]
routers = int(next(w for w in lines if w[0] == 'routers')[1])
fail = [w for w in next(w for w in lines if w[0] == 'fail')[1:]]
origin = [w for w in lines if w[0] == 'origin']
assert len(origin) == 1 and ' '.join(origin[0][2:]) == 'true : rank=0', 'one origin at rank 0'
src = int(origin[0][1])
edges, bound, step = [], set(), set()
for i, w in enumerate(lines):
    if w[0] == 'edge':
        case = lines[i + 1]
        m = re.fullmatch(r'case (e\d+) rank<(\d+) : rank\+=(\d+)', ' '.join(case))
        assert m, 'single hop-count case per edge'
        edges.append((int(w[1]), int(w[2]), m.group(1)))
        bound.add(int(m.group(2)))
        step.add(int(m.group(3)))
assert len(bound) == 1 and len(step) == 1
B, C = bound.pop(), step.pop()
H = (B - 1) // C + 1

for w in lines:
    if w[0] != 'query' or (only and w[1] != only):
        continue
    t = time.time()
    g = Graph()
    nodes = [g.addNode() for _ in range(routers)]
    link = {e: Var() for e in fail}
    for s, d, e in edges:
        x = g.addEdge(nodes[s], nodes[d], 1)
        Assert(Or(Not(x), link[e]))
        Assert(Or(x, Not(link[e])))
    AssertLessEqPB([Not(link[e]) for e in fail], budget)
    name, kind, body = w[1], w[2], ' '.join(w[3:])
    terms = []
    for term in body.split(' | '):
        m = re.fullmatch(r'(!?)(\d+)\{(.*)\}', term.strip())
        neg, v, tests = m.group(1) == '!', int(m.group(2)), m.group(3)
        if tests:
            r = int(re.fullmatch(r'rank=(\d+)', tests).group(1))
            hops = r // C if r % C == 0 and r // C <= H else None
            atom = None if hops is None else (g.distance_leq(nodes[src], nodes[v], hops) if hops == 0 else And(g.distance_leq(nodes[src], nodes[v], hops), Not(g.distance_leq(nodes[src], nodes[v], hops - 1))))
        else:
            atom = g.distance_leq(nodes[src], nodes[v], H)
        if atom is None:
            continue
        terms.append(Not(atom) if neg else atom)
    q = Or(*terms) if terms else None
    if kind == 'no':
        q = Not(q)
    ok = Solve(q) if q is not None else False
    print(f'{name}\t{kind}\tmonosat\t{"sat" if ok else "unsat"}\t{(time.time() - t) * 1e3:.1f}', flush=True)
