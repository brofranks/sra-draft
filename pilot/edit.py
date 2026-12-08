#!/usr/bin/env python3
"""One edit of a record spec that keeps its shape, for warm-update measurements.

  edit.py SPEC KIND WHERE WHICH OUT
  edit.py SPEC KIND edge S D OUT

WHERE picks a router: `hub` (most outgoing edges), `leaf` (farthest from every origin,
then fewest outgoing edges), `mid` (half that distance, then most outgoing edges), or
`first`, `second` (one or two edges from an origin, then most outgoing edges). WHICH picks
one of its incoming edges: from the neighbor `near`est to an origin, or the `far`thest.
`edge S D` in their place names the edge. KIND changes that edge:
  dead   an unreachable case after the last one
  len    the first `+=` of the last case grows by one
  drop   the edge offers nothing
  pref   the last case sets `lp` to the largest value any edge sets
  new    the last case sets `lp` to the next lower value that neither an edge nor an
         origin sets, so the edge worsens what it worsened before
Prints the edge and the routers' distances from an origin.
"""
import re, sys
from collections import deque

spec, kind, where, which, out = sys.argv[1:6]
lines = open(spec).read().split('\n')
routers = int(next(l for l in lines if l.startswith('routers ')).split()[1])
edges = []
for i, l in enumerate(lines):
    w = l.split()
    if w[:1] == ['edge']:
        edges.append([int(w[1]), int(w[2]), i, i])
    elif w[:1] == ['case']:
        edges[-1][3] = i
succ = [[] for _ in range(routers)]
for s, d, _, _ in edges:
    succ[s].append(d)
dist = [routers] * routers
todo = deque()
for l in lines:
    if l.startswith('origin '):
        dist[int(l.split()[1])] = 0
        todo.append(int(l.split()[1]))
while todo:
    v = todo.popleft()
    for d in succ[v]:
        if dist[d] > dist[v] + 1:
            dist[d] = dist[v] + 1
            todo.append(d)
lps = lambda ls: {int(m) for l in ls for m in re.findall(r'\blp=(\d+)', l)}
on_edges = lps(l for l in lines if l.startswith('case '))
seen = [r for r in range(routers) if dist[r] < routers]
if where in ('hub', 'edge'):
    v = max(range(routers), key=lambda r: (len(succ[r]), -r))
elif where == 'leaf':
    v = max(seen, key=lambda r: (dist[r], -len(succ[r]), r))
else:
    at = {'first': 1, 'second': 2}.get(where, max(dist[r] for r in seen) // 2)
    v = max((r for r in seen if dist[r] == at), key=lambda r: (len(succ[r]), -r))
# The edges into the router that the edit changes.
mine = [e for e in edges if e[1] == v and e[3] > e[2] and (kind != 'pref' or lps([lines[e[3]]]) not in (set(), {max(on_edges)}))]
pick = min if which == 'near' else max
if where == 'edge':
    s, d, first, last = next(e for e in edges if e[:2] == [int(which), int(out)])
    out = sys.argv[6]
else:
    s, d, first, last = pick(mine, key=lambda e: (dist[e[0]], e[0]))
if kind == 'dead':
    lines.insert(last + 1, 'case true : drop')
elif kind == 'drop':
    del lines[first + 1:last + 1]
elif kind == 'len':
    lines[last], n = re.subn(r'\+=(\d+)', lambda m: f'+={int(m.group(1)) + 1}', lines[last], count=1)
    assert n == 1, lines[last]
elif kind in ('pref', 'new'):
    used = on_edges | lps(l for l in lines if l.startswith('origin '))
    to = max(on_edges) if kind == 'pref' else next(x for x in range(max(lps([lines[last]])) - 1, 0, -1) if x not in used)
    lines[last], n = re.subn(r'\blp=\d+', f'lp={to}', lines[last], count=1)
    assert n == 1, lines[last]
else:
    raise SystemExit(f'unknown edit {kind}')
open(out, 'w').write('\n'.join(lines))
print(f'{kind} {where} {which}: edge {s} -> {d} dist {dist[s]} -> {dist[d]} out-degree {len(succ[d])}')
