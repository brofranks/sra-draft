#!/usr/bin/env python3
"""Edits of a record spec that keep its shape, for warm-update measurements.

  edit.py SPEC KIND WHERE WHICH OUT
  edit.py SPEC KIND edge S D OUT
  edit.py SPEC seq N SEED OUT.patch

WHERE picks a router: `hub` (most outgoing edges), `leaf` (farthest from every origin,
then fewest outgoing edges), `mid` (half that distance, then most outgoing edges), or
`first`, `second` (one or two edges from an origin, then most outgoing edges). WHICH picks
one of its incoming edges: from the neighbor `near`est to an origin, or the `far`thest.
`edge S D` in their place names the edge. KIND changes that edge:
  dead   an unreachable case after the last one
  len    the first `+=` of the last case grows by one
  drop   the edge offers nothing
  comm   the last case also sets community bit 1 (the key stays as it was)
  pref   the last case sets `lp` to the largest value any edge sets
  new    the last case sets `lp` to the next lower value that neither an edge nor an
         origin sets, so the edge worsens what it worsened before
or, with WHERE and WHICH ignored, the first origin:
  swap   its first two community bits change places
OUT is the edited spec or, when it ends in `.patch`, a patch for `HYBRID_PATCH`: a step
that makes the edit and a step `revert...` that undoes it. `seq` writes N such pairs, each
a random KIND (dead, len, drop, comm, swap), WHERE, and WHICH. Prints each edit and the
routers' distances from an origin.
"""
import random, re, sys
from collections import deque

spec = sys.argv[1]
lines = open(spec).read().split('\n')
routers = int(next(l for l in lines if l.startswith('routers ')).split()[1])
edges = []
for i, l in enumerate(lines):
    w = l.split()
    if w[:1] == ['edge']:
        edges.append([int(w[1]), int(w[2]), i, i])
    elif w[:1] == ['case']:
        edges[-1][3] = i
births = [i for i, l in enumerate(lines) if l.startswith('origin ')]
succ = [[] for _ in range(routers)]
for s, d, _, _ in edges:
    succ[s].append(d)
dist = [routers] * routers
todo = deque()
for i in births:
    dist[int(lines[i].split()[1])] = 0
    todo.append(int(lines[i].split()[1]))
while todo:
    v = todo.popleft()
    for d in succ[v]:
        if dist[d] > dist[v] + 1:
            dist[d] = dist[v] + 1
            todo.append(d)
lps = lambda ls: {int(m) for l in ls for m in re.findall(r'\blp=(\d+)', l)}
on_edges = lps(l for l in lines if l.startswith('case '))
seen = [r for r in range(routers) if dist[r] < routers]
wide = any(int(f.split(':')[1]) > 1 for l in lines if l.startswith('fields ') for f in l.split()[1:] if f.startswith('comm:'))


def change(kind, where, which, named=None):
    """The edit as (item, index, old lines, new lines, description)."""
    if kind == 'swap':
        old = lines[births[0]]
        new, n = re.subn(r'comm=\[([^\s\]]+) ([^\s\]]+)', r'comm=[\2 \1', old, count=1)
        assert n == 1, old
        return 'origin', 0, [old], [new], f'{kind}: origin 0 at router {old.split()[1]}'
    if where in ('hub', 'edge'):
        v = max(range(routers), key=lambda r: (len(succ[r]), -r))
    elif where == 'leaf':
        v = max(seen, key=lambda r: (dist[r], -len(succ[r]), r))
    else:
        at = {'first': 1, 'second': 2}.get(where, max(dist[r] for r in seen) // 2)
        v = max((r for r in seen if dist[r] == at), key=lambda r: (len(succ[r]), -r))
    if named:
        k = next(k for k, e in enumerate(edges) if e[:2] == list(named))
    else:
        # The edges into the router that the edit changes.
        mine = [k for k, e in enumerate(edges) if e[1] == v and e[3] > e[2] and (kind != 'pref' or lps([lines[e[3]]]) not in (set(), {max(on_edges)}))]
        k = (min if which == 'near' else max)(mine, key=lambda k: (dist[edges[k][0]], edges[k][0]))
    s, d, first, last = edges[k]
    old = lines[first:last + 1]
    new = list(old)
    if kind == 'dead':
        new.append('case true : drop')
    elif kind == 'drop':
        new = new[:1]
    elif kind == 'len':
        new[-1], n = re.subn(r'\+=(\d+)', lambda m: f'+={int(m.group(1)) + 1}', new[-1], count=1)
        assert n == 1, new[-1]
    elif kind == 'comm':
        assert wide and ': drop' not in new[-1], new[-1]
        new[-1] += ' comm.1=1'
    elif kind in ('pref', 'new'):
        used = on_edges | lps(lines[i] for i in births)
        to = max(on_edges) if kind == 'pref' else next(x for x in range(max(lps([new[-1]])) - 1, 0, -1) if x not in used)
        new[-1], n = re.subn(r'\blp=\d+', f'lp={to}', new[-1], count=1)
        assert n == 1, new[-1]
    else:
        raise SystemExit(f'unknown edit {kind}')
    return 'edge', k, old, new, f'{kind} {where} {which}: edge {s} -> {d} dist {dist[s]} -> {dist[d]} out-degree {len(succ[d])}'


def steps(name, item, k, old, new):
    return [f'step {name}', f'@{k} {new[0]}', *new[1:], f'step revert-{name}', f'@{k} {old[0]}', *old[1:]]


if sys.argv[2] == 'seq':
    rng = random.Random(int(sys.argv[4]))
    out = []
    for n in range(int(sys.argv[3])):
        kind = rng.choice(['dead', 'len', 'drop', 'comm', 'swap'])
        where, which = rng.choice(['hub', 'leaf', 'mid', 'first', 'second']), rng.choice(['near', 'far'])
        try:
            item, k, old, new, note = change(kind, where, which)
        except (AssertionError, ValueError, StopIteration):
            continue
        out += steps(f'{n}-{kind}-{where}-{which}', item, k, old, new)
        print(note)
    open(sys.argv[5], 'w').write('\n'.join(out) + '\n')
else:
    kind, where, which, out = sys.argv[2:6]
    named = None
    if where == 'edge':
        named, out = (int(which), int(out)), sys.argv[6]
    item, k, old, new, note = change(kind, where, which, named)
    if out.endswith('.patch'):
        open(out, 'w').write('\n'.join(steps(f'{kind}-{where}-{which}', item, k, old, new)) + '\n')
    else:
        at = births[0] if item == 'origin' else edges[k][2]
        lines[at:at + len(old)] = new
        open(out, 'w').write('\n'.join(lines))
    print(note)
