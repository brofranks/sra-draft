#!/usr/bin/env python3
"""Generates, by search, the pairs of keys two cut routers hold together in some stable state
of some admitted environment, and proves the lists complete.

Starts from complete per-router lists (`candidates.py`). Each round asks `rec decide` for a
stable state in which some two cut routers hold a pair not yet listed; every pair of the
witness is added. The last round is `unsat`, which proves that every stable state keeps every
two cut routers inside their list, so `ask` may restrict two residual records jointly
(`HYBRID_PAIRS`) exactly.

  pairs.py SPEC BUDGET KEYS OUT [--from OLD]

writes `v w : key... ; key...` lines (`-` for no route) and prints rounds and pairs listed
over pairs the key lists allow. `--from OLD` starts from the pairs of file OLD that the
key lists still allow.
"""
import os, subprocess, sys, tempfile, time

spec, budget, listed, out = sys.argv[1:5]
rec = os.path.join(os.path.dirname(__file__), '..', 'engine', 'target', 'release', 'examples', 'rec')
base = [l for l in open(spec) if not l.startswith('query')]
names = [f[1:] for f in next(l.split()[1:] for l in base if l.startswith('key'))]
keys = {}
for l in open(listed):
    keys.setdefault(l.split()[0], [None]).append(tuple(map(int, l.split()[1:])))
cuts = sorted(keys, key=int)
duos = [(v, w) for i, v in enumerate(cuts) for w in cuts[i + 1:]]
seen = {d: set() for d in duos}
read = lambda k: tuple(map(int, k.split())) if k.strip() != '-' else None
for l in open(sys.argv[sys.argv.index('--from') + 1]) if '--from' in sys.argv else []:
    (v, w), (a, b) = l.split(' : ')[0].split(), map(read, l.split(' : ')[1].split(';'))
    if (v, w) in seen and a in keys[v] and b in keys[w]:
        seen[(v, w)].add((a, b))
holds = lambda c, k: f'{c}{{' + ','.join(f'{n}={x}' for n, x in zip(names, k)) + '}'
rounds, t = 0, time.time()
fd, path = tempfile.mkstemp(suffix='.rec')
os.close(fd)
while True:
    rounds += 1
    terms = []
    for v, w in duos:
        for a in keys[v]:
            with_a = {b for x, b in seen[(v, w)] if x == a}
            if len(with_a) == len(keys[w]):
                continue
            term = [f'!{v}{{}}' if a is None else holds(v, a)]
            term += [f'{w}{{}}'] if None in with_a else []
            term += ['!' + holds(w, b) for b in sorted(with_a - {None})]
            terms.append(' '.join(term))
    if not terms:
        break
    with open(path, 'w') as f:
        f.writelines(base)
        f.write('query pair some ' + ' | '.join(terms) + '\n')
    r = subprocess.run([rec, path, 'decide', budget], capture_output=True, text=True, env={**os.environ, 'REC_KEYS': '1'}, check=True)
    held = {c: None if k == 'none' else tuple(map(int, k.split())) for _, c, k in (l.split('\t') for l in r.stdout.splitlines() if l.startswith('key\t'))}
    if not held:
        break
    for v, w in duos:
        seen[(v, w)].add((held[v], held[w]))
os.remove(path)
show = lambda k: '-' if k is None else ' '.join(map(str, k))
with open(out, 'w') as f:
    for (v, w), ps in seen.items():
        for a, b in sorted(ps, key=lambda p: (p[0] or (), p[1] or ())):
            f.write(f'{v} {w} : {show(a)} ; {show(b)}\n')
free = sum(len(keys[v]) * len(keys[w]) for v, w in duos)
some = sum(map(len, seen.values()))
small = min((len(ps) / (len(keys[v]) * len(keys[w])) for (v, w), ps in seen.items()), default=1)
print(f'pairs cuts={len(cuts)} duos={len(duos)} listed={some} allowed={free} ratio={some / max(free, 1):.3f} least={small:.3f} rounds={rounds} s={time.time() - t:.1f}')
