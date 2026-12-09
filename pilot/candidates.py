#!/usr/bin/env python3
"""Generates, by search, the keys each cut router holds in some stable state of some admitted
environment, and proves the list complete.

Each round asks `rec decide` (eager SAT) for a stable state in which some cut router holds a
route whose key is not yet listed; the witness's keys are added. The last round is `unsat`,
which proves that every stable state of every admitted environment keeps every cut router
inside its list, so `ask` may restrict residual records to it (`HYBRID_KEYS`) exactly.

  candidates.py SPEC BUDGET OUT [--from OLD]    writes `router key...` lines; prints
                                                rounds and seconds

`--from OLD` starts from the lists of file OLD (of an earlier network, say): if they are
still complete, the proof is the one `unsat` round after the round that finds the cuts.
"""
import os, subprocess, sys, tempfile, time

spec, budget, out = sys.argv[1], sys.argv[2], sys.argv[3]
rec = os.path.join(os.path.dirname(__file__), '..', 'engine', 'target', 'release', 'examples', 'rec')
base = [l for l in open(spec) if not l.startswith('query')]
fields = next(l.split()[1:] for l in base if l.startswith('key'))
names = [f[1:] for f in fields]
keys, cuts, rounds, t = {}, None, 0, time.time()
old = [l.split() for l in open(sys.argv[sys.argv.index('--from') + 1])] if '--from' in sys.argv else []
fd, path = tempfile.mkstemp(suffix='.rec')
os.close(fd)
while True:
    rounds += 1
    if cuts is None:
        terms = ['0{}', '!0{}']
    else:
        terms = []
        for c in cuts:
            outside = ' '.join(f'!{c}{{' + ','.join(f'{n}={v}' for n, v in zip(names, k)) + '}' for k in sorted(keys[c]))
            terms.append(f'{c}{{}} {outside}'.strip())
    with open(path, 'w') as f:
        f.writelines(base)
        f.write('query cand some ' + ' | '.join(terms) + '\n')
    r = subprocess.run([rec, path, 'decide', budget], capture_output=True, text=True, env={**os.environ, 'REC_KEYS': '1'}, check=True)
    lines = r.stdout.splitlines()
    if cuts is None:
        cuts = next(l.split()[2:] for l in lines if l.startswith('# cuts'))
        keys = {c: {tuple(map(int, w[1:])) for w in old if w[0] == c} for c in cuts}
    found = [l.split('\t') for l in lines if l.startswith('key\t')]
    for _, c, k in found:
        if k != 'none':
            keys[c].add(tuple(int(x) for x in k.split()))
    if not found:
        break
os.remove(path)
with open(out, 'w') as f:
    for c in cuts:
        for k in sorted(keys[c]):
            f.write(f'{c} ' + ' '.join(map(str, k)) + '\n')
print(f'candidates cuts={len(cuts)} keys={sum(len(v) for v in keys.values())} rounds={rounds} s={time.time() - t:.1f}')
