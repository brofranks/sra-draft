#!/usr/bin/env python3
"""Compares rows of rec_bench TSVs: every `project` row against the `ref` row of the same
case and query (answer, count, hash), and every `decide` row against `project` (answer).

  rec-check.py TSV...
"""
import sys
from collections import defaultdict

rows = defaultdict(dict)
for p in sys.argv[1:]:
    for l in open(p).read().splitlines()[1:]:
        w = l.split('\t')
        if w[13] != 'ok':
            continue
        fam, comm, odd, budget, method, size, env, q, kind, ans, count, h = w[:12]
        rows[(fam, comm, odd, budget, size, q)][method] = (kind, ans, count, h)
agree = disagree = 0
for k, m in sorted(rows.items()):
    pairs = []
    if 'project' in m and 'ref' in m:
        pairs.append(('ref', m['project'][1:], m['ref'][1:]))
    if 'project' in m and 'decide' in m and m['decide'][1] != 'skip':
        pairs.append(('decide', m['project'][1], m['decide'][1]))
    if 'project' in m and 'smt' in m and m['smt'][1] != 'skip':
        pairs.append(('smt', m['project'][1], m['smt'][1]))
    if 'decide' in m and 'smt' in m and 'project' not in m and m['decide'][1] != 'skip':
        pairs.append(('decide-smt', m['decide'][1], m['smt'][1]))
    for name, a, b in pairs:
        if a == b:
            agree += 1
        else:
            disagree += 1
            print('DISAGREE', name, k, a, b)
print(f'agree={agree} disagree={disagree}')
