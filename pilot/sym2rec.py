#!/usr/bin/env python3
"""Translates a rank-format spec (`sym bits B attrs 0 top T`, guards over environment bits
only) into the record format: one field `rank`, lower preferred. A case whose entries add
one constant to every rank below a bound becomes one `rank+=c` case; any other case becomes
one case per entry.

  sym2rec.py IN OUT [QUERY...]   keeps only the named queries when names are given
"""
import sys

src, out, keep = sys.argv[1], sys.argv[2], set(sys.argv[3:])
lines = [l.split() for l in open(src) if l.strip()]
head = next(w for w in lines if w[0] == 'sym')
bits, attrs, top = int(head[2]), int(head[4]), int(head[6])
assert attrs == 0, 'attribute bits are not translated'
width = max(1, (top - 1).bit_length())
origin = [int(x) for x in next(w for w in lines if w[0] == 'origin')[1:]]
fail = next((w[1:] for w in lines if w[0] == 'fail'), [str(i) for i in range(bits)])
o = [f'env {bits}', f'fields rank:{width}', 'key +rank', f'routers {len(origin)}', 'fail ' + ' '.join('e' + i for i in fail)]
o += ['assume ' + ' '.join(w[1:]) for w in lines if w[0] == 'assume']
o += [f'origin {v} true : rank={r}' for v, r in enumerate(origin) if r != top]
for w in lines:
    if w[0] == 'edge':
        o.append(f'edge {w[1]} {w[2]}')
    elif w[0] == 'case':
        c = w.index(':')
        terms = ' '.join(w[1:c]).split(' | ')
        assert all(x.lstrip('!').startswith('e') for t in terms for x in t.split()), 'guards over the environment only'
        entries = sorted(tuple(int(x) for x in e.split('>')) for e in w[c + 1:])
        step = {t - x for x, t in entries}
        if len(step) == 1 and [x for x, _ in entries] == list(range(len(entries))):
            o.append('case ' + ' | '.join(f'{t} rank<{len(entries)}' for t in terms) + f' : rank+={step.pop()}')
        else:
            o += ['case ' + ' | '.join(f'{t} rank={x}' for t in terms) + f' : rank={t2}' for x, t2 in entries]
    elif w[0] == 'query' and (not keep or w[1] in keep):
        no = w[2] == 'no'
        v, ranks = w[2 + no], [int(r) for r in w[3 + no:]]
        assert '&' not in w and '|' not in w, 'single-atom queries only'
        atoms = [f'!{v}{{}}' if r == top else f'{v}{{rank={r}}}' for r in ranks]
        o.append(f'query {w[1]} {"no" if no else "some"} ' + ' | '.join(atoms))
open(out, 'w').write('\n'.join(o) + '\n')
