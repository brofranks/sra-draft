#!/usr/bin/env python3
"""Translates a free-key synthetic record spec (`rec.py syn ... free`) to the rank format,
which has one rank per key value: the enumeration a concrete-rank engine needs when an
advertisement's preference and length are free inputs.

  free2sym.py IN OUT

Accepts fields `lp:W len:W comm:C` with key `-lp +len`, origins `R eA : lp=[..] len=[..]`,
and edges of one case `true : len+=K`. Rank 0 is the route of an added source router; the
rank of key (lp, len) is `1 + (2^W - 1 - lp) * 2^W + len`, lower preferred. An origin
becomes an edge from the source with one case per key value, guarded by the availability
bit and the values of the origin's free bits. Queries over communities are dropped.
"""
import re, sys

src, out = sys.argv[1], sys.argv[2]
lines = [l.split() for l in open(src) if l.strip() and not l.startswith('#')]
env = int(next(w for w in lines if w[0] == 'env')[1])
w = int(re.search(r'lp:(\d+)', ' '.join(next(x for x in lines if x[0] == 'fields'))).group(1))
routers = int(next(x for x in lines if x[0] == 'routers')[1])
n = 1 << w
top = 1 + n * n
rank = lambda lp, ln: 1 + (n - 1 - lp) * n + ln
o = [f'sym bits {env} attrs 0 top {top}', 'origin ' + ' '.join([str(top)] * routers + ['0'])]
o += ['fail ' + ' '.join(x[1:] for x in next(x for x in lines if x[0] == 'fail')[1:])]


def cube(bits, value):
    """The literals fixing bit list `bits` (LSB first) to `value`, or None if a constant differs."""
    lits = []
    for i, b in enumerate(bits):
        want = value >> i & 1
        if b in ('0', '1'):
            if int(b) != want:
                return None
        else:
            neg = b.startswith('!')
            lits.append(('' if (want == 1) != neg else '!') + b.lstrip('!'))
    return lits


i = 0
while i < len(lines):
    x = lines[i]
    if x[0] == 'origin':
        text = ' '.join(x)
        lp, ln = (re.search(rf'{f}=\[([^\]]*)\]', text).group(1).split() for f in ('lp', 'len'))
        o.append(f'edge {routers} {x[1]}')
        for a in range(n):
            for b in range(n):
                ca, cb = cube(lp, a), cube(ln, b)
                if ca is not None and cb is not None:
                    o.append('case ' + ' '.join([x[2]] + ca + cb) + f' : 0>{rank(a, b)}')
    elif x[0] == 'edge':
        case = lines[i + 1]
        k = int(re.fullmatch(r'len\+=(\d+)', ' '.join(case[3:])).group(1)) if len(case) > 3 else 0
        assert case[:3] == ['case', 'true', ':'], case
        o.append(f'edge {x[1]} {x[2]}')
        o.append('case : ' + ' '.join(f'{rank(a, b)}>{rank(a, b + k)}' for a in range(n) for b in range(n - k)))
        i += 1
    elif x[0] == 'query' and 'comm' not in ' '.join(x):
        v, tests = re.fullmatch(r'(\d+)\{(.*)\}', x[3]).groups()
        keep = lambda a, b: all((a if f == 'lp' else b) >= int(c) for f, c in re.findall(r'(lp|len)>=(\d+)', tests))
        o.append(f'query {x[1]} {"no " if x[2] == "no" else ""}{v} ' + ' '.join(str(rank(a, b)) for a in range(n) for b in range(n) if keep(a, b)))
    i += 1
open(out, 'w').write('\n'.join(o) + '\n')
