#!/usr/bin/env python3
"""Rank-free micro families with symbolic communities, AS-path length, and AS membership.

  rec.py FAMILY SIZE COMM OUT [odd]

Families (every external advertisement has a symbolic availability bit, COMM symbolic
community bits, and, where stated, symbolic path-length or membership bits):
  adv N      N actors into a border router B and a customer Q. Import policy reads a
             community AND the path length to set local preference; `assume` correlates
             communities with path length and with AS membership.
  mesh K     K border routers in an iBGP full mesh with split horizon, one actor each.
  apart N    N independent DISAGREE gadgets whose preference flip depends on a community.
  chain N    N DISAGREE gadgets in series; each passes its selected route (and communities)
             on to the next gadget's origin.
  clique N   N routers pairwise connected, each preferring routes through others when a
             community is set; AS membership bits prevent loops.
  backup N   A primary route and an N-router backup branch with symbolic communities.
With `odd`, apart and chain add a three-router BAD GADGET whose flip depends on a community,
so some environments have no stable state.
"""
import sys


class Out:
    def __init__(self):
        self.lenw = 4
        self.env = 0; self.lines = []; self.routers = 0; self.fail = []

    def bit(self, fail=False):
        self.env += 1
        if fail:
            self.fail.append(self.env - 1)
        return self.env - 1

    def bits(self, n):
        return [self.bit() for _ in range(n)]

    def router(self):
        self.routers += 1
        return self.routers - 1

    def add(self, s):
        self.lines.append(s)


def blist(bits, width):
    vals = [f'e{b}' if isinstance(b, int) else b for b in bits]
    vals += ['0'] * (width - len(vals))
    return '[' + ' '.join(vals) + ']'


def actor(o, r, comm, lenbits=0, seen=None, seenw=1):
    av = o.bit(True)
    cb = o.bits(comm)
    lb = o.bits(lenbits)
    fields = f'lp=100 len={blist(lb, o.lenw)} comm={blist(cb, comm)}'
    if seen is not None:
        fields += f' seen={blist(seen, seenw)}'
    o.add(f'origin {r} e{av} : {fields}')
    return av, cb, lb


def adv(o, n, comm):
    seenw = 1
    o.head = (f'fields lp:8 len:4 comm:{comm} seen:{seenw}', 'key -lp +len')
    acts = [o.router() for _ in range(n)]
    b, q = o.router(), o.router()
    for r in acts:
        m = o.bit()
        av, cb, lb = actor(o, r, comm, 2, [m], seenw)
        # A tagged route (community 0) is only advertised over short paths, and a path
        # through the tracked AS never carries community 0.
        o.add(f'assume !e{cb[0]} | !e{lb[1]}')
        o.add(f'assume !e{m} | !e{cb[0]}')
        o.add(f'edge {r} {b}')
        o.add('case seen.0 len>=3 : drop')
        o.add('case comm.0 len<2 : lp=200 len+=1')
        if comm > 1:
            o.add('case comm.1 : lp=50 len+=1')
        o.add('case true : len+=1')
    o.add(f'edge {b} {q}')
    o.add('case true : len+=1')
    o.add(f'query pref some {q}{{lp=200}}')
    o.add(f'query long some {q}{{len>=3,lp=100}}')
    o.add(f'query nopref no {q}{{lp=200}}')
    o.add(f'query none some !{q}{{}}')


def mesh(o, k, comm):
    o.head = (f'fields lp:8 len:4 comm:{comm} ibgp:1', 'key -lp +len +ibgp')
    bs = [o.router() for _ in range(k)]
    for b in bs:
        a = o.router()
        av, cb, lb = actor(o, a, comm, 2)
        o.add(f'edge {a} {b}')
        o.add('case comm.0 : lp=150 len+=1')
        o.add('case true : len+=1')
    for i in bs:
        for j in bs:
            if i != j:
                o.add(f'edge {i} {j}')
                o.add('case ibgp.0 : drop')
                o.add('case true : ibgp.0=1')
    o.add(f'query pref some {bs[0]}{{lp=150,ibgp.0}}')
    o.add(f'query short some {bs[0]}{{len<2}} {bs[-1]}{{len>=2}}')
    o.add(f'query noroute no {bs[0]}{{}}')


def disagree(o, d, comm, prev=None):
    """One DISAGREE pair fed by router d; returns (a, b)."""
    a, b = o.router(), o.router()
    ab, ba = o.bit(True), o.bit(True)
    o.add(f'edge {d} {a}')
    o.add('case true : lp=100 len+=1 seen=0 seen.0=1')
    o.add(f'edge {d} {b}')
    o.add('case true : lp=100 len+=1 seen=0 seen.1=1')
    for (x, y, link, me) in ((a, b, ab, 1), (b, a, ba, 0)):
        o.add(f'edge {x} {y}')
        o.add(f'case !e{link} : drop')
        o.add(f'case seen.{me} : drop')
        o.add(f'case comm.0 : lp=200 len+=1 seen.{me}=1')
        o.add(f'case true : lp=50 len+=1 seen.{me}=1')
    return a, b


def bad(o, d):
    rs = [o.router() for _ in range(3)]
    for i, r in enumerate(rs):
        o.add(f'edge {d} {r}')
        o.add(f'case true : lp=100 len+=1 seen=0 seen.{i}=1')
    for i, r in enumerate(rs):
        nxt = rs[(i + 1) % 3]
        o.add(f'edge {nxt} {r}')
        o.add(f'case seen.{i} : drop')
        o.add('case len>=2 : drop')
        o.add(f'case comm.0 : lp=200 len+=1 seen.{i}=1')
        o.add('case true : drop')
    return rs


def gadgets(o, n, comm, odd, chained):
    o.lenw = 8
    seenw = 3
    o.head = (f'fields lp:8 len:8 comm:{comm} seen:{seenw}', 'key -lp +len')
    pairs = []
    d = o.router()
    actor(o, d, comm, 0, [], seenw)
    for i in range(n):
        if i > 0 and not chained:
            d = o.router()
            actor(o, d, comm, 0, [], seenw)
        a, b = disagree(o, d, comm)
        pairs.append((a, b))
        if chained and i + 1 < n:
            nd = o.router()
            o.add(f'edge {b} {nd}')
            o.add('case true : lp=100 len+=1 seen=0')
            d = nd
    if odd:
        od = o.router()
        actor(o, od, comm, 0, [], seenw)
        bad(o, od)
    a, b = pairs[-1]
    a0, b0 = pairs[0]
    o.add(f'query both some {a}{{lp=200}} {b}{{lp=200}}')
    o.add(f'query left some {a}{{lp=200}}')
    o.add(f'query first some {a0}{{lp=200}} !{b0}{{lp=50}}')
    o.add('query stuck no true')
    o.add(f'query noleft no {a}{{lp=200}}')


def clique(o, n, comm):
    o.head = (f'fields lp:8 len:4 comm:{comm} seen:{n}', 'key -lp +len')
    d = o.router()
    actor(o, d, comm, 0, [], n)
    rs = [o.router() for _ in range(n)]
    links = {}
    for i in range(n):
        for j in range(i + 1, n):
            links[i, j] = links[j, i] = o.bit(True)
    for i, r in enumerate(rs):
        o.add(f'edge {d} {r}')
        o.add(f'case true : len+=1 seen.{i}=1')
    for i, r in enumerate(rs):
        for j, s in enumerate(rs):
            if i == j:
                continue
            o.add(f'edge {s} {r}')
            o.add(f'case !e{links[i, j]} : drop')
            o.add(f'case seen.{i} : drop')
            o.add(f'case comm.0 : lp=200 len+=1 seen.{i}=1')
            o.add(f'case true : lp=50 len+=1 seen.{i}=1')
    o.add(f'query pair some {rs[0]}{{lp=200}} {rs[1]}{{lp=200}}')
    o.add(f'query long some {rs[0]}{{len>=3}}')
    o.add('query stuck no true')
    o.add(f'query nopref no {rs[0]}{{lp=200}}')


def backup(o, n, comm):
    o.head = (f'fields lp:8 len:6 comm:{comm}', 'key -lp +len')
    q, p, src = o.router(), o.router(), o.router()
    pa = o.bit(True)
    o.add(f'origin {p} e{pa} : lp=200 len=1')
    o.add(f'edge {p} {q}')
    o.add('case true : len+=1')
    av = o.bit(True)
    cb = o.bits(comm)
    o.add(f'origin {src} e{av} : lp=100 len=1 comm={blist(cb, comm)}')
    prev = src
    for _ in range(n):
        r = o.router()
        o.add(f'edge {prev} {r}')
        o.add('case len>=60 : drop')
        o.add('case comm.0 : lp=150 len+=1')
        o.add('case true : len+=1')
        prev = r
    o.add(f'edge {prev} {q}')
    o.add('case true : lp=50 len+=1')
    o.add(f'query backup some {q}{{lp=50,comm.0}}')
    o.add(f'query nobackup no {q}{{lp=200}}')


def main():
    fam, size, comm, out = sys.argv[1], int(sys.argv[2]), int(sys.argv[3]), sys.argv[4]
    odd = 'odd' in sys.argv[5:]
    o = Out()
    if fam == 'adv': adv(o, size, comm)
    elif fam == 'mesh': mesh(o, size, comm)
    elif fam == 'apart': gadgets(o, size, comm, odd, False)
    elif fam == 'chain': gadgets(o, size, comm, odd, True)
    elif fam == 'clique': clique(o, size, comm)
    elif fam == 'backup': backup(o, size, comm)
    else: raise SystemExit(f'unknown family {fam}')
    with open(out, 'w') as f:
        f.write(f'# {" ".join(sys.argv[1:4])}{" odd" if odd else ""}\n')
        f.write(f'env {o.env}\n{o.head[0]}\n{o.head[1]}\nrouters {o.routers}\n')
        if o.fail:
            f.write('fail ' + ' '.join(f'e{b}' for b in o.fail) + '\n')
        f.write('\n'.join(o.lines) + '\n')


main()
