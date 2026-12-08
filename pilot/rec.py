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
  gr N       A Gao-Rexford AS hierarchy (see `gr`); `odd` adds peer-preferring ASes, and
             `bg=M` appends M background ASes.
  ft K       A BGP fat-tree with symbolic link failures (see `ft`); `fixed` keeps links up.
  syn N      `rec.py syn N COMM OUT KIND W [free]`: synthetic growth families (see `syn`).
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


def gr(o, n, comm, odd=False, extra=0):
    """A Gao-Rexford AS hierarchy: three peering tier-1 ASes, then each AS buys transit
    from two earlier ASes, with occasional peering. External advertisements at the last
    ASes carry symbolic communities (0: prepend twice upstream, 1: no export to peers),
    symbolic path length, and membership of tier-1 AS 0. Tier-1 ASes are tracked:
    they drop paths that contain them and mark the paths they forward. With `odd`, every
    50th AS (from AS 6) prefers routes from peers over customer routes (local preference 250), a
    common misconfiguration whose peer edges are no longer worsening. `extra` appends that
    many ASes after the origins: a background that leaves origins and queries in place."""
    n = max(n, 4)
    # Small instances keep one origin, so that the references can enumerate them.
    origins = 1 if n < 10 else 4
    o.lenw = 6
    t = 3
    o.head = (f'fields lp:8 len:6 comm:{max(comm, 2)} seen:{t}', 'key -lp +len')
    comm = max(comm, 2)
    rs = [o.router() for _ in range(n + extra)]
    rel = []
    x = 12345
    for i in range(n + extra):
        if i < t:
            rel += [(i, j, 'peer') for j in range(i)]
            continue
        x = (x * 1103515245 + 12345) % 2**31
        ps = sorted({x % i, (x // 7) % i}) if i > 1 else [0]
        if len(ps) < 2 and i > 1:
            ps.append((ps[0] + 1) % i)
        rel += [(i, p, 'up') for p in ps]
        if i % 3 == 0 and i - 1 not in ps and i - 1 >= t:
            rel.append((i, i - 1, 'peer'))
        elif odd and i % 50 == 6:
            rel.append((i, next(j for j in range(i - 1, -1, -1) if j not in ps), 'peer'))

    def mark(v):
        return f' seen.{v}=1' if v < t else ''

    def edge(u, v, kind, link=None):
        o.add(f'edge {u} {v}')
        if link is not None:
            o.add(f'case !e{link} : drop')
        if v < t:
            o.add(f'case seen.{v} : drop')
        if kind == 'up':
            o.add('case lp<200 : drop')
            o.add(f'case comm.0 : lp=200 len+=3{mark(v)}')
            o.add(f'case true : lp=200 len+=1{mark(v)}')
        elif kind == 'peer':
            o.add('case lp<200 : drop')
            o.add('case comm.1 : drop')
            o.add(f'case true : lp={250 if odd and v % 50 == 6 else 100} len+=1{mark(v)}')
        else:
            if v % 5 == 0:
                o.add('case seen.0 : drop')
            o.add(f'case true : lp=50 len+=1{mark(v)}')

    for r in rs[max(t + 1, n - origins):n]:
        av = o.bit(True)
        cb = o.bits(comm)
        lb = o.bits(2)
        m = o.bit()
        o.add(f'origin {r} e{av} : lp=250 len={blist(lb, o.lenw)} comm={blist(cb, comm)} seen={blist([m], t)}')
        o.add(f'assume !e{cb[0]} | !e{lb[1]}')
        o.add(f'assume !e{m} | !e{cb[1]}')
    for (a, b, kind) in rel:
        if kind == 'peer':
            link = o.bit(True)
            edge(a, b, kind, link)
            edge(b, a, kind, link)
        else:
            edge(a, b, 'up')
            edge(b, a, 'down')
    q = rs[t] if n > t else rs[0]
    leaf = rs[max(t, n - origins - 1)]
    o.add(f'query leaf some {leaf}{{lp=50,len>=4}}')
    o.add(f'query top no {rs[0]}{{lp>=200}}')
    o.add(f'query cust some {q}{{lp=200}}')
    o.add(f'query via some {q}{{seen.0}}')
    o.add(f'query long some {q}{{len>=5}}')
    o.add(f'query noroute no {q}{{}}')
    o.add(f'query tier some {rs[1]}{{lp=100}} {rs[2]}{{lp=50}}')


def ft(o, k, comm, fixed=False):
    """A BGP fat-tree with one AS per switch: k pods of k/2 edge (ToR) and k/2 aggregation
    switches, and (k/2)^2 cores; aggregation switch j of every pod connects to cores
    j*k/2 .. j*k/2+k/2-1. ToR 0 of pod 0 originates the prefix with symbolic communities
    and path length. Each physical link has a symbolic up bit (counted by failure budgets)
    unless `fixed`. Community 0 keeps the route inside its pod (aggregation switches do not
    export it to cores); community 1 makes cores prepend twice."""
    h = k // 2
    o.lenw = 6
    o.head = (f'fields lp:8 len:6 comm:{max(comm, 2)}', 'key -lp +len')
    comm = max(comm, 2)
    tor = [[o.router() for _ in range(h)] for _ in range(k)]
    agg = [[o.router() for _ in range(h)] for _ in range(k)]
    core = [o.router() for _ in range(h * h)]
    cb = o.bits(comm)
    lb = o.bits(2)
    o.add(f'origin {tor[0][0]} : lp=100 len={blist(lb, o.lenw)} comm={blist(cb, comm)}')
    o.add(f'assume !e{cb[0]} | !e{cb[1]}')

    def link(a, b, up, down):
        bit = None if fixed else o.bit(True)
        for (u, v, rules) in ((a, b, up), (b, a, down)):
            o.add(f'edge {u} {v}')
            if bit is not None:
                o.add(f'case !e{bit} : drop')
            for r in rules:
                o.add(r)

    plain = ['case true : lp=100 len+=1']
    for p in range(k):
        for i in range(h):
            for j in range(h):
                link(tor[p][i], agg[p][j], plain, plain)
    for p in range(k):
        for j in range(h):
            for m in range(h):
                link(agg[p][j], core[j * h + m], ['case comm.0 : drop'] + plain,
                     ['case comm.1 : lp=100 len+=3'] + plain)
    far = tor[-1][-1]
    o.add(f'query cut no {far}{{}}')
    o.add(f'query stretch some {far}{{len>=7}}')
    o.add(f'query tagged some {far}{{comm.1}}')
    o.add(f'query local some {tor[0][-1]}{{len<3}} !{far}{{}}')


def syn(o, n, comm, kind, w, free=False):
    """Synthetic families that isolate one source of growth, over a key of two W-bit fields
    (local preference, then path length). Every advertisement has a symbolic availability
    bit, two symbolic low bits of preference and of length (with `free`, every bit of both),
    and COMM symbolic communities.
      id, inc, reset  A line of N routers, each with its own advertisement competing with the
                      route from its predecessor; edges keep the route (id), lengthen it (inc,
                      routes overflowing W bits are dropped), or set preference to the top
                      value when community 0 is set and lengthen it (reset).
      diamond         N stages s -> a, b -> s'; via a the length grows by one, via b by two
                      unless community 0 is set, so the two paths reconverge correlated.
      fanin           N advertisements into one router.
      corr            fanin whose advertisements share preference and community bits in
                      pairs, so offers are correlated."""
    o.lenw = w
    o.head = (f'fields lp:{w} len:{w} comm:{comm}', 'key -lp +len')
    low = w if free else min(w, 2)

    def ad(r, shared=None):
        av = o.bit(True)
        lp, cb = shared or (o.bits(low), o.bits(comm))
        o.add(f'origin {r} e{av} : lp={blist(lp, w)} len={blist(o.bits(low), w)} comm={blist(cb, comm)}')
        return lp, cb

    def edge(u, v, rules):
        o.add(f'edge {u} {v}')
        for r in rules:
            o.add(r)

    if kind in ('id', 'inc', 'reset'):
        rs = [o.router() for _ in range(n)]
        rule = {'id': ['case true :'], 'inc': ['case true : len+=1'],
                'reset': [f'case comm.0 : lp={2**w - 1} len+=1', 'case true : len+=1']}[kind]
        for i, r in enumerate(rs):
            ad(r)
            if i:
                edge(rs[i - 1], r, rule)
        last = rs[-1]
    elif kind == 'diamond':
        s = o.router()
        ad(s)
        for _ in range(n):
            a, b, t = o.router(), o.router(), o.router()
            edge(s, a, ['case true : len+=1'])
            edge(s, b, ['case true : len+=1'])
            edge(a, t, ['case true :'])
            edge(b, t, ['case comm.0 :', 'case true : len+=1'])
            s = t
        last = s
    else:
        last = o.router()
        prev = None
        for i in range(n):
            r = o.router()
            prev = ad(r, prev if kind == 'corr' and i % 2 else None)
            edge(r, last, ['case true : len+=1'])
    o.add(f'query top some {last}{{lp>={2**w - 1}}}')
    o.add(f'query long some {last}{{len>={min(n, 2**w - 1)}}}')
    o.add(f'query tagged some {last}{{comm.0}}')
    o.add(f'query none no {last}{{}}')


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
    elif fam == 'gr': gr(o, size, comm, odd, next((int(a[3:]) for a in sys.argv[5:] if a.startswith('bg=')), 0))
    elif fam == 'ft': ft(o, size, comm, 'fixed' in sys.argv[5:])
    elif fam == 'syn': syn(o, size, comm, sys.argv[5], int(sys.argv[6]), 'free' in sys.argv[7:])
    else: raise SystemExit(f'unknown family {fam}')
    with open(out, 'w') as f:
        f.write(f'# {" ".join(sys.argv[1:4] + sys.argv[5:])}\n')
        f.write(f'env {o.env}\n{o.head[0]}\n{o.head[1]}\nrouters {o.routers}\n')
        if o.fail:
            f.write('fail ' + ' '.join(f'e{b}' for b in o.fail) + '\n')
        f.write('\n'.join(o.lines) + '\n')


main()
