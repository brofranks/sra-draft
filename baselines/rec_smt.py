#!/usr/bin/env python3
"""Flat Z3 reference for rank-free record specs (see engine/src/net.rs for the format).

Encodes every router's record as a valid Bool plus one bit-vector per field and requires
every router to hold its best offer: the stable-state equations, written independently of
the engine's plan (no relevance, cuts, or iteration).

  rec_smt.py SPEC project [none|BUDGET]   exact environment sets by enumerating environments
  rec_smt.py SPEC decide  [none|BUDGET]   one solver call per query (`no` uses a quantifier)

Output per query: name, kind, mode, sat/unsat, count, FNV-1a hash (project), milliseconds.
"""
import sys, time
import z3


def num(s):
    return int(s)


def env_lit(w):
    pos = not w.startswith('!')
    w = w.lstrip('!')
    if w.startswith('e') and w[1:].isdigit():
        return int(w[1:]), pos
    return None


class Spec:
    def __init__(self, text):
        self.env = 0; self.fields = []; self.width = {}; self.key = []; self.routers = 0
        self.assume = []; self.fail = []; self.origins = []; self.edges = []; self.queries = []
        for raw in text.splitlines():
            line = raw.split('#')[0].strip()
            if not line:
                continue
            head, _, rest = line.partition(' ')
            rest = rest.strip()
            if head == 'env': self.env = num(rest)
            elif head == 'routers': self.routers = num(rest)
            elif head == 'fields':
                for w in rest.split():
                    n, k = w.split(':'); self.fields.append(n); self.width[n] = num(k)
            elif head == 'key':
                self.key = [(w[1:], w[0] == '-') for w in rest.split()]
            elif head == 'assume': self.assume.append(self.guard(rest))
            elif head == 'fail': self.fail = [env_lit(w)[0] for w in rest.split()]
            elif head == 'origin':
                lhs, rhs = rest.split(':', 1)
                parts = lhs.split(None, 1)
                r = num(parts[0]); g = self.guard(parts[1] if len(parts) > 1 else 'true')
                vals = {}
                toks = rhs.replace('[', ' [ ').replace(']', ' ] ').split()
                i = 0
                while i < len(toks):
                    name, _, v = toks[i].partition('=')
                    if v == '' and toks[i + 1] == '[':
                        j = toks.index(']', i)
                        vals[name] = toks[i + 2:j]; i = j + 1
                    else:
                        vals[name] = int(v); i += 1
                self.origins.append((r, g, vals))
            elif head == 'edge':
                s, d = map(num, rest.split()); self.edges.append((s, d, []))
            elif head == 'case':
                g, a = rest.split(':', 1)
                a = a.strip()
                self.edges[-1][2].append((self.guard(g), None if a == 'drop' else a.split()))
            elif head == 'query':
                parts = rest.split(None, 2)
                body = parts[2] if len(parts) > 2 else 'true'
                dnf = [[self.atom(w) for w in t.split() if w != 'true'] for t in body.split('|')]
                self.queries.append((parts[0], parts[1] == 'no', dnf))
            else:
                raise SystemExit(f'unknown item {head}')

    def guard(self, s):
        return [[w for w in t.split() if w != 'true'] for t in s.split('|')]

    def atom(self, w):
        holds = not w.startswith('!')
        w = w.lstrip('!')
        r, tests = w.split('{')
        tests = [t for t in tests.rstrip('}').split(',') if t]
        return int(r), tests, holds


class Enc:
    def __init__(self, sp):
        self.sp = sp
        self.e = [z3.Bool(f'e{i}') for i in range(sp.env)]
        self.st = [(z3.Bool(f'v{r}'), {f: z3.BitVec(f'r{r}_{f}', sp.width[f]) for f in sp.fields})
                   for r in range(sp.routers)]

    def test(self, rec, w):
        el = env_lit(w)
        if el:
            return self.e[el[0]] if el[1] else z3.Not(self.e[el[0]])
        pos = not w.startswith('!')
        w = w.lstrip('!')
        if '.' in w:
            f, i = w.split('.')
            x = z3.Extract(int(i), int(i), rec[1][f]) == 1
            return x if pos else z3.Not(x)
        for op in ('!=', '>=', '=', '<'):
            if op in w:
                f, k = w.split(op)
                x, k = rec[1][f], int(k)
                if k >= 1 << self.sp.width[f]:
                    return {'!=': True, '>=': False, '=': False, '<': True}[op]
                return {'!=': x != k, '>=': z3.UGE(x, k), '=': x == k, '<': z3.ULT(x, k)}[op]
        raise SystemExit(f'bad test {w}')

    def guard(self, rec, g):
        return z3.Or([z3.And([self.test(rec, w) for w in t]) for t in g])

    def update(self, rec, upds):
        f = dict(rec[1]); ok = []
        for u in upds:
            if '+=' in u:
                n, k = u.split('+='); k = int(k); w = self.sp.width[n]
                wide = z3.ZeroExt(1, f[n]) + k if k < (1 << w) else None
                ok.append(z3.ULT(wide, 1 << w) if wide is not None else False)
                f[n] = f[n] + (k % (1 << w))
            else:
                lhs, k = u.split('='); k = int(k)
                if '.' in lhs:
                    n, i = lhs.split('.'); i = int(i)
                    m = z3.BitVecVal(1 << i, self.sp.width[n])
                    f[n] = (f[n] | m) if k else (f[n] & ~m)
                else:
                    f[lhs] = z3.BitVecVal(k, self.sp.width[lhs])
        return f, z3.And(ok) if ok else True

    def transfer(self, rec, cases):
        out_v = False
        out_f = {n: z3.BitVecVal(0, self.sp.width[n]) for n in self.sp.fields}
        rest = rec[0]
        for g, a in cases:
            gg = self.guard(rec, g)
            hit = z3.And(rest, gg)
            rest = z3.And(rest, z3.Not(gg))
            if a is None:
                continue
            f, ok = self.update(rec, a)
            take = z3.And(hit, ok)
            out_v = z3.Or(take, out_v)
            out_f = {n: z3.If(take, f[n], out_f[n]) for n in self.sp.fields}
        return out_v, out_f

    def origin(self, g, vals):
        v = self.guard(None, g)
        f = {}
        for n in self.sp.fields:
            w = self.sp.width[n]; x = vals.get(n, 0)
            if isinstance(x, int):
                f[n] = z3.BitVecVal(x, w)
            else:
                bits = []
                for b in x:
                    if b in ('0', '1'):
                        bits.append(z3.BitVecVal(int(b), 1))
                    else:
                        i, pos = env_lit(b)
                        lit = self.e[i] if pos else z3.Not(self.e[i])
                        bits.append(z3.If(lit, z3.BitVecVal(1, 1), z3.BitVecVal(0, 1)))
                f[n] = z3.Concat(list(reversed(bits))) if w > 1 else bits[0]
        return v, f

    def better(self, x, y):
        res = False; eq = True
        for n, high in self.sp.key:
            a, b = x[1][n], y[1][n]
            lt = z3.UGT(a, b) if high else z3.ULT(a, b)
            res = z3.Or(res, z3.And(eq, lt)); eq = z3.And(eq, a == b)
        return res

    def stability(self):
        cons = []
        for r in range(self.sp.routers):
            offers = [self.origin(g, vals) for (o, g, vals) in self.sp.origins if o == r]
            offers += [self.transfer(self.st[s], cases) for (s, d, cases) in self.sp.edges if d == r]
            bv, bf = False, {n: z3.BitVecVal(0, self.sp.width[n]) for n in self.sp.fields}
            first = True
            for ov, of in offers:
                if first:
                    bv, bf = ov, of; first = False; continue
                take = z3.And(ov, z3.Or(z3.Not(bv), self.better((ov, of), (bv, bf))))
                bv = z3.Or(take, bv)
                bf = {n: z3.If(take, of[n], bf[n]) for n in self.sp.fields}
            v, f = self.st[r]
            cons.append(v == bv)
            cons.append(z3.Implies(v, z3.And([f[n] == bf[n] for n in self.sp.fields])))
        return cons

    def query(self, dnf):
        terms = []
        for t in dnf:
            lits = []
            for r, tests, holds in t:
                x = z3.And([self.st[r][0]] + [self.test(self.st[r], w) for w in tests])
                lits.append(x if holds else z3.Not(x))
            terms.append(z3.And(lits))
        return z3.Or(terms)

    def admitted(self, budget):
        h = [self.guard(None, g) for g in self.sp.assume]
        if budget is not None:
            h.append(z3.Sum([z3.If(self.e[i], 0, 1) for i in self.sp.fail]) <= budget)
        return z3.And(h)


def fnv(xs):
    h = 0xcbf29ce484222325
    for x in xs:
        for b in x.to_bytes(8, 'little'):
            h ^= b; h = (h * 0x100000001b3) & 0xffffffffffffffff
    return h


def main():
    sp = Spec(open(sys.argv[1]).read())
    mode = sys.argv[2]
    budget = None if len(sys.argv) < 4 or sys.argv[3] == 'none' else int(sys.argv[3])
    only = sys.argv[4] if len(sys.argv) > 4 else None
    en = Enc(sp)
    g = en.stability()
    h = en.admitted(budget)
    hs = z3.Solver(); hs.add(h)
    admitted = None
    for name, no, dnf in sp.queries:
        if only and name != only:
            continue
        t = time.time()
        q = en.query(dnf)
        if mode == 'project':
            if admitted is None:
                admitted = [x for x in range(1 << sp.env)
                            if hs.check([en.e[i] if x >> i & 1 else z3.Not(en.e[i]) for i in range(sp.env)]) == z3.sat]
            s = z3.Solver(); s.add(g); s.add(q)
            r = [x for x in admitted
                 if s.check([en.e[i] if x >> i & 1 else z3.Not(en.e[i]) for i in range(sp.env)]) == z3.sat]
            if no:
                rs = set(r); r = [x for x in admitted if x not in rs]
            ms = (time.time() - t) * 1e3
            print(f'{name}\t{"no" if no else "some"}\tproject\t{"sat" if r else "unsat"}\t{len(r)}\t{fnv(r):016x}\t{ms:.1f}', flush=True)
        else:
            s = z3.Solver(); s.add(h)
            if no:
                svars = [x for v, f in en.st for x in [v] + list(f.values())]
                s.add(z3.ForAll(svars, z3.Not(z3.And(g + [q]))))
            else:
                s.add(g); s.add(q)
            res = s.check()
            ms = (time.time() - t) * 1e3
            print(f'{name}\t{"no" if no else "some"}\tdecide\t{res}\t-\t-\t{ms:.1f}', flush=True)


main()
