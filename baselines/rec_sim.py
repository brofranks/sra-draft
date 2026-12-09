#!/usr/bin/env python3
"""Concrete simulation reference for rank-free record specs.

For every admitted environment, runs BGP-style synchronous rounds from "no routes" until no
router changes, then evaluates each query on the reached state. This follows the routing
process rather than any equation encoding, so it is independent of both the engine and
`rec_smt.py`. It is exact for networks with a unique stable state (every cycle passes only
worsening edges). Elsewhere rounds may oscillate (reported as `nofix`) or settle on one of
several stable states, so it is only a reference where the engine's plan has no cut.

  rec_sim.py SPEC [none|BUDGET] [QUERY]

Output per query: name, kind, `project`, sat/unsat, count, FNV-1a hash, milliseconds.
"""
import sys, time

from rec_spec import Spec, env_lit

NONE = None


def lit(w, env):
    i, pos = env_lit(w)
    return env[i] == pos


class Sim:
    def __init__(self, sp):
        self.sp = sp
        self.into = [[] for _ in range(sp.routers)]
        for s, d, cases in sp.edges:
            self.into[d].append((s, cases))

    def test(self, rec, w, env):
        if env_lit(w):
            return lit(w, env)
        pos = not w.startswith('!')
        w = w.lstrip('!')
        if '.' in w:
            f, i = w.split('.')
            x = rec[f] >> int(i) & 1 == 1
            return x == pos
        for op in ('!=', '>=', '=', '<'):
            if op in w:
                f, k = w.split(op)
                x, k = rec[f], int(k)
                return {'!=': x != k, '>=': x >= k, '=': x == k, '<': x < k}[op]
        raise SystemExit(f'bad test {w}')

    def guard(self, rec, g, env):
        return any(all(self.test(rec, w, env) for w in t) for t in g)

    def transfer(self, rec, cases, env):
        if rec is NONE:
            return NONE
        for g, a in cases:
            if not self.guard(rec, g, env):
                continue
            if a is None:
                return NONE
            out = dict(rec)
            for u in a:
                if '+=' in u:
                    n, k = u.split('+=')
                    out[n] = out[n] + int(k)
                    if out[n] >= 1 << self.sp.width[n]:
                        return NONE
                else:
                    lhs, k = u.split('=')
                    if '.' in lhs:
                        n, i = lhs.split('.')
                        m = 1 << int(i)
                        out[n] = out[n] | m if int(k) else out[n] & ~m
                    else:
                        out[lhs] = int(k)
            return out
        return NONE

    def origin(self, g, vals, env):
        if not self.guard({}, g, env):
            return NONE
        rec = {}
        for n in self.sp.fields:
            x = vals.get(n, 0)
            if isinstance(x, list):
                x = sum((b == '1' or (b not in ('0', '1') and lit(b, env))) << i for i, b in enumerate(x))
            rec[n] = x
        return rec

    def key(self, rec):
        return tuple(-rec[n] if high else rec[n] for n, high in self.sp.key)

    def best(self, offers):
        """The first offer with the smallest key: lower keys are preferred."""
        best = NONE
        for o in offers:
            if o is not NONE and (best is NONE or self.key(o) < self.key(best)):
                best = o
        return best

    def run(self, env):
        sp = self.sp
        state = [NONE] * sp.routers
        for _ in range(4 * sp.routers + 64):
            nxt = []
            for v in range(sp.routers):
                offers = [self.origin(g, vals, env) for (o, g, vals) in sp.origins if o == v]
                offers += [self.transfer(state[s], cases, env) for (s, cases) in self.into[v]]
                nxt.append(self.best(offers))
            if nxt == state:
                return state
            state = nxt
        return None

    def holds(self, state, dnf, env):
        def atom(r, tests, pos):
            rec = state[r]
            x = rec is not NONE and all(self.test(rec, w, env) for w in tests)
            return x == pos
        return any(all(atom(*a) for a in t) for t in dnf)


def fnv(xs):
    h = 0xcbf29ce484222325
    for x in xs:
        for b in x.to_bytes(8, 'little'):
            h ^= b; h = (h * 0x100000001b3) & 0xffffffffffffffff
    return h


def main():
    sp = Spec(open(sys.argv[1]).read())
    budget = None if len(sys.argv) < 3 or sys.argv[2] == 'none' else int(sys.argv[2])
    only = sys.argv[3] if len(sys.argv) > 3 else None
    sim = Sim(sp)
    t = time.time()
    states = {}
    for x in range(1 << sp.env):
        env = [x >> i & 1 == 1 for i in range(sp.env)]
        if not all(sim.guard({}, g, env) for g in sp.assume):
            continue
        if budget is not None and sum(not env[i] for i in sp.fail) > budget:
            continue
        states[x] = (env, sim.run(env))
    base = (time.time() - t) * 1e3
    for name, no, dnf in sp.queries:
        if only and name != only:
            continue
        t = time.time()
        if any(s is None for _, s in states.values()):
            print(f'{name}\t{"no" if no else "some"}\tproject\tnofix\t-\t-\t-', flush=True)
            continue
        r = [x for x, (env, s) in states.items() if sim.holds(s, dnf, env) != no]
        ms = base + (time.time() - t) * 1e3
        print(f'{name}\t{"no" if no else "some"}\tproject\t{"sat" if r else "unsat"}\t{len(r)}\t{fnv(r):016x}\t{ms:.1f}', flush=True)


if __name__ == '__main__':
    main()
