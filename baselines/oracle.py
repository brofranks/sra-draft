"""Answers every query of an increasing spec by enumerating its admitted environments.

Usage: `python3 oracle.py <spec> <budget|none>`. Reads either spec format, without attribute
bits, predicates, assumptions, or injections. Per environment with at most `budget` failure
bits clear, it computes the one stable state by synchronous rounds from no routes, checks that
every router selects its best offer there, and records which queries hold. It shares no code
or encoding with the engine; its only assumption is that the spec is increasing, so that the
rounds reach the unique stable state. Prints `envs=`, `ms=`, and `answers=` in query order.
"""

import itertools
import sys
import time


def parse(text):
    """The routers' origins, top, failure bits, edges as (src, dst, cases), and queries."""
    lines = [l.split() for l in text.splitlines() if l.strip()]
    sym = lines[0][0] == "sym"
    top, origin, fail, edges, queries = None, None, None, [], []
    for w in lines:
        k = w[0]
        if k == "sym":
            assert w[4] == "0", "attribute bits are not supported"
            bits, top = int(w[2]), int(w[6])
        elif k == "bits":
            bits, top = int(w[1]), int(w[3])
        elif k == "origin":
            origin = [int(x) for x in w[1:]]
        elif k == "fail":
            fail = [int(x) for x in w[1:]]
        elif k == "order":
            pass
        elif k == "edge":
            edges.append((int(w[1]), int(w[2]), []))
        elif k == "case" and sym:
            c = w.index(":")
            guard = []
            for t in " ".join(w[1:c]).split("|"):
                term = []
                for x in t.split():
                    neg = x.startswith("!")
                    x = x.lstrip("!")
                    assert x[0] == "e", "only environment literals are supported"
                    term.append((int(x[1:]), not neg))
                guard.append(term)
            table = [top] * (top + 1)
            entries = w[c + 1:]
            if not entries or ">" in entries[0]:
                for e in entries:
                    x, t = e.split(">")
                    assert ";" not in t
                    table[int(x)] = int(t)
            else:
                table = [int(x) for x in entries]
            edges[-1][2].append((guard, table))
        elif k == "case":
            mask, val = int(w[1]), int(w[2])
            lits = [(i, (val >> i) & 1 == 1) for i in range(bits) if (mask >> i) & 1]
            edges[-1][2].append(([lits], [int(x) for x in w[3:]]))
        elif k == "query":
            assert ":" not in w, "attribute literals are not supported"
            assert not {"no", "&", "|"} & set(w[2:]) and w[2][0] != "!", "only one positive atom is supported"
            queries.append((int(w[2]), set(int(x) for x in w[3:])))
        else:
            raise ValueError("unsupported spec line " + k)
    if fail is None:
        fail = list(range(bits))
    return bits, top, origin, fail, edges, queries


def holds(guard, env):
    return any(all(env[i] == b for i, b in term) for term in guard)


def settle(top, origin, edges, env):
    """The stable state of `env`, by synchronous rounds from no routes."""
    live = [(s, d, [t for g, t in cases if holds(g, env)]) for s, d, cases in edges]
    live = [(s, d, ts) for s, d, ts in live if ts]
    state = [top] * len(origin)
    for _ in range(len(origin) * (top + 1) + 2):
        best = list(origin)
        for s, d, ts in live:
            for t in ts:
                best[d] = min(best[d], t[state[s]])
        if best == state:
            return state
        state = best
    raise AssertionError("rounds did not settle; the spec is not increasing")


def main():
    path, budget = sys.argv[1], sys.argv[2]
    bits, top, origin, fail, edges, queries = parse(open(path).read())
    start = time.time()
    k = len(fail) if budget == "none" else int(budget)
    hit = [False] * len(queries)
    envs = 0
    for n in range(k + 1):
        for down in itertools.combinations(fail, n):
            env = [True] * bits
            for i in down:
                env[i] = False
            state = settle(top, origin, edges, env)
            envs += 1
            for j, (v, bad) in enumerate(queries):
                hit[j] = hit[j] or state[v] in bad
    ms = (time.time() - start) * 1e3
    print("envs=%d ms=%.0f answers=%s" % (envs, ms, "".join("1" if h else "0" for h in hit)))


if __name__ == "__main__":
    main()
