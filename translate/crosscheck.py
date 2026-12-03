"""Checks a translated spec against symbolic-bgp's synchronous simulation.

For sampled environments (one advertisement variant per actor, or a set of failed iBGP router
pairs with every actor at its baseline), simulates the compiled network
directly and evaluates the spec synchronously, then compares every query.

Usage: crosscheck.py <actors> <spec> <samples> [prefix] [variants|failures] [as-is|hardened]
"""

import random
import sys
from ipaddress import IPv4Network
from pathlib import Path

from symbolic_bgp.model import (
    ConvergesBy, IngressInput, OriginType, SimulationStatus, _simulate_compiled,
)

sys.path.insert(0, str(Path(__file__).parent))
from internet2 import ARMS, LOCAL, VARIANTS, WIDTH, load, pair_bits, queries  # noqa: E402


def spec_sync(text: str, env: int) -> list[int]:
    lines = [l.split() for l in text.splitlines()]
    top = int(lines[0][3])
    origin = [int(x) for x in lines[1][1:]]
    edges, i = [], 2
    while lines[i][0] == "edge":
        src, dst, n = map(int, lines[i][1:])
        cases = [(int(c[1]), int(c[2]), [int(x) for x in c[3:]]) for c in lines[i + 1 : i + 1 + n]]
        edges.append((src, dst, cases))
        i += 1 + n
    state = [top] * len(origin)
    for _ in range(4 * len(origin) + 4):
        new = list(origin)
        for src, dst, cases in edges:
            for mask, bits, table in cases:
                if env & mask == bits:
                    new[dst] = min(new[dst], table[state[src]])
                    break
        if new == state:
            return state
        state = new
    raise AssertionError("spec did not converge")


def main() -> None:
    size, spec, samples = int(sys.argv[1]), Path(sys.argv[2]), int(sys.argv[3])
    prefix = IPv4Network(sys.argv[4] if len(sys.argv) > 4 else "115.114.246.16/29")
    failures = len(sys.argv) > 5 and sys.argv[5] == "failures"
    arm = sys.argv[6] if len(sys.argv) > 6 else None
    net, base = load(size, arm is not None)
    local = {LOCAL: IngressInput(True, ARMS[arm], 0, False, OriginType.IGP)} if arm else {}
    pairs = pair_bits(net)
    incoming = dict(net.incoming)
    names = [e.ingress for e in net.external_ingresses]
    text = spec.read_text()
    rows = {l.split()[1]: l.split()[2:] for l in text.splitlines() if l.startswith("query")}
    rng = random.Random(1)
    pick = (1 << WIDTH) - 1
    width = len(set(pairs.values())) if failures else len(names) * WIDTH
    # Failure environments clear at most three bits; variant environments are uniform.
    envs = [0, (1 << width) - 1] + [
        (1 << width) - 1 - sum(1 << b for b in rng.sample(range(width), rng.randrange(1, 4)))
        if failures else rng.getrandbits(width) for _ in range(samples)]
    hits = 0
    for env in envs:
        if failures:
            inputs = base | local
            up = {r: tuple(s for s in ss if env >> pairs[s.src, s.dst] & 1) for r, ss in incoming.items()}
            object.__setattr__(net, "incoming", up)
        else:
            inputs = {n: VARIANTS[env >> a * WIDTH & pick](base[n]) for a, n in enumerate(names)} | local
        result = _simulate_compiled(net, prefix, inputs, ConvergesBy(4 * len(net.routers) + 4))
        assert result.status == SimulationStatus.CONVERGED
        final = result.trace[-1]
        ranks = spec_sync(text, env)
        for name, router, bad in queries(net, prefix, arm is not None):
            route = final.routes[net.routers.index(router)]
            truth = route is None if bad is None else route is not None and bad(route)
            v, ranks_bad = int(rows[name][0]), {int(x) for x in rows[name][1:]}
            assert truth == (ranks[v] in ranks_bad), f"env {env:#x} {name}: {truth} vs {ranks[v]}"
            hits += truth
    print(f"ok: {len(envs)} environments x {len(rows)} queries agree; {hits} violations seen")


main()
