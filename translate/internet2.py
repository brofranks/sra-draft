"""Translates an Internet2 native default-VRF panel into a hybrid-search spec.

Uses symbolic-bgp's compiler and concrete transfer functions for one fixed prefix. The
environment is one of two universes. Under `variants`, each external actor gives one of
`VARIANTS` advertisements (variant 0 is absence), encoded in `WIDTH` bits per actor. Under
`failures`, every actor announces its baseline and each pair of routers with an iBGP session
has one bit, set while the sessions between them are up (IGP resolution is unchanged). Routes are the concrete routes reachable by closing the actors' candidates
under session transfer; every route lives at exactly one router (it records the session it
arrived on), so each router's BGP decision order extends to one global rank order.

Usage: internet2.py <actors> <out> [prefix] [variants|failures] [as-is|hardened]
With an arm, the workload is symbolic-bgp's RouteHijack: chic-re1 also originates the prefix
locally (IGP origin, local preference 100 as-is or 1100 hardened), and the queries ask, per
core, whether it selects no route or a route other than the local one.
Writes the spec text format read by `hybrid_search::scenario::Spec::parse`, with one
BlockToExternal query per egress (the egress exports a route carrying 11537:888) and one
provenance query per egress and actor (the egress exports a route learned from that actor),
and one no-route query per egress (its source router selects no route).
"""

import sys
from dataclasses import replace
from ipaddress import IPv4Network
from pathlib import Path

from symbolic_bgp.internet2_native import _load_internet2_default_vrf
from symbolic_bgp.model import (
    ExternalIngressInput, Ingress, OriginType, Route, _apply_policy, compile_network,
)

BASE = Path(
    "/repos/workspaces/symrib/experiments/change-zone/artifacts/cohorts/"
    "native-re1-current-20260724-r2/inputs/baseline"
)
BTE = "11537:888"
EGRESSES = (
    "ebgp-egress|newy-re1|default|10.11.1.17|4755",
    "ebgp-egress|chic-re1|default|128.223.51.102|6447",
    "ebgp-egress|chic-re1|default|128.223.51.108|6447",
    "ebgp-egress|chic-re1|default|207.75.164.213|65535",
    "ebgp-egress|chic-re1|default|207.75.164.233|65535",
)
LOCAL = "local-origin|chic-re1|default|ipv4"
ARMS = {"as-is": 100, "hardened": 1100}
# Advertisement variants of an actor's baseline input; absence is variant 0.
VARIANTS = (
    lambda a: ExternalIngressInput(False),
    lambda a: a,
    lambda a: replace(a, as_path=a.as_path + a.as_path[-1:] * 2),
    lambda a: replace(a, origin=OriginType.IGP),
)
WIDTH = (len(VARIANTS) - 1).bit_length()


def load(size: int, local: bool = False):
    """The compiled network for the first `size` actors and each external ingress's input,
    with the RouteHijack local origin at chic-re1 when `local`."""
    configs, isis = BASE / "configs", BASE / "isisTopology.json"
    evidence = _load_internet2_default_vrf(configs, isis, ())[1]
    # The BlockToExternal panel's egresses, plus the first resolvable egress at every other core.
    first: dict[str, str] = {}
    for e in evidence.resolvable_egress_ids:
        first.setdefault(e.split("|")[1], e)
    covered = {e.split("|")[1] for e in EGRESSES}
    egresses = frozenset(EGRESSES) | {e for r, e in first.items() if r not in covered}
    workload, _ = _load_internet2_default_vrf(configs, isis, evidence.actor_order[:size], egresses)
    network = workload.network
    if local:
        network = replace(network, ingresses=(Ingress(LOCAL, "chic-re1|default|ipv4"),))
    net = compile_network(network, workload.resolver, community_seeds=(BTE,))
    return net, dict(zip((e.ingress for e in net.external_ingresses), workload.inputs, strict=True))


def queries(net, prefix, hijack):
    """Each query's name, router, and predicate on its selected route (None: no route)."""
    def exported(egress, route):
        return net._export_candidate(prefix, route, egress)

    if hijack:
        return [q for router in net.routers for q in (
            (f"none:{router}", router, None),
            (f"foreign:{router}", router, lambda r: r.ingress != LOCAL))]
    out = []
    for g in net.external_egresses:
        out.append((f"none:{g.name}", g.src, None))
        out.append((f"bte:{g.name}", g.src, lambda r, g=g: (a := exported(g, r)) is not None
                    and BTE in a.communities))
        for e in net.external_ingresses:
            out.append((f"from:{e.ingress}:{g.name}", g.src, lambda r, g=g, e=e:
                        r.ingress == e.ingress and exported(g, r) is not None))
    return out


def pair_bits(net) -> dict[tuple[str, str], int]:
    """One bit per unordered pair of routers joined by an iBGP session, keyed both ways."""
    pairs = sorted({tuple(sorted((s.src, s.dst))) for s in net.sessions})
    return {k: i for i, (a, b) in enumerate(pairs) for k in ((a, b), (b, a))}


def main() -> None:
    size, out = int(sys.argv[1]), Path(sys.argv[2])
    prefix = IPv4Network(sys.argv[3] if len(sys.argv) > 3 else "115.114.246.16/29")
    failures = len(sys.argv) > 4 and sys.argv[4] == "failures"
    arm = sys.argv[5] if len(sys.argv) > 5 else None
    net, inputs = load(size, arm is not None)
    choices = VARIANTS[1:2] if failures else VARIANTS[1:]

    # Close the actors' variant candidates under session transfer.
    at: dict[object, str] = {}
    actor_routes = []
    work = []
    for edge in net.external_ingresses:
        variants = [net.external_candidate(prefix, edge.name, v(inputs[edge.ingress]))
                    for v in choices]
        actor_routes.append((edge.dst, variants))
        for route in variants:
            if route is not None and route not in at:
                at[route] = edge.dst
                work.append(route)
    actors = len(actor_routes)
    if arm:
        # The local origin's route, built as symbolic-bgp's `_next_route` builds it.
        ingress = net.ingresses[0]
        route = net._resolve_candidate(ingress.router, _apply_policy(net, prefix, Route(
            ingress=LOCAL, local_preference=ARMS[arm], med=0, med_present=False,
            neighbor_as=None, as_path=ingress.as_path, received_from_session=None,
            next_hop=None, origin=OriginType.IGP, communities=ingress.communities,
        ), ingress.policy).route)
        actor_routes.append((ingress.router, [route]))
        at[route] = ingress.router
        work.append(route)
    transfer: dict[tuple[str, object], object] = {}
    while work:
        route = work.pop()
        for session in net.sessions:
            if session.src != at[route]:
                continue
            new = net._session_candidate(prefix, route, session)
            transfer[session.name, route] = new
            if new is not None and new not in at:
                assert new.received_from_session == session.name
                at[new] = session.dst
                work.append(new)

    # Per-router decision keys; refuse orders the key cannot represent.
    def key(router, r):
        return (
            -r.local_preference,
            r.as_path_length,
            r.origin.preference,
            r.med,
            net._source_class(r),
            net._resolution_cost(router, r),
            len(r.cluster_list),
            0 if r.originator_id is None else int(r.originator_id),
            net._peer_address(r),
        )

    routes = sorted(at, key=lambda r: (net.routers.index(at[r]), key(at[r], r)))
    for a in routes:
        for b in routes:
            # One arrival edge offers one route at a time, so only routes from different
            # edges compete; ties among one edge's routes are ordered arbitrarily.
            if at[a] != at[b] or a.received_from_session == b.received_from_session:
                continue
            ka, kb = key(at[a], a), key(at[b], b)
            assert ka != kb, f"undefined selection at {at[a]}:\n{a}\n{b}"
            if ka[:3] == kb[:3] and a.neighbor_as != b.neighbor_as:
                assert a.med == b.med, f"MED across neighbor ASes at {at[a]}"
            assert net.select_route(at[a], [a, b]) == (a if ka < kb else b)
    rank = {r: i for i, r in enumerate(routes)}
    top = len(routes)

    # Routers are the cores, then one source node per actor with some candidate. A source
    # selects rank 0 and its edge maps rank 0 to the candidate of the variant its bits choose.
    node = {r: i for i, r in enumerate(net.routers)}
    lines = []
    edges = []
    origin = [top] * len(net.routers)
    for a, (dst, variants) in enumerate(actor_routes):
        if all(r is None for r in variants):
            continue
        origin.append(0)
        cases = []
        for j, route in enumerate(variants, 1):
            if route is not None:
                table = [top] * (top + 1)
                table[0] = rank[route]
                cube = (0, 0) if failures or a == actors else ((1 << WIDTH) - 1 << a * WIDTH, j << a * WIDTH)
                cases.append((*cube, table))
        edges.append((len(origin) - 1, node[dst], cases))
    pairs = pair_bits(net)
    for session in net.sessions:
        table = [top] * (top + 1)
        for r in routes:
            if (session.name, r) in transfer and transfer[session.name, r] is not None:
                table[rank[r]] = rank[transfer[session.name, r]]
        if any(t != top for t in table):
            bit = 1 << pairs[session.src, session.dst] if failures else 0
            edges.append((node[session.src], node[session.dst], [(bit, bit, table)]))
    lines.append(f"bits {len(set(pairs.values())) if failures else actors * WIDTH} top {top}")
    lines.append("origin " + " ".join(map(str, origin)))
    for src, dst, cases in edges:
        lines.append(f"edge {src} {dst} {len(cases)}")
        for mask, bits, table in cases:
            lines.append(f"case {mask} {bits} " + " ".join(map(str, table)))
    named = queries(net, prefix, arm is not None)
    for name, router, bad in named:
        ranks = [top] if bad is None else [rank[r] for r in routes if at[r] == router and bad(r)]
        lines.append(f"query {name} {node[router]} " + " ".join(map(str, ranks)))
    out.write_text("\n".join(lines) + "\n")
    print(f"actors={len(actor_routes)} routers={len(origin)} routes={top} edges={len(edges)} "
          f"queries={len(named)}")


if __name__ == "__main__":
    main()
