"""Translates an Internet2 native default-VRF panel into a hybrid-search spec.

Uses symbolic-bgp's compiler and concrete transfer functions for one fixed prefix. The
environment is one of two universes. Under `variants`, each external actor gives one of
`VARIANTS` advertisements (variant 0 is absence), encoded in `WIDTH` bits per actor. Under
`failures`, every actor announces its baseline and each pair of routers with an iBGP session
has one bit, set while the sessions between them are up (IGP resolution is unchanged). Routes are the concrete routes reachable by closing the actors' candidates
under session transfer; every route lives at exactly one router (it records the session it
arrived on), so each router's BGP decision order extends to one global rank order.
Under `links`, every actor announces its baseline and each IS-IS level-2 link has one bit, set
while the link is up; the spec is in the symbolic format and layered (see `links`).

Usage: internet2.py <actors> <out> [prefix] [variants|failures|links] [as-is|hardened]
With an arm, the workload is symbolic-bgp's RouteHijack: chic-re1 also originates the prefix
locally (IGP origin, local preference 100 as-is or 1100 hardened), and the queries ask, per
core, whether it selects no route or a route other than the local one.
Writes the spec text format read by `hybrid_search::scenario::Spec::parse`, with one
BlockToExternal query per egress (the egress exports a route carrying 11537:888) and one
provenance query per egress and actor (the egress exports a route learned from that actor),
and one no-route query per egress (its source router selects no route).
"""

import os
import sys
from itertools import combinations
from dataclasses import replace
from ipaddress import IPv4Network
from pathlib import Path

from symbolic_bgp.internet2_native import _load_internet2_default_vrf
from symbolic_bgp.model import (
    ExternalIngressInput, Ingress, OriginType, Route, _apply_policy, compile_network,
)

# `HYBRID_I2_BASE` names another snapshot of the same layout, such as an edited copy.
BASE = Path(os.environ.get("HYBRID_I2_BASE") or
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


def load(size: int, local: bool = False, every: bool = False):
    """The compiled network for the first `size` actors and each external ingress's input,
    with the RouteHijack local origin at chic-re1 when `local`, and with every resolvable
    egress instead of the BlockToExternal panel's when `every`."""
    configs, isis = BASE / "configs", BASE / "isisTopology.json"
    evidence = _load_internet2_default_vrf(configs, isis, ())[1]
    # The BlockToExternal panel's egresses, plus the first resolvable egress at every other core.
    first: dict[str, str] = {}
    for e in evidence.resolvable_egress_ids:
        first.setdefault(e.split("|")[1], e)
    covered = {e.split("|")[1] for e in EGRESSES}
    egresses = frozenset(EGRESSES) | {e for r, e in first.items() if r not in covered}
    if every:
        egresses = frozenset(evidence.resolvable_egress_ids)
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


def links(net, out, prefix, at, transfer, actor_routes, key) -> None:
    """Writes the layered spec of the `links` universe.

    The lower layer is IS-IS: for every owner core `g` of a route's next hop, one copy of each
    core selects its distance to `g`, the copy of `g` originating distance 0 and the link
    from `a` to `b` adding `a`'s interface cost. Its candidates are the costs of simple paths,
    which include every shortest distance under some set of failed links. The upper layer is
    BGP: each route at a core is one variant per distance its core may have to the route's
    next-hop owner, ranked with that distance as the resolution cost. A session offers a
    variant at the receiver whose distance the receiver's IS-IS copy selects, read through
    selection atoms that encode the index of the selected distance in binary, and offers
    nothing while that copy reaches no distance; an actor's edge does the same at its core.
    A session therefore runs only between cores that both reach the owner, and so reach each
    other.
    """
    evidence = _load_internet2_default_vrf(BASE / "configs", BASE / "isisTopology.json", ())[1]
    cost = {(e.src, e.dst): e.cost for e in evidence.effective_edges}
    assert all(c > 0 for c in cost.values()), "a zero cost admits a distance without a path"
    link = {k: i for i, k in enumerate(sorted({tuple(sorted(k)) for k in cost}))}
    core = {router: router.split("|", 1)[0] for router in net.routers}
    cores = sorted(core.values())
    assert len(cores) == len(net.routers) and set(cores) == {a for a, _ in cost}

    # A next hop's owner is the one core resolving it at cost 0.
    owner = {}
    for r in at:
        found = [core[v] for v in net.routers if net._resolution_cost(v, r) == 0]
        assert len(found) == 1, f"next hop {r.next_hop} has owners {found}"
        owner[r.next_hop] = found[0]

    def own(r):
        return owner[r.next_hop]

    def paths(v, g, seen, acc, found):
        if v == g:
            found.add(acc)
            return found
        for (a, b), c in cost.items():
            if a == v and b not in seen:
                paths(b, g, seen | {b}, acc + c, found)
        return found

    targets = sorted({own(r) for r in at})
    dist = {(g, v): sorted(paths(v, g, {v}, 0, set())) for g in targets for v in cores}
    assert all(dist[own(r), core[at[r]]][0] == net._resolution_cost(at[r], r) for r in at)
    values = sorted(set().union(*dist.values()))
    level = {x: i for i, x in enumerate(values)}

    def rekey(v):
        k = key(at[v[0]], v[0])
        return k[:5] + (v[1],) + k[6:]

    variants = sorted(((r, d) for r in at for d in dist[own(r), core[at[r]]]),
                      key=lambda v: (net.routers.index(at[v[0]]), rekey(v)))
    rank = {v: i for i, v in enumerate(variants)}
    top = max(len(values), len(variants))

    # Nodes: the cores, one source per actor with a candidate, then the IS-IS copies.
    node = {r: i for i, r in enumerate(net.routers)}
    origin = [top] * len(net.routers)
    sources = []
    for dst, variants_of in actor_routes:
        if variants_of[0] is not None:
            sources.append((len(origin), dst, variants_of[0]))
            origin.append(0)
    copy = {}
    for g in targets:
        for v in cores:
            copy[g, v] = len(origin)
            origin.append(level[0] if v == g else top)
    edges = []
    for g in targets:
        for (a, b), c in cost.items():
            entries = [(level[x], level[x + c]) for x in dist[g, b] if x + c in dist[g, a]]
            if entries:
                edges.append((copy[g, b], copy[g, a], [([f"e{link[tuple(sorted((a, b)))]}"], entries)]))

    # Atom `(n, j)`: copy `n` selects a distance whose index plus one has bit `j` set.
    sels = {}

    def atom(n, d, j):
        if (n, j) not in sels:
            sels[n, j] = (len(sels), [level[x] for i, x in enumerate(d) if i + 1 >> j & 1])
        return sels[n, j][0]

    def deliver(src, dst, sent):
        """Adds the edges from node `src` that offer, per sender rank `x`, route `new` at
        router `dst`, one edge per next-hop owner."""
        by: dict[str, list] = {}
        for x, new in sent:
            by.setdefault(own(new), []).append((x, new))
        for o, part in sorted(by.items()):
            n, d = copy[o, core[dst]], dist[o, core[dst]]
            cases = []
            for i, y in enumerate(d):
                guard = [("" if i + 1 >> j & 1 else "!") + f"s{atom(n, d, j)}"
                         for j in range(len(d).bit_length())]
                cases.append((guard, [(x, rank[new, y]) for x, new in part]))
            edges.append((src, node[dst], cases))

    for src, dst, route in sources:
        deliver(src, dst, [(0, route)])
    for session in net.sessions:
        sent = [(r, d, transfer[session.name, r]) for r, d in rank
                if at[r] == session.src and transfer.get((session.name, r)) is not None]
        # The receiver reaches the new next hop's owner, which the sender reaches as well.
        assert all(own(new) in (own(r), core[session.src]) for r, _, new in sent), \
            "a session between cores that may be cut off"
        deliver(node[session.src], session.dst, [(rank[r, d], new) for r, d, new in sent])

    # Variants offered on one edge never compete; any others need distinct keys.
    for a, b in combinations(variants, 2):
        if at[a[0]] == at[b[0]] and (a[0].received_from_session, own(a[0])) != (
                b[0].received_from_session, own(b[0])):
            assert rekey(a) != rekey(b), f"undefined selection at {at[a[0]]}"
    lines = [f"sym bits {len(link)} attrs 0 top {top}", "origin " + " ".join(map(str, origin))]
    lines += [f"sel {n} " + " ".join(map(str, ranks)) for (n, _), (_, ranks) in
              sorted(sels.items(), key=lambda kv: kv[1][0])]
    for src, dst, cases in edges:
        lines.append(f"edge {src} {dst} {len(cases)}")
        lines += ["case " + " ".join(g) + " : " + " ".join(f"{x}>{t}" for x, t in entries)
                  for g, entries in cases]
    named = queries(net, prefix, False)
    for name, router, bad in named:
        ranks = [top] if bad is None else [rank[v] for v in variants if at[v[0]] == router and bad(v[0])]
        lines.append(f"query {name} {node[router]} " + " ".join(map(str, ranks)))
    out.write_text("\n".join(lines) + "\n")
    print(f"actors={len(actor_routes)} routers={len(origin)} routes={len(at)} variants={len(variants)} "
          f"distances={len(values)} atoms={len(sels)} edges={len(edges)} queries={len(named)}")


def main() -> None:
    size, out = int(sys.argv[1]), Path(sys.argv[2])
    prefix = IPv4Network(sys.argv[3] if len(sys.argv) > 3 else "115.114.246.16/29")
    mode = sys.argv[4] if len(sys.argv) > 4 else "variants"
    failures = mode != "variants"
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
    if mode == "links":
        assert arm is None, "the links universe has no local origin"
        return links(net, out, prefix, at, transfer, actor_routes, key)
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
