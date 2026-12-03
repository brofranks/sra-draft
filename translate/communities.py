"""Translates an Internet2 panel into a symbolic spec with symbolic input communities.

The environment has, per external actor, an availability bit and one input bit per community
atom of symbolic-bgp's compiled domain (`compile_network(...).community_domain`): the actor
advertises its baseline route (AS path, origin, MED, next hop) carrying exactly the atoms whose
bits are set. Under `bte`, the BlockToExternal input assumption leaves 11537:888 out of every
input. Each route's communities are the spec's attribute bits (one per atom); its other
attributes are concrete and ranked as in `internet2.py`.

Policies read communities only through `_apply_policy`, so an edge's transfer depends on the
atoms its policies read. For each edge the translator enumerates every assignment of those
atoms, runs symbolic-bgp's concrete transfer (`external_candidate`, `_session_candidate`, or
`_export_candidate`) on every route at the sender, records each atom as kept, set, or cleared,
and merges assignments with equal outcomes into disjoint cubes. Atoms the policies do not read
are present in the evaluated route, so a policy that replaces the community set clears them.

Every external egress is a router of its own whose one candidate is the export to it.
Queries: under `bte`, per egress, `bte:<egress>` (the exported route carries 11537:888) and
`none:<egress>` (nothing is exported); under `hijack-as-is` / `hijack-hardened`, symbolic-bgp's
RouteHijack local origin at chic-re1 and, per core, `none:<core>` and `foreign:<core>`.

Usage: communities.py <actors> <out> [prefix] [bte|hijack-as-is|hijack-hardened]
       communities.py <actors> <out> [prefix] [mode] --check <samples>
With `--check`, the spec already at <out> is evaluated by synchronous rounds in sampled
environments and compared on every query with symbolic-bgp's own simulation.
"""

import itertools
import random
import sys
from dataclasses import replace
from ipaddress import IPv4Network
from pathlib import Path

from symbolic_bgp.model import (
    ConvergesBy, ExternalIngressInput, IngressInput, OriginType, Route, SimulationStatus,
    _apply_policy,
    _simulate_compiled,
)
from symbolic_bgp.policy import _policy_requirements

sys.path.insert(0, str(Path(__file__).parent))
from internet2 import ARMS, BTE, LOCAL, load  # noqa: E402


def relevant(net, *policies):
    """The atom indices the policies read or write by name."""
    dom = net.community_domain
    out = set()
    for policy in policies:
        if policy is None:
            continue
        req = _policy_requirements(policy)
        out |= {dom.atom_index[c] for c in req.communities if c in dom.atom_index}
        for p in req.community_predicates:
            out |= set(dom.predicate_indices[p])
    return sorted(out)


def shape(route):
    return None if route is None else replace(route, communities=frozenset())


class Universe:
    """The translated network: nodes, environment bits, routes, and edge outcomes."""

    def __init__(self, size, prefix, mode):
        self.prefix, self.mode = prefix, mode
        hijack = mode.startswith("hijack")
        self.net, self.inputs = load(size, hijack)
        net = self.net
        self.atoms = net.community_domain.atoms
        self.bte = net.community_domain.atom_index[BTE]
        self.actors = [e for e in net.external_ingresses]
        # Environment bits: availability per actor, then input bits per allowed (actor, atom).
        self.avail = {a: a for a in range(len(self.actors))}
        allowed = [j for j in range(len(self.atoms)) if mode != "bte" or j != self.bte]
        self.input = {}
        for j in allowed:
            for a in range(len(self.actors)):
                self.input[a, j] = len(self.avail) + len(self.input)
        self.bits = len(self.avail) + len(self.input)
        # Nodes: cores, then one source per actor, the local origin when hijacking, then egresses.
        self.cores = list(net.routers)
        self.node = {r: i for i, r in enumerate(self.cores)}
        self.source = {a: len(self.cores) + a for a in range(len(self.actors))}
        n = len(self.cores) + len(self.actors)
        self.local = None
        if hijack:
            ingress = net.ingresses[0]
            self.local = net._resolve_candidate(ingress.router, _apply_policy(net, prefix, Route(
                ingress=LOCAL, local_preference=ARMS[mode.split("-", 1)[1]], med=0,
                med_present=False, neighbor_as=None, as_path=ingress.as_path,
                received_from_session=None, next_hop=None, origin=OriginType.IGP,
                communities=ingress.communities,
            ), ingress.policy).route)
            self.local_node = n
            n += 1
        self.egress = {g.name: n + i for i, g in enumerate(net.external_egresses)}

    def transfers(self):
        """Per edge: (src node, dst node, fn(route) -> route, the shapes at the sender, read
        atoms, extra environment literals), closing the route shapes under session transfer."""
        net, prefix = self.net, self.prefix
        at = {}  # shape -> node
        work = []

        def add(route, node):
            s = shape(route)
            if s is not None and s not in at:
                at[s] = node
                work.append(s)

        # Seeds: each actor's import of its baseline under every assignment of the atoms read.
        actor_edges = []
        for a, edge in enumerate(self.actors):
            base = self.inputs[edge.ingress]
            fn = (lambda route, edge=edge, base=base:
                  self.net.external_candidate(prefix, edge.name, replace(base, communities=route.communities)))
            read = relevant(net, edge.import_policy)
            seed = Route(ingress="input", local_preference=0, med=0, med_present=False,
                         neighbor_as=None, as_path=(), received_from_session=None, next_hop=None,
                         origin=OriginType.IGP)
            for out in self.evaluate(fn, seed, read):
                add(out, self.node[edge.dst])
            actor_edges.append((self.source[a], self.node[edge.dst], fn, [seed], read, [(a, True)]))
        if self.local is not None:
            add(self.local, self.node[net.ingresses[0].router])
        sessions = []
        while work:
            s = work.pop()
            for session in net.sessions:
                if session.src != self.cores[at[s]]:
                    continue
                fn = lambda route, session=session: self.net._session_candidate(prefix, route, session)
                for out in self.evaluate(fn, s, relevant(net, session.export_policy, session.import_policy)):
                    if out is not None:
                        assert out.received_from_session == session.name
                    add(out, self.node[session.dst])
        for session in net.sessions:
            fn = lambda route, session=session: self.net._session_candidate(prefix, route, session)
            sessions.append((self.node[session.src], self.node[session.dst], fn,
                             [s for s in at if at[s] == self.node[session.src]],
                             relevant(net, session.export_policy, session.import_policy), []))
        exports = []
        for g in net.external_egresses:
            fn = lambda route, g=g: self.net._export_candidate(prefix, route, g)
            exports.append((self.node[g.src], self.egress[g.name], fn,
                            [s for s in at if at[s] == self.node[g.src]],
                            relevant(net, g.export_policy), []))
        return at, actor_edges + sessions + exports

    def evaluate(self, fn, s, read):
        """The transfer of shape `s` under every assignment of the atoms `read`."""
        for bits in itertools.product((False, True), repeat=len(read)):
            yield fn(replace(s, communities=self.carry(read, bits)))

    def carry(self, read, bits):
        """The community set with the read atoms as assigned and every other atom present."""
        chosen = {self.atoms[j] for j, b in zip(read, bits) if b}
        return frozenset(chosen | {c for j, c in enumerate(self.atoms) if j not in read})

    def outcome(self, fn, s, read, bits):
        """The shape `fn` gives `s` with the read atoms assigned, and its writes."""
        out = fn(replace(s, communities=self.carry(read, bits)))
        if out is None:
            return None, ()
        # Atoms not read are never matched, so absent ones stay absent (checked) and present
        # ones are kept or cleared.
        bare = fn(replace(s, communities=frozenset(self.atoms[j] for j, b in zip(read, bits) if b)))
        assert shape(bare) == shape(out), "an unread atom changed the route"
        writes = []
        for j, c in enumerate(self.atoms):
            assert j in read or c not in bare.communities, "a policy added an atom it does not name"
            had = bits[read.index(j)] if j in read else True
            has = c in out.communities
            if has != had:
                writes.append((j, has))
        return shape(out), tuple(writes)

    def build(self):
        at, edges = self.transfers()
        net = self.net
        key = lambda node, r: (
            -r.local_preference, r.as_path_length, r.origin.preference, r.med,
            net._source_class(r), net._resolution_cost(self.cores[node], r), len(r.cluster_list),
            0 if r.originator_id is None else int(r.originator_id), net._peer_address(r))
        routes = sorted(at, key=lambda r: (at[r], key(at[r], r)))
        for a in routes:
            for b in routes:
                if at[a] != at[b] or a.received_from_session == b.received_from_session:
                    continue
                ka, kb = key(at[a], a), key(at[b], b)
                assert ka != kb, f"undefined selection at {self.cores[at[a]]}"
                if ka[:3] == kb[:3] and a.neighbor_as != b.neighbor_as:
                    assert a.med == b.med, f"MED across neighbor ASes at {self.cores[at[a]]}"
                assert net.select_route(self.cores[at[a]], [a, b]) == (a if ka < kb else b)
        rank = {r: i for i, r in enumerate(routes)}
        # Exported advertisements get ranks after the routes, one per egress and advertisement
        # (equal advertisements at different egresses are different routes); each egress has
        # one candidate.
        out_edges = []
        ads = {}
        for src, dst, fn, shapes, read, env in edges:
            groups = {}
            for bits in itertools.product((False, True), repeat=len(read)):
                per = []
                for s in shapes:
                    o, w = self.outcome(fn, s, read, bits)
                    if o is not None and dst in self.egress.values():
                        o = (dst, o)
                        ads[o] = dst
                    per.append((o, w))
                groups.setdefault(tuple(per), []).append(dict(zip(read, bits)))
            out_edges.append((src, dst, shapes, env, groups))
        for o in sorted(ads, key=lambda o: (ads[o], repr(o))):
            rank[o] = len(rank)
        top = len(rank)
        self.rank, self.top, self.at, self.ads = rank, top, at, ads
        n = max(self.egress.values()) + 1
        origin = [top] * n
        for a in self.source.values():
            origin[a] = 0
        lines = []
        edge_lines = []
        for src, dst, shapes, env, groups in out_edges:
            cases = []
            for per, cubes in groups.items():
                if all(o is None for o, _ in per):
                    continue
                table = [top] * (top + 1)
                writes = [()] * (top + 1)
                for s, (o, w) in zip(shapes, per):
                    x = 0 if src in self.source.values() else rank[s]
                    if o is not None:
                        table[x], writes[x] = rank[o], w
                for cube in merge(cubes):
                    lits = [f"{'' if b else '!'}e{self.avail[a]}" for a, b in env]
                    lits += [f"{'' if b else '!'}a{j}" for j, b in sorted(cube.items())]
                    entries = [f"{t}" + "".join(f";a{j}={int(b)}" for j, b in w)
                               for t, w in zip(table, writes)]
                    cases.append(f"case {' '.join(lits)} : {' '.join(entries)}")
            if cases:
                edge_lines.append(f"edge {src} {dst} {len(cases)}")
                edge_lines.extend(cases)
        if self.local is not None:
            # The local origin is a source node offering its route to chic-re1 unconditionally.
            origin[self.local_node] = 0
            table = [top] * (top + 1)
            table[0] = rank[shape(self.local)]
            writes = [()] * (top + 1)
            writes[0] = tuple((j, self.atoms[j] in self.local.communities) for j in range(len(self.atoms))
                              if self.atoms[j] in self.local.communities)
            entries = [f"{t}" + "".join(f";a{j}={int(b)}" for j, b in w) for t, w in zip(table, writes)]
            edge_lines.append(f"edge {self.local_node} {self.node[net.ingresses[0].router]} 1")
            edge_lines.append(f"case : {' '.join(entries)}")
        # Variable order: availability bits, then per atom its attribute bit and the actors'
        # input bits for it.
        level = {}
        for a in self.avail.values():
            level[("e", a)] = len(level)
        for j in range(len(self.atoms)):
            level[("a", j)] = len(level)
            for a in range(len(self.actors)):
                if (a, j) in self.input:
                    level[("e", self.input[a, j])] = len(level)
        order = [level["e", i] for i in range(self.bits)] + [level["a", j] for j in range(len(self.atoms))]
        lines.append(f"sym bits {self.bits} attrs {len(self.atoms)} top {top}")
        lines.append("origin " + " ".join(map(str, origin)))
        for a, v in self.source.items():
            pairs = [f"{j} {self.input[a, j]}" for j in range(len(self.atoms)) if (a, j) in self.input]
            if pairs:
                lines.append(f"inject {v} " + " ".join(pairs))
        lines.append("fail " + " ".join(str(self.avail[a]) for a in self.avail))
        lines.append("order " + " ".join(map(str, order)))
        lines.extend(edge_lines)
        lines.extend(self.query_lines())
        return "\n".join(lines) + "\n"

    def queries(self):
        """Each query's name, node, bad ranks, and attribute literals."""
        top = self.top
        if self.local is None:
            out = []
            for g in self.net.external_egresses:
                v = self.egress[g.name]
                mine = [self.rank[o] for o in self.ads if self.ads[o] == v]
                out.append((f"none:{g.name}", v, [top], []))
                out.append((f"bte:{g.name}", v, mine, [(self.bte, True)]))
            return out
        out = []
        for r in self.cores:
            v = self.node[r]
            mine = [self.rank[s] for s in self.at if self.at[s] == v and s.ingress != LOCAL]
            out.append((f"none:{r}", v, [top], []))
            out.append((f"foreign:{r}", v, mine, []))
        return out

    def query_lines(self):
        lines = []
        for name, v, bad, attr in self.queries():
            tail = (" : " + " ".join(f"{'' if b else '!'}a{j}" for j, b in attr)) if attr else ""
            lines.append(f"query {name} {v} {' '.join(map(str, bad))}{tail}")
        return lines


def merge(cubes):
    """Disjoint cubes covering the given full assignments, merging pairs that differ in one
    variable."""
    cubes = [dict(c) for c in cubes]
    changed = True
    while changed:
        changed = False
        index = {}
        for i, c in enumerate(cubes):
            index[tuple(sorted(c.items()))] = i
        for i, c in enumerate(cubes):
            for j, b in c.items():
                other = dict(c)
                other[j] = not b
                k = index.get(tuple(sorted(other.items())))
                if k is not None and k != i:
                    merged = {u: v for u, v in c.items() if u != j}
                    cubes = [d for t, d in enumerate(cubes) if t not in (i, k)] + [merged]
                    changed = True
                    break
            if changed:
                break
    return cubes


def spec_sync(text, env):
    """Synchronous rounds of a symbolic spec in one environment: (rank, communities) per node."""
    lines = [l.split() for l in text.splitlines()]
    top = int(lines[0][6])
    origin = [int(x) for x in lines[1][1:]]
    inject = {int(l[1]): list(zip(map(int, l[2::2]), map(int, l[3::2]))) for l in lines if l[0] == "inject"}
    edges = []
    for i, l in enumerate(lines):
        if l[0] == "edge":
            cases = []
            for c in lines[i + 1:i + 1 + int(l[3])]:
                k = c.index(":")
                lits = [(x.lstrip("!")[0], int(x.lstrip("!")[1:]), not x.startswith("!")) for x in c[1:k]]
                entries = [e.split(";") for e in c[k + 1:]]
                table = [int(e[0]) for e in entries]
                writes = [[(int(y.split("=")[0][1:]), y.endswith("1")) for y in e[1:]] for e in entries]
                cases.append((lits, table, writes))
            edges.append((int(l[1]), int(l[2]), cases))
    def start(v):
        return (origin[v], frozenset(j for j, e in inject.get(v, []) if env[e]))
    state = [start(v) if origin[v] < top else (top, frozenset()) for v in range(len(origin))]
    for _ in range(4 * len(origin) + 4):
        offers = [[start(v)] if origin[v] < top else [] for v in range(len(origin))]
        for src, dst, cases in edges:
            x, a = state[src]
            if x == top:
                continue
            for lits, table, writes in cases:
                if all((env[i] if k == "e" else (i in a)) == b for k, i, b in lits):
                    if table[x] < top:
                        b = set(a)
                        for j, val in writes[x]:
                            (b.add if val else b.discard)(j)
                        offers[dst].append((table[x], frozenset(b)))
                    break
        new = []
        for v in range(len(origin)):
            best = min(offers[v], default=(top, frozenset()))
            assert sum(o[0] == best[0] for o in offers[v]) <= 1 or best[0] == top, "tie"
            new.append(best if best[0] < top else (top, frozenset()))
        if new == state:
            return state
        state = new
    raise AssertionError("spec did not converge")


def check(u, text, samples):
    """Compares the spec's synchronous rounds with symbolic-bgp's simulation in sampled
    environments: random availability and random input communities."""
    net, prefix = u.net, u.prefix
    rng = random.Random(1)
    queries = u.queries()
    local = ({LOCAL: IngressInput(True, ARMS[u.mode.split("-", 1)[1]], 0, False, OriginType.IGP)}
             if u.local is not None else {})
    hits = {}
    for t in range(samples):
        env = [rng.random() < (0.9 if i < len(u.avail) else 0.3) for i in range(u.bits)]
        inputs = {}
        for a, edge in enumerate(u.actors):
            base = u.inputs[edge.ingress]
            comms = frozenset(u.atoms[j] for j in range(len(u.atoms)) if (a, j) in u.input and env[u.input[a, j]])
            inputs[edge.ingress] = replace(base, communities=comms) if env[u.avail[a]] else ExternalIngressInput(False)
        result = _simulate_compiled(net, prefix, inputs | local, ConvergesBy(4 * len(net.routers) + 4))
        assert result.status == SimulationStatus.CONVERGED
        final = result.trace[-1].routes
        state = spec_sync(text, env)
        for name, v, bad, attr in queries:
            if name.startswith(("none:ebgp", "bte:")):
                g = next(g for g in net.external_egresses if g.name == name.split(":", 1)[1])
                ad = net._export_candidate(prefix, final[net.routers.index(g.src)], g)
                truth = ad is None if name.startswith("none") else ad is not None and BTE in ad.communities
            else:
                route = final[net.routers.index(name.split(":", 1)[1])]
                truth = route is None if name.startswith("none") else route is not None and route.ingress != LOCAL
            x, a = state[v]
            got = x in bad and (x == u.top or all((j in a) == b for j, b in attr))
            assert truth == got, f"sample {t} {name}: {truth} vs {got} ({x})"
            kind = name.split(":", 1)[0]
            hits[kind] = hits.get(kind, 0) + truth
    print(f"ok: {samples} environments x {len(queries)} queries agree; violations seen: {hits}")


def main():
    args = [a for a in sys.argv[1:] if a != "--check"]
    samples = None
    if "--check" in sys.argv:
        samples = int(args.pop())
    size, out = int(args[0]), Path(args[1])
    prefix = IPv4Network(args[2] if len(args) > 2 else "8.8.8.0/24")
    mode = args[3] if len(args) > 3 else "bte"
    u = Universe(size, prefix, mode)
    if samples is None:
        text = u.build()
        out.write_text(text)
        edges = sum(1 for l in text.splitlines() if l.startswith("edge"))
        cases = sum(1 for l in text.splitlines() if l.startswith("case"))
        print(f"actors={len(u.actors)} bits={u.bits} attrs={len(u.atoms)} routes={u.top} "
              f"edges={edges} cases={cases} queries={len(u.queries())}")
    else:
        u.build()
        check(u, out.read_text(), samples)


if __name__ == "__main__":
    main()
