"""Translates an Internet2 panel into a symbolic spec with symbolic input communities.

The environment has, per external actor, an availability bit and one input bit per community
atom of symbolic-bgp's compiled domain (`compile_network(...).community_domain`): the actor
advertises its baseline route (AS path, origin, MED, next hop) carrying exactly the atoms whose
bits are set. Under `bte`, the BlockToExternal input assumption leaves 11537:888 out of every
input. Each route's communities are the spec's attribute bits (one per atom); its other
attributes are concrete and ranked as in `internet2.py`.

Policies read communities only through community matches, so an edge's transfer depends on
them only through the conditions its matches test: per match, whether some atom it accepts is
present. For each edge the translator runs symbolic-bgp's concrete transfer
(`external_candidate`, `_session_candidate`, or `_export_candidate`) on every route at the
sender, branching only where a match tests a condition the branch has not assigned and
skipping branches no community set meets. Two runs per leaf, every atom present and every
atom absent, record each atom as kept, set, or cleared, so a policy that replaces the
community set clears the atoms it does not name. Each leaf's conditions become atom cubes, and
leaves with equal outcomes share a case.

Every external egress is a router of its own whose one candidate is the export to it. Mode
`bte-all` builds every resolvable egress instead of the BlockToExternal panel's 13.
Queries: under `bte`, per egress, `bte:<egress>` (the exported route carries 11537:888) and
`none:<egress>` (nothing is exported); under `hijack-as-is` / `hijack-hardened`, symbolic-bgp's
RouteHijack local origin at chic-re1 and, per core, `none:<core>` and `foreign:<core>`.

With prefix `symbolic`, the destination prefix is 38 more environment bits shared by every
router (32 address bits, most significant first, then 6 length bits), restricted to canonical
prefixes by an `assume` line. Policies read the prefix only through prefix-list matches, so each
edge partitions the prefix space by the spaces its own policies read (symbolic-bgp's
`_prefix_classes`) and evaluates the transfer at each class's representative. Every prefix space
is a named predicate of the spec (per range, its network bits and its length interval as a few
cubes over the length bits), and a class guards its cases by its signature: in or out of each
space the edge reads.

With `--variants`, each actor also chooses among four advertisements (`ADS`): its baseline,
its AS path prepended once or twice, and origin IGP, by two environment bits per actor. These
change preference (AS-path length and origin rank routes), so selection depends on symbolic
inputs.

Usage: communities.py <actors> <out> [prefix|symbolic] [bte|bte-all|hijack-as-is|hijack-hardened] [--variants]
       communities.py <actors> <out> [prefix|symbolic] [mode] --check <samples>
       communities.py <actors> <out> symbolic [mode] --probe
With `--check`, the spec already at <out> is evaluated by synchronous rounds in sampled
environments (with a symbolic prefix: sampled prefixes, half of them class representatives)
and compared on every query with symbolic-bgp's own simulation. `--probe` prints each edge's
prefix class count and read atoms without building.
"""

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
from symbolic_bgp.policy import _policy_prefix_spaces, _policy_requirements
from symbolic_bgp import model as _model
from symbolic_bgp import prefix as _prefix
from symbolic_bgp.prefix import PrefixRange, PrefixSpace, _prefix_classes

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


# Advertisements an actor may send under `--variants`, chosen by two environment bits per actor:
# its baseline, its AS path prepended once or twice, and its origin set to IGP.
ADS = (
    lambda a: a,
    lambda a: replace(a, as_path=a.as_path + a.as_path[-1:]),
    lambda a: replace(a, as_path=a.as_path + a.as_path[-1:] * 2),
    lambda a: replace(a, origin=OriginType.IGP),
)

# Prefix-list membership is asked of a few class representatives millions of times; it is
# remembered per space (by identity: spaces live as long as the compiled network) and prefix.
_contained = {}
_plain_contains = PrefixSpace.contains


def _contains(space, prefix):
    key = (id(space), prefix)
    found = _contained.get(key)
    if found is None:
        found = _contained[key] = _plain_contains(space, prefix)
    return found


_prefix.PrefixSpace.contains = _contains
_prefix.PrefixSpace.__contains__ = _contains

# Every route a transfer builds validates its community set atom by atom; a set already
# validated is returned as is, which is what validation returns for it.
_valid = set()
_plain_communities = _model._communities


def _communities(values):
    if type(values) is frozenset and values in _valid:
        return values
    found = _plain_communities(values)
    _valid.add(found)
    return found


_model._communities = _communities

_plain_holds = _model._match_holds


class _Untested(Exception):
    """A community match tested a condition the current branch has not assigned."""

    def __init__(self, atoms):
        self.atoms = atoms


def feasible(tested):
    """Whether some community set meets the assigned conditions: false conditions force their
    atoms absent, and each true condition needs an atom outside those."""
    absent = {j for atoms, b in tested.items() if not b for j in atoms}
    return all(set(atoms) - absent for atoms, b in tested.items() if b)


def cubes(tested):
    """Atom cubes whose union is the community sets meeting the assigned conditions. Smaller
    true conditions go first, and a cube that already meets a condition is kept whole, so a
    condition inside another adds no cubes."""
    out = [{j: False for atoms, b in tested.items() if not b for j in atoms}]
    for atoms in sorted((atoms for atoms, b in tested.items() if b), key=len):
        out = [d for c in out for d in ([c] if any(c.get(j) for j in atoms) else
                                        [{**c, j: True} for j in atoms if j not in c])]
    return out


DOMAIN = PrefixSpace((PrefixRange(IPv4Network("0.0.0.0/0"), 0, 32),))


def spaces(*policies):
    """The prefix spaces the policies match, without repeats."""
    return tuple(dict.fromkeys(s for p in policies if p is not None for s in _policy_prefix_spaces(p)))


# The sender route of an edge out of a source node, whose transfer reads only its communities.
SEED = Route(ingress="input", local_preference=0, med=0, med_present=False, neighbor_as=None,
             as_path=(), received_from_session=None, next_hop=None, origin=OriginType.IGP)


def shape(route):
    return None if route is None else replace(route, communities=frozenset())


class Universe:
    """The translated network: nodes, environment bits, routes, and edge outcomes."""

    def __init__(self, size, prefix, mode, variants=False):
        # `prefix` is one IPv4Network, or None for a symbolic prefix.
        self.prefix, self.mode = prefix, mode
        hijack = mode.startswith("hijack")
        self.net, self.inputs = load(size, hijack, mode == "bte-all")
        net = self.net
        self.atoms = net.community_domain.atoms
        self.atom_index = {c: j for j, c in enumerate(self.atoms)}
        self.bte = net.community_domain.atom_index[BTE]
        self.actors = [e for e in net.external_ingresses]
        # Environment bits: availability per actor, then input bits per allowed (actor, atom).
        self.avail = {a: a for a in range(len(self.actors))}
        allowed = [j for j in range(len(self.atoms)) if not mode.startswith("bte") or j != self.bte]
        self.input = {}
        for j in allowed:
            for a in range(len(self.actors)):
                self.input[a, j] = len(self.avail) + len(self.input)
        self.bits = len(self.avail) + len(self.input)
        # With variants, two bits per actor choose its advertisement among `ADS`.
        self.vbits = {}
        if variants:
            for a in range(len(self.actors)):
                self.vbits[a] = (self.bits, self.bits + 1)
                self.bits += 2
        # Prefix bits: address bits, most significant first, then the length's 6 bits.
        self.pbits = list(range(self.bits, self.bits + 38)) if prefix is None else []
        self.bits += len(self.pbits)
        self.partitions = {}
        self.space_id = {}
        # Nodes: cores, then one source per actor, the local origin when hijacking, then egresses.
        self.cores = list(net.routers)
        self.node = {r: i for i, r in enumerate(self.cores)}
        self.source = {a: len(self.cores) + a for a in range(len(self.actors))}
        n = len(self.cores) + len(self.actors)
        self.local = None
        if hijack:
            self.local = net.ingresses[0]
            self.local_node = n
            n += 1
        self.egress = {g.name: n + i for i, g in enumerate(net.external_egresses)}

    def classes(self, *policies):
        """The prefix classes an edge with these policies distinguishes, as (representative,
        signature) pairs; the signature lists (predicate, membership) per space read, and is
        empty when the class is every prefix."""
        if self.prefix is not None:
            return [(self.prefix, [])]
        key = spaces(*policies)
        if not key:
            return [(IPv4Network("0.0.0.0/0"), [])]
        if key not in self.partitions:
            ids = [self.space_id.setdefault(sp, len(self.space_id)) for sp in key]
            self.partitions[key] = [(c.representative, list(zip(ids, c.signature)))
                                    for c in _prefix_classes(DOMAIN, key)]
        return self.partitions[key]

    def pred(self, space):
        """The terms of a prefix space's predicate over the prefix bits."""
        terms = []
        for r in space.ranges:
            n, net = int(r.network.network_address), r.network.prefixlen
            addr = [(self.pbits[i], bool(n >> (31 - i) & 1)) for i in range(net)]
            # The length interval as aligned blocks, each a cube over the high length bits.
            lo = r.min_length
            while lo <= r.max_length:
                k = 0
                while k < 6 and lo % (2 << k) == 0 and lo + (2 << k) - 1 <= r.max_length:
                    k += 1
                terms.append(addr + [(self.pbits[32 + b], bool(lo >> (5 - b) & 1)) for b in range(6 - k)])
                lo += 1 << k
        return terms

    def transfers(self):
        """Per edge: (src node, dst node, fn(prefix, route) -> route, the shapes at the sender,
        read atoms, extra environment literals, prefix classes), closing the route shapes under
        session transfer over every class."""
        net = self.net
        at = {}  # shape -> node
        work = []

        def add(route, node):
            s = shape(route)
            if s is not None and s not in at:
                at[s] = node
                work.append(s)

        # Seeds: each actor's import of its baseline, branching on the atoms it tests.
        # With variants, one edge per advertisement, guarded by the actor's variant bits.
        actor_edges = []
        for a, edge in enumerate(self.actors):
            classes = self.classes(edge.import_policy)
            for k, ad in enumerate(ADS if self.vbits else ADS[:1]):
                base = ad(self.inputs[edge.ingress])
                fn = (lambda prefix, route, edge=edge, base=base:
                      self.net.external_candidate(prefix, edge.name, replace(base, communities=route.communities)))
                for rep, _ in classes:
                    for _, out, _ in self.leaves(fn, rep, SEED):
                        add(out, self.node[edge.dst])
                env = [(self.avail[a], True)] + [(bit, bool(k >> i & 1)) for i, bit in enumerate(self.vbits.get(a, ()))]
                actor_edges.append((self.source[a], self.node[edge.dst], fn, [SEED], env, classes, False))
        if self.local is not None:
            # symbolic-bgp's local ingress: a fresh route through the ingress policy, as
            # `_next_route` builds it, offered at the ingress router.
            ingress = self.local
            lp = ARMS[self.mode.split("-", 1)[1]]
            fn = (lambda prefix, route, ingress=ingress, lp=lp: self.net._resolve_candidate(
                ingress.router, _apply_policy(self.net, prefix, Route(
                    ingress=LOCAL, local_preference=lp, med=0, med_present=False, neighbor_as=None,
                    as_path=ingress.as_path, received_from_session=None, next_hop=None,
                    origin=OriginType.IGP, communities=ingress.communities), ingress.policy).route))
            classes = self.classes(ingress.policy)
            for rep, _ in classes:
                for _, out, _ in self.leaves(fn, rep, SEED, fresh=True):
                    add(out, self.node[ingress.router])
            # Its communities come from the ingress, not from the (attribute-free) source node,
            # so every atom is written.
            actor_edges.append((self.local_node, self.node[ingress.router], fn, [SEED], [], classes, True))
        sessions = []
        while work:
            s = work.pop()
            for session in net.sessions:
                if session.src != self.cores[at[s]]:
                    continue
                fn = lambda prefix, route, session=session: self.net._session_candidate(prefix, route, session)
                classes = self.classes(session.export_policy, session.import_policy)
                for rep, _ in classes:
                    for _, out, _ in self.leaves(fn, rep, s):
                        if out is not None:
                            assert out.received_from_session == session.name
                        add(out, self.node[session.dst])
        for session in net.sessions:
            fn = lambda prefix, route, session=session: self.net._session_candidate(prefix, route, session)
            sessions.append((self.node[session.src], self.node[session.dst], fn,
                             [s for s in at if at[s] == self.node[session.src]], [],
                             self.classes(session.export_policy, session.import_policy), False))
        exports = []
        for g in net.external_egresses:
            fn = lambda prefix, route, g=g: self.net._export_candidate(prefix, route, g)
            exports.append((self.node[g.src], self.egress[g.name], fn,
                            [s for s in at if at[s] == self.node[g.src]], [], self.classes(g.export_policy), False))
        return at, actor_edges + sessions + exports

    def leaves(self, fn, prefix, s, fresh=False):
        """The transfer of shape `s` at `prefix`, branching only on the community conditions
        its matches test: per leaf, the tested conditions as assigned, the outcome route
        (`None` when dropped), and its writes. A condition is the sorted tuple of atoms a match
        accepts, true when one of them is present, so predicates accepting the same atoms are
        one condition, and branches no community set meets are skipped. Matches read
        communities only through conditions, so each atom is kept, set, or cleared whatever
        the communities, which two runs (every atom present, every atom absent) show. With
        `fresh`, the transfer makes its own communities and every atom is written."""
        out = []
        stack = [{}]
        while stack:
            tested = stack.pop()
            try:
                hi, lo = (self.run(fn, prefix, s, tested, rest) for rest in (True, False))
            except _Untested as need:
                stack.extend(t for t in ({**tested, need.atoms: b} for b in (False, True)) if feasible(t))
                continue
            assert (hi is None) == (lo is None) and (hi is None or shape(hi) == shape(lo)), "a path depends on communities outside its matches"
            if hi is None:
                out.append((tested, None, ()))
                continue
            writes = []
            for j, c in enumerate(self.atoms):
                kept, both = c in hi.communities, c in lo.communities
                if fresh:
                    writes.append((j, kept))
                    continue
                assert kept or not both, "an atom is inverted"
                if both or not kept:
                    writes.append((j, both))
            out.append((tested, hi, tuple(writes)))
        return out

    def run(self, fn, prefix, s, tested, rest):
        """`fn` on `s` at `prefix` with every atom present when `rest` and absent otherwise,
        and each community match answered by its condition in `tested`; a match on a
        condition outside `tested` raises `_Untested`, and one accepting no atom fails."""
        def holds(compiled, prefix, route, match):
            if isinstance(match, _model.CommunityCondition):
                atoms = tuple(sorted(self.atom_index[compiled.community_atoms[i]]
                                     for i in compiled.community_predicate_indices[match.predicate]))
                if atoms and atoms not in tested:
                    raise _Untested(atoms)
                return tested.get(atoms, False)
            return _plain_holds(compiled, prefix, route, match)

        _model._match_holds = holds
        try:
            return fn(prefix, replace(s, communities=frozenset(self.atoms if rest else ())))
        finally:
            _model._match_holds = _plain_holds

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
        for src, dst, fn, shapes, env, classes, fresh in edges:
            # Per shape and class, its leaves, as tested conditions -> (outcome shape, writes).
            # Shapes whose leaves test the same conditions in every class share an edge; other
            # groups become parallel edges between the same routers, which offer nothing for
            # the shapes they do not carry.
            trees = {s: [{tuple(sorted(t.items())): (shape(o) if o is not None else None, w)
                          for t, o, w in self.leaves(fn, rep, s, fresh)} for rep, _ in classes] for s in shapes}
            together = {}
            for s in shapes:
                together.setdefault(tuple(tuple(sorted(tree)) for tree in trees[s]), []).append(s)
            for key, members in together.items():
                # Outcome over the members -> class index -> the atom cubes giving it.
                groups = {}
                for c, tests in enumerate(key):
                    for t in tests:
                        per = []
                        for s in members:
                            o, w = trees[s][c][t]
                            if o is not None and dst in self.egress.values():
                                o = (dst, o)
                                ads[o] = dst
                            per.append((o, w))
                        groups.setdefault(tuple(per), {}).setdefault(c, []).extend(cubes(dict(t)))
                out_edges.append((src, dst, members, env, classes, groups))
        for o in sorted(ads, key=lambda o: (ads[o], repr(o))):
            rank[o] = len(rank)
        # Each source node offers a rank of its own, in its actor's attribute group.
        sources = dict(self.source)
        if self.local is not None:
            sources[len(self.actors)] = self.local_node
        for g, v in sources.items():
            rank["source", v] = len(rank)
        top = len(rank)
        # Attribute groups follow provenance, which no transfer changes: actor `a` is group `a`
        # and the local origin is group `len(self.actors)`.
        gid = {e.ingress: a for a, e in enumerate(self.actors)} | {LOCAL: len(self.actors)}
        group = [0] * (top + 1)
        for r, x in rank.items():
            if isinstance(r, tuple) and r[0] == "source":
                group[x] = next(g for g, v in sources.items() if v == r[1])
            elif isinstance(r, tuple):
                group[x] = gid[r[1].source_ingress]
            else:
                group[x] = gid[r.ingress]
        self.groups = len(self.actors) + (self.local is not None)
        self.rank, self.top, self.at, self.ads = rank, top, at, ads
        n = max(self.egress.values()) + 1
        origin = [top] * n
        for v in sources.values():
            origin[v] = rank["source", v]
        lines = []
        edge_lines = []
        self.terms = 0
        for src, dst, shapes, env, classes, groups in out_edges:
            cases = []
            for per, members in groups.items():
                if all(o is None for o, _ in per):
                    continue
                table = [top] * (top + 1)
                writes = [()] * (top + 1)
                for s, (o, w) in zip(shapes, per):
                    x = rank["source", src] if src in sources.values() else rank[s]
                    if o is not None:
                        table[x], writes[x] = rank[o], w
                # One term per (prefix piece, merged community cube) of every class giving this
                # outcome; classes are disjoint, so cases with different outcomes are too.
                terms = []
                for c, found in members.items():
                    for cube in found:
                        lits = [f"{'' if b else '!'}p{k}" for k, b in classes[c][1]]
                        lits += [f"{'' if b else '!'}e{i}" for i, b in env]
                        lits += [f"{'' if b else '!'}a{j}" for j, b in sorted(cube.items())]
                        terms.append(" ".join(lits))
                self.terms += len(terms)
                # Sparse entries: only the sender ranks the case maps to a route.
                entries = [f"{x}>{t}" + "".join(f";a{j}={int(b)}" for j, b in w)
                           for x, (t, w) in enumerate(zip(table, writes)) if t < top]
                cases.append(f"case {' | '.join(terms)} : {' '.join(entries)}")
            if cases:
                edge_lines.append(f"edge {src} {dst} {len(cases)}")
                edge_lines.extend(cases)
        # Variable order, actor-major: per actor its availability bit, then per atom its input
        # bit and its routes' attribute bit side by side; then the local origin's attribute
        # bits; then the prefix bits. A guard couples one route's attributes only with its own
        # actor's inputs, so each actor's block stays local; with one shared set of attribute
        # bits instead, no order keeps both couplings local (A229 at 8.8.8.0/24 exceeded 54 GB).
        level = {}
        for a in range(len(self.actors)):
            level[("e", self.avail[a])] = len(level)
            for i in self.vbits.get(a, ()):
                level[("e", i)] = len(level)
            for j in range(len(self.atoms)):
                if (a, j) in self.input:
                    level[("e", self.input[a, j])] = len(level)
                level[("a", a, j)] = len(level)
        for g in range(len(self.actors), self.groups):
            for j in range(len(self.atoms)):
                level[("a", g, j)] = len(level)
        for i in self.pbits:
            level[("e", i)] = len(level)
        order = [level["e", i] for i in range(self.bits)]
        order += [level["a", g, j] for g in range(self.groups) for j in range(len(self.atoms))]
        lines.append(f"sym bits {self.bits} attrs {len(self.atoms)} top {top}")
        lines.append("origin " + " ".join(map(str, origin)))
        for a, v in self.source.items():
            pairs = [f"{j} {self.input[a, j]}" for j in range(len(self.atoms)) if (a, j) in self.input]
            if pairs:
                lines.append(f"inject {v} " + " ".join(pairs))
        lines.append("fail " + " ".join(str(self.avail[a]) for a in self.avail))
        lines.append(f"groups {self.groups}")
        lines.append("group " + " ".join(map(str, group)))
        lines.append("order " + " ".join(map(str, order)))
        if self.pbits:
            # Canonical prefixes: for each length, the address bits beyond it are clear.
            terms = []
            for length in range(33):
                lits = [(self.pbits[32 + k], bool(length >> (5 - k) & 1)) for k in range(6)]
                lits += [(self.pbits[i], False) for i in range(length, 32)]
                terms.append(" ".join(f"{'' if b else '!'}e{i}" for i, b in lits))
            lines.append("assume " + " | ".join(terms))
        for sp in sorted(self.space_id, key=self.space_id.get):
            lines.append("pred " + " | ".join(" ".join(f"{'' if b else '!'}e{i}" for i, b in t)
                                              for t in self.pred(sp)))
        lines.extend(edge_lines)
        lines.extend(self.query_lines())
        return "\n".join(lines) + "\n"

    def probe(self):
        """Each edge's kind, prefix class count, and read-atom count, before any evaluation."""
        net = self.net
        rows = [("import", len(self.classes(e.import_policy)), len(relevant(net, e.import_policy)))
                for e in self.actors]
        rows += [("session", len(self.classes(s.export_policy, s.import_policy)),
                  len(relevant(net, s.export_policy, s.import_policy))) for s in net.sessions]
        rows += [("export", len(self.classes(g.export_policy)), len(relevant(net, g.export_policy)))
                 for g in net.external_egresses]
        return rows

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


def spec_sync(text, env):
    """Synchronous rounds of a symbolic spec in one environment: (rank, communities) per node."""
    lines = [l.split() for l in text.splitlines()]
    top = int(lines[0][6])
    origin = [int(x) for x in lines[1][1:]]
    inject = {int(l[1]): list(zip(map(int, l[2::2]), map(int, l[3::2]))) for l in lines if l[0] == "inject"}

    def terms_of(words):
        out = [[]]
        for x in words:
            if x == "|":
                out.append([])
            else:
                out[-1].append((x.lstrip("!")[0], int(x.lstrip("!")[1:]), not x.startswith("!")))
        return out

    preds = [any(all(env[i] == b for _, i, b in t) for t in terms_of(l[1:])) for l in lines if l[0] == "pred"]
    edges = []
    for i, l in enumerate(lines):
        if l[0] == "edge":
            cases = []
            for c in lines[i + 1:i + 1 + int(l[3])]:
                k = c.index(":")
                terms = terms_of(c[1:k])
                table, writes = [top] * (top + 1), [[] for _ in range(top + 1)]
                for e in c[k + 1:]:
                    x, e = e.split(">", 1)
                    x = int(x)
                    e = e.split(";")
                    table[x] = int(e[0])
                    writes[x] = [(int(y.split("=")[0][1:]), y.endswith("1")) for y in e[1:]]
                cases.append((terms, table, writes))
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
            for terms, table, writes in cases:
                value = lambda k, i: env[i] if k == "e" else preds[i] if k == "p" else i in a
                if any(all(value(k, i) == b for k, i, b in t) for t in terms):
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
    environments: random availability, random input communities, and, with a symbolic prefix,
    a sampled prefix (half class representatives, half random canonical prefixes)."""
    net = u.net
    rng = random.Random(1)
    reps = sorted({r for cs in u.partitions.values() for r, _ in cs}) or [IPv4Network("0.0.0.0/0")]
    queries = u.queries()
    local = ({LOCAL: IngressInput(True, ARMS[u.mode.split("-", 1)[1]], 0, False, OriginType.IGP)}
             if u.local is not None else {})
    hits = {}
    for t in range(samples):
        env = [rng.random() < (0.9 if i < len(u.avail) else 0.3) for i in range(u.bits)]
        prefix = u.prefix
        if prefix is None:
            length = rng.randrange(33)
            prefix = (rng.choice(reps) if t % 2 == 0 else
                      IPv4Network((rng.getrandbits(32) >> (32 - length) << (32 - length) if length else 0, length)))
            n = int(prefix.network_address)
            for i in range(32):
                env[u.pbits[i]] = bool(n >> (31 - i) & 1)
            for k in range(6):
                env[u.pbits[32 + k]] = bool(prefix.prefixlen >> (5 - k) & 1)
        inputs = {}
        for a, edge in enumerate(u.actors):
            k = sum(env[bit] << i for i, bit in enumerate(u.vbits.get(a, ())))
            base = ADS[k](u.inputs[edge.ingress])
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
            assert truth == got, f"sample {t} prefix {prefix} {name}: {truth} vs {got} ({x})"
            kind = name.split(":", 1)[0]
            hits[kind] = hits.get(kind, 0) + truth
    print(f"ok: {samples} environments x {len(queries)} queries agree; violations seen: {hits}")


def main():
    args = [a for a in sys.argv[1:] if a not in ("--check", "--probe", "--variants")]
    samples = None
    if "--check" in sys.argv:
        samples = int(args.pop())
    size, out = int(args[0]), Path(args[1])
    given = args[2] if len(args) > 2 else "8.8.8.0/24"
    prefix = None if given == "symbolic" else IPv4Network(given)
    mode = args[3] if len(args) > 3 else "bte"
    u = Universe(size, prefix, mode, "--variants" in sys.argv)
    if "--probe" in sys.argv:
        rows = u.probe()
        for kind in ("import", "session", "export"):
            ks = [r for r in rows if r[0] == kind]
            work = sum(c * 2 ** a for _, c, a in ks)
            print(f"{kind}: edges={len(ks)} classes max={max(c for _, c, _ in ks)} "
                  f"sum={sum(c for _, c, _ in ks)} atoms max={max(a for _, _, a in ks)} "
                  f"class*assignment sum={work}")
        return
    if samples is None:
        text = u.build()
        out.write_text(text)
        edges = sum(1 for l in text.splitlines() if l.startswith("edge"))
        cases = sum(1 for l in text.splitlines() if l.startswith("case"))
        print(f"actors={len(u.actors)} bits={u.bits} attrs={len(u.atoms)} routes={u.top} "
              f"edges={edges} cases={cases} terms={u.terms} queries={len(u.queries())}")
    else:
        u.build()
        check(u, out.read_text(), samples)


if __name__ == "__main__":
    main()
