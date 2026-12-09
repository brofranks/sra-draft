"""Translates an Internet2 panel into a record spec (`engine/src/net.rs`) for one prefix.

No route is enumerated. A route is a record `lp len org cls igp src asp comm`, preferred by
`-lp +len +org +cls +igp` (symbolic-bgp's `select_route` up to its last tie-break, the peer
address, which is the order of a router's incoming edges here). Each policy is compiled by
walking its statements once: a branch on a match adds the match to the guard of the cases
under it, and the walk tracks per field whether it still holds the sender's value or a
constant, so a match after an update is decided or restated over the sender's record. The
leaves are emitted in walk order as first-match cases, so a false branch needs no negated
guard: the cases of the true branch come first and cover it.

The environment bits and router numbers are those of `communities.py` (`Universe`): per
external actor an availability bit and one input bit per community atom, optionally two
advertisement bits (`--variants`), and routers for the cores, one source per actor, the
local origin when hijacking, and one router per external egress holding what is exported.
With `--free W`, each actor's AS-path length is instead its baseline plus a free W-bit
number (its last AS repeated), which ranks cannot state without enumerating the lengths.

AS-path contents are read only where they are concrete: at an actor's import, where the
path is its advertisement's. What later edges read of the path (an egress's remote-AS
check, AS-path matches in an egress or session policy) is evaluated there and carried as
`asp` bits. Stated limits, each refused rather than approximated: eBGP sessions between
cores, sessions without next-hop-self, an AS-path prepend or a MED write anywhere, a
local-preference decrement of a value the edge did not set, route reflection.

Usage: internet2_rec.py <actors> <out> [prefix] [bte|bte-all|hijack-as-is|hijack-hardened]
           [--variants | --free W] [--check SAMPLES]
With `--check`, the spec at <out> is run by `baselines/rec_sim.py`'s synchronous rounds in
sampled environments and compared on every query with symbolic-bgp's own simulation.
"""

import random
import sys
import time
from dataclasses import replace
from ipaddress import IPv4Network
from itertools import product
from pathlib import Path

from symbolic_bgp.as_path import StateMatch
from symbolic_bgp.model import (
    AllowRemoteAsOutMode, ConvergesBy, ExternalIngressInput, IngressInput, OriginType,
    SessionType, SimulationStatus, _simulate_compiled,
)
from symbolic_bgp.policy import (
    AsPathCondition, CommunityCondition, Comparison, Condition, DiscardNextHop, MatchAll,
    MatchAny, MatchNot, PolicyDecision, PolicyIf, PrefixCondition, RouteField, RouteUpdate,
    _specialize_policy_prefix,
)

here = Path(__file__).parent
sys.path.insert(0, str(here))
sys.path.insert(0, str(here.parent / "baselines"))
from communities import ADS, Universe  # noqa: E402
from internet2 import ARMS, BTE, LOCAL  # noqa: E402

TRUE = [frozenset()]
LEN = 6


def flip(lit):
    """The negation of a literal."""
    if lit.startswith("!"):
        return lit[1:]
    for a, b in (("!=", "="), (">=", "<")):
        if a in lit:
            return lit.replace(a, b)
    for a, b in (("=", "!="), ("<", ">=")):
        if a in lit:
            return lit.replace(a, b)
    return "!" + lit


def both(a, b):
    """The conjunction of two DNFs, without terms holding a literal and its negation."""
    return [t for t in dict.fromkeys(x | y for x in a for y in b) if not any(flip(l) in t for l in t)]


def neg(a):
    out = TRUE
    for t in a:
        out = both(out, [frozenset([flip(l)]) for l in t])
    return out


class Walk:
    """One edge's cases: guards over the sender's record, updates of it."""

    def __init__(self, t, path):
        # `path` is the concrete AS path where the edge knows it, else None.
        self.t, self.path, self.cases = t, path, []

    def start(self, **known):
        """A state: per field a constant, or absent while it holds the sender's value;
        `comm` maps written atoms to their bits; `grown` is what was added to `len`."""
        return {"comm": {}, "grown": 0, "nh": "in", **known}

    def compare(self, st, m):
        name = {RouteField.LOCAL_PREFERENCE: "lp", RouteField.AS_PATH_LENGTH: "len", RouteField.MED: "med"}[m.field]
        lo, hi = {Comparison.LT: (None, m.value), Comparison.LE: (None, m.value + 1), Comparison.EQ: (m.value, m.value + 1),
                  Comparison.GE: (m.value, None), Comparison.GT: (m.value + 1, None)}[m.comparison]
        if name == "med":
            # MED is absent everywhere (`Translation` asserts it), so it reads 0.
            return (lo is None or lo <= 0) and (hi is None or 0 < hi)
        if name in st:
            return (lo is None or lo <= st[name]) and (hi is None or st[name] < hi)
        # The sender's value plus what this edge added, restated over the sender's value.
        top = 1 << self.t.width[name]
        lo = 0 if lo is None else max(lo - st["grown"], 0)
        hi = top if hi is None else min(hi - st["grown"], top)
        if lo >= hi:
            return False
        if hi == lo + 1:
            return [frozenset([f"{name}={lo}"])]
        return [frozenset(([f"{name}>={lo}"] if lo else []) + ([f"{name}<{hi}"] if hi < top else []))]

    def holds(self, st, m):
        """A match in state `st`: a constant, or a DNF over the sender's record."""
        t = self.t
        if isinstance(m, Condition):
            return self.compare(st, m)
        if isinstance(m, CommunityCondition):
            out = []
            for i in t.net.community_predicate_indices[m.predicate]:
                j = t.u.atom_index[t.net.community_atoms[i]]
                if st["comm"].get(j) is True:
                    return True
                if j not in st["comm"]:
                    out.append(frozenset([f"comm.{j}"]))
            return out or False
        if isinstance(m, AsPathCondition):
            if self.path is not None:
                return t.observe(m.observation, self.path)
            return [frozenset([f"asp.{t.asp('obs', m.observation)}"])]
        if isinstance(m, MatchNot):
            x = self.holds(st, m.match)
            return not x if isinstance(x, bool) else neg(x) or False
        assert isinstance(m, (MatchAll, MatchAny)) and not isinstance(m, PrefixCondition)
        every = isinstance(m, MatchAll)
        out = TRUE if every else []
        for c in m.matches:
            x = self.holds(st, c)
            if isinstance(x, bool):
                if x != every:
                    return x
            else:
                out = both(out, x) if every else out + x
        return out or False

    def update(self, st, s):
        t = self.t
        st = {**st, "comm": dict(st["comm"])}
        if s.set_local_preference is not None:
            st["lp"] = s.set_local_preference
        elif s.decrement_local_preference is not None:
            if "lp" not in st:
                raise NotImplementedError("a decrement of the sender's local preference")
            st["lp"] = max(st["lp"] - s.decrement_local_preference, 0)
        if s.set_med is not None or s.as_path_prepend is not None:
            raise NotImplementedError("a MED write or an AS-path prepend")
        if s.set_origin is not None:
            st["org"] = s.set_origin.preference
        if s.set_next_hop is not None:
            st["nh"], st["nh_written"] = s.set_next_hop, True
        if s.replace_communities is not None:
            st["comm"] = {j: False for j in range(len(t.u.atoms))}
        for j, c in enumerate(t.u.atoms):
            if c in s.remove_communities or any(p.matches(c) for p in s.remove_predicates):
                st["comm"][j] = False
        for c in s.add_communities:
            st["comm"][t.u.atom_index[c]] = True
        for name in ("lp",):
            if name in st:
                t.seen[name] = max(t.seen.get(name, 0), st[name])
        return st

    def run(self, stmts, default, st, guard, then):
        """Walks `stmts` from `st` under `guard`; `then(st, guard)` continues a permitted
        route, and a rejected one becomes a `drop` case."""
        for i, s in enumerate(stmts):
            if isinstance(s, RouteUpdate):
                st = self.update(st, s)
            elif isinstance(s, PolicyIf):
                x = self.holds(st, s.guard)
                rest = stmts[i + 1:]
                if x is not False:
                    g = guard if x is True else both(guard, x)
                    if g:
                        self.run(s.true_statements + rest, default, st, g, then)
                if x is not True:
                    self.run(s.false_statements + rest, default, st, guard, then)
                return
            else:
                return then(st, guard) if s.decision is PolicyDecision.PERMIT else self.cases.append((guard, None))
        return then(st, guard) if default is PolicyDecision.PERMIT else self.cases.append((guard, None))

    def policy(self, p, st, guard, then):
        p = _specialize_policy_prefix(p, self.t.prefix)
        self.run(p.statements, p.default, {**st, "nh_written": False}, guard, then)

    def offer(self, st, guard, dst, cls, extra=()):
        """The case of a route arriving at core `dst`, or a `drop` when its next hop does
        not resolve there."""
        t = self.t
        nh = st["nh"]
        cost = 0 if nh is None or isinstance(nh, DiscardNextHop) else t.net.next_hop_domain.cost(dst, t.net.next_hop_domain.encode(nh))
        if cost is None:
            return self.cases.append((guard, None))
        t.seen["igp"] = max(t.seen.get("igp", 0), cost)
        ups = [f"{n}={st[n]}" for n in ("lp", "len", "org") if n in st]
        if "len" not in st and st["grown"]:
            ups.append(f"len+={st['grown']}")
        ups += [f"cls={cls}", f"igp={cost}", *extra]
        ups += [f"comm.{j}={int(b)}" for j, b in sorted(st["comm"].items())]
        self.cases.append((guard, ups))


class Translation:
    def __init__(self, size, prefix, mode, variants=False, free=0):
        self.u = u = Universe(size, prefix, mode, variants)
        self.net, self.prefix, self.mode, self.free = u.net, prefix, mode, free
        net = self.net
        assert all(not i.med_present and i.med == 0 for i in u.inputs.values()), "MED is present"
        assert not net.route_reflector_client_egresses, "route reflection"
        self.seen = {"lp": 100}
        self.bits = {}
        self.width = {"len": LEN, "lp": 11}
        # Free length bits per actor, after the bits `communities.py` lays out.
        self.fbits = {a: [u.bits + a * free + i for i in range(free)] for a in range(len(u.actors))} if free else {}
        self.env = u.bits + len(u.actors) * free
        self.n = max(u.egress.values()) + 1

    def asp(self, kind, what):
        """The `asp` bit carrying a fact about the path's contents."""
        return self.bits.setdefault((kind, what), len(self.bits))

    def observe(self, obs, path):
        dom = self.net.as_path_domain
        return dom.match(StateMatch(self.net.policy_as_path_observation_ids[obs]), dom.encode(path))

    def facts(self, path):
        """The `asp` field of a route with this path."""
        x = 0
        for (kind, what), i in self.bits.items():
            hit = (self.observe(what, path) if kind == "obs" else
                   bool(path) and path[0] == what if kind == "first" else what in path)
            x |= hit << i
        return x

    def build(self):
        u, net = self.u, self.net
        into = {r: [] for r in net.routers}  # core -> (peer address, lines)
        tail = []

        # Edges that read the path's contents come first, so that `asp` is laid out before
        # the imports that write it.
        for g in net.external_egresses:
            w = Walk(self, None)
            if g.allow_remote_as_out is not AllowRemoteAsOutMode.ALWAYS:
                first = g.allow_remote_as_out is AllowRemoteAsOutMode.EXCEPT_FIRST
                w.cases.append(([frozenset([f"asp.{self.asp('first' if first else 'has', g.receiver_as)}"])], None))
            # The advertisement keeps the route's record and its communities as exported;
            # the egress has this one offer, so nothing else of it is compared.
            w.policy(g.export_policy, w.start(), TRUE, lambda st, guard: w.cases.append(
                (guard, [f"comm.{j}={int(b)}" for j, b in sorted(st["comm"].items())])))
            tail.append((u.node[g.src], u.egress[g.name], w.cases))
        for s in net.sessions:
            if s.kind is not SessionType.IBGP or not s.next_hop_self:
                raise NotImplementedError("an eBGP session between cores or one without next-hop-self")
            w = Walk(self, None)
            w.cases.append(([frozenset(["cls=2"])], None))

            def sent(st, guard, s=s, w=w):
                # Next-hop-self: the sender's address unless the export policy wrote one.
                st = st if st["nh_written"] else {**st, "nh": s.sender_address}
                w.policy(s.import_policy, st, guard, lambda st, guard: w.offer(st, guard, s.dst, 2))

            w.policy(s.export_policy, w.start(), TRUE, sent)
            into[s.dst].append((int(s.sender_address), u.node[s.src], w.cases))
        self.width["asp"] = max(len(self.bits), 1)

        origins = []
        for a, e in enumerate(u.actors):
            v = u.source[a]
            comm = " ".join(f"e{u.input[a, j]}" if (a, j) in u.input else "0" for j in range(len(u.atoms)))
            grow = f" len=[{' '.join([f'e{i}' for i in self.fbits[a]] + ['0'] * (LEN - self.free))}]" if self.free else ""
            origins.append(f"origin {v} e{u.avail[a]} : src={a + 1}{grow} comm=[{comm}]")
            cases = []
            base = u.inputs[e.ingress]
            for k, ad in enumerate(ADS if u.vbits else ADS[:1]):
                inp = ad(base)
                pick = [frozenset(f"{'' if k >> i & 1 else '!'}e{bit}" for i, bit in enumerate(u.vbits.get(a, ())))]
                if not e.allow_local_as_in and e.receiver_as in inp.as_path:
                    cases.append((pick, None))
                    continue
                # With free lengths the path is the baseline with its last AS repeated; the
                # cases must not depend on how often.
                found = []
                for extra in range(1 << self.free):
                    path = inp.as_path + inp.as_path[-1:] * extra
                    w = Walk(self, path)
                    st = w.start(lp=100, org=inp.origin.preference, nh=inp.next_hop, grown=len(inp.as_path))
                    if not self.free:
                        st["len"] = len(path)
                    w.policy(e.import_policy, st, pick, lambda st, guard, w=w, path=path: w.offer(
                        st, guard, e.dst, 1, [f"asp={self.facts(path)}"] if self.bits else []))
                    found.append(w.cases)
                if any(f != found[0] for f in found):
                    raise NotImplementedError(f"actor {a}'s import depends on its free path length")
                cases += found[0]
            into[e.dst].append((int(e.sender_address), v, cases))
        if u.local is not None:
            i = u.local
            origins.append(f"origin {u.local_node} : src={len(u.actors) + 1}")
            w = Walk(self, i.as_path)
            st = w.start(lp=ARMS[self.mode.split("-", 1)[1]], len=len(i.as_path), org=OriginType.IGP.preference, nh=None,
                         comm={j: c in i.communities for j, c in enumerate(u.atoms)})
            self.seen["lp"] = max(self.seen["lp"], st["lp"])
            w.policy(i.policy, st, TRUE, lambda st, guard: w.offer(
                st, guard, i.router, 0, [f"asp={self.facts(i.as_path)}"] if self.bits else []))
            into[i.router].append((0, u.local_node, w.cases))

        assert self.seen["lp"] < 1 << self.width["lp"]
        self.width |= {"org": 2, "cls": 2, "igp": max(self.seen.get("igp", 0).bit_length(), 1),
                       "src": (len(u.actors) + 1).bit_length(), "comm": len(u.atoms)}
        assert len(u.atoms) <= 63
        fields = ["lp", "len", "org", "cls", "igp", "src", "asp", "comm"]
        lines = [f"env {self.env}", "fields " + " ".join(f"{n}:{self.width[n]}" for n in fields),
                 "key -lp +len +org +cls +igp", f"routers {self.n}",
                 "fail " + " ".join(f"e{u.avail[a]}" for a in u.avail)]
        lines += origins
        # A core's incoming edges in peer-address order, the decision's last tie-break.
        edges = [(src, u.node[r], cases) for r in net.routers for _, src, cases in sorted(into[r], key=lambda x: x[:2])]
        self.cases = 0
        for src, dst, cases in edges + tail:
            lines.append(f"edge {src} {dst}")
            for guard, ups in cases:
                lines.append(f"case {' | '.join(' '.join(sorted(t)) or 'true' for t in guard)} : {' '.join(ups) if ups is not None else 'drop'}")
            self.cases += len(cases)
        self.edges = len(edges) + len(tail)
        for name, v, test in self.queries():
            lines.append(f"query {name} some {v}{{{test}}}" if test is not None else f"query {name} some !{v}{{}}")
        return "\n".join(lines) + "\n"

    def queries(self):
        """Each query's name, router, and test on its route (None: it holds no route)."""
        u = self.u
        out = []
        if u.local is None:
            for g in self.net.external_egresses:
                out.append((f"none:{g.name}", u.egress[g.name], None))
                out.append((f"bte:{g.name}", u.egress[g.name], f"comm.{u.bte}"))
            return out
        for r in u.cores:
            out.append((f"none:{r}", u.node[r], None))
            out.append((f"foreign:{r}", u.node[r], f"src!={len(u.actors) + 1}"))
        return out


def check(t, text, samples):
    """Compares the spec's synchronous rounds with symbolic-bgp's simulation in sampled
    environments: random availability, input communities, and advertisements."""
    from rec_sim import Sim
    from rec_spec import Spec

    u, net = t.u, t.net
    sim = Sim(Spec(text))
    rng = random.Random(1)
    local = ({LOCAL: IngressInput(True, ARMS[u.mode.split("-", 1)[1]], 0, False, OriginType.IGP)}
             if u.local is not None else {})
    hits = {}
    for n in range(samples):
        env = [rng.random() < (0.9 if i < len(u.avail) else 0.3) for i in range(t.env)]
        inputs = {}
        for a, edge in enumerate(u.actors):
            base = ADS[sum(env[bit] << i for i, bit in enumerate(u.vbits.get(a, ())))](u.inputs[edge.ingress])
            if t.free:
                base = replace(base, as_path=base.as_path + base.as_path[-1:] * sum(env[bit] << i for i, bit in enumerate(t.fbits[a])))
            comms = frozenset(u.atoms[j] for j in range(len(u.atoms)) if (a, j) in u.input and env[u.input[a, j]])
            inputs[edge.ingress] = replace(base, communities=comms) if env[u.avail[a]] else ExternalIngressInput(False)
        result = _simulate_compiled(net, t.prefix, inputs | local, ConvergesBy(4 * len(net.routers) + 4))
        assert result.status == SimulationStatus.CONVERGED
        final = result.trace[-1].routes
        state = sim.run(env)
        assert state is not None, "the spec's rounds do not settle"
        for (name, no, dnf) in sim.sp.queries:
            if name.startswith(("none:ebgp", "bte:")):
                g = next(g for g in net.external_egresses if g.name == name.split(":", 1)[1])
                ad = net._export_candidate(t.prefix, final[net.routers.index(g.src)], g)
                truth = ad is None if name.startswith("none") else ad is not None and BTE in ad.communities
            else:
                route = final[net.routers.index(name.split(":", 1)[1])]
                truth = route is None if name.startswith("none") else route is not None and route.ingress != LOCAL
            got = sim.holds(state, dnf, env)
            assert truth == got, f"sample {n} {name}: {truth} vs {got}"
            kind = name.split(":", 1)[0]
            hits[kind] = hits.get(kind, 0) + truth
        # Beyond the queries: every core's selected route, field by field.
        for r in u.cores:
            route, rec = final[net.routers.index(r)], state[u.node[r]]
            assert (route is None) == (rec is None), f"sample {n} {r}: {route} vs {rec}"
            if route is not None:
                want = (route.local_preference, route.as_path_length, route.origin.preference, net._source_class(route),
                        net._resolution_cost(r, route), sorted(u.atom_index[c] for c in route.communities))
                have = (rec["lp"], rec["len"], rec["org"], rec["cls"], rec["igp"],
                        [j for j in range(len(u.atoms)) if rec["comm"] >> j & 1])
                assert want == have, f"sample {n} {r}: {want} vs {have}"
    print(f"ok: {samples} environments x {len(sim.sp.queries)} queries and {len(u.cores)} selected routes agree; violations seen: {hits}")


def main():
    args = sys.argv[1:]
    samples = free = None
    if "--check" in args:
        i = args.index("--check")
        samples = int(args[i + 1])
        del args[i:i + 2]
    if "--free" in args:
        i = args.index("--free")
        free = int(args[i + 1])
        del args[i:i + 2]
    variants = "--variants" in args
    args = [a for a in args if a != "--variants"]
    size, out = int(args[0]), Path(args[1])
    prefix = IPv4Network(args[2] if len(args) > 2 else "8.8.8.0/24")
    mode = args[3] if len(args) > 3 else "bte"
    start = time.time()
    t = Translation(size, prefix, mode, variants, free or 0)
    loaded = time.time() - start
    text = t.build()
    if samples is None:
        out.write_text(text)
        print(f"actors={len(t.u.actors)} env={t.env} routers={t.n} fields={' '.join(f'{n}:{w}' for n, w in t.width.items())} "
              f"edges={t.edges} cases={t.cases} queries={len(t.queries())} load_s={loaded:.1f} build_s={time.time() - start - loaded:.2f}")
    else:
        check(t, out.read_text(), samples)


if __name__ == "__main__":
    main()
