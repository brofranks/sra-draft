"""Spec parsing and concrete, first-match routing semantics for the Python baselines."""


def lit(w):
    """A literal `e3`, `!a1`, `s0`, ... as (kind, index, value)."""
    neg = w.startswith("!")
    w = w.lstrip("!")
    assert w[0] in "eaps", f"a guard literal {w} is none of e, a, p, and s"
    return w[0], int(w[1:]), not neg


def split(words):
    """Words separated by `|` into terms."""
    terms = [[]]
    for x in words:
        if x == "|":
            terms.append([])
        else:
            terms[-1].append(x)
    return terms


def atom(a):
    """The words `[!]v r.. [: lit..]` as ((v, ranks, attribute literals), required value)."""
    c = a.index(":") if ":" in a else len(a)
    attr = [lit(x)[1:] for x in a[c + 1:]]
    return (int(a[0].lstrip("!")), [int(x) for x in a[1:c]], attr), a[0][0] != "!"


def parse(text):
    spec = {"edges": [], "queries": [], "rels": [], "budget": None, "attrs": 0, "inject": {},
            "fail": None, "assume": [], "preds": [], "sels": []}
    sym = text.startswith("sym")
    for line in text.splitlines():
        w = line.split()
        nums = [int(x) for x in w[1:] if x.lstrip("-").isdigit()]
        match w[0]:
            case "sym":
                spec["bits"], spec["attrs"], spec["top"] = int(w[2]), int(w[4]), int(w[6])
            case "bits":
                spec["bits"], spec["top"] = int(w[1]), int(w[3])
            case "origin":
                spec["origin"] = nums
            case "inject":
                spec["inject"][nums[0]] = list(zip(nums[1::2], nums[2::2]))
            case "fail":
                spec["fail"] = nums
            case "order":
                spec["order"] = nums
            case "groups" | "group":
                # Variable placement only; the stable-state semantics is unchanged.
                pass
            case "pred":
                spec["preds"].append([[lit(x)[1:] for x in t] for t in split(w[1:])])
            case "assume":
                spec["assume"].extend([lit(x)[1:] for x in t] for t in split(w[1:]))
            case "sel":
                spec["sels"].append(atom(w[1:])[0])
            case "edge":
                spec["edges"].append((nums[0], nums[1], []))
            case "case" if sym:
                c = w.index(":")
                terms = []
                for t in split(w[1:c]):
                    env, attr, pred, sel = [], [], [], []
                    for x in t:
                        k, i, v = lit(x)
                        {"e": env, "a": attr, "p": pred, "s": sel}[k].append((i, v))
                    terms.append((env, attr, pred, sel))
                table, write = [spec["top"]] * (spec["top"] + 1), [[] for _ in range(spec["top"] + 1)]
                for e in w[c + 1:]:
                    x, e = e.split(">", 1)
                    x = int(x)
                    e = e.split(";")
                    table[x] = int(e[0])
                    write[x] = [(int(a[1:]), v == "1") for a, v in (y.split("=") for y in e[1:])]
                spec["edges"][-1][2].append((terms, table, write))
            case "case":
                mask, bits = nums[0], nums[1]
                env = [(i, bool(bits >> i & 1)) for i in range(64) if mask >> i & 1]
                spec["edges"][-1][2].append(([(env, [], [], [])], nums[2:], [[] for _ in nums[2:]]))
            case "query":
                no = w[2:3] == ["no"]
                terms, term, atoms = [], [], []
                for x in w[2 + no:] + ["|"]:
                    if x in ("&", "|"):
                        if term:
                            atoms.append(atom(term))
                        term = []
                        if x == "|":
                            terms.append(atoms)
                            atoms = []
                    else:
                        term.append(x)
                spec["queries"].append((w[1], no, terms))
            case "budget":
                spec["budget"] = nums[0]
            case "rel":
                spec["rels"].append((nums, []))
            case "row":
                spec["rels"][-1][1].append(nums)
            case k:
                raise ValueError(f"unknown spec line {k}")
    if spec["fail"] is None:
        spec["fail"] = list(range(spec["bits"]))
    return spec


def offers(spec, env, sel, att, v):
    """Router v's offers as (rank, attributes) under the first case of each edge that holds."""
    top = spec["top"]
    pred = [any(all(env[i] == b for i, b in t) for t in p) for p in spec["preds"]]
    out = [(spec["origin"][v], sum(1 << j for j, e in spec["inject"].get(v, []) if env[e]))]
    for src, dst, cases in spec["edges"]:
        if dst != v:
            continue
        a = att[src]
        holds = [table for table in cases if any(
            all(env[i] == b for i, b in e) and all((a >> j & 1) == b for j, b in x)
            and all(pred[k] == b for k, b in p)
            and all(selects(spec, sel, att, *spec["sels"][k]) == b for k, b in s)
            for e, x, p, s in table[0])]
        if not holds:
            out.append((top, a))
            continue
        _, table, write = holds[0]
        for j, b in write[sel[src]]:
            a = a | 1 << j if b else a & ~(1 << j)
        out.append((table[sel[src]], a))
    return out


def stable(spec, env, sel, att):
    """Whether every router selects its best offer, in attributes too below top."""
    top = spec["top"]
    for v in range(len(spec["origin"])):
        o = offers(spec, env, sel, att, v)
        if sel[v] != min(r for r, _ in o) or sel[v] != top and (sel[v], att[v]) not in o:
            return False
    return True


def selects(spec, rank, attr, v, bad, lits):
    """Whether router v selects one of `bad` with attribute literals `lits`."""
    return rank[v] in bad and (rank[v] == spec["top"] or all((attr[v] >> j & 1 == 1) == b for j, b in lits))


def holds(spec, rank, attr, terms):
    """Whether the selections satisfy the query formula `terms`."""
    return any(all(selects(spec, rank, attr, *a) == b for a, b in t) for t in terms)


def admitted(spec, env, budget):
    """Whether the environment satisfies the assumption and clears at most `budget` failure bits."""
    ok = not spec["assume"] or any(all(env[i] == b for i, b in t) for t in spec["assume"])
    return ok and (budget is None or sum(not env[i] for i in spec["fail"]) <= budget)
