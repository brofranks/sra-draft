"""Parser for rank-free record specs (see engine/src/net.rs for the format), shared by the
references."""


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
