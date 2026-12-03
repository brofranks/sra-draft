"""Reduced environment decision diagrams for S2 reference and flat-SMT output.

The family declares bit i at level i. Serialization follows the S0 low-first
postorder contract. The supplied count comes from the reference recurrence or
from exhausted SMT models, separately from the digest.
"""

from struct import pack


class Diagram:
    def __init__(self, bits):
        self.bits = bits
        self.nodes = [(bits, 0, 0), (bits, 1, 1)]
        self.unique = {}

    def node(self, bit, lo, hi):
        if lo == hi:
            return lo
        key = (bit, lo, hi)
        if key not in self.unique:
            self.unique[key] = len(self.nodes)
            self.nodes.append(key)
        return self.unique[key]

    def budget(self, k):
        if k is None:
            return 1
        row = [1] * (k + 1)
        for bit in reversed(range(self.bits)):
            row = [self.node(bit, lo, hi) for lo, hi in zip([0, *row], row)]
        return row[k]

    def within(self, domain, hit, no):
        """Intersects domain with hit or with its complement."""
        known = {}
        stack = [(domain, hit, False)]
        while stack:
            d, h, expanded = stack.pop()
            key = (d, h)
            if key in known:
                continue
            if d == 0 or h < 2:
                known[key] = d if bool(h) != no else 0
                continue
            if d == 1 and not no:
                known[key] = h
                continue
            a, dl, dh = self.nodes[d]
            b, hl, hh = self.nodes[h]
            bit = min(a, b)
            low = (dl if a == bit else d, hl if b == bit else h)
            high = (dh if a == bit else d, hh if b == bit else h)
            if expanded:
                known[key] = self.node(bit, known[low], known[high])
            else:
                stack.extend([(d, h, True), (*high, False), (*low, False)])
        return known[domain, hit]

    def points(self, masks):
        """Builds a diagram bottom up from distinct complete environment masks."""
        row = dict.fromkeys(masks, 1)
        for i in reversed(range(self.bits)):
            if not row:
                break
            bit = 1 << i
            row = {p: self.node(i, row.get(p, 0), row.get(p | bit, 0))
                   for p in {mask & ~bit for mask in row}}
        return row.get(0, 0)

    def digest(self, root):
        value = 0x6c62272e07bb014262b821756295c58d

        def feed(data):
            nonlocal value
            for byte in data:
                value = ((value ^ byte) * 0x1000000000000000000013b) & ((1 << 128) - 1)

        feed(pack("<I", self.bits))
        ids = {0: 0, 1: 1}
        stack = [(root, False)]
        while stack:
            node, expanded = stack.pop()
            if node in ids:
                continue
            bit, lo, hi = self.nodes[node]
            if expanded:
                feed(pack("<III", bit, ids[lo], ids[hi]))
                ids[node] = len(ids)
            else:
                stack.extend([(node, True), (hi, False), (lo, False)])
        feed(pack("<I", ids[root]))
        return f"{value:032x}"
