"""Replaces a symbolic spec's queries with the route-leak matrix of its egresses.

A spec from `communities.py` in a `bte` mode has, per egress, a query `bte:<egress>` listing
the egress router's ranks, and every rank's attribute group is the external actor its route
came from. For each egress and each actor with a rank there, the output asks
`from:<group>:<egress>`: the egress exports a route that came from that actor. Whether it does
depends on that route winning selection against every other actor's.

Usage: leaks.py <in> <out>
"""

import sys


def main():
    group, out, queries = [], [], []
    for line in open(sys.argv[1]):
        w = line.split()
        if w[0] == "group":
            group = [int(x) for x in w[1:]]
        if w[0] != "query":
            out.append(line)
        elif w[1].startswith("bte:"):
            ranks = [int(x) for x in w[3 : w.index(":")]]
            for g in sorted({group[x] for x in ranks}):
                mine = " ".join(str(x) for x in ranks if group[x] == g)
                queries.append(f"query from:{g}:{w[1][4:]} {w[2]} {mine}\n")
    open(sys.argv[2], "w").writelines(out + queries)
    print(f"queries={len(queries)}")


main()
