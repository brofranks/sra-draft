#!/usr/bin/env python3
"""A patch for `HYBRID_PATCH` from two record specs of one shape.

  specdiff.py OLD NEW NAME

Prints a step NAME that replaces each origin and edge of OLD whose lines differ in NEW, and
a step `revert-NAME` that puts OLD's back. Origins and edges are matched by position.
"""
import sys


def items(path):
    out = {'origin': [], 'edge': []}
    for l in open(path).read().split('\n'):
        w = l.split(None, 1)
        if w[:1] == ['origin'] or w[:1] == ['edge']:
            out[w[0]].append([l])
        elif w[:1] == ['case']:
            out['edge'][-1].append(l)
    return out


old, new = items(sys.argv[1]), items(sys.argv[2])
steps = [[f'step {sys.argv[3]}'], [f'step revert-{sys.argv[3]}']]
for kind in ('origin', 'edge'):
    assert len(old[kind]) == len(new[kind]), f'{kind} count differs'
    for k, (a, b) in enumerate(zip(old[kind], new[kind])):
        if a != b:
            steps[0] += [f'@{k} {b[0]}', *b[1:]]
            steps[1] += [f'@{k} {a[0]}', *a[1:]]
print('\n'.join(steps[0] + steps[1]))
