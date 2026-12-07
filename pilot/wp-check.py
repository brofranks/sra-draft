#!/usr/bin/env python3
"""Cross-checks goal-directed projection against the forward baseline and both references.

  wp-check.py SPEC... [--budgets none,1] [--decide]

Per spec and budget, compares answer, count, and hash of: the engine with goals, the engine
with `HYBRID_NEED=all`, `rec_sim.py` (only where the plan has no cut, so the stable state is unique), and
`rec_smt.py`.
With `--decide`, also checks that every `some` SAT answer equals the projection.
"""
import os, subprocess, sys

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
ENGINE = os.path.join(ROOT, 'engine/target/release/examples/rec')
PY = os.environ.get('HYBRID_PYTHON', '/repos/.hybrid/venv/bin/python3')


def cuts(spec):
    out = subprocess.run([ENGINE, spec, 'project', 'none', '-'], capture_output=True, text=True, check=True).stdout
    return int(out.split('cut=')[1].split()[0])


def rows(cmd, env=None):
    out = subprocess.run(cmd, capture_output=True, text=True, env=env, check=True).stdout
    return {l.split('\t')[0]: tuple(l.split('\t')[3:6]) for l in out.splitlines() if l and not l.startswith('#')}


def main():
    args = [a for a in sys.argv[1:] if not a.startswith('--')]
    budgets = ['none', '1', '2']
    decide = '--decide' in sys.argv
    bad = 0
    for spec in args:
        for b in budgets:
            got = {
                'goals': rows([ENGINE, spec, 'project', b]),
                'all': rows([ENGINE, spec, 'project', b], dict(os.environ, HYBRID_NEED='all')),
                'smt': rows([PY, os.path.join(ROOT, 'baselines/rec_smt.py'), spec, 'project', b]),
            }
            if cuts(spec) == 0:
                got['sim'] = rows([PY, os.path.join(ROOT, 'baselines/rec_sim.py'), spec, b])
            if decide:
                d = rows([ENGINE, spec, 'decide', b])
            for q, want in got['goals'].items():
                for name, r in got.items():
                    if r[q] != want:
                        bad += 1
                        print(f'DIFF {os.path.basename(spec)} {b} {q}: goals={want} {name}={r[q]}')
                if decide and d[q][0] != 'skip' and d[q][0] != want[0]:
                    bad += 1
                    print(f'DIFF {os.path.basename(spec)} {b} {q}: goals={want[0]} decide={d[q][0]}')
            print(f'checked {os.path.basename(spec)} {b}: {len(got["goals"])} queries', flush=True)
    print('OK' if bad == 0 else f'{bad} differences')
    sys.exit(bad != 0)


main()
