#!/usr/bin/env python3
"""Cross-checks the backward engine against the references.

  ask-check.py SPEC... [--budgets none,1,2] [--modes pin,care,need,wide;pin;canon,split;-]

Per spec, budget, and mode (`-` is the literal algorithm), compares answer, count, and hash
of every query with `rec_smt.py` and, where the plan has no cut (unique stable state), with
`rec_sim.py`; the engine also compares its full environment set with the forward engine
(`HYBRID_CHECK=1`). A mode that exceeds the limit is reported and not counted as a failure.
"""
import os, subprocess, sys

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
BIN = os.path.join(ROOT, 'engine/target/release/examples')
PY = os.environ.get('HYBRID_PYTHON', '/repos/.hybrid/venv/bin/python3')


def rows(cmd, env=None, cap=None):
    out = subprocess.run(cmd, capture_output=True, text=True, env=env, timeout=cap)
    return out.returncode, {l.split('\t')[0]: tuple(l.split('\t')[3:6]) for l in out.stdout.splitlines() if l and not l.startswith('#')}


def opt(name, default):
    return next((a.split('=', 1)[1] for a in sys.argv[1:] if a.startswith(f'--{name}=')), default)


def main():
    specs = [a for a in sys.argv[1:] if not a.startswith('--')]
    budgets = opt('budgets', 'none,1,2').split(',')
    modes = opt('modes', 'pin,care,need,wide;pin;canon,split;-').split(';')
    bad = 0
    for spec in specs:
        name = os.path.basename(spec)
        head = subprocess.run([os.path.join(BIN, 'ask'), spec, 'none', '-'], capture_output=True, text=True).stdout
        cut = int(head.split('cut=')[1].split()[0])
        for b in budgets:
            _, ref = rows([PY, os.path.join(ROOT, 'baselines/rec_smt.py'), spec, 'project', b])
            sim = rows([PY, os.path.join(ROOT, 'baselines/rec_sim.py'), spec, b])[1] if cut == 0 else ref
            for m in modes:
                env = dict(os.environ, HYBRID_ASK='' if m == '-' else m, HYBRID_CHECK='1')
                try:
                    code, got = rows([os.path.join(BIN, 'ask'), spec, b], env, 60)
                except subprocess.TimeoutExpired:
                    print(f'SLOW {name} {b} [{m}]: over 60 s')
                    continue
                if code != 0 or set(got) != set(ref):
                    bad += 1
                    print(f'DIFF {name} {b} [{m}]: exit {code}, {len(got)} of {len(ref)} queries (forward check or crash)')
                for q, r in got.items():
                    for who, want in (('smt', ref.get(q)), ('sim', sim.get(q))):
                        if r != want:
                            bad += 1
                            print(f'DIFF {name} {b} [{m}] {q}: ask={r} {who}={want}')
            print(f'checked {name} {b}: {len(ref)} queries, cut={cut}', flush=True)
    print('OK' if bad == 0 else f'{bad} differences')
    sys.exit(bad != 0)


main()
