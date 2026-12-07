#!/usr/bin/env python3
"""Capped micro-sweeps of the rank-free cores against the flat Z3 reference.

  rec_bench.py OUT.tsv PLAN [CAP_SECONDS]

PLAN lines: `family comm odd|- budget method sizes...`, where method is `project` (BDD
core), `decide` (circuit core + SAT), `ask` (backward engine, steps from `HYBRID_ASK`), `smt` (flat Z3, one call per query), or `ref` (flat Z3
projection by enumerating environments). Sizes run in order and stop at the first size
that fails or times out. Rows already in OUT are skipped, so a rerun resumes.
"""
import os, resource, subprocess, sys, time

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
BIN = os.path.join(os.environ.get('CARGO_TARGET_DIR', os.path.join(ROOT, 'engine/target')), 'release/examples/rec')
PY = os.environ.get('HYBRID_PYTHON', '/repos/.hybrid/venv/bin/python3')
SPECS = os.path.join(ROOT, 'results/specs')
HEAD = 'family\tcomm\todd\tbudget\tmethod\tsize\tenv\tquery\tkind\tanswer\tcount\thash\tms\tstatus\twall_ms\tstats\n'


def limit():
    resource.setrlimit(resource.RLIMIT_AS, (8 << 30, 8 << 30))


def spec(fam, size, comm, odd):
    os.makedirs(SPECS, exist_ok=True)
    path = os.path.join(SPECS, f'{fam}-{size}-{comm}{"-odd" if odd else ""}.spec')
    subprocess.run([PY, os.path.join(HERE, 'rec.py'), fam, str(size), str(comm), path] + (['odd'] if odd else []), check=True)
    env = next(int(l.split()[1]) for l in open(path) if l.startswith('env '))
    return path, env


def run(method, path, budget, cap):
    cmd = {
        'project': [BIN, path, 'project', budget],
        'decide': [BIN, path, 'decide', budget],
        'ask': [os.path.join(os.path.dirname(BIN), 'ask'), path, budget],
        'smt': [PY, os.path.join(ROOT, 'baselines/rec_smt.py'), path, 'decide', budget],
        'ref': [PY, os.path.join(ROOT, 'baselines/rec_smt.py'), path, 'project', budget],
    }[method]
    t = time.time()
    try:
        p = subprocess.run(cmd, capture_output=True, text=True, timeout=cap, preexec_fn=limit)
        status = 'ok' if p.returncode == 0 else f'exit{p.returncode}'
        out = p.stdout
        if status != 'ok':
            err = (p.stderr.strip().splitlines() or ['?'])[-1]
            status += ':' + err[:80].replace('\t', ' ')
    except subprocess.TimeoutExpired as e:
        status, out = 'timeout', (e.stdout or b'').decode() if isinstance(e.stdout, bytes) else (e.stdout or '')
    return status, out, (time.time() - t) * 1e3


def main():
    out_path, plan_path = sys.argv[1], sys.argv[2]
    cap = float(sys.argv[3]) if len(sys.argv) > 3 else 20
    done = set()
    if os.path.exists(out_path):
        for l in open(out_path).read().splitlines()[1:]:
            w = l.split('\t')
            if len(w) >= 14:
                done.add(tuple(w[:6]))
    else:
        open(out_path, 'w').write(HEAD)
    for line in open(plan_path):
        line = line.split('#')[0].split()
        if not line:
            continue
        fam, comm, odd, budget, method, *sizes = line
        for size in sizes:
            key = (fam, comm, odd, budget, method, size)
            if key in done:
                prior = [l for l in open(out_path) if tuple(l.split('\t')[:6]) == key]
                if any(l.split('\t')[13] != 'ok' for l in prior):
                    break
                continue
            path, env = spec(fam, int(size), int(comm), odd == 'odd')
            status, out, wall = run(method, path, budget, cap)
            rows = [l.split('\t') for l in out.splitlines() if l and not l.startswith('#')]
            with open(out_path, 'a') as f:
                if not rows or status != 'ok':
                    f.write('\t'.join(list(key) + [str(env), '-', '-', '-', '-', '-', '-', status, f'{wall:.0f}', '-']) + '\n')
                for r in rows if status == 'ok' else []:
                    r += ['-'] * (8 - len(r))
                    f.write('\t'.join(list(key) + [str(env)] + r[:2] + r[3:7] + [status, f'{wall:.0f}', r[7]]) + '\n')
            print(fam, comm, odd, budget, method, size, status, f'{wall:.0f}ms', flush=True)
            if status != 'ok':
                break


main()
