"""Solves a DIMACS stream and returns only the true BDD level variables."""

import sys

import z3


def main():
    levels = int(sys.argv[1])
    solver = z3.Tactic("sat").solver()
    print("ready", flush=True)
    _, _, n, _ = sys.stdin.buffer.readline().split()
    variables = [z3.Bool(f"v{i}") for i in range(1, int(n) + 1)]
    negative = [z3.Not(v) for v in variables]
    for line in sys.stdin.buffer:
        ids = list(map(int, line.split()))
        solver.add(z3.Or([variables[i - 1] if i > 0 else negative[-i - 1] for i in ids[:-1]]))
    result = solver.check()
    if result == z3.sat:
        model = solver.model()
        print("sat", " ".join(str(i) for i, v in enumerate(variables[:levels], 1)
                              if z3.is_true(model.eval(v, model_completion=True))))
    else:
        print(result)


if __name__ == "__main__":
    main()
