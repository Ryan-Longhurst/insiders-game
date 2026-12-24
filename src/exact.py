"""Solve the n-round game in exact fractions and write a certificate for verify.py.

Method. V_n is a concave function of p made of straight pieces. One linear programme finds the
piece at a given p, from the opponent's side: they choose a mix over their bids, and after each
insider bid i a mix over the lines of V_{n-1}. It is solved by the revised simplex method in
exact fractions, with Bland's rule so that it cannot cycle. The remaining pieces are found by
going to the point where two known lines cross and solving again.

Nothing here needs to be trusted: verify.py checks the output without using this file.

Usage: python src/exact.py m rounds [--out FILE]
Example: python src/exact.py 4 8          (about 2 seconds)
         python src/exact.py 5 5          (under a minute)
"""
import argparse
import json
import time
from fractions import Fraction

from flint import fmpq, fmpq_mat

ZERO, ONE = Fraction(0), Fraction(1)


def payoff(worth, i, j):
    """The insider's profit when the insider bids i and the opponent bids j."""
    return 0 if i == j else (worth - i if i > j else j - worth)


def to_flint(x):
    return fmpq(x.numerator, x.denominator)


def from_flint(x):
    return Fraction(int(x.p), int(x.q))


def solve_at(m, p, lines):
    """Find the piece of the new value function at belief p.

    The unknowns are a and b (what the insider can earn if the share is worth 0 or m), the
    opponent's mix t over bids, a mix u[i] over the old lines after each insider bid i, and
    slack variables. The aim is to make (1-p) a + p b as small as possible.

    Returns the line (a, b), t, u, and the insider's plan, read from the dual solution.
    """
    size = 3 * m + 1                                            # number of equations
    names, costs, columns = [], [], []

    def add(name, cost, column):
        names.append(name)
        costs.append(cost)
        columns.append(column)

    # Rows 0..m-1: worth 0, one per insider bid. Rows m..2m-1: worth m.
    # Rows 2m..3m-1: each u[i] adds up to 1. Row 3m: t adds up to 1.
    add("a", 1 - p, {i: ONE for i in range(m)})
    add("b", p, {m + i: ONE for i in range(m)})
    for j in range(m):
        column = {i: Fraction(-payoff(0, i, j)) for i in range(m)}
        column.update({m + i: Fraction(-payoff(m, i, j)) for i in range(m)})
        column[3 * m] = ONE
        add(("t", j), ZERO, column)
    for i in range(m):
        for k, (a, b) in enumerate(lines):
            add(("u", i, k), ZERO, {i: -a, m + i: -b, 2 * m + i: ONE})
    for row in range(2 * m):
        add(("slack", row), ZERO, {row: -ONE})
    index = {name: c for c, name in enumerate(names)}
    right_side = fmpq_mat(size, 1, [fmpq(0)] * (2 * m) + [fmpq(1)] * (m + 1))

    # Starting point: the opponent bids 0 and always moves to the first old line.
    start_0 = [payoff(0, i, 0) + lines[0][0] for i in range(m)]
    start_m = [payoff(m, i, 0) + lines[0][1] for i in range(m)]
    tight = (max(range(m), key=lambda i: start_0[i]), m + max(range(m), key=lambda i: start_m[i]))
    basis = [index["a"], index["b"], index["t", 0]] + [index["u", i, 0] for i in range(m)]
    basis += [index["slack", row] for row in range(2 * m) if row not in tight]

    while True:
        matrix = fmpq_mat(size, size, [to_flint(columns[c].get(row, ZERO)) for row in range(size) for c in basis])
        inverse = matrix.inv()
        solution = inverse * right_side
        dual = fmpq_mat(1, size, [to_flint(costs[c]) for c in basis]) * inverse
        dual = [dual[0, row] for row in range(size)]

        def reduced_cost(c):
            return to_flint(costs[c]) - sum((dual[row] * to_flint(v) for row, v in columns[c].items()), fmpq(0))

        in_basis = set(basis)
        entering = next((c for c in range(len(columns)) if c not in in_basis and reduced_cost(c) < 0), None)
        if entering is None:
            break
        direction = inverse * fmpq_mat(size, 1, [to_flint(columns[entering].get(row, ZERO)) for row in range(size)])
        _, _, leaving = min((solution[row, 0] / direction[row, 0], basis[row], row)
                            for row in range(size) if direction[row, 0] > 0)
        basis[leaving] = entering

    value = {names[c]: from_flint(solution[row, 0]) for row, c in enumerate(basis)}
    t = [value.get(("t", j), ZERO) for j in range(m)]
    u = [{k: value["u", i, k] for k in range(len(lines)) if value.get(("u", i, k), 0)} for i in range(m)]
    insider = [from_flint(v) for v in dual[:2 * m]]
    return (value.get("a", ZERO), value.get("b", ZERO)), t, u, insider


def next_level(m, lines):
    """From the lines of V_{n-1}, find those of V_n with opponent strategies, and the insider's plan at each kink."""
    strategies, kinks = {}, {}

    def solve(p):
        line, t, u, insider = solve_at(m, p, lines)
        strategies.setdefault(line, (t, u))
        return line, insider

    def height(line, p):
        return line[0] * (1 - p) + line[1] * p

    def fill_between(left, right):
        """Find every piece between two known lines."""
        if left == right:
            return
        p = (left[0] - right[0]) / ((right[1] - right[0]) - (left[1] - left[0]))
        line, insider = solve(p)
        if height(line, p) == height(left, p):                  # nothing lower here: p is a kink
            kinks[p] = insider
            return
        fill_between(left, line)
        fill_between(line, right)

    tiny = Fraction(1, 10**9)
    first, last = solve(tiny)[0], solve(1 - tiny)[0]
    if first[0] != 0 or last[1] != 0:
        raise RuntimeError("the pieces at p = 0 and p = 1 were not reached")
    fill_between(first, last)
    ordered = sorted(strategies, key=lambda line: -(line[1] - line[0]))
    used = [line for line in ordered if any(height(line, p) == min(height(o, p) for o in ordered) for p in kinks)]
    return used, strategies, dict(sorted(kinks.items()))


def level_as_json(m, n, lines, strategies, kinks):
    return {
        "n": n,
        "lines": [{"a": str(line[0]), "b": str(line[1]),
                   "opponent": [str(z) for z in strategies[line][0]],
                   "after_bid": [{str(k): str(z) for k, z in reply.items()} for reply in strategies[line][1]]}
                  for line in lines],
        "kinks": [{"p": str(p),
                   "insider_if_0": [str(z) for z in plan[:m]],
                   "insider_if_m": [str(z) for z in plan[m:]]} for p, plan in kinks.items()],
    }


def solve_game(m, rounds, report=None):
    """Return the certificate for V_1, ..., V_rounds."""
    lines, certificate = [(ZERO, ZERO)], {"m": m, "levels": []}
    for n in range(1, rounds + 1):
        lines, strategies, kinks = next_level(m, lines)
        certificate["levels"].append(level_as_json(m, n, lines, strategies, kinks))
        if report:
            report(n, lines)
    return certificate


def main():
    parser = argparse.ArgumentParser(description="Solve the game exactly and write a certificate.")
    parser.add_argument("m", type=int, help="the share is worth 0 or m; bids run from 0 to m-1")
    parser.add_argument("rounds", type=int)
    parser.add_argument("--out", help="where to save the certificate (default: do not save)")
    options = parser.parse_args()
    start = time.time()

    def report(n, lines):
        half = min((a + b) / 2 for a, b in lines)
        print(f"m={options.m} n={n}: {len(lines)} pieces, V(1/2) = {half} = {float(half):.10f}"
              f"  ({time.time() - start:.1f}s)", flush=True)

    certificate = solve_game(options.m, options.rounds, report)
    if options.out:
        with open(options.out, "w", encoding="utf-8", newline="\n") as handle:
            json.dump(certificate, handle, indent=1)


if __name__ == "__main__":
    main()
