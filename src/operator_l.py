"""The one-round operator L and its eigenvalue, in floating point.

This is a search tool, not a proof. src/make_rates.py uses it to guess certificates, which
verify_rates.py then checks in exact fractions.

Beliefs are measured by x = m * p, so x runs from 0 to m. phi is a shortfall: how far the
insider is below the unlimited-round value W. From belief x = k + z in [k, k+1], a plan that
loses nothing against W uses only the bids k-1, k and k+1, and bid i must leave a belief in
[i, i+1]. Write w for the chances. The opponent must also gain nothing by leaving bid k:
    w[k-1] * (k - belief after bid k-1) <= 1 - z,
    w[k+1] * (belief after bid k+1 - k) <= z.
In the two end intervals both hold automatically. L(phi)(x) is the smallest average of phi over
the beliefs left behind, taken over all such plans. The rate r_m is the eigenvalue of L.

In the code phi is a list with one entry per unit interval. Each entry is a list of lines
(c0, c1), meaning c0 + c1 * x, and phi is the highest of them (phi is convex on each interval).

Usage: python src/operator_l.py m iterations
Example: python src/operator_l.py 4 60    (about 5 seconds)
"""
import argparse

import numpy as np
from scipy.optimize import linprog

SOLVER = dict(method="highs-ds", options=dict(primal_feasibility_tolerance=1e-10, dual_feasibility_tolerance=1e-10))


def apply_at(m, phi, k, z):
    """Work out L(phi) at x = k + z.

    Returns the value, the line (c0, c1) that supports L(phi) there, the opponent's extra
    weights (a, b) on bids k-1 and k+1, and the insider's plan as (bid, chance, belief left).
    """
    bids = [i for i in (k - 1, k, k + 1) if 0 <= i < m]
    r = len(bids)
    size = 3 * r                # for each bid: its chance, chance * (belief - k), and its cost
    rows, limits = [], []

    def at_most(limit, entries):
        row = np.zeros(size)
        for position, coefficient in entries:
            row[position] = coefficient
        rows.append(row)
        limits.append(limit)
        return len(rows) - 1

    for s, bid in enumerate(bids):
        chance, moment, cost = s, r + s, 2 * r + s
        for c0, c1 in phi[bid]:
            at_most(0, [(chance, c0 + c1 * k), (moment, c1), (cost, -1)])
        at_most(0, [(chance, bid - k), (moment, -1)])           # belief at least bid
        at_most(0, [(chance, -(bid - k + 1)), (moment, 1)])     # belief at most bid + 1
    inner = 0 < k < m - 1
    if inner:
        down = at_most(1 - z, [(r + bids.index(k - 1), -1)])
        up = at_most(z, [(r + bids.index(k + 1), 1)])
    objective = np.zeros(size)
    objective[2 * r:] = 1
    equations = np.zeros((2, size))
    equations[0, :r] = 1                                        # chances add to 1
    equations[1, r:2 * r] = 1                                   # the average belief does not change
    bounds = [(0, None)] * r + [(None, None)] * (2 * r)
    result = linprog(objective, A_ub=np.array(rows), b_ub=limits, A_eq=equations, b_eq=[1, z], bounds=bounds, **SOLVER)
    if result.status != 0:
        raise RuntimeError(result.message)
    a = -result.ineqlin.marginals[up] if inner else 0.0
    b = -result.ineqlin.marginals[down] if inner else 0.0
    e0, e1 = result.eqlin.marginals
    at_k, slope = e0 - b, e1 + b - a
    plan = [(bid, result.x[s], k + result.x[r + s] / result.x[s] if result.x[s] > 1e-9 else None)
            for s, bid in enumerate(bids)]
    return result.fun, (at_k - slope * k, slope), (a, b), plan


def apply(m, phi, tolerance=1e-11):
    """Work out L(phi) everywhere, by finding all its lines on each unit interval."""
    result = []
    for k in range(m):
        lines = []

        def add(line):
            if any(abs(line[0] - old[0]) + abs(line[1] - old[1]) <= 1e-9 for old in lines):
                return False
            lines.append(line)
            return True

        def fill_between(left, right, depth):
            if abs(left[1] - right[1]) < 1e-9 or depth > 30:
                return
            x = (left[0] - right[0]) / (right[1] - left[1])
            if not k + 1e-9 < x < k + 1 - 1e-9:
                return
            value, line, _, _ = apply_at(m, phi, k, x - k)
            if value - (left[0] + left[1] * x) < tolerance:
                return
            if add(line):
                fill_between(left, line, depth + 1)
                fill_between(line, right, depth + 1)

        first = apply_at(m, phi, k, 1e-7)[1]
        last = apply_at(m, phi, k, 1 - 1e-7)[1]
        add(first)
        add(last)
        fill_between(first, last, 0)
        result.append(sorted(lines, key=lambda line: line[1]))
    return result


def evaluate(m, phi, x):
    k = min(m - 1, int(x))
    return max(c0 + c1 * x for c0, c1 in phi[k])


def breakpoints(phi):
    """The points inside (0, m) where phi changes slope, together with all whole numbers."""
    points = []
    for k, lines in enumerate(phi):
        if k:
            points.append(float(k))
        for (c0, c1), (d0, d1) in zip(lines, lines[1:]):
            x = (c0 - d0) / (d1 - c1)
            if k + 1e-7 < x < k + 1 - 1e-7:
                points.append(x)
    return points


def eigenvalue(m, iterations, report=None):
    """Apply L again and again, rescaling each time. Returns the last growth factor and phi."""
    phi = [[(0.0, 1.0)] if k < m - 1 else [(m * (m - 1.0), -(m - 1.0))] for k in range(m)]
    rate = None
    for step in range(iterations):
        new = apply(m, phi)
        rate = max(evaluate(m, new, k) for k in range(1, m))
        shrink = 1 / rate
        phi = [[(c0 * shrink, c1 * shrink) for c0, c1 in lines] for lines in new]
        if report:
            report(step + 1, rate, phi)
    return rate, phi


def main():
    parser = argparse.ArgumentParser(description="Estimate the rate r_m in floating point.")
    parser.add_argument("m", type=int)
    parser.add_argument("iterations", type=int)
    options = parser.parse_args()

    def report(step, rate, phi):
        if step % 10 == 0 or step == options.iterations:
            print(f"step {step}: factor {rate:.12f}, {len(breakpoints(phi))} breakpoints", flush=True)

    rate, _ = eigenvalue(options.m, options.iterations, report)
    print(f"m={options.m}: r_m is about {rate:.10f} (floating point); cos(pi/m) = {np.cos(np.pi / options.m):.10f}")


if __name__ == "__main__":
    main()
