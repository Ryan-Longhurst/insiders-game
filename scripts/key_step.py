"""Random test of the key step in the proof, written without using the other scripts.

The claim. Let W be the unlimited-round value. Let phi >= 0 be zero at 0 and m and convex between
whole numbers, with largest value M and steepest slope S. If 0 < eps <= 1 / (4M + 3S), then one
round of the real game applied to W - eps * phi gives exactly W - eps * L(phi).

The left side is worked out from the rules of the game, where any bid may leave any belief. The
right side is worked out from the definition of L. Beliefs are measured by x = m * p. Both sides
are linear programmes in floating point, so this is evidence, not proof. As a control, the test
is repeated with eps 40 times too big, where the two sides should be able to differ.

Usage: python scripts/key_step.py [seed] [functions]
"""
import sys

import numpy as np
from scipy.optimize import linprog

TOLERANCE = 1e-9
SOLVER = dict(method="highs-ds", options=dict(primal_feasibility_tolerance=1e-10, dual_feasibility_tolerance=1e-10))


def solve(*args, **kwargs):
    result = linprog(*args, **kwargs, **SOLVER)
    if result.status != 0:
        raise RuntimeError(result.message)
    return result.fun


def payoff(worth, i, j):
    return 0 if i == j else (worth - i if i > j else j - worth)


def unlimited_value(m, x):
    return min(k * (m - k) / 2 + (x - k) * (m - 1 - 2 * k) / 2 for k in range(m))


def one_round(m, x, grid, future):
    """The insider's best guarantee from belief x when belief grid[a] is worth future[a] afterwards."""
    n = len(grid)
    size = m * n + 1                                            # chance of (bid, belief left), then the guarantee
    objective = np.zeros(size)
    objective[-1] = -1
    limits = np.zeros((m, size))
    limits[:, -1] = 1
    for i in range(m):
        objective[i * n:(i + 1) * n] = -future
        for j in range(m):
            limits[j, i * n:(i + 1) * n] = [-(1 - y / m) * payoff(0, i, j) - y / m * payoff(m, i, j) for y in grid]
    equations = np.zeros((2, size))
    equations[0, :-1] = 1
    equations[1, :-1] = np.tile(grid, m)
    bounds = [(0, None)] * (size - 1) + [(None, None)]
    return -solve(objective, A_ub=limits, b_ub=np.zeros(m), A_eq=equations, b_eq=[1, x], bounds=bounds)


def operator_l(m, x, grid, phi):
    """L(phi)(x), straight from the definition."""
    k = min(int(np.floor(x + 1e-12)), m - 1)
    z = x - k
    moves = [(i, a) for i in (k - 1, k, k + 1) if 0 <= i < m
             for a in range(len(grid)) if i - 1e-12 <= grid[a] <= i + 1 + 1e-12]
    limits, right_side = [], []
    if k > 0:
        limits.append([k - grid[a] if i == k - 1 else 0 for i, a in moves])
        right_side.append(1 - z)
    if k < m - 1:
        limits.append([grid[a] - k if i == k + 1 else 0 for i, a in moves])
        right_side.append(z)
    return solve([phi[a] for _, a in moves], A_ub=limits, b_ub=right_side,
                 A_eq=[[1] * len(moves), [grid[a] for _, a in moves]], b_eq=[1, x])


def random_function(m, steps, rng):
    """Values on the grid 0, 1/steps, ..., m of a random phi that is convex between whole numbers."""
    height = np.r_[0, rng.random(m - 1) * rng.choice([0.1, 1, 3]), 0]
    phi = np.zeros(m * steps + 1)
    t = np.linspace(0, 1, steps + 1)
    for k in range(m):
        turn = rng.random()
        dip = np.minimum(t / turn, (1 - t) / (1 - turn))
        chord = height[k] + (height[k + 1] - height[k]) * t
        piece = np.maximum(chord - rng.random() * min(height[k], height[k + 1]) * dip, 0)
        convex = piece.copy()                                   # lower convex envelope on the grid
        for a in range(1, steps):
            for left in range(a):
                for right in range(a + 1, steps + 1):
                    between = (piece[left] * (right - a) + piece[right] * (a - left)) / (right - left)
                    convex[a] = min(convex[a], between)
        phi[k * steps:(k + 1) * steps + 1] = convex
    return phi


def run(seed, functions):
    """Return the number of tests, the largest disagreement, and the largest when eps is too big."""
    rng = np.random.default_rng(seed)
    count, worst, control = 0, 0.0, 0.0
    for _ in range(functions):
        m, steps = int(rng.integers(3, 8)), int(rng.integers(2, 5))
        grid = np.arange(m * steps + 1) / steps
        phi = random_function(m, steps, rng)
        top, slope = phi.max(), np.abs(np.diff(phi)).max() * steps
        if top < 1e-3:
            continue
        eps = 1 / (4 * top + 3 * slope)
        limit = np.array([unlimited_value(m, x) for x in grid])
        for x in [*rng.uniform(0, m, 3), float(rng.integers(1, m))]:
            step = operator_l(m, x, grid, phi)
            here = unlimited_value(m, x)
            worst = max(worst, abs(one_round(m, x, grid, limit - eps * phi) - (here - eps * step)))
            control = max(control, abs(one_round(m, x, grid, limit - 40 * eps * phi) - (here - 40 * eps * step)))
            count += 1
    return count, worst, control


def main():
    seed = int(sys.argv[1]) if len(sys.argv) > 1 else 1
    functions = int(sys.argv[2]) if len(sys.argv) > 2 else 100
    count, worst, control = run(seed, functions)
    print(f"{count} random tests, m from 3 to 7: largest disagreement {worst:.1e}")
    print(f"control, eps 40 times too big: largest disagreement {control:.2f}")
    if worst > TOLERANCE or control < 0.01:
        raise SystemExit("FAILED")
    print(f"PASSED: the two sides agree to within {TOLERANCE:.0e}, and the control shows the test can fail")


if __name__ == "__main__":
    main()
