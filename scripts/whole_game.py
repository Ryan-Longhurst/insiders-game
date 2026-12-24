"""Solve the whole n-round game as one linear programme and compare with the certificates.

The certificates are built round by round. This check does not use that shortcut. It writes down
the complete game, with one variable for every sequence of bids the insider could have made, and
solves it in one go. If the round-by-round method were wrong, the two answers would differ.

The linear programme is in floating point, so agreement is to about 9 decimal places. It covers
p = 1/2 for m = 3 with 1 to 5 rounds and m = 4 with 1 to 4 rounds.

Usage: python scripts/whole_game.py
"""
import itertools
import sys
from fractions import Fraction
from pathlib import Path

import numpy as np
from scipy.optimize import linprog
from scipy.sparse import lil_matrix

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT))
import verify  # noqa: E402

TOLERANCE = 1e-9
CASES = {3: 5, 4: 4}            # m: largest number of rounds


def whole_game_value(m, n, p):
    """The insider's guaranteed profit over n rounds, starting from belief p.

    plan[s, h] is the chance that the share is worth m*s and the insider's bids so far are h.
    worst[h] is what the insider can be held to in the round after h. The opponent knows h, and
    their own past bids tell them nothing extra.
    """
    histories = [list(itertools.product(range(m), repeat=k)) for k in range(n + 1)]
    index = {}
    for s in (0, 1):
        for k in range(1, n + 1):
            for h in histories[k]:
                index["plan", s, h] = len(index)
    for k in range(n):
        for h in histories[k]:
            index["worst", h] = len(index)
    earlier = [h for k in range(n) for h in histories[k]]
    size = len(index)

    # worst[h] is at most the insider's gain in that round, for every opponent bid j.
    limits = lil_matrix((len(earlier) * m, size))
    for row, (h, j) in enumerate(itertools.product(earlier, range(m))):
        limits[row, index["worst", h]] = 1
        for i in range(m):
            for s in (0, 1):
                limits[row, index["plan", s, h + (i,)]] -= verify.insider_gain(m * s, i, j)

    # The chances of the next bids add up to the chance of the history so far.
    totals, right_side = lil_matrix((2 * len(earlier), size)), []
    for row, (s, h) in enumerate(itertools.product((0, 1), earlier)):
        for i in range(m):
            totals[row, index["plan", s, h + (i,)]] = 1
        if h:
            totals[row, index["plan", s, h]] = -1
        right_side.append(0 if h else (p if s else 1 - p))

    objective = np.zeros(size)
    bounds = [(0, None)] * size
    for h in earlier:
        objective[index["worst", h]] = -1
        bounds[index["worst", h]] = (None, None)
    result = linprog(objective, A_ub=limits.tocsr(), b_ub=np.zeros(limits.shape[0]),
                     A_eq=totals.tocsr(), b_eq=right_side, bounds=bounds, method="highs")
    if result.status != 0:
        raise RuntimeError(result.message)
    return -result.fun


def main():
    worst = 0.0
    for m, rounds in CASES.items():
        _, proved = verify.check_file(ROOT / "certificates" / "games" / f"m{m}.json")
        for n in range(1, rounds + 1):
            exact = verify.lowest(proved[n], Fraction(1, 2))
            whole = whole_game_value(m, n, 0.5)
            worst = max(worst, abs(whole - float(exact)))
            print(f"m={m} n={n}: whole game {whole:.9f}, certificate {exact} = {float(exact):.9f}")
    if worst > TOLERANCE:
        raise SystemExit(f"FAILED: largest difference {worst:.1e}")
    print(f"PASSED: all {sum(CASES.values())} values at p = 1/2 agree to within {TOLERANCE:.0e}")


if __name__ == "__main__":
    main()
