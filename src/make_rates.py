"""Make a certificate for the range of r_m, to be checked by verify_rates.py.

Floating point is used to guess the trial function phi, the opponent's weights and the insider's
plans. They are rounded to fractions and adjusted so that every inequality holds exactly. The
certificate is then run through the independent checker before it is saved.

Usage: python src/make_rates.py m iterations [--out FILE]
Iterations used for the saved files: 40, 60, 70, 60, 60 for m = 3, 4, 5, 6, 7.
"""
import argparse
import json
import os
import sys
from fractions import Fraction

import operator_l

sys.path.insert(0, os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
import verify_rates  # noqa: E402

UNIT = 10**13
STAY = Fraction(1, 10**10)      # a small chance of staying put absorbs rounding errors in a plan


def rounded(x):
    return Fraction(round(float(x) * UNIT), UNIT)


def end_line(m, k, nodes, phi, intervals):
    """End intervals: the steepest line through the end that stays below phi. Needs a = b = 0."""
    if len(intervals[k]) != 2:
        raise RuntimeError("phi should be a single line on each end interval")
    end = 0 if k == 0 else m
    reachable = intervals[0] + intervals[1] if k == 0 else intervals[m - 2] + intervals[m - 1]
    slope = min(phi[j] / abs(nodes[j] - end) for j in reachable if nodes[j] != end)
    return (Fraction(0), slope) if k == 0 else (slope * m, -slope)


def line_for_piece(m, k, left, nodes, phi, intervals, phi_float):
    if k in (0, m - 1):
        c0, c1 = end_line(m, k, nodes, phi, intervals)
        return dict(c0=c0, c1=c1, a=Fraction(0), b=Fraction(0))
    middle = float((nodes[left] + nodes[left + 1]) / 2 - k)
    _, line, weights, _ = operator_l.apply_at(m, phi_float, k, middle)
    c0, c1 = map(rounded, line)
    a, b = (max(Fraction(0), rounded(w)) for w in weights)
    slack = []
    for bid in (k - 1, k, k + 1):
        for j in intervals[bid]:
            t = nodes[j] - k
            extra = {k - 1: b + a * t, k: a * t + b * (1 - t), k + 1: b * (1 - t)}[bid]
            slack.append(phi[j] - c0 - c1 * nodes[j] - extra)
    return dict(c0=c0 + min(slack), c1=c1, a=a, b=b)            # shift so that every inequality holds


def plans_at_node(m, k, j, nodes, intervals, phi_float):
    """Yield exact plans at node j that are allowed when it is seen from the interval [k, k+1]."""
    x, z = nodes[j], nodes[j] - k
    guess = operator_l.apply_at(m, phi_float, k, float(z))[3]
    moves = [(bid, min(intervals[bid], key=lambda q: abs(float(nodes[q]) - belief)))
             for bid, chance, belief in guess if chance > 1e-7]
    places = [nodes[to] for _, to in moves]
    candidates = []
    if len(moves) == 2 and places[0] != places[1]:
        w = (places[1] - x) / (places[1] - places[0])
        candidates.append([w, 1 - w])
    if len(moves) == 3:
        low, mid, high = places
        if low != k:                                            # make the first constraint tight
            down = (1 - z) / (k - low)
            up = (x - down * low - (1 - down) * mid) / (high - mid)
            candidates.append([down, 1 - down - up, up])
        up = z / (high - k)                                     # make the second constraint tight
        if mid != low:
            down = (x - up * high - (1 - up) * mid) / (low - mid)
            candidates.append([down, 1 - down - up, up])
    for chances in candidates:
        if min(chances) < 0:
            continue
        stay = Fraction(0)
        if 0 < k < m - 1:
            down = sum(((k - nodes[to]) * c for (bid, to), c in zip(moves, chances) if bid == k - 1), Fraction(0))
            up = sum(((nodes[to] - k) * c for (bid, to), c in zip(moves, chances) if bid == k + 1), Fraction(0))
            if (1 - STAY) * down <= 1 - z and (1 - STAY) * up <= z:
                stay = STAY
            elif not (down <= 1 - z and up <= z):
                continue
        plan = [(bid, to, (1 - stay) * c) for (bid, to), c in zip(moves, chances)]
        if stay:
            plan.append((k, j, stay))
        yield dict(k=k, moves=plan)


def best_plan(m, j, nodes, phi, intervals, phi_float):
    whole = nodes[j].denominator == 1
    options = [plan for k in ([int(nodes[j]) - 1, int(nodes[j])] if whole else [int(nodes[j])])
               for plan in plans_at_node(m, k, j, nodes, intervals, phi_float)]
    if not options:
        raise RuntimeError(f"no plan found at {float(nodes[j])}")
    return min(options, key=lambda plan: sum(c * phi[to] for _, to, c in plan["moves"]))


def make(m, iterations, report=None):
    _, phi_float = operator_l.eigenvalue(m, iterations, report)
    inner = operator_l.breakpoints(phi_float)
    nodes = [Fraction(0)] + [Fraction(round(x)) if abs(x - round(x)) < 1e-6 else rounded(x) for x in inner] + [Fraction(m)]
    phi = [Fraction(0)] + [rounded(operator_l.evaluate(m, phi_float, float(x))) for x in nodes[1:-1]] + [Fraction(0)]
    intervals = [verify_rates.nodes_in(nodes, k) for k in range(m)]
    pieces = [line_for_piece(m, int(nodes[left]), left, nodes, phi, intervals, phi_float) for left in range(len(nodes) - 1)]
    plans = [best_plan(m, j, nodes, phi, intervals, phi_float) for j in range(1, len(nodes) - 1)]
    return {
        "m": m,
        "nodes": [str(x) for x in nodes],
        "phi": [str(v) for v in phi],
        "pieces": [{name: str(v) for name, v in piece.items()} for piece in pieces],
        "plans": [{"k": plan["k"], "moves": [[bid, to, str(c)] for bid, to, c in plan["moves"]]} for plan in plans],
    }


def main():
    parser = argparse.ArgumentParser(description="Make a certificate for the range of r_m.")
    parser.add_argument("m", type=int)
    parser.add_argument("iterations", type=int)
    parser.add_argument("--out", help="where to save the certificate (default: do not save)")
    options = parser.parse_args()
    certificate = make(options.m, options.iterations)
    m, low, high, count = verify_rates.check_certificate(certificate)
    print(f"m={m}: {verify_rates.round_down(low)} <= r_{m} <= {verify_rates.round_up(high)}  ({count} inner nodes)")
    if options.out:
        with open(options.out, "w", encoding="utf-8", newline="\n") as handle:
            json.dump(certificate, handle, indent=1)
            handle.write("\n")


if __name__ == "__main__":
    main()
