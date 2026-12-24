"""Check the exact solutions of the n-round game.

This file uses only Python's built-in fractions and shares no code with the solver
(src/exact.py), so a mistake in the solver cannot hide here.

A certificate lists, for each number of rounds n:
  * some straight lines in p, each with an opponent strategy;
  * the kinks (the values of p where the lowest line changes), each with an insider plan.

For every n the checker confirms two things.
  1. Each line is a true ceiling. The listed opponent strategy holds the insider to it,
     using the ceilings already confirmed for n-1 rounds.
  2. The insider reaches the ceiling. At each kink the listed plan earns at least the
     lowest line, using the values already confirmed for n-1 rounds.

V_n is concave in p and is 0 at p = 0 and p = 1. The lowest line is straight between
neighbouring kinks, so matching at the kinks and at both ends gives equality for EVERY p.

Usage: python verify.py certificates/games/m3.json [more files]
"""
import json
import sys
from fractions import Fraction


class Rejected(Exception):
    """The certificate does not prove what it claims."""


def require(condition, message):
    if not condition:
        raise Rejected(message)


def insider_gain(worth, own_bid, other_bid):
    """The insider's profit in one round. The higher bidder buys one share at their own bid."""
    if own_bid > other_bid:
        return worth - own_bid
    if own_bid < other_bid:
        return other_bid - worth
    return 0


def is_probability(weights):
    return len(weights) > 0 and min(weights) >= 0 and sum(weights) == 1


def lowest(lines, p):
    """Height at p of the lowest line. A line (a, b) has height a at p = 0 and b at p = 1."""
    return min(a * (1 - p) + b * p for a, b in lines)


def check_ceiling(m, n, line, previous):
    """The opponent mixes over their own bids. After seeing the insider bid i, they switch to a
    mix of the strategies behind the ceilings for n-1 rounds. The result must hold the insider
    to a when the share is worth 0, and to b when it is worth m, whatever the insider bids."""
    a, b = Fraction(line["a"]), Fraction(line["b"])
    mix = [Fraction(z) for z in line["opponent"]]
    require(len(mix) == m and is_probability(mix), f"n={n}: opponent mix is not a probability")
    require(len(line["after_bid"]) == m, f"n={n}: a reply to some bid is missing")
    for i in range(m):
        reply = {int(k): Fraction(z) for k, z in line["after_bid"][i].items()}
        require(all(0 <= k < len(previous) for k in reply), f"n={n}: reply uses an unknown line")
        require(is_probability(list(reply.values())), f"n={n}: reply mix is not a probability")
        if_0 = sum(mix[j] * insider_gain(0, i, j) for j in range(m))
        if_m = sum(mix[j] * insider_gain(m, i, j) for j in range(m))
        if_0 += sum(z * previous[k][0] for k, z in reply.items())
        if_m += sum(z * previous[k][1] for k, z in reply.items())
        require(if_0 <= a, f"n={n}: line fails when the share is worth 0 and the insider bids {i}")
        require(if_m <= b, f"n={n}: line fails when the share is worth m and the insider bids {i}")


def check_insider_plan(m, n, kink, lines, previous):
    """x0[i] is the chance that the share is worth 0 and the insider bids i; x1[i] is the same for m."""
    p = Fraction(kink["p"])
    x0 = [Fraction(z) for z in kink["insider_if_0"]]
    x1 = [Fraction(z) for z in kink["insider_if_m"]]
    require(len(x0) == m and len(x1) == m, f"n={n}: insider plan has the wrong length")
    require(min(x0 + x1) >= 0 and sum(x0) == 1 - p and sum(x1) == p,
            f"n={n}: insider plan is not a probability")
    this_round = min(sum(x0[i] * insider_gain(0, i, j) + x1[i] * insider_gain(m, i, j)
                         for i in range(m)) for j in range(m))
    later = sum(min(a * x0[i] + b * x1[i] for a, b in previous) for i in range(m))
    require(this_round + later >= lowest(lines, p), f"n={n}: insider plan earns too little at p={p}")
    return p


def check_certificate(certificate):
    """Raise Rejected unless every level is proved. Return (m, lines), where lines[n] describes V_n."""
    m, levels = certificate["m"], certificate["levels"]
    require(type(m) is int and m >= 2, "m must be a whole number, at least 2")
    require(len(levels) > 0, "no rounds listed")
    proved = [[(Fraction(0), Fraction(0))]]                     # V_0 = 0
    for n, level in enumerate(levels, 1):
        require(level["n"] == n, "rounds are out of order")
        previous = proved[-1]
        lines = [(Fraction(l["a"]), Fraction(l["b"])) for l in level["lines"]]
        for line in level["lines"]:
            check_ceiling(m, n, line, previous)
        require(lowest(lines, 0) == 0 and lowest(lines, 1) == 0, f"n={n}: value is not 0 at the ends")
        kinks = [check_insider_plan(m, n, kink, lines, previous) for kink in level["kinks"]]
        points = sorted({Fraction(0), Fraction(1), *kinks})
        for left, right in zip(points, points[1:]):
            middle = (left + right) / 2
            require(2 * lowest(lines, middle) == lowest(lines, left) + lowest(lines, right),
                    f"n={n}: a kink is missing between {left} and {right}")
        proved.append(lines)
    return m, proved


def check_file(path):
    with open(path, encoding="utf-8") as handle:
        try:
            return check_certificate(json.load(handle))
        except (KeyError, IndexError, TypeError, ValueError, ZeroDivisionError, AttributeError) as error:
            raise Rejected(f"badly formed certificate ({type(error).__name__}: {error})") from error


def main(paths):
    if not paths:
        raise SystemExit("usage: python verify.py certificates/games/m3.json [more files]")
    for path in paths:
        try:
            m, proved = check_file(path)
        except Rejected as error:
            raise SystemExit(f"REJECTED {path}: {error}")
        n = len(proved) - 1
        half = lowest(proved[n], Fraction(1, 2))
        exact = f" = {half}" if len(str(half)) <= 24 else ""
        print(f"VERIFIED m={m}: exact V_n(p) for every p, n = 1 to {n}. V_{n}(1/2){exact} = {float(half):.12f}")


if __name__ == "__main__":
    main(sys.argv[1:])
