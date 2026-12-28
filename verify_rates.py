"""Check the proved ranges for the rate r_m, for m = 3 to 7.

Uses only Python's built-in fractions. A certificate holds a trial function phi and the
evidence for two inequalities, lo * phi <= L(phi) <= hi * phi, where L is the one-round
operator described in DETAILS.md. Those inequalities give lo <= r_m <= hi.

Beliefs are measured by x = m * p, so x runs from 0 to m. phi is given by its values at some
nodes and is straight between them. It must be 0 at both ends, positive in between, and convex
on each unit interval [k, k+1].

Lower end. On each piece between neighbouring nodes in [k, k+1] the certificate gives a line
lam(x) = c0 + c1 x and two weights a, b >= 0 (extra chances the opponent puts on bids k-1 and
k+1). With t = x - k, weak duality gives L(phi) >= lam on the piece if
    phi(x) >= lam(x) + b + a t          on [k-1, k],
    phi(x) >= lam(x) + a t + b (1 - t)  on [k, k+1],
    phi(x) >= lam(x) + b (1 - t)        on [k+1, k+2].
Both sides are straight between nodes, so testing the nodes is enough. In the two end
intervals a = b = 0 and only the intervals that exist are tested.

Upper end. At each inner node the certificate gives an insider plan that is allowed in L.
Its cost is at least L(phi) there. L(phi) is convex on each unit interval and phi is straight
between nodes, so a bound at the nodes holds everywhere.

Usage: python verify_rates.py certificates/rates/m3.json [more files]
"""
import json
import sys
from fractions import Fraction

DIGITS = 13


class Rejected(Exception):
    """The certificate does not prove what it claims."""


def require(condition, message):
    if not condition:
        raise Rejected(message)


def nodes_in(nodes, k):
    """Positions of the nodes lying in the unit interval [k, k+1]."""
    return [j for j, x in enumerate(nodes) if k <= x <= k + 1]


def check_shape(m, nodes, phi):
    require(len(nodes) == len(phi), "nodes and values do not match")
    require(all(x < y for x, y in zip(nodes, nodes[1:])), "nodes are not in order")
    require(nodes[0] == 0 and nodes[-1] == m, "nodes must run from 0 to m")
    require(set(range(m + 1)) <= set(nodes), "every whole number must be a node")
    require(phi[0] == 0 and phi[-1] == 0 and all(v > 0 for v in phi[1:-1]),
            "phi must be 0 at the ends and positive in between")
    for k in range(m):
        inside = nodes_in(nodes, k)
        for u, v, w in zip(inside, inside[1:], inside[2:]):
            require((phi[w] - phi[v]) * (nodes[v] - nodes[u]) >= (phi[v] - phi[u]) * (nodes[w] - nodes[v]),
                    f"phi is not convex on [{k}, {k + 1}]")


def lower_end(m, nodes, phi, pieces):
    """The largest lo with L(phi) >= lo * phi that the certificate supports."""
    require(len(pieces) == len(nodes) - 1, "one line is needed for each piece")
    ratios = []
    for left, piece in enumerate(pieces):
        k = int(nodes[left])                                    # the piece lies in [k, k+1]
        c0, c1, a, b = (Fraction(piece[name]) for name in ("c0", "c1", "a", "b"))
        require(a >= 0 and b >= 0, "negative weight")
        require(0 < k < m - 1 or a == b == 0, "weights must be 0 in the end intervals")
        for bid in (k - 1, k, k + 1):
            if not 0 <= bid < m:
                continue
            for j in nodes_in(nodes, bid):
                t = nodes[j] - k
                extra = {k - 1: b + a * t, k: a * t + b * (1 - t), k + 1: b * (1 - t)}[bid]
                require(phi[j] >= c0 + c1 * nodes[j] + extra, f"line too high on piece {left}")
        for j in (left, left + 1):
            height = c0 + c1 * nodes[j]
            if phi[j] > 0:
                ratios.append(height / phi[j])
            else:
                require(height >= 0, f"line below 0 at an end on piece {left}")
    return min(ratios)


def upper_end(m, nodes, phi, plans):
    """The smallest hi with L(phi) <= hi * phi that the certificate supports."""
    require(len(plans) == len(nodes) - 2, "one plan is needed for each inner node")
    ratios = []
    for j, plan in enumerate(plans, 1):
        k, x = plan["k"], nodes[j]
        require(type(k) is int and 0 <= k < m and k <= x <= k + 1, f"wrong interval at node {j}")
        moves = [(bid, to, Fraction(chance)) for bid, to, chance in plan["moves"]]
        for bid, to, chance in moves:
            require(bid in (k - 1, k, k + 1) and 0 <= bid < m, f"bid not allowed at node {j}")
            require(to in nodes_in(nodes, bid), f"destination not allowed at node {j}")
            require(chance >= 0, f"negative chance at node {j}")
        require(sum(c for _, _, c in moves) == 1, f"chances do not add to 1 at node {j}")
        require(sum(c * nodes[to] for _, to, c in moves) == x, f"average belief changes at node {j}")
        if 0 < k < m - 1:                                       # the opponent must not gain by leaving bid k
            down = sum(c * (k - nodes[to]) for bid, to, c in moves if bid == k - 1)
            up = sum(c * (nodes[to] - k) for bid, to, c in moves if bid == k + 1)
            require(down <= k + 1 - x and up <= x - k, f"plan is not free at node {j}")
        ratios.append(sum(c * phi[to] for _, to, c in moves) / phi[j])
    return max(ratios)


def check_certificate(certificate):
    """Raise Rejected on any error. Return m, the two ends as exact fractions, and the node count."""
    m = certificate["m"]
    require(type(m) is int and m >= 3, "m must be a whole number, at least 3")
    nodes = [Fraction(x) for x in certificate["nodes"]]
    phi = [Fraction(v) for v in certificate["phi"]]
    check_shape(m, nodes, phi)
    low = lower_end(m, nodes, phi, certificate["pieces"])
    high = upper_end(m, nodes, phi, certificate["plans"])
    require(0 < low <= high < 1, "the ends are not a sensible range")
    return m, low, high, len(nodes) - 2


def check_file(path):
    with open(path, encoding="utf-8") as handle:
        try:
            return check_certificate(json.load(handle))
        except (KeyError, IndexError, TypeError, ValueError, ZeroDivisionError, AttributeError) as error:
            raise Rejected(f"badly formed certificate ({type(error).__name__}: {error})") from error


def round_down(q):
    return f"0.{q.numerator * 10**DIGITS // q.denominator:0{DIGITS}d}"


def round_up(q):
    return f"0.{-(-q.numerator * 10**DIGITS // q.denominator):0{DIGITS}d}"


def main(paths):
    if not paths:
        raise SystemExit("usage: python verify_rates.py certificates/rates/m3.json [more files]")
    for path in paths:
        try:
            m, low, high, count = check_file(path)
        except Rejected as error:
            raise SystemExit(f"REJECTED {path}: {error}")
        print(f"VERIFIED m={m}: {round_down(low)} <= r_{m} <= {round_up(high)}  ({count} inner nodes)")


if __name__ == "__main__":
    main(sys.argv[1:])
