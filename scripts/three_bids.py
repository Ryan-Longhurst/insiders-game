"""Three bids: exact check of the finite part of the proof.

The three-bid game was solved by V. Kreps (2009). It is here as the smallest case of our method.
Every number is of the form a + b * sqrt(3) with a, b fractions, and no floating point is used.

Statement: for all n >= 1, with rho = (sqrt(3) - 1) / 2 and phi given below,
    (1 - 1/sqrt(3)) * rho^n * phi <= W - V_n <= rho^n * phi.

The script checks three things.
  1. One round. For each of four intervals of beliefs there is an opponent mix that holds the
     insider to W - eps * rho * phi when the future is worth W - eps * phi, for every eps from 0
     to E0. (These mixes are a step in the proof. They are not a strategy to play, because the
     belief depends on the insider's plan, which a real opponent does not know.)
     All terms are straight lines between the nodes 0, 1, sqrt(3), 2, 3 and straight in eps, so
     testing the nodes at eps = 0 and eps = E0 is enough: 120 inequalities.
  2. The start: V_1 <= W - (1 - 1/sqrt(3)) * rho * phi.
  3. The insider's plans, which show that phi shrinks by at least the factor rho each round.

Beliefs are measured by x = 3p. Usage: python scripts/three_bids.py
"""
from fractions import Fraction


def require(condition, message):
    if not condition:
        raise SystemExit(f"FAILED: {message}")


class Surd:
    """The exact number a + b * sqrt(3)."""

    def __init__(self, a, b=0):
        self.a, self.b = Fraction(a), Fraction(b)

    @staticmethod
    def of(x):
        return x if isinstance(x, Surd) else Surd(x)

    def __add__(self, other):
        other = Surd.of(other)
        return Surd(self.a + other.a, self.b + other.b)

    def __neg__(self):
        return Surd(-self.a, -self.b)

    def __sub__(self, other):
        return self + (-Surd.of(other))

    def __rsub__(self, other):
        return Surd.of(other) - self

    def __mul__(self, other):
        other = Surd.of(other)
        return Surd(self.a * other.a + 3 * self.b * other.b, self.a * other.b + self.b * other.a)

    def __truediv__(self, other):
        other = Surd.of(other)
        norm = other.a**2 - 3 * other.b**2                      # never 0 unless other is 0
        return self * Surd(other.a / norm, -other.b / norm)

    def __rtruediv__(self, other):
        return Surd.of(other) / self

    __radd__, __rmul__ = __add__, __mul__

    def sign(self):
        if self.a >= 0 and self.b >= 0:
            return int(self.a > 0 or self.b > 0)
        if self.a <= 0 and self.b <= 0:
            return -1
        a_wins = self.a**2 > 3 * self.b**2                      # opposite signs: compare a^2 with 3 b^2
        return 1 if a_wins == (self.a > 0) else -1

    def __eq__(self, other):
        return (self - other).sign() == 0

    def __ge__(self, other):
        return (self - other).sign() >= 0

    def __float__(self):
        return float(self.a) + float(self.b) * 3**0.5


ROOT3 = Surd(0, 1)
RHO = (ROOT3 - 1) / 2
START = 1 - 1 / ROOT3                                           # the constant in the lower bound
E0 = START * RHO                                                # eps = START * rho^n is at most this
MU = 1 + 1 / ROOT3
NODES = [Surd(0), Surd(1), ROOT3, Surd(2), Surd(3)]
PHI = [Surd(0), MU, Surd(1), 1 + 2 / ROOT3, Surd(0)]
LIMIT = [Surd(0), Surd(1), Surd(1), Surd(1), Surd(0)]           # W at the nodes

# For each interval: its two end nodes; the opponent's main bid k; W as (constant, slope);
# rho * phi as (constant, slope); extra weights a and b on bids k-1 and k+1, per unit of eps.
PIECES = [
    ((0, 1), 0, (Surd(0), Surd(1)), (Surd(0), 1 / ROOT3), Surd(0), Surd(0)),
    ((1, 2), 1, (Surd(1), Surd(0)), (ROOT3 / 2, -1 / (2 * ROOT3)), ROOT3 / 2, Surd(0)),
    ((2, 3), 1, (Surd(1), Surd(0)), (MU * Fraction(-3, 2), MU), Surd(0), (3 + ROOT3) / 2),
    ((3, 4), 2, (Surd(3), Surd(-1)), (MU * Fraction(3, 2), MU * Fraction(-1, 2)), Surd(0), Surd(0)),
]

# Four opponent mixes, each with the line (constant, slope) it holds the insider to in one round.
FIRST_ROUND = [
    ((1, 0, 0), (Fraction(0), Fraction(2, 3))),
    ((Fraction(1, 2), Fraction(1, 2), 0), (Fraction(1, 2), Fraction(1, 6))),
    ((Fraction(1, 2), 0, Fraction(1, 2)), (Fraction(1), Fraction(-1, 6))),
    ((0, 0, 1), (Fraction(2), Fraction(-2, 3))),
]

# Insider plans: from node, then (chance, node reached).
INSIDER = [
    (1, [(1 - 1 / ROOT3, 0), (1 / ROOT3, 2)]),
    (2, [(2 - ROOT3, 0), (RHO, 2), (RHO, 4)]),
    (3, [(1 / (3 - ROOT3), 2), ((2 - ROOT3) / (3 - ROOT3), 4)]),
]


def line(coefficients, x):
    return coefficients[0] + coefficients[1] * x


def gain(mix, i, x):
    """Average gain from bid i at belief x against an opponent mix."""
    total = Surd(0)
    for j in range(3):
        if j < i:
            total = total + mix[j] * (x - i)
        elif j > i:
            total = total + mix[j] * (j - x)
    return total


def check_one_round():
    checks = equalities = 0
    for ends, k, limit, shrunk, a, b in PIECES:
        for e in ends:
            require(line(limit, NODES[e]) == LIMIT[e], "wrong line for W")
            require(line(shrunk, NODES[e]) == RHO * PHI[e], "wrong line for rho * phi")
        for eps in (Surd(0), E0):
            mix = [Surd(0)] * 3
            mix[k] = 1 - eps * (a + b)
            if k > 0:
                mix[k - 1] = eps * a
            if k < 2:
                mix[k + 1] = eps * b
            require(all(v >= 0 for v in mix) and sum(mix, Surd(0)) == 1, "opponent mix is not a probability")
            for i in range(3):
                for x, w, f in zip(NODES, LIMIT, PHI):
                    slack = line(limit, x) - eps * line(shrunk, x) - gain(mix, i, x) - w + eps * f
                    require(slack >= 0, f"one-round inequality at bid {i}, x = {float(x)}")
                    checks += 1
                    equalities += slack == 0
    return checks, equalities


def check_start():
    for mix, bound in FIRST_ROUND:
        mix = [Surd(v) for v in mix]
        require(sum(mix, Surd(0)) == 1, "first-round mix is not a probability")
        for i in range(3):
            for x in (Surd(0), Surd(3)):
                require(line(bound, x) >= gain(mix, i, x), "first-round bound")
    middle = Surd(Fraction(3, 2))                               # where two of the four bounds cross
    share = (middle - 1) / (ROOT3 - 1)
    phi_middle = PHI[1] + share * (PHI[2] - PHI[1])
    for x, w, f in [*zip(NODES, LIMIT, PHI), (middle, Surd(1), phi_middle)]:
        allowed = w - START * RHO * f
        require(any(allowed >= line(bound, x) for _, bound in FIRST_ROUND), f"start at x = {float(x)}")


def check_insider():
    for start, moves in INSIDER:
        require(all(w >= 0 for w, _ in moves), "negative chance")
        require(sum((w for w, _ in moves), Surd(0)) == 1, "chances do not add to 1")
        require(sum((w * NODES[d] for w, d in moves), Surd(0)) == NODES[start], "average belief changes")
        require(sum((w * PHI[d] for w, d in moves), Surd(0)) == RHO * PHI[start], "plan does not give rho * phi")
    require(all(f >= w for f, w in zip(PHI, LIMIT)), "W <= phi")


def main():
    checks, equalities = check_one_round()
    print(f"one round: {checks} exact inequalities hold ({equalities} are equalities)")
    check_start()
    print(f"start: V_1 <= W - c * rho * phi with c = 1 - 1/sqrt(3) = {float(START):.6f}")
    check_insider()
    print("insider: the plans at 1, sqrt(3) and 2 give exactly rho * phi")
    print(f"PASSED: rate (sqrt(3) - 1)/2 = {float(RHO):.10f} for three bids")


if __name__ == "__main__":
    main()
