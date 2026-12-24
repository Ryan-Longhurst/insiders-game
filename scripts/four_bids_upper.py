"""Four bids, the opponent's side: no insider strategy converges faster than rho^n.

Statement: for all n >= 1,
    0.605 * rho^n * phi <= W - V_n <= 2.06 * rho^n * phi,
where rho = 0.6598373727..., and phi is straight between the nodes 0, 1, A, B, 2, C, D, E, 3, 4.

Numbers are held in python-flint's ball arithmetic: each is a midpoint with a guaranteed error
bound, and a comparison counts as true only if it holds for the whole ball. So each strict
inequality tested here is rigorous, as long as python-flint is correct.

All quantities are explicit functions of sqrt(3), of the root A of one equation and of the root
rho of another. Each root is pinned down by a sign change. Some constraints are equalities by
definition (the paper says why). For those the script only confirms that the ball contains 0.

Beliefs are measured by x = 4p. Usage: python scripts/four_bids_upper.py
"""
from flint import arb, ctx

ctx.prec = 400

NAMES = "0 1 A B 2 C D E 3 4".split()
INDEX = {name: j for j, name in enumerate(NAMES)}
SQRT3 = arb(3).sqrt()
EPS = arb("0.4")                # the one-round inequality is proved for eps from 0 to this
LOWER, UPPER = arb("0.605"), arb("2.06")

# Each piece: its end nodes, the opponent's main bid k, which extra weights are used (a on bid
# k-1, b on bid k+1), and the constraints (bid, node) that hold with equality and define them.
PIECES = [
    ("0", "1", 0, "", [(0, "0"), (1, "A")]),
    ("1", "A", 1, "a", [(0, "0"), (1, "A"), (2, "D")]),
    ("A", "B", 1, "ab", [(0, "0"), (1, "A"), (2, "C"), (2, "D")]),
    ("B", "2", 1, "ab", [(0, "0"), (1, "1"), (1, "A"), (2, "C")]),
    ("2", "C", 2, "a", [(1, "1"), (2, "C"), (3, "4")]),
    ("C", "D", 2, "ab", [(1, "1"), (1, "A"), (2, "C"), (3, "4")]),
    ("D", "E", 2, "ab", [(1, "A"), (1, "B"), (2, "C"), (3, "4")]),
    ("E", "3", 2, "b", [(1, "B"), (1, "2"), (3, "4")]),
    ("3", "4", 3, "", [(2, "2"), (3, "4")]),
]
# Constraints that are equalities as a consequence of the ones above.
ALSO_EQUAL = {("B", "2"): [(0, "1")], ("E", "3"): [(2, "2"), (2, "C")], ("3", "4"): [(2, "C")]}


class Counter:
    """Counts strict inequalities, and stops the script if one fails."""

    def __init__(self):
        self.count = 0

    def strict(self, condition, message):
        if not condition:
            raise SystemExit(f"FAILED: {message}")
        self.count += 1


def require(condition, message):
    if not condition:
        raise SystemExit(f"FAILED: {message}")


def root(function, low, high, steps=330):
    """Enclose a root of function between low and high by bisection. The signs at the ends must differ."""
    low, high = arb(low), arb(high)
    at_low, at_high = function(low), function(high)
    require((at_low > 0 and at_high < 0) or (at_low < 0 and at_high > 0), "no sign change")
    rising = at_high > 0
    for _ in range(steps):
        middle = arb(((low + high) / 2).mid())
        value = function(middle)
        if value > 0:
            low, high = (low, middle) if rising else (middle, high)
        elif value < 0:
            low, high = (middle, high) if rising else (low, middle)
        else:
            break
    return low.union(high)


def build(check):
    """Work out the nodes, phi and rho. Each node's chances follow from its destinations."""
    C = 1 + SQRT3
    stay_C = (SQRT3 - 1) / 2                                    # C moves to 1, C, 4

    def D_from(A):                                              # A moves to 0, A, D
        return A * (2 * A - 3) / (A * A - A - 1)

    def average_at_D(A):                                        # D moves to A, C, 4
        D = D_from(A)
        to_A, to_4 = (3 - D) / (2 - A), (D - 2) / 2
        return to_A * A + (1 - to_A - to_4) * C + 4 * to_4 - D

    A = root(average_at_D, "1.74", "1.742")
    D = D_from(A)
    q = (1 - 1 / SQRT3) * A + C / SQRT3
    B = q / (q - 1)                                             # B moves to 0, A, C
    A_to_D = (A - 1) / (D - 1)
    A_to_A = (A - 1) - A_to_D
    D_to_A, D_to_4 = (3 - D) / (2 - A), (D - 2) / 2
    D_to_C = 1 - D_to_A - D_to_4

    def values(rho):                                            # phi at 1, C and D, scaled so that phi(A) = 1
        at_1 = 1 / (rho * A)
        at_C = (2 - SQRT3) * at_1 / (rho - stay_C)
        return at_1, at_C, (D_to_A + D_to_C * at_C) / rho

    rho = root(lambda r: r - A_to_A - A_to_D * values(r)[2], "0.65", "0.67")
    phi_1, phi_C, phi_D = values(rho)
    B_to_C = (B - 1) / (C - 1)
    B_to_A = (B - 1) - B_to_C
    phi_B = (B_to_A + B_to_C * phi_C) / rho
    phi_2 = ((1 - 1 / SQRT3) * phi_1 + phi_C / SQRT3) / rho     # 2 moves to 1, C

    def average_at_E(E):                                        # E moves to B, C, 4; this is linear in E
        to_B, to_4 = (3 - E) / (2 - B), (E - 2) / 2
        return to_B * B + (1 - to_B - to_4) * C + 4 * to_4 - E

    at_0, at_1 = average_at_E(arb(0)), average_at_E(arb(1))
    E = at_0 / (at_0 - at_1)
    E_to_B, E_to_4 = (3 - E) / (2 - B), (E - 2) / 2
    E_to_C = 1 - E_to_B - E_to_4
    phi_E = (E_to_B * phi_B + E_to_C * phi_C) / rho
    phi_3 = phi_2 / (2 * rho)                                   # 3 moves to 2, 4

    chances = [A_to_A, A_to_D, 2 - A, D_to_A, D_to_C, D_to_4, B_to_A, B_to_C, 2 - B, E_to_B, E_to_C, E_to_4]
    for chance in chances:
        check.strict(chance > 0, "a chance is not positive")
    nodes = [arb(0), arb(1), A, B, arb(2), C, D, E, arb(3), arb(4)]
    phi = [arb(0), phi_1, arb(1), phi_B, phi_2, phi_C, phi_D, phi_E, phi_3, arb(0)]
    return nodes, phi, rho


def interval_nodes(k):
    """Positions of the nodes in [k, k+1]. The order of the nodes is checked separately."""
    return list(range(INDEX[str(k)], INDEX[str(k + 1)] + 1))


def limit_line(x, k):
    """The line that W follows on [k, k+1], extended to every x."""
    return arb(k * (4 - k)) / 2 + (x - k) * arb(3 - 2 * k) / 2


def weight_terms(bid, k, t):
    """How the weights a and b enter the constraint for this bid, at x = k + t."""
    if bid < k - 1:
        return arb(-1), arb(1)
    if bid == k - 1:
        return t, arb(1)
    if bid == k:
        return t, 1 - t
    if bid == k + 1:
        return arb(0), 1 - t
    return arb(0), arb(0)


def check_shape(nodes, phi, check):
    for x, y in zip(nodes, nodes[1:]):
        check.strict(y - x > 0, "nodes out of order")
    for value in phi[1:-1]:
        check.strict(value > 0, "phi not positive")
    for k in range(4):
        inside = interval_nodes(k)
        for a, b, c in zip(inside, inside[1:], inside[2:]):
            check.strict((phi[c] - phi[b]) / (nodes[c] - nodes[b]) > (phi[b] - phi[a]) / (nodes[b] - nodes[a]),
                         "phi not convex")
    # Equality proved in the text: phi is straight through 2, C and 4.
    require((phi[INDEX["C"]] - phi[INDEX["2"]] * (4 - nodes[INDEX["C"]]) / 2).contains(0), "2, C, 4 in line")


def solve_linear(rows, right_side):
    from flint import arb_mat
    solution = arb_mat(rows).solve(arb_mat([[v] for v in right_side]))
    return [solution[i, 0] for i in range(len(rows))]


def check_piece(piece, nodes, phi, rho, check):
    """One round on one piece: the opponent's mix works for every bid, node and eps in [0, EPS]."""
    left, right, k, used, defining = piece
    unknowns = ["constant", "slope", *used]
    rows = []
    for bid, name in defining:
        x = nodes[INDEX[name]]
        a_term, b_term = weight_terms(bid, k, x - k)
        term = {"constant": arb(1), "slope": x, "a": a_term, "b": b_term}
        rows.append([term[u] for u in unknowns])
    solved = dict(zip(unknowns, solve_linear(rows, [phi[INDEX[name]] for _, name in defining])))
    a, b = solved.get("a", arb(0)), solved.get("b", arb(0))
    for name in used:
        check.strict(solved[name] > 0, "weight not positive")
    check.strict(1 - EPS * (a + b) > 0, "opponent mix is not a probability")
    for name in (left, right):                                  # equality by complementary slackness
        j = INDEX[name]
        require((solved["constant"] + solved["slope"] * nodes[j] - rho * phi[j]).contains(0), "line is not rho * phi")

    equal = set(defining) | set(ALSO_EQUAL.get((left, right), []))
    least = None
    for bid in range(4):
        for j, x in enumerate(nodes):
            if bid < k - 1 and j in interval_nodes(k - 1):
                continue                                        # implied by the test for bid k-1
            a_term, b_term = weight_terms(bid, k, x - k)
            slack = phi[j] - solved["constant"] - solved["slope"] * x - a_term * a - b_term * b
            where = f"piece [{left}, {right}], bid {bid}, node {NAMES[j]}"
            if j in interval_nodes(bid) and abs(bid - k) <= 1:
                if (bid, NAMES[j]) in equal:
                    require(slack.contains(0), f"expected equality: {where}")
                    continue
                check.strict(slack > 0, where)
                least = slack if least is None or slack < least else least
            else:                                               # here W itself leaves room
                nearest = min((limit_line(x, h) for h in range(4)), key=lambda v: float(v.mid()))
                gain = x - bid if bid > k else k - x if bid < k else arb(0)
                check.strict(limit_line(x, k) - nearest - gain + EPS * slack > 0, where)
    return a, b, least


def check_constants(nodes, phi, rho):
    """The start V_1 <= (3/4) min(x, 4 - x) <= W - 0.605 rho phi, and W <= 2.06 phi."""
    require(LOWER * rho < EPS, "eps range is too short")
    room, ratios = [], []
    for j in range(1, 9):
        x = nodes[j]
        k = next(k for k in range(4) if j in interval_nodes(k))
        limit = limit_line(x, k)
        first_round = 3 * (x if j <= INDEX["2"] else 4 - x) / 4
        room.append((limit - first_round) / (rho * phi[j]))
        ratios.append(limit / phi[j])
    require(all(v > LOWER for v in room), "start")
    require(all(v < UPPER for v in ratios), "W <= 2.06 phi")
    return min(room, key=float), max(ratios, key=float)


def main():
    check = Counter()
    nodes, phi, rho = build(check)
    check_shape(nodes, phi, check)
    print("rho   =", rho.str(40, radius=False))
    print("nodes:", ", ".join(f"{n}={x.str(10, radius=False)}" for n, x in zip(NAMES, nodes) if not n.isdigit()))
    for piece in PIECES:
        a, b, least = check_piece(piece, nodes, phi, rho, check)
        print(f"piece [{piece[0]}, {piece[1]}], main bid {piece[2]}: a = {float(a):.6f}, b = {float(b):.6f}, "
              f"least slack {float(least):.4f}")
    room, ratio = check_constants(nodes, phi, rho)
    print(f"start holds for constants up to {float(room):.6f} (0.605 is used); largest W/phi is {float(ratio):.6f}")
    print(f"PASSED: {check.count} strict inequalities hold, for every eps from 0 to 0.4")


if __name__ == "__main__":
    main()
