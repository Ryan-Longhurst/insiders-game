"""Four bids, the insider's side: an explicit strategy whose shortfall shrinks like rho^n.

Statement: for all p and n, V_n(p) >= W(p) - (2 + 1/sqrt(3)) * rho^n, with rho = 0.6598373727...

The strategy moves between four beliefs, x = 1, a, b, c, where x = 4p and b = 1 + sqrt(3).
Put s = 2 - a and beta = sqrt(3) - 1. The condition that beliefs average out becomes one cubic
in s. The script then uses python-flint in two ways:
  * exact algebra: eliminating s and beta gives the minimal polynomial of rho, of degree 24, and
    shows that it cannot be factorised, so rho has no formula as simple as the three-bid one;
  * ball arithmetic: numbers with guaranteed error bounds show that the beliefs exist, that
    every chance is positive, and that the constant is right.

Usage: python scripts/four_bids_lower.py
"""
from flint import Ordering, arb, ctx, fmpq, fmpq_mpoly_ctx, fmpz_poly

ctx.dps = 80


def require(condition, message):
    if not condition:
        raise SystemExit(f"FAILED: {message}")


def cubic(s, beta):
    return 2 * beta + s * (2 - 10 * beta) + s**2 * (9 * beta - 8) + s**3 * (2 - 2 * beta)


def chain_parts(s, beta):
    """The belief a, and common denominators for the chances of moving from a and from c."""
    a = 2 - s
    d = 1 - 3 * s + s**2                                        # c - 2 = e / d
    e = (2 - 5 * s + 2 * s**2) - 2 * d
    return a, d, e, d + e * a, 2 * beta + s * (2 - beta)


def characteristic(rate, s, beta):
    """A multiple of det(rate - M), where M is the matrix of moves between the four beliefs."""
    a, d, e, z, y = chain_parts(s, beta)
    return (rate**2 * (rate * z - e) * (rate - beta / 2) * y * a
            - d * beta * rate * (rate - beta / 2) * a - d * s * (1 - beta))


def integer_polynomial(poly, variable):
    """Turn a one-variable rational polynomial into integer coefficients with no common factor."""
    coefficients = [fmpq(0)] * (poly.degrees()[variable] + 1)
    for exponents, value in poly.terms():
        coefficients[exponents[variable]] = fmpq(value)
    scale = 1
    for value in coefficients:
        scale *= int(value.q)
    whole = fmpz_poly([int((value * scale).p) for value in coefficients])
    common = int(whole.content())
    return fmpz_poly([int(value) // common for value in whole.coeffs()])


def exact_algebra():
    ring = fmpq_mpoly_ctx.get(("rate", "s", "beta"), Ordering.lex)
    rate, s, beta = ring.gens()
    beta_rule = beta**2 + 2 * beta - 2                          # beta = sqrt(3) - 1
    in_s = integer_polynomial(cubic(s, beta).resultant(beta_rule, "beta"), 1)
    factors = in_s.factor()[1]
    require([(f.degree(), times) for f, times in factors] == [(6, 1)], "polynomial of s should not factorise")
    print("minimal polynomial of s = 2 - a:", factors[0][0])
    in_rate = characteristic(rate, s, beta).resultant(cubic(s, beta), "s").resultant(beta_rule, "beta")
    factors = integer_polynomial(in_rate, 0).factor()[1]
    require([(f.degree(), times) for f, times in factors] == [(24, 1)], "polynomial of rho should not factorise")
    print("minimal polynomial of rho:", factors[0][0])
    return factors[0][0]


def enclose_s(beta):
    """The cubic changes sign on [0.25, 0.27] and falls all the way, so it has exactly one root there."""
    low, high = arb("0.25"), arb("0.27")
    require(cubic(low, beta) > 0 and cubic(high, beta) < 0, "no sign change")
    whole = low.union(high)
    slope = (2 - 10 * beta) + 2 * whole * (9 * beta - 8) + 3 * whole**2 * (2 - 2 * beta)
    require(slope < 0, "the cubic is not falling")
    for _ in range(240):
        middle = arb(((low + high) / 2).mid())
        if cubic(middle, beta) > 0:
            low = middle
        elif cubic(middle, beta) < 0:
            high = middle
        else:
            break
    return low.union(high)


def limit(k, x):
    return arb(k * (4 - k)) / 2 + (x - k) * arb(3 - 2 * k) / 2


def main():
    minimal = exact_algebra()
    root3 = arb(3).sqrt()
    beta = root3 - 1
    s = enclose_s(beta)
    a, d, e, z, y = chain_parts(s, beta)
    b, c = 1 + root3, 2 + e / d
    from_a = [e * (a - 1) / z, e / z, d / z]                    # to 0, a, c
    from_b = [1 - beta, beta / 2, beta / 2]                     # to 1, b, 4
    from_c = [beta / y, s / y, (beta + s * (1 - beta)) / y]     # to a, b, 4
    require(a > 1 and a < 2 and c > 2 and c < 3, "beliefs in the wrong intervals")
    require(all(w > 0 for w in from_a + from_b + from_c), "a chance is not positive")
    require((from_a[1] * a + from_a[2] * c - a).contains(0), "average belief at a")
    require((from_c[0] * a + from_c[1] * b + 4 * from_c[2] - c).contains(0), "average belief at c")
    print("beliefs: a =", a.str(25, radius=False), " c =", c.str(25, radius=False))
    for name, chances in (("a to 0, a, c", from_a), ("b to 1, b, 4", from_b), ("c to a, b, 4", from_c)):
        print(f"  chances from {name}:", ", ".join(w.str(10, radius=False) for w in chances))

    near = [r.real for r, _ in minimal.complex_roots()
            if r.imag.contains(0) and abs(r.real - arb("0.6598373727")) < arb("1e-9")]
    require(len(near) == 1, "root of the minimal polynomial")
    rho = near[0]
    phi_1 = arb(1)                                              # positive eigenvector, so rho is the top eigenvalue
    phi_a = rho * a * phi_1
    phi_b = from_b[0] * phi_1 / (rho - from_b[1])
    phi_c = (from_c[0] * phi_a + from_c[1] * phi_b) / rho
    require(all(v > 0 for v in (phi_a, phi_b, phi_c)), "eigenvector not positive")
    require((rho * phi_a - from_a[1] * phi_a - from_a[2] * phi_c).contains(0), "eigenvector")
    print("rho =", rho.str(50, radius=False))

    ratio = max((limit(1, arb(1)) / phi_1, limit(1, a) / phi_a, limit(2, b) / phi_b, limit(2, c) / phi_c), key=float)
    to_1, from_3 = beta / (1 + beta), 1 / (4 - b)               # moves from the whole numbers 2 and 3
    constants = [ratio * phi_1, ratio * (to_1 * phi_1 + (1 - to_1) * phi_b) / rho, ratio * from_3 * phi_b / rho]
    claimed = 2 + 1 / root3
    require(constants[1].contains(claimed) or abs(constants[1] - claimed) < arb("1e-50"), "constant at 2")
    require(constants[0] < claimed and constants[2] < claimed, "constants at 1 and 3")
    print("constants at x = 1, 2, 3:", ", ".join(f"{float(v):.6f}" for v in constants))
    print(f"PASSED: V_n >= W - {float(claimed):.4f} * rho^n for four bids; rho has degree 24")


if __name__ == "__main__":
    main()
