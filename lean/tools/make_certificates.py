"""Turn a rate certificate (certificates/rates/mN.json in the main repository) into a Lean file.

Nothing in this script has to be trusted: Lean checks the finished data again from scratch.

Usage: python make_certificates.py path/to/certificates/rates Insider
"""
import json
import sys
from fractions import Fraction as F

DIGITS = 13


def q(x):
    x = F(x)
    s = str(x.numerator) if x.denominator == 1 else f"{x.numerator}/{x.denominator}"
    return f"({s})" if x < 0 or x.denominator != 1 else s


def dec(x):
    return f"0.{x.numerator * (10 ** DIGITS // x.denominator):0{DIGITS}d}"


def main(source, target):
    for m in range(3, 8):
        cert = json.load(open(f"{source}/m{m}.json", encoding="utf-8"))
        nodes = [F(x) for x in cert["nodes"]]
        phi = [F(x) for x in cert["phi"]]
        lows = []
        for j, p in enumerate(cert["pieces"]):
            for i in (j, j + 1):
                if phi[i] > 0:
                    lows.append((F(p["c0"]) + F(p["c1"]) * nodes[i]) / phi[i])
        highs = [sum(F(c) * phi[to] for _, to, c in p["moves"]) / phi[j]
                 for j, p in enumerate(cert["plans"], 1)]
        ten = 10 ** DIGITS
        lo = F(min(lows).numerator * ten // min(lows).denominator, ten)
        hi = F(-(-max(highs).numerator * ten // max(highs).denominator), ten)
        units = []
        for k in range(m):
            inside = [j for j, x in enumerate(nodes) if k <= x <= k + 1]
            pts = ", ".join(f"({q(nodes[j] - k)}, {q(phi[j])})" for j in inside)
            plans = []
            for j in inside:
                x, z = nodes[j], nodes[j] - k
                if j == 0 or j == len(nodes) - 1:
                    moves = [(k, x, F(1))]
                else:
                    moves = [(b, nodes[to], F(c)) for b, to, c in cert["plans"][j - 1]["moves"]]
                if x.denominator == 1 and 0 < x < m:
                    # at a whole number x only the bids x-1 and x matter; a move to x-1 or x+1 made
                    # with an outer bid can be made with the neighbouring one
                    i = int(x)
                    moves = [(min(max(b, i - 1), i), y, c) for b, y, c in moves if c != 0]
                out = []
                for b in (k - 1, k, k + 1):
                    w = sum((c for bb, _, c in moves if bb == b), F(0))
                    y = sum((c * y for bb, y, c in moves if bb == b), F(0))
                    out.append((w, y / w if w else F(k) if b == k - 1 else F(b)))
                assert sum(w for w, _ in out) == 1, (m, k, x)
                (A, ya), (B, yb), (C, yc) = out
                plans.append("⟨" + ", ".join(map(q, (A, B, C, k - ya, yb - k, yc - k - 1))) + "⟩")
            lines = []
            for j in inside[:-1]:
                p = cert["pieces"][j]
                c0, c1 = F(p["c0"]), F(p["c1"])
                lines.append("⟨" + ", ".join(map(q, (c0 + c1 * k, c1, p["a"], p["b"]))) + "⟩")
            units.append("    { nodes := [" + pts + "],\n      plans := [" +
                         ",\n        ".join(plans) + "],\n      lines := [" +
                         ",\n        ".join(lines) + "] }")
        text = f"""/-
Rate certificate for m = {m}. Written by `tools/make_certificates.py` from the file
`certificates/rates/m{m}.json`; checked here by Lean.
-/
import Insider.Certificate
import Mathlib.Tactic.IntervalCases

namespace Insider

/-- The certificate for `m = {m}`. -/
def cert{m} : RateCert where
  m := {m}
  lo := {lo.numerator * (ten // lo.denominator)}/{ten}
  hi := {hi.numerator * (ten // hi.denominator)}/{ten}
  units := [
""" + ",\n".join(units) + f"""]

/-! The checks, carried out by the Lean kernel itself (`decide +kernel`, not `native_decide`),
one unit interval at a time to save memory. -/

""" + "".join(f"theorem cert{m}_unit{k} : cert{m}.checkUnit {k} = true := by decide +kernel\n"
              for k in range(m)) + f"""
theorem cert{m}_check : cert{m}.check = true := by
  refine RateCert.check_of (by decide +kernel) fun k hk => ?_
  have hk' : k < {m} := hk
  interval_cases k
  exacts [{", ".join(f"cert{m}_unit{k}" for k in range(m))}]

/-- There are a function `ψ`, positive inside `(0,{m})`, and constants `a, b > 0` such that
`a lo^n ψ(x) ≤ W(x) - V_n(x) ≤ b hi^n ψ(x)` for all `n ≥ 1` and all `x` in `[0,{m}]`, where
`lo` and `hi` are the two decimals below. -/
theorem rate{m} : RateBetween {m} {dec(lo)} {dec(hi)} :=
  RateCert.rateBetween cert{m}_check rfl
    (by rw [show cert{m}.lo = {lo.numerator * (ten // lo.denominator)}/{ten} from rfl]; norm_num)
    (by rw [show cert{m}.hi = {hi.numerator * (ten // hi.denominator)}/{ten} from rfl]; norm_num)

end Insider
"""
        with open(f"{target}/Cert{m}.lean", "w", encoding="utf-8", newline="\n") as f:
            f.write(text)
        print(m, float(lo), float(hi), len(text))


if __name__ == "__main__":
    main(*sys.argv[1:])
