"""Turn certificates/games/m3.json, m4.json and m5.json of the main repository into Lean files.

The script does not have to be trusted: Lean checks the finished data itself (Values/Checker.lean).
Usage: python tools/make_values.py path/to/certificates/games Insider/Values
"""
import json
import sys
from fractions import Fraction as F
from pathlib import Path

TABLE = {3: ["1", "2"], 4: ["1", "2", "3"], 5: ["5/2"]}         # the beliefs of Table 3


def q(x):
    x = F(x)
    if x.denominator == 1:
        return str(x.numerator) if x >= 0 else f"({x.numerator})"
    return f"({x.numerator}/{x.denominator})"


def lst(items):
    return "[" + ", ".join(items) + "]"


def pair(line):
    return f"({q(line[0])}, {q(line[1])})"


def low(lines, x, m):
    return min(a + (b - a) / m * x for a, b in lines)


def pieces(lines, kinks, m):
    """The line that gives the value between each pair of neighbouring kinks."""
    points = [F(0), *kinks, F(m)]
    out = []
    for l, r in zip(points, points[1:]):
        fits = [i for i, (a, b) in enumerate(lines) if all(a + (b - a) / m * x == low(lines, x, m) for x in (l, r))]
        assert fits, "no line fits a piece"
        out.append((l, r, fits[0]))
    return out


def main(source, target):
    for m in (3, 4, 5):
        data = json.loads((Path(source) / f"m{m}.json").read_text(encoding="utf-8"))
        old_lines, old_pieces = [(F(0), F(0))], [(F(0), F(m), 0)]
        for level in data["levels"]:
            n = level["n"]
            lines = [(F(l["a"]), F(l["b"])) for l in level["lines"]]
            kinks = sorted(level["kinks"], key=lambda k: F(k["p"]))
            new = pieces(lines, [F(k["p"]) * m for k in kinks], m)
            replies = []
            for l in level["lines"]:
                z = [lst(q(row.get(str(i), 0)) for i in range(len(old_lines))) for row in l["after_bid"]]
                replies.append(f"⟨{lst(map(q, l['opponent']))}, {lst(z)}⟩")
            plans = []
            for k in kinks:
                x = F(k["p"]) * m
                x0, x1 = [F(v) for v in k["insider_if_0"]], [F(v) for v in k["insider_if_m"]]
                w = [a + b for a, b in zip(x0, x1)]
                X = [m * b / s if s else F(0) for b, s in zip(x1, w)]
                seg = [next(i for i, (l, r, _) in enumerate(old_pieces) if l <= y <= r) for y in X]
                plans.append(f"⟨{q(x)}, {q(low(lines, x, m))}, {lst(map(q, w))}, {lst(map(q, X))}, {lst(map(str, seg))}⟩")
            name = f"{m}_{n}"
            before = "[(0, 0)]" if n == 1 else f"lines{m}_{n - 1}"
            before_p = f"[⟨0, {m}, (0, 0)⟩]" if n == 1 else f"pieces{m}_{n - 1}"
            join = ",\n  "
            text = f"""/-
Exact value of the game with m = {m} and n = {n}. Made by tools/make_values.py, checked by Lean.
-/
import Insider.Values.{"Checker" if n == 1 else f"M{m}N{n - 1}"}

namespace Insider

def lines{name} : List (ℚ × ℚ) := [{", ".join(map(pair, lines))}]

def replies{name} : List Reply := [
  {join.join(replies)}]

def kinks{name} : List Kink := [
  {join.join(plans)}]

def pieces{name} : List Piece := [
  {join.join(f"⟨{q(l)}, {q(r)}, {pair(lines[i])}⟩" for l, r, i in new)}]

theorem level{name} : levelOK {m} {before} {before_p} lines{name} replies{name} kinks{name}
    pieces{name} = true := by decide +kernel

theorem known{name} : Known {m} {n} lines{name} pieces{name} :=
  level_sound (by norm_num) {"(known_zero " + str(m) + ")" if n == 1 else f"known{m}_{n - 1}"} level{name}

/-- The value for m = {m} and n = {n}, at every belief: the lowest of {len(lines)} explicit lines. -/
theorem exact{name} : IsLowest {m} {n} lines{name} :=
  known{name}.isLowest (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel)

end Insider
"""
            (Path(target) / f"M{m}N{n}.lean").write_text(text, encoding="utf-8", newline="\n")
            print(m, n, len(lines), len(new), [str(low(lines, F(x), m)) if n < 6 else "" for x in TABLE[m]], len(text))
            old_lines, old_pieces = lines, new


if __name__ == "__main__":
    main(*sys.argv[1:])
