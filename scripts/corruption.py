"""Does verify.py reject wrong answers?

Takes real certificates, changes one thing at a time, and counts how many altered copies are
rejected. An altered copy may be accepted only if it is still correct: an insider can have
several equally good plans. So each accepted copy is checked a second way, by working out what
the altered plan earns with the whole-game linear programme, which uses no certificate.

Usage: python scripts/corruption.py
"""
import copy
import json
import random
import sys
from fractions import Fraction
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT))
import verify  # noqa: E402
from whole_game import whole_game_value  # noqa: E402

KINDS = ("line lowered", "opponent mix", "insider plan", "kink removed", "profit shifted between plans")
TINY = Fraction(1, 10**12)
ROUNDS = 5                      # only the first five rounds are altered, to keep the second check quick
REPEATS = 6


def add_to(numbers, position, amount):
    numbers[position] = str(Fraction(numbers[position]) + amount)


def corrupt(certificate, kind, rng):
    """Return an altered copy, and the (level, kink) that was changed if it was an insider plan."""
    altered = copy.deepcopy(certificate)
    m = altered["m"]
    level = rng.choice(altered["levels"][1:])
    if kind == "line lowered":
        line = rng.choice(level["lines"])
        add_to(line, rng.choice("ab"), -TINY)
    elif kind == "opponent mix":
        add_to(rng.choice(level["lines"])["opponent"], 0, TINY)
    elif kind == "insider plan":
        add_to(rng.choice(level["kinks"])["insider_if_0"], 0, TINY)
    elif kind == "kink removed":
        level["kinks"].pop(rng.randrange(len(level["kinks"])))
    else:                       # still a valid plan, but a different one
        kink = rng.choice(level["kinks"])
        plan = kink["insider_if_m"]
        source = max(range(m), key=lambda i: Fraction(plan[i]))
        target = rng.choice([i for i in range(m) if i != source])
        amount = Fraction(plan[source]) / 7
        add_to(plan, source, -amount)
        add_to(plan, target, amount)
        return altered, (level, kink)
    return altered, None


def is_rejected(certificate):
    try:
        verify.check_certificate(certificate)
    except verify.Rejected:
        return True
    return False


def plan_shortfall(m, level, kink):
    """How much less than V_n the altered plan earns, using only the whole-game programme."""
    n, p = level["n"], float(Fraction(kink["p"]))
    x0 = [float(Fraction(z)) for z in kink["insider_if_0"]]
    x1 = [float(Fraction(z)) for z in kink["insider_if_m"]]
    earned = min(sum(x0[i] * verify.insider_gain(0, i, j) + x1[i] * verify.insider_gain(m, i, j)
                     for i in range(m)) for j in range(m))
    if n > 1:
        for a, b in zip(x0, x1):
            if a + b > 1e-12:
                earned += (a + b) * whole_game_value(m, n - 1, b / (a + b))
    return whole_game_value(m, n, p) - earned


def main():
    rng = random.Random(1)
    rejected = {kind: [0, 0] for kind in KINDS}
    accepted, problems = [], 0
    for m in (3, 4):
        with open(ROOT / "certificates" / "games" / f"m{m}.json", encoding="utf-8") as handle:
            genuine = json.load(handle)
        genuine["levels"] = genuine["levels"][:ROUNDS]
        if is_rejected(genuine):
            raise SystemExit(f"FAILED: the genuine certificate for m={m} was rejected")
        for kind in KINDS:
            for _ in range(REPEATS):
                altered, change = corrupt(genuine, kind, rng)
                rejected[kind][1] += 1
                if is_rejected(altered):
                    rejected[kind][0] += 1
                else:
                    accepted.append((m, kind, change))
    for kind, (count, total) in rejected.items():
        print(f"{kind}: {count} of {total} rejected")
    for m, kind, change in accepted:
        if change is None:
            problems += 1
            print(f"  PROBLEM: accepted a wrong certificate (m={m}, {kind})")
            continue
        level, kink = change
        shortfall = plan_shortfall(m, level, kink)
        good = abs(shortfall) < 1e-9
        problems += not good
        print(f"  accepted: m={m} n={level['n']} p={kink['p']}, altered plan is "
              + ("equally good" if good else f"WORSE by {shortfall:.1e}"))
    total = sum(t for _, t in rejected.values())
    if problems:
        raise SystemExit(f"FAILED: {problems} wrong certificates were accepted")
    print(f"PASSED: {total - len(accepted)} of {total} rejected; the other {len(accepted)} are still correct")


if __name__ == "__main__":
    main()
