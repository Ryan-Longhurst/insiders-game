"""Make certificates again from nothing and compare them with the saved ones.

The solver works in exact fractions, so a rebuilt game certificate must be identical to the
saved one. The search for rate certificates starts in floating point, so its last digits can
depend on the machine. There the test is that the new certificate passes the exact checker, and
that its range is narrow and overlaps the saved one.

Usage: python scripts/rebuild.py games 3 4        (a few seconds)
       python scripts/rebuild.py games 5          (under a minute)
       python scripts/rebuild.py rates 3 4 5 6 7  (one to two minutes)
"""
import json
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
sys.path[:0] = [str(ROOT), str(ROOT / "src")]
import exact  # noqa: E402
import make_rates  # noqa: E402
import verify_rates  # noqa: E402

ITERATIONS = {3: 40, 4: 60, 5: 70, 6: 60, 7: 60}
WIDEST = 1e-8


def rebuild_game(m):
    with open(ROOT / "certificates" / "games" / f"m{m}.json", encoding="utf-8") as handle:
        saved = json.load(handle)
    rounds = len(saved["levels"])
    if exact.solve_game(m, rounds) != saved:
        raise SystemExit(f"FAILED: the rebuilt certificate for m={m} is different")
    print(f"m={m}: {rounds} rounds solved again, identical to the saved certificate", flush=True)


def rebuild_rate(m):
    _, saved_low, saved_high, _ = verify_rates.check_file(ROOT / "certificates" / "rates" / f"m{m}.json")
    _, low, high, _ = verify_rates.check_certificate(make_rates.make(m, ITERATIONS[m]))
    if high - low > WIDEST or low > saved_high or high < saved_low:
        raise SystemExit(f"FAILED: the rebuilt range for m={m} does not fit the saved one")
    print(f"m={m}: rebuilt range {verify_rates.round_down(low)} to {verify_rates.round_up(high)}", flush=True)


def main():
    if len(sys.argv) < 3 or sys.argv[1] not in ("games", "rates"):
        raise SystemExit("usage: python scripts/rebuild.py games|rates m [m ...]")
    for m in map(int, sys.argv[2:]):
        (rebuild_game if sys.argv[1] == "games" else rebuild_rate)(m)
    print(f"PASSED: {len(sys.argv) - 2} rebuilt")


if __name__ == "__main__":
    main()
