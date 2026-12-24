"""Run the checks and print a pass or fail table.

Usage: python run_checks.py             quick checks, well under a minute
       python run_checks.py --full      also rebuilds every certificate, a minute or two
       python run_checks.py --verbose   also prints what each check says

Each check is a separate script that can be run on its own. The exit code is 0 only if all pass.
"""
import argparse
import subprocess
import sys
import time
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

ROOT = Path(__file__).resolve().parent
GAMES = [f"certificates/games/m{m}.json" for m in (3, 4, 5)]
RATES = [f"certificates/rates/m{m}.json" for m in (3, 4, 5, 6, 7)]

# What is checked, how sure the method makes us, and the command.
QUICK = [
    ("Exact solutions, m = 3, 4, 5", "exact", ["verify.py", *GAMES]),
    ("Ranges for the rate, m = 3 to 7", "exact", ["verify_rates.py", *RATES]),
    ("Three bids, finite part of the proof", "exact", ["scripts/three_bids.py"]),
    ("Four bids, opponent's side", "error bounds", ["scripts/four_bids_upper.py"]),
    ("Four bids, insider's side", "error bounds", ["scripts/four_bids_lower.py"]),
    ("Insider strategies, m = 5, 6, 7", "error bounds", ["scripts/chains.py"]),
    ("Certificates against the whole game", "floating point", ["scripts/whole_game.py"]),
    ("Corrupted certificates are caught", "test", ["scripts/corruption.py"]),
    ("Key step of the proof, random cases", "floating point", ["scripts/key_step.py"]),
    ("Solutions rebuilt, m = 3, 4", "exact", ["scripts/rebuild.py", "games", "3", "4"]),
]
SLOW = [
    ("Solution rebuilt, m = 5", "exact", ["scripts/rebuild.py", "games", "5"]),
    ("Rate ranges rebuilt, m = 3, 4, 5", "exact", ["scripts/rebuild.py", "rates", "3", "4", "5"]),
    ("Rate ranges rebuilt, m = 6, 7", "exact", ["scripts/rebuild.py", "rates", "6", "7"]),
    ("Key step, five times as many cases", "floating point", ["scripts/key_step.py", "2", "500"]),
]


def run(check):
    start = time.perf_counter()
    result = subprocess.run([sys.executable, *check[2]], cwd=ROOT, capture_output=True, text=True)
    return result, time.perf_counter() - start


def main():
    parser = argparse.ArgumentParser(description="Run the checks and print a pass or fail table.")
    parser.add_argument("--full", action="store_true", help="also rebuild every certificate (a minute or two)")
    parser.add_argument("--verbose", action="store_true", help="print what each check says")
    options = parser.parse_args()
    checks = QUICK + (SLOW if options.full else [])
    start = time.perf_counter()
    failures = 0
    print(f"{'Check':<38} {'Method':<15} {'Result':<7} Seconds")
    print("-" * 70)
    with ThreadPoolExecutor(2) as pool:                         # two at a time keeps memory use low
        for (name, method, command), (result, seconds) in zip(checks, pool.map(run, checks)):
            passed = result.returncode == 0
            failures += not passed
            print(f"{name:<38} {method:<15} {'pass' if passed else 'FAIL':<7} {seconds:7.1f}", flush=True)
            if options.verbose or not passed:
                print("    > python", " ".join(command))
                for line in (result.stdout + result.stderr).splitlines():
                    print("    " + line)
    print("-" * 70)
    print(f"{len(checks) - failures} of {len(checks)} passed in {time.perf_counter() - start:.0f} seconds")
    return 1 if failures else 0


if __name__ == "__main__":
    sys.exit(main())
