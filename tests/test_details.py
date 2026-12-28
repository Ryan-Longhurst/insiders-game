"""The numbers in DETAILS.md match what the checkers work out."""
from fractions import Fraction

import pytest

import verify
import verify_rates
from conftest import ROOT

DETAILS = (ROOT / "DETAILS.md").read_text(encoding="utf-8")


@pytest.mark.parametrize("m", [3, 4, 5, 6, 7])
def test_rate_table(load, m):
    _, low, high, _ = verify_rates.check_certificate(load("rates", m))
    assert f"| {m} | {verify_rates.round_down(low)} | {verify_rates.round_up(high)} |" in DETAILS


@pytest.mark.parametrize("m", [3, 4, 5])
def test_solution_table(load, m):
    _, proved = verify.check_certificate(load("games", m))
    half = verify.lowest(proved[-1], Fraction(1, 2))
    shown = str(half) if m == 3 else f"about {float(half):.12f}"
    assert f"| {m} | 1 to {len(proved) - 1} | {shown} |" in DETAILS


def test_worked_example(load):
    _, proved = verify.check_certificate(load("games", 3))
    assert verify.lowest(proved[1], Fraction(1, 2)) == Fraction(3, 4)
    assert verify.lowest(proved[2], Fraction(1, 2)) == Fraction(7, 8)
    for bid in range(3):
        if_0 = verify.insider_gain(0, 0, bid)
        if_3 = Fraction(verify.insider_gain(3, 1, bid) + verify.insider_gain(3, 2, bid), 2)
        assert (if_0 + if_3) / 2 == Fraction(3, 4)
