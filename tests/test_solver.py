"""The solver, the operator L, and the pieces used by the proof scripts."""
import json
from fractions import Fraction

import numpy as np
import pytest
from flint import arb

import chains
import exact
import operator_l
import verify
import verify_rates
from conftest import ROOT
from three_bids import ROOT3, Surd


def test_payoffs_agree():
    """The solver and the checker have separate copies of the rules."""
    for m in (3, 4, 5):
        for i in range(m):
            for j in range(m):
                for worth in (0, m):
                    assert exact.payoff(worth, i, j) == verify.insider_gain(worth, i, j)


def test_two_bids():
    """A size with no saved certificate: solve it and check the result."""
    _, proved = verify.check_certificate(json.loads(json.dumps(exact.solve_game(2, 4))))
    assert len(proved) == 5


@pytest.mark.parametrize("m, iterations, rate", [(3, 20, (3**0.5 - 1) / 2), (4, 40, 0.65983737271737)])
def test_eigenvalue(m, iterations, rate):
    found, _ = operator_l.eigenvalue(m, iterations)
    assert found == pytest.approx(rate, abs=1e-8)


def test_simple_random_walk_gives_the_published_bound():
    """With phi(k) = sin(pi k / m), L(phi) is at most cos(pi / m) * phi at every whole number."""
    for m in range(3, 8):
        height = np.sin(np.pi * np.arange(m + 1) / m)
        phi = [[(height[k] - k * (height[k + 1] - height[k]), height[k + 1] - height[k])] for k in range(m)]
        for k in range(1, m):
            assert operator_l.apply_at(m, phi, k, 0.0)[0] <= np.cos(np.pi / m) * height[k] + 1e-9


def test_chain_factors_fit_the_proved_ranges(load):
    for m in (5, 6, 7):
        _, _, chain_low, chain_high = chains.certify(ROOT / "certificates" / "chains" / f"m{m}.json")
        _, low, high, _ = verify_rates.check_certificate(load("rates", m))
        assert arb(low.numerator) / low.denominator < chain_low
        assert chain_high < arb(high.numerator) / high.denominator


def test_wrong_chain_is_rejected(load, tmp_path):
    chain = load("chains", 5)
    chain["beliefs"][3]["bids"][1][1] = 4                       # send one bid to a different belief
    chain["beliefs"][4]["bids"][1][1] = 5
    path = tmp_path / "chain.json"
    path.write_text(json.dumps(chain))
    with pytest.raises(SystemExit):
        chains.certify(path)


def test_exact_arithmetic_with_root_three():
    assert ROOT3 * ROOT3 == 3
    assert (ROOT3 - 1) * (ROOT3 + 1) == 2
    assert 1 / (1 + ROOT3) == (ROOT3 - 1) / 2
    for a in range(-4, 5):
        for b in range(-4, 5):
            value = a + b * 3**0.5
            assert Surd(a, b).sign() == (value > 1e-9) - (value < -1e-9)
    assert Surd(Fraction(-7), Fraction(4)).sign() < 0 < Surd(7, -4).sign()
