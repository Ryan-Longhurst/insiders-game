"""The checker for rate ranges accepts the saved certificates and rejects altered ones."""
from fractions import Fraction

import pytest

import verify_rates


@pytest.mark.parametrize("m", [3, 4, 5, 6, 7])
def test_saved_certificates_pass(load, m):
    size, low, high, _ = verify_rates.check_certificate(load("rates", m))
    assert size == m and high - low < Fraction(2, 10**9)


def test_three_bid_range_contains_the_known_rate(load):
    _, low, high, _ = verify_rates.check_certificate(load("rates", 3))
    assert (2 * low + 1) ** 2 < 3 < (2 * high + 1) ** 2         # the rate is (sqrt(3) - 1) / 2


def shift(numbers, key, amount):
    numbers[key] = str(Fraction(numbers[key]) + amount)


def raise_a_line(c):
    shift(c["pieces"][5], "c0", Fraction(1, 1000))


def negative_weight(c):
    c["pieces"][5]["a"] = "-1/1000"


def weight_in_an_end_interval(c):
    c["pieces"][0]["b"] = "1/1000"


def break_convexity(c):
    shift(c["phi"], 3, Fraction(1, 10))


def phi_not_zero_at_the_end(c):
    c["phi"][0] = "1/10"


def move_a_node(c):
    shift(c["nodes"], 3, Fraction(1, 10**6))


def change_a_chance(c):
    shift(c["plans"][4]["moves"][0], 2, Fraction(1, 10**6))


def reveal_everything(c):
    """Going straight to 0 or m costs nothing afterwards, but it is not allowed."""
    x, last = Fraction(c["nodes"][5]), len(c["nodes"]) - 1
    c["plans"][4]["moves"] = [[0, 0, str(1 - x / c["m"])], [c["m"] - 1, last, str(x / c["m"])]]


def leave_out_a_plan(c):
    c["plans"].pop()


def leave_out_a_line(c):
    c["pieces"].pop()


@pytest.mark.parametrize("change", [raise_a_line, negative_weight, weight_in_an_end_interval, break_convexity,
                                    phi_not_zero_at_the_end, move_a_node, change_a_chance, reveal_everything,
                                    leave_out_a_plan, leave_out_a_line])
def test_altered_certificates_are_rejected(load, change):
    certificate = load("rates", 4)
    change(certificate)
    with pytest.raises(verify_rates.Rejected):
        verify_rates.check_certificate(certificate)


def test_rounding_goes_outwards():
    assert verify_rates.round_down(Fraction(1, 3)) == "0.3333333333333"
    assert verify_rates.round_up(Fraction(1, 3)) == "0.3333333333334"
    assert verify_rates.round_up(Fraction(1, 2)) == "0.5000000000000"
