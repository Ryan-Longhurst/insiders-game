"""The checker for exact solutions accepts the saved certificates and rejects altered ones."""
import ast
from fractions import Fraction

import pytest

import verify
from conftest import ROOT


@pytest.mark.parametrize("m, rounds", [(3, 10), (4, 8), (5, 5)])
def test_saved_certificates_pass(load, m, rounds):
    size, proved = verify.check_certificate(load("games", m))
    assert size == m and len(proved) == rounds + 1


def lower_a_line(c):
    line = c["levels"][2]["lines"][1]
    line["a"] = str(Fraction(line["a"]) - Fraction(1, 10**12))


def drop_a_kink(c):
    c["levels"][2]["kinks"].pop(1)


def swap_rounds(c):
    c["levels"][0], c["levels"][1] = c["levels"][1], c["levels"][0]


def negative_mix(c):
    c["levels"][1]["lines"][0]["opponent"] = ["2", "-1", "0"]


def mass_on_a_bid_that_does_not_exist(c):
    kink = c["levels"][1]["kinks"][0]
    kink["insider_if_0"].append("0")


def unknown_line_in_reply(c):
    c["levels"][1]["lines"][0]["after_bid"][0] = {"99": "1"}


def missing_reply(c):
    c["levels"][1]["lines"][0]["after_bid"].pop()


def no_rounds(c):
    c["levels"] = []


@pytest.mark.parametrize("change", [lower_a_line, drop_a_kink, swap_rounds, negative_mix,
                                    mass_on_a_bid_that_does_not_exist, unknown_line_in_reply, missing_reply, no_rounds])
def test_altered_certificates_are_rejected(load, change):
    certificate = load("games", 3)
    change(certificate)
    with pytest.raises(verify.Rejected):
        verify.check_certificate(certificate)


def test_unreadable_certificate_is_rejected(tmp_path):
    path = tmp_path / "bad.json"
    path.write_text('{"m": 3, "levels": [{"n": 1}]}')
    with pytest.raises(verify.Rejected):
        verify.check_file(path)


@pytest.mark.parametrize("name", ["verify.py", "verify_rates.py"])
def test_checkers_use_only_the_standard_library(name):
    imported = set()
    for node in ast.walk(ast.parse((ROOT / name).read_text(encoding="utf-8"))):
        if isinstance(node, ast.Import):
            imported |= {alias.name for alias in node.names}
        elif isinstance(node, ast.ImportFrom):
            imported.add(node.module)
    assert imported == {"json", "sys", "fractions"}


def test_three_bids_match_the_published_solution(load):
    """V. Kreps (2009): with d(0) = 0, d(1) = 2 and d(n+1) = 2 (d(n) + d(n-1)), the kinks for n >= 2
    are at 1/3, 2/3 and a point between them, with the values below."""
    _, proved = verify.check_certificate(load("games", 3))
    d = [0, 2]
    while len(d) < 11:
        d.append(2 * (d[-1] + d[-2]))
    for n in range(1, 11):
        assert verify.lowest(proved[n], Fraction(1, 3)) == 1 - Fraction(2, 3 * d[n])
        if n >= 2:
            assert verify.lowest(proved[n], Fraction(2, 3)) == 1 - Fraction(1, 3 * d[n - 1])
            middle = Fraction(d[n - 1] + d[n], d[n - 1] + 2 * d[n])
            assert verify.lowest(proved[n], middle) == 1 - Fraction(1, 2 * d[n] + d[n - 1])


@pytest.mark.parametrize("m", [3, 4, 5])
def test_values_rise_with_rounds_and_stay_below_the_limit(load, m):
    _, proved = verify.check_certificate(load("games", m))
    for k in range(1, m):
        values = [verify.lowest(lines, Fraction(k, m)) for lines in proved]
        assert all(a < b for a, b in zip(values, values[1:]))
        assert values[-1] < Fraction(k * (m - k), 2)
