"""Unit tests for zero-float `nilplie.exact_enclosures`."""

from __future__ import annotations

import math
from fractions import Fraction

import pytest

from nilplie.exact_enclosures import (
    compare_rational_powers,
    log_enclosure,
    log_lower,
    log_upper,
    sqrt_enclosure,
    sqrt_lower,
    sqrt_upper,
)


def test_sqrt_enclosure_exact_squares() -> None:
    lo, hi = sqrt_enclosure(Fraction(9, 4), digits=24)
    assert lo == hi == Fraction(3, 2)
    assert sqrt_enclosure(0, digits=6) == (Fraction(0, 1), Fraction(0, 1))


def test_sqrt_enclosure_irrational_direction() -> None:
    for x in [2, 3, Fraction(3, 2), Fraction(10, 7)]:
        lo, hi = sqrt_enclosure(x, digits=24)
        assert lo * lo <= Fraction(x) <= hi * hi
        assert hi - lo == Fraction(1, 10**24)
        assert sqrt_lower(x, digits=24) == lo
        assert sqrt_upper(x, digits=24) == hi


def test_sqrt_enclosure_validation() -> None:
    with pytest.raises(ValueError):
        sqrt_enclosure(-1)
    with pytest.raises(ValueError):
        sqrt_enclosure(2, digits=-1)


def test_compare_rational_powers() -> None:
    # (3/2)^(2/3) vs 2^(1/2): square/cube both -> (3/2)^4 = 81/16 = 5.0625 vs 2^3 = 8
    assert compare_rational_powers(Fraction(3, 2), Fraction(2, 3), 2, Fraction(1, 2)) == -1
    # Exact tie: 4^(1/2) == 2^1 == 8^(1/3)
    assert compare_rational_powers(4, Fraction(1, 2), 8, Fraction(1, 3)) == 0
    # 3^53 > 2^84 (Collatz irrationality benchmark from paper)
    assert compare_rational_powers(3, 53, 2, 84) == 1
    assert compare_rational_powers(3, 530000, 2, 840031) == -1
    # Negative exponents
    assert compare_rational_powers(2, Fraction(-1, 2), Fraction(3, 4), 1) == -1


def test_compare_rational_powers_validation() -> None:
    with pytest.raises(ValueError):
        compare_rational_powers(0, 1, 2, 1)
    with pytest.raises(ValueError):
        compare_rational_powers(2, 1, -1, 1)


def test_log_enclosure_bounds_and_symmetry() -> None:
    assert log_enclosure(1) == (Fraction(0, 1), Fraction(0, 1))
    lo2, hi2 = log_enclosure(2, terms=8)
    assert lo2 <= Fraction(693148, 10**6)
    assert hi2 < Fraction(693148, 10**6)
    # Cross-check against stdlib math.log (float allowed in test suite, banned in src/)
    val = math.log(2)
    assert float(lo2) <= val <= float(hi2)
    assert log_lower(2, terms=8) == lo2
    assert log_upper(2, terms=8) == hi2

    lo_half, hi_half = log_enclosure(Fraction(1, 2), terms=8)
    assert lo_half == -hi2
    assert hi_half == -lo2


def test_log_enclosure_monotonicity_in_terms() -> None:
    lo_a, hi_a = log_enclosure(Fraction(3, 2), terms=4)
    lo_b, hi_b = log_enclosure(Fraction(3, 2), terms=10)
    assert lo_a <= lo_b <= hi_b <= hi_a
    val = math.log(1.5)
    assert float(lo_b) <= val <= float(hi_b)
