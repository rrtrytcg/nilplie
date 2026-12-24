"""Zero-float stdlib-only exact irrational enclosures for `nilplie`.

Provides directional integer-root square-root bounds via `math.isqrt`,
exact rational-power comparisons by clearing fractional exponents to a
common integer denominator, and exact `log` Taylor enclosures in
`z = (x - 1) / (x + 1)` with explicit geometric remainder bounds.

Architectural guardrail (`check_source.py` Gate 4):
- This module is strictly zero-float (no floating-point literals, no
  `float` references, no `numpy`/`scipy`/`mpmath`).
- Any margin-buffered heuristic proposer (e.g., tightening feasibility
  bounds slightly in an external script before rounding to exact
  rationals) MUST live strictly outside `src/nilplie/` (such as in
  `scratch/` or `nilplie-blood/`) and pass exact rational candidates
  into this verifier.
"""

from __future__ import annotations

import math
from fractions import Fraction


def _as_fraction(value: Fraction | int) -> Fraction:
    if isinstance(value, Fraction):
        return value
    if isinstance(value, int) and not isinstance(value, bool):
        return Fraction(value, 1)
    raise TypeError(f"Expected Fraction or int, got {type(value).__name__}")


def _isqrt_floor_scaled(x: Fraction, scale_sq: int) -> int:
    """Return floor(sqrt(x * scale_sq)) exactly for x >= 0 and integer scale_sq >= 1."""
    if x < 0:
        raise ValueError(f"Square root domain error: x = {x} < 0")
    if scale_sq < 1:
        raise ValueError(f"scale_sq must be >= 1, got {scale_sq}")
    scaled_floor = (x.numerator * scale_sq) // x.denominator
    return math.isqrt(scaled_floor)


def sqrt_enclosure(x: Fraction | int, digits: int = 24) -> tuple[Fraction, Fraction]:
    """Return exact `(lo, hi)` `Fraction` bounds with `lo <= sqrt(x) <= hi`.

    Uses the exact integer-root formula:
        lo = floor(sqrt(floor(x * 10^(2*digits)))) / 10^digits
        hi = lo   if lo^2 == x, else (floor(sqrt(floor(x * 10^(2*digits)))) + 1) / 10^digits.
    """
    xf = _as_fraction(x)
    if digits < 0:
        raise ValueError(f"digits must be >= 0, got {digits}")
    scale = 10**digits
    r = _isqrt_floor_scaled(xf, scale * scale)
    lo = Fraction(r, scale)
    if lo * lo == xf:
        return lo, lo
    return lo, Fraction(r + 1, scale)


def sqrt_lower(x: Fraction | int, digits: int = 24) -> Fraction:
    """Return a rational lower bound `lo <= sqrt(x)` accurate to `10^(-digits)`."""
    return sqrt_enclosure(x, digits=digits)[0]


def sqrt_upper(x: Fraction | int, digits: int = 24) -> Fraction:
    """Return a rational upper bound `hi >= sqrt(x)` accurate to `10^(-digits)`."""
    return sqrt_enclosure(x, digits=digits)[1]


def compare_rational_powers(
    lhs_base: Fraction | int,
    lhs_exp: Fraction | int,
    rhs_base: Fraction | int,
    rhs_exp: Fraction | int,
) -> int:
    """Compare `lhs_base ** lhs_exp` vs `rhs_base ** rhs_exp` in pure integers.

    Requires positive rational bases (`> 0`). Clears fractional exponents by
    raising both sides to `D = lcm(lhs_exp.denominator, rhs_exp.denominator)`
    and cross-multiplying integer numerators and denominators.

    Returns `-1` if LHS < RHS, `0` if LHS == RHS, `+1` if LHS > RHS.
    """
    lb = _as_fraction(lhs_base)
    le = _as_fraction(lhs_exp)
    rb = _as_fraction(rhs_base)
    re_ = _as_fraction(rhs_exp)
    if lb <= 0 or rb <= 0:
        raise ValueError("compare_rational_powers requires strictly positive bases")

    common_d = math.lcm(le.denominator, re_.denominator)
    l_pow = le.numerator * (common_d // le.denominator)
    r_pow = re_.numerator * (common_d // re_.denominator)

    lhs_val = lb**l_pow
    rhs_val = rb**r_pow
    # Cross-multiply positive Fractions in pure integers
    left_int = lhs_val.numerator * rhs_val.denominator
    right_int = rhs_val.numerator * lhs_val.denominator
    if left_int < right_int:
        return -1
    if left_int > right_int:
        return 1
    return 0


def log_enclosure(x: Fraction | int, terms: int = 12) -> tuple[Fraction, Fraction]:
    """Return exact `(lo, hi)` `Fraction` bounds with `lo <= ln(x) <= hi` for `x >= 1`.

    Uses the convergent atanh series with `z = (x - 1) / (x + 1)` in `[0, 1)`:
        ln(x) = 2 * sum_{j=0}^{terms-1} z^(2j+1) / (2j+1) + R_terms,
        0 <= R_terms <= 2 * z^(2*terms+1) / ((2*terms + 1) * (1 - z^2)).

    For `0 < x < 1`, applies `-ln(1 / x)` and swaps bounds.
    """
    xf = _as_fraction(x)
    if xf <= 0:
        raise ValueError(f"log_enclosure requires x > 0, got {xf}")
    if terms < 1:
        raise ValueError(f"terms must be >= 1, got {terms}")
    if xf == 1:
        zero = Fraction(0, 1)
        return zero, zero
    if xf < 1:
        lo_inv, hi_inv = log_enclosure(Fraction(1, 1) / xf, terms=terms)
        return -hi_inv, -lo_inv

    z = (xf - 1) / (xf + 1)
    z_sq = z * z
    z_pow = z
    partial = Fraction(0, 1)
    for j in range(terms):
        partial += z_pow / (2 * j + 1)
        z_pow *= z_sq
    lo = 2 * partial
    rem = (2 * z_pow) / ((2 * terms + 1) * (1 - z_sq))
    return lo, lo + rem


def log_lower(x: Fraction | int, terms: int = 12) -> Fraction:
    """Return a rational lower bound `lo <= ln(x)`."""
    return log_enclosure(x, terms=terms)[0]


def log_upper(x: Fraction | int, terms: int = 12) -> Fraction:
    """Return a rational upper bound `hi >= ln(x)`."""
    return log_enclosure(x, terms=terms)[1]
