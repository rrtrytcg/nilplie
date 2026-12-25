"""Exact-FLINT Directed Minimal Lattice-Inclusion Valuations mu_p(L_i, L_j)
and Bruhat-Tits / Z-Form Commensurability Matrix for Integral Lie Lattices.

For two full-rank Z-lattices L_1 = Z^d * B_1 and L_2 = Z^d * B_2 inside Q^d
(row-basis convention, zero floating-point arithmetic):
- Exact change-of-basis matrix C = B_1 * B_2^{-1} in GL_d(Q) via `flint.fmpq_mat`.
- Exact p-adic elementary-divisor exponents (e_1 <= e_2 <= ... <= e_d) via
  `flint.fmpz_mat.snf()` on the cleared-denominator matrix D * C.
- Directed minimal inclusion valuation:
      mu_p(L_1, L_2) = min { k in Z : p^k L_1 <= L_2 (locally at p) } = -e_1.
  Note that mu_p is asymmetric in general, satisfies the exact triangle inequality
      mu_p(L_1, L_3) <= mu_p(L_1, L_2) + mu_p(L_2, L_3),
  and induces the homothety-invariant symmetric Bruhat-Tits distance:
      d_p(L_1, L_2) = mu_p(L_1, L_2) + mu_p(L_2, L_1) = e_d - e_1 >= 0.
- Exact Lie-lattice Z-form integrality & minimal scaling check for arbitrary
  arity-k `IntegralStructureTensor` objects under rational basis changes B.
"""

from __future__ import annotations

import itertools
import math
from collections.abc import Sequence
from fractions import Fraction
from typing import Any

import flint

from nilplie.flint_linalg import prime_factors, snf_invariants
from nilplie.tensor import IntegralStructureTensor


def _v_p(n: int, p: int) -> int:
    """Exact p-adic valuation of a nonzero integer n."""
    if n == 0:
        raise ValueError("v_p(0) is +infinity.")
    x = abs(n)
    k = 0
    while x % p == 0:
        x //= p
        k += 1
    return k


def _v_p_frac(val: Fraction, p: int) -> int:
    if val == 0:
        raise ValueError("v_p(0) is +infinity.")
    return _v_p(val.numerator, p) - _v_p(val.denominator, p)


def _to_fmpq_mat(rows: Sequence[Sequence[int | Fraction | flint.fmpq]]) -> flint.fmpq_mat:
    if not rows:
        return flint.fmpq_mat(0, 0)
    ncols = len(rows[0])
    out: list[list[flint.fmpq]] = []
    for row in rows:
        if len(row) != ncols:
            raise ValueError("Ragged lattice basis matrix.")
        f_row: list[flint.fmpq] = []
        for entry in row:
            if isinstance(entry, flint.fmpq):
                f_row.append(entry)
            elif isinstance(entry, Fraction):
                f_row.append(flint.fmpq(entry.numerator, entry.denominator))
            elif isinstance(entry, int):
                f_row.append(flint.fmpq(entry, 1))
            else:
                raise TypeError(f"Unsupported lattice entry type: {type(entry).__name__}")
        out.append(f_row)
    return flint.fmpq_mat(out)


def _fmpq_to_fraction(q: flint.fmpq) -> Fraction:
    return Fraction(int(q.p), int(q.q))


def _clear_denominators(M: flint.fmpq_mat) -> tuple[flint.fmpz_mat, int]:
    """Return `(D * M, D)` where `D > 0` is the exact LCM of entry denominators."""
    r, c = M.nrows(), M.ncols()
    lcm_d = 1
    for i in range(r):
        for j in range(c):
            q = M[i, j]
            den = int(q.q)
            if den != 1:
                lcm_d = math.lcm(lcm_d, den)
    z_rows: list[list[int]] = []
    for i in range(r):
        row_i: list[int] = []
        for j in range(c):
            q = M[i, j]
            row_i.append(int(q.p) * (lcm_d // int(q.q)))
        z_rows.append(row_i)
    return flint.fmpz_mat(z_rows), lcm_d


def _check_invertible_square(B: flint.fmpq_mat, label: str) -> None:
    if B.nrows() != B.ncols() or B.nrows() == 0:
        raise ValueError(f"{label} must be a nonempty square matrix (got {B.nrows()}x{B.ncols()}).")
    if B.det() == 0:
        raise ValueError(f"{label} is singular (det == 0); lattice must have full rank.")


def padic_elementary_exponents(
    basis_src: Sequence[Sequence[int | Fraction | flint.fmpq]],
    basis_dst: Sequence[Sequence[int | Fraction | flint.fmpq]],
    p: int,
) -> list[int]:
    """Compute the sorted p-adic elementary-divisor exponents (e_1 <= ... <= e_d)
    of the relative lattice position L_src = Z^d B_src inside L_dst = Z^d B_dst.

    Specifically, if C = B_src * B_dst^{-1} = U * diag(p^{e_1}, ..., p^{e_d}) * V
    over Z_{(p)}, then:
      - mu_p(L_src, L_dst) = -e_1
      - mu_p(L_dst, L_src) =  e_d
      - Bruhat-Tits distance d_p(L_src, L_dst) = e_d - e_1.
    """
    if p < 2:
        raise ValueError(f"Expected prime p >= 2, got {p}.")
    B1 = _to_fmpq_mat(basis_src)
    B2 = _to_fmpq_mat(basis_dst)
    _check_invertible_square(B1, "basis_src")
    _check_invertible_square(B2, "basis_dst")
    if B1.nrows() != B2.nrows():
        raise ValueError(f"Dimension mismatch: {B1.nrows()} vs {B2.nrows()}.")

    C = B1 * B2.inv()
    Z_mat, den = _clear_denominators(C)
    invs = snf_invariants(Z_mat)
    if len(invs) != B1.nrows():
        raise RuntimeError("Unexpected rank drop in invertible relative lattice matrix.")
    v_den = _v_p(den, p)
    return sorted(_v_p(inv, p) - v_den for inv in invs)


def lattice_inclusion_valuation(
    basis_src: Sequence[Sequence[int | Fraction | flint.fmpq]],
    basis_dst: Sequence[Sequence[int | Fraction | flint.fmpq]],
    p: int,
) -> dict[str, Any]:
    """Exact directed minimal lattice-inclusion valuation mu_p(L_src, L_dst) and
    elementary-divisor invariants at prime p.
    """
    exps = padic_elementary_exponents(basis_src, basis_dst, p)
    mu_fwd = -exps[0]
    mu_rev = exps[-1]
    return {
        "p": p,
        "dim": len(exps),
        "elementary_exponents": exps,
        "mu_p": mu_fwd,
        "mu_p_reverse": mu_rev,
        "bruhat_tits_distance": mu_fwd + mu_rev,
        "asymmetry": mu_fwd - mu_rev,
        "is_p_sublattice": mu_fwd <= 0,
        "is_p_homothetic": (mu_fwd + mu_rev) == 0,
        "index_valuation": sum(exps),
    }


def global_minimal_inclusion_scalar(
    basis_src: Sequence[Sequence[int | Fraction | flint.fmpq]],
    basis_dst: Sequence[Sequence[int | Fraction | flint.fmpq]],
) -> dict[str, Any]:
    """Compute the exact global rational scalar r = prod_p p^{mu_p(L_src, L_dst)} such that
    r * L_src <= L_dst is tight at every prime p, plus the minimal positive integer N
    with N * L_src <= L_dst.
    """
    B1 = _to_fmpq_mat(basis_src)
    B2 = _to_fmpq_mat(basis_dst)
    _check_invertible_square(B1, "basis_src")
    _check_invertible_square(B2, "basis_dst")
    if B1.nrows() != B2.nrows():
        raise ValueError(f"Dimension mismatch: {B1.nrows()} vs {B2.nrows()}.")

    C = B1 * B2.inv()
    Z_mat, den = _clear_denominators(C)
    # Minimal integer N >= 1 with N * C integral is the LCM of denominators of C = den
    # Exact gcd of all entries of Z_mat gives the maximal integer content dividing Z_mat
    g = 0
    for i in range(Z_mat.nrows()):
        for j in range(Z_mat.ncols()):
            v = abs(int(Z_mat[i, j]))
            if v:
                g = v if g == 0 else math.gcd(g, v)
    tight_scalar = Fraction(den, g)  # tight_scalar * C is primitive integral!
    active_primes = sorted(set(prime_factors(tight_scalar.numerator)) | set(prime_factors(tight_scalar.denominator)))
    per_prime = {p: _v_p_frac(tight_scalar, p) for p in active_primes}
    return {
        "min_positive_int_N": den,
        "tight_rational_scalar": f"{tight_scalar.numerator}/{tight_scalar.denominator}"
        if tight_scalar.denominator != 1
        else str(tight_scalar.numerator),
        "is_sublattice_global": den == 1,
        "nonzero_mu_primes": per_prime,
    }


def directed_inclusion_matrix(
    lattices: Sequence[Sequence[Sequence[int | Fraction | flint.fmpq]]],
    p: int,
    *,
    labels: Sequence[str] | None = None,
) -> dict[str, Any]:
    """Compute the full r x r directed inclusion matrix M[i][j] = mu_p(L_i, L_j),
    the symmetric Bruhat-Tits distance matrix D[i][j] = mu_p(L_i, L_j) + mu_p(L_j, L_i),
    p-neighbor edges (D[i][j] == 1), and verify all triangle inequalities.
    """
    r = len(lattices)
    names = list(labels) if labels is not None else [f"L{i}" for i in range(r)]
    if len(names) != r:
        raise ValueError(f"Expected {r} labels, got {len(names)}.")

    mats = [_to_fmpq_mat(L) for L in lattices]
    for idx, B in enumerate(mats):
        _check_invertible_square(B, f"lattice[{idx}]")
    if r > 0:
        d = mats[0].nrows()
        for idx, B in enumerate(mats):
            if B.nrows() != d:
                raise ValueError(f"Dimension mismatch at lattice[{idx}]: {B.nrows()} vs {d}.")

    invs = [B.inv() for B in mats]
    mu_mat = [[0] * r for _ in range(r)]
    for i in range(r):
        for j in range(r):
            if i == j:
                mu_mat[i][j] = 0
                continue
            C = mats[i] * invs[j]
            min_v: int | None = None
            for a in range(C.nrows()):
                for b in range(C.ncols()):
                    q = C[a, b]
                    if q != 0:
                        v = _v_p_frac(_fmpq_to_fraction(q), p)
                        if min_v is None or v < min_v:
                            min_v = v
            assert min_v is not None
            mu_mat[i][j] = -min_v

    dist_mat = [[mu_mat[i][j] + mu_mat[j][i] for j in range(r)] for i in range(r)]
    # Exact triangle inequality self-check
    triangle_ok = True
    for i in range(r):
        for j in range(r):
            for k in range(r):
                if mu_mat[i][k] > mu_mat[i][j] + mu_mat[j][k]:
                    triangle_ok = False
                    break

    p_neighbors: list[tuple[str, str]] = []
    asymmetric_pairs: list[tuple[str, str, int, int]] = []
    for i in range(r):
        for j in range(i + 1, r):
            if dist_mat[i][j] == 1:
                p_neighbors.append((names[i], names[j]))
            if mu_mat[i][j] != mu_mat[j][i]:
                asymmetric_pairs.append((names[i], names[j], mu_mat[i][j], mu_mat[j][i]))

    return {
        "p": p,
        "labels": names,
        "mu_matrix": mu_mat,
        "bruhat_tits_distance_matrix": dist_mat,
        "triangle_inequality_ok": triangle_ok,
        "p_neighbor_edges": p_neighbors,
        "asymmetric_pairs": asymmetric_pairs,
    }


def bracket_lattice_integrality(
    tensor: IntegralStructureTensor,
    basis: Sequence[Sequence[int | Fraction | flint.fmpq]],
    *,
    p: int | None = None,
) -> dict[str, Any]:
    """Given an arity-k `IntegralStructureTensor` (with standard lattice Z^d) and a new
    row-basis B (new basis vectors b_i = row i of B), compute the exact transformed structure
    constants in basis B and determine whether L = Z^d * B is a closed Z-form (or Z_{(p)}-form):
        [L, ..., L] <= L.

    For arity k, scaling L -> s * L multiplies structure constants by s^{k - 1}, so
    [p^t L, ..., p^t L] <= p^t L  iff  (k - 1) * t + min_v >= 0,
    giving the exact minimal scaling exponent `min_scale_exp = ceil(max(0, -min_v) / (k - 1))`.
    """
    d = tensor.dim
    k = tensor.arity
    B = _to_fmpq_mat(basis)
    _check_invertible_square(B, "basis")
    if B.nrows() != d:
        raise ValueError(f"Basis dim {B.nrows()} != tensor dim {d}.")
    B_inv = B.inv()

    B_frac = [[_fmpq_to_fraction(B[r, c]) for c in range(d)] for r in range(d)]
    Binv_frac = [[_fmpq_to_fraction(B_inv[r, c]) for c in range(d)] for r in range(d)]
    col_supp = [[i for i in range(d) if B_frac[i][j] != 0] for j in range(d)]

    std_out: dict[tuple[int, ...], dict[int, Fraction]] = {}
    for key, coeff in tensor.entries.items():
        inp_j = key[:-1]
        out_l = key[-1]
        c_frac = Fraction(coeff)
        supp_lists = [col_supp[j] for j in inp_j]
        for inp_i in itertools.product(*supp_lists):
            prod = c_frac
            for r_pos in range(k):
                prod *= B_frac[inp_i[r_pos]][inp_j[r_pos]]
            if prod != 0:
                bucket = std_out.setdefault(inp_i, {})
                bucket[out_l] = bucket.get(out_l, Fraction(0)) + prod

    den_lcm = 1
    min_vp: int | None = None
    nonzero_transformed = 0

    for vec_std in std_out.values():
        for m in range(d):
            val = Fraction(0)
            for l_idx, w in vec_std.items():
                bi = Binv_frac[l_idx][m]
                if bi != 0:
                    val += w * bi
            if val != 0:
                nonzero_transformed += 1
                den_lcm = math.lcm(den_lcm, val.denominator)
                if p is not None:
                    v = _v_p_frac(val, p)
                    if min_vp is None or v < min_vp:
                        min_vp = v

    if p is not None:
        deficit = 0 if (min_vp is None or min_vp >= 0) else -min_vp
        min_scale_exp = (deficit + (k - 1) - 1) // (k - 1) if deficit > 0 else 0
        return {
            "p": p,
            "arity": k,
            "nonzero_entries": nonzero_transformed,
            "is_z_form_local": deficit == 0,
            "bracket_mu_p": deficit,
            "min_scale_exp": min_scale_exp,
            "global_den_lcm": den_lcm,
        }

    bad_primes = prime_factors(den_lcm)
    min_global_scale = 1
    per_prime_exp: dict[int, int] = {}
    for pr in bad_primes:
        vp_d = _v_p(den_lcm, pr)
        exp = (vp_d + (k - 1) - 1) // (k - 1)
        per_prime_exp[pr] = exp
        min_global_scale *= pr**exp

    return {
        "p": None,
        "arity": k,
        "nonzero_entries": nonzero_transformed,
        "is_z_form_global": den_lcm == 1,
        "global_den_lcm": den_lcm,
        "min_global_scale": min_global_scale,
        "per_prime_scale_exps": per_prime_exp,
    }
