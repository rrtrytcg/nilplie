"""Exact-rational dual-cone obstruction & minimal-signed-basis certificate engine.

Inspired by Asiryan (arXiv:2612.28466v2), this module turns convex/nonnegative
membership problems over a finite set of extremal points `e_1, ..., e_n` observed
through linear generators `g_1, ..., g_m` (rows of `A` in `Q^{m x n}`) into compact,
exact-rational (zero-float) dual certificates:

  - Primal polytope: `P = conv{e_1, ..., e_n}` in `W*`, where `W = span(rows(A))`.
  - Outer dual cone: `K = {l in W* : l(1) = 1, l(g_i) >= 0 for all i}`.
  - Minimal signed basis: picks a column basis `B` of size `r = rank_Q(A)` and builds
    `w = q_B * A_B^{-1}` so `w * A = q`.
  - Dual refutation witness (`DualConeRefutation`): a rational linear combination
    `alpha in Q^m` such that `F = alpha^T A >= 0` entrywise while `alpha^T q < 0`.
    Clearing denominators gives an integer vector `F >= 0` and `alpha^T (den * q) < 0`,
    which compiles directly to a standalone, zero-dependency, pure-kernel Lean 4.36.0
    theorem (`zero sorry`, `zero native_decide`, strict 3-axiom allowlist).
  - Exact rational simplex / Farkas solver (Bland's rule over `fractions.Fraction`):
    decides `l in P` unconditionally with zero floating point, returning either an
    exact nonnegative weight vector `lambda in Q_{>=0}^n` (`DualConeMembership`) or a
    fresh separating hyperplane (`DualConeRefutation`).
  - Built-in `s4_holden_system()` providing the S_4 incidence functions `P_{I,J}`,
    Holden's 14-term signed basis, the 48 branch functionals `f_{pi, eps}`, and
    Asiryan's Section 5 rational counterexample matrix.
"""

from __future__ import annotations

import itertools
import math
from collections.abc import Sequence
from dataclasses import dataclass
from fractions import Fraction
from typing import Any

import flint

# ---------------------------------------------------------------------------
# Exact rational helpers
# ---------------------------------------------------------------------------


def _to_frac(x: int | Fraction) -> Fraction:
    if isinstance(x, Fraction):
        return x
    if isinstance(x, bool):
        raise TypeError("bool is not a valid exact scalar")
    return Fraction(int(x))


def _lcm(a: int, b: int) -> int:
    return math.lcm(a, b) if (a and b) else abs(a or b) or 1


def _clear_denoms_vec(vec: Sequence[Fraction]) -> tuple[list[int], int]:
    """Return `(int_vec, common_den)` with `common_den > 0` and `int_vec[i]/common_den == vec[i]`."""
    den = 1
    for v in vec:
        den = _lcm(den, v.denominator)
    ints = [v.numerator * (den // v.denominator) for v in vec]
    return ints, den


def _reduce_int_vec(vec: Sequence[int]) -> list[int]:
    g = 0
    for v in vec:
        g = math.gcd(g, abs(v))
    if g <= 1:
        return [int(v) for v in vec]
    return [int(v) // g for v in vec]


def _frac_to_fmpq(v: Fraction) -> flint.fmpq:
    return flint.fmpq(v.numerator, v.denominator)


def _fmpq_to_frac(v: flint.fmpq) -> Fraction:
    return Fraction(int(v.p), int(v.q))


# ---------------------------------------------------------------------------
# Core data structures
# ---------------------------------------------------------------------------


@dataclass(frozen=True)
class SignedBasis:
    """Minimal signed basis for `W = span(rows(A))` of dimension `r`."""

    rank: int
    row_pivots: tuple[int, ...]
    col_pivots: tuple[int, ...]
    inv_block: tuple[tuple[Fraction, ...], ...]  # (A[row_pivots, col_pivots])^{-1}

    def signed_weights(self, q: Sequence[Fraction]) -> tuple[Fraction, ...]:
        """Compute `w` supported on `col_pivots` such that `w[col_pivots] = q[row_pivots] * inv_block`."""
        r = self.rank
        q_sub = [_to_frac(q[i]) for i in self.row_pivots]
        return tuple(
            sum((q_sub[a] * self.inv_block[a][b] for a in range(r)), Fraction(0)) for b in range(r)
        )


@dataclass(frozen=True)
class DualConeRefutation:
    """Exact-rational certificate proving no nonnegative `lambda` satisfies `A @ lambda == q`."""

    alpha: tuple[Fraction, ...]  # length m: combination of generator rows
    evals: tuple[Fraction, ...]  # length n: F = alpha^T A, guaranteed >= 0 entrywise
    dot_q: Fraction  # alpha^T q < 0
    label: str = ""
    # Sparse cleared-integer payload for Lean 4 / independent audit
    alpha_int: tuple[int, ...] = ()
    alpha_den: int = 1
    q_int: tuple[int, ...] = ()
    q_den: int = 1
    evals_int: tuple[int, ...] = ()

    def verify_exact(self, A: Sequence[Sequence[Fraction]], q: Sequence[Fraction]) -> bool:
        """Independently verify `alpha^T A >= 0` entrywise and `alpha^T q < 0`."""
        m = len(A)
        n = len(A[0]) if m > 0 else 0
        if len(self.alpha) != m or len(self.evals) != n or len(q) != n and len(q) != m:
            return False
        if len(q) != m:
            return False
        for j in range(n):
            col_dot = sum((self.alpha[i] * _to_frac(A[i][j]) for i in range(m)), Fraction(0))
            if col_dot != self.evals[j] or col_dot < 0:
                return False
        dq = sum((self.alpha[i] * _to_frac(q[i]) for i in range(m)), Fraction(0))
        return dq == self.dot_q and dq < 0


@dataclass(frozen=True)
class DualConeMembership:
    """Exact-rational certificate proving `lambda >= 0`, `sum(lambda) = 1`, `A @ lambda == q`."""

    weights: tuple[Fraction, ...]  # length n, >= 0, sum == 1
    weights_int: tuple[int, ...]
    weights_den: int

    def verify_exact(self, A: Sequence[Sequence[Fraction]], q: Sequence[Fraction]) -> bool:
        """Independently verify nonnegativity, normalization, and exact generator match."""
        m = len(A)
        n = len(A[0]) if m > 0 else 0
        if len(self.weights) != n or len(q) != m:
            return False
        if any(w < 0 for w in self.weights):
            return False
        if sum(self.weights, Fraction(0)) != 1:
            return False
        for i in range(m):
            lhs = sum((_to_frac(A[i][j]) * self.weights[j] for j in range(n)), Fraction(0))
            if lhs != _to_frac(q[i]):
                return False
        return True


def _build_refutation(
    A: Sequence[Sequence[Fraction]],
    q: Sequence[Fraction],
    alpha: Sequence[Fraction],
    label: str = "",
) -> DualConeRefutation:
    m = len(A)
    n = len(A[0]) if m > 0 else 0
    alpha_f = tuple(_to_frac(x) for x in alpha)
    q_f = tuple(_to_frac(x) for x in q)
    evals = tuple(
        sum((alpha_f[i] * _to_frac(A[i][j]) for i in range(m)), Fraction(0)) for j in range(n)
    )
    dot_q = sum((alpha_f[i] * q_f[i] for i in range(m)), Fraction(0))
    if any(e < 0 for e in evals):
        raise ValueError("alpha^T A has a negative entry; not a valid dual refutation.")
    if dot_q >= 0:
        raise ValueError(f"alpha^T q = {dot_q} >= 0; not a valid dual refutation.")

    a_int_raw, a_den = _clear_denoms_vec(alpha_f)
    # Reduce alpha_int by its gcd (preserves sign and validity)
    a_int = _reduce_int_vec(a_int_raw)
    g_a = math.gcd(*[abs(x) for x in a_int_raw]) if any(a_int_raw) else 1
    a_den_red = a_den // math.gcd(a_den, g_a)
    q_int, q_den = _clear_denoms_vec(q_f)
    # Check integer matrix assumption for evals_int
    evals_int_f = tuple(
        sum((a_int[i] * _to_frac(A[i][j]) for i in range(m)), Fraction(0)) for j in range(n)
    )
    if all(e.denominator == 1 for e in evals_int_f):
        e_int = tuple(e.numerator for e in evals_int_f)
    else:
        e_scaled, e_den = _clear_denoms_vec(evals_int_f)
        a_int = [x * e_den for x in a_int]
        a_den_red *= e_den
        e_int = tuple(e_scaled)

    return DualConeRefutation(
        alpha=alpha_f,
        evals=evals,
        dot_q=dot_q,
        label=label,
        alpha_int=tuple(a_int),
        alpha_den=a_den_red,
        q_int=tuple(q_int),
        q_den=q_den,
        evals_int=e_int,
    )


# ---------------------------------------------------------------------------
# Minimal signed basis & exact rational linear algebra (python-flint fmpq_mat)
# ---------------------------------------------------------------------------


def compute_signed_basis(A: Sequence[Sequence[int | Fraction]]) -> SignedBasis:
    """Compute a minimal signed basis (row pivots, column pivots, inverse block) using FLINT."""
    m = len(A)
    n = len(A[0]) if m > 0 else 0
    if m == 0 or n == 0:
        return SignedBasis(rank=0, row_pivots=(), col_pivots=(), inv_block=())

    M = flint.fmpq_mat([[_frac_to_fmpq(_to_frac(x)) for x in row] for row in A])
    R_rref, r = M.rref()
    col_pivots: list[int] = []
    for i in range(r):
        for j in range(n):
            if R_rref[i, j] != 0:
                col_pivots.append(j)
                break

    # Find row pivots via rref of transpose
    MT = M.transpose()
    RT_rref, rt = MT.rref()
    if rt != r:
        raise RuntimeError("Rank mismatch between A and A^T in FLINT rref.")
    row_pivots: list[int] = []
    for i in range(r):
        for j in range(m):
            if RT_rref[i, j] != 0:
                row_pivots.append(j)
                break

    sub = flint.fmpq_mat([[M[i, j] for j in col_pivots] for i in row_pivots])
    sub_inv = sub.inv()
    inv_block = tuple(tuple(_fmpq_to_frac(sub_inv[i, j]) for j in range(r)) for i in range(r))
    return SignedBasis(
        rank=r,
        row_pivots=tuple(row_pivots),
        col_pivots=tuple(col_pivots),
        inv_block=inv_block,
    )


def express_in_generators(
    A: Sequence[Sequence[int | Fraction]],
    f: Sequence[int | Fraction],
    basis: SignedBasis | None = None,
) -> tuple[Fraction, ...] | None:
    """Return `alpha in Q^m` with `alpha^T A == f`, or `None` if `f` is not in the row space of `A`."""
    m = len(A)
    n = len(A[0]) if m > 0 else 0
    if basis is None:
        basis = compute_signed_basis(A)
    f_frac = [_to_frac(x) for x in f]
    alpha = [Fraction(0)] * m
    # f_col_pivots = alpha_row_pivots^T * A_sub  =>  alpha_row_pivots^T = f_col_pivots * sub_inv
    r = basis.rank
    f_sub = [f_frac[j] for j in basis.col_pivots]
    for a in range(r):
        val = sum((f_sub[b] * basis.inv_block[b][a] for b in range(r)), Fraction(0))
        alpha[basis.row_pivots[a]] = val
    for j in range(n):
        dot = sum((alpha[i] * _to_frac(A[i][j]) for i in range(m)), Fraction(0))
        if dot != f_frac[j]:
            return None
    return tuple(alpha)


def check_dual_branches(
    A: Sequence[Sequence[int | Fraction]],
    q: Sequence[int | Fraction],
    branches: Sequence[tuple[str, Sequence[Fraction]]],
) -> DualConeRefutation | None:
    """Test a list of `(label, alpha)` branch functionals against `q`.

    Returns the first `DualConeRefutation` with `alpha^T q < 0` (and `alpha^T A >= 0`),
    or `None` if all branches are nonnegative on `q`.
    """
    A_f = [[_to_frac(x) for x in row] for row in A]
    q_f = [_to_frac(x) for x in q]
    for label, alpha in branches:
        dq = sum((_to_frac(alpha[i]) * q_f[i] for i in range(len(q_f))), Fraction(0))
        if dq < 0:
            return _build_refutation(A_f, q_f, alpha, label=label)
    return None


# ---------------------------------------------------------------------------
# Exact rational Phase-I Simplex / Farkas solver (zero floats, Bland's rule)
# ---------------------------------------------------------------------------


def solve_dual_cone_exact(
    A: Sequence[Sequence[int | Fraction]],
    q: Sequence[int | Fraction],
    *,
    basis: SignedBasis | None = None,
    max_pivots: int = 5000,
) -> DualConeMembership | DualConeRefutation:
    """Decide whether `exists lambda >= 0` with `A @ lambda == q` (with `1^T lambda = 1`).

    Uses exact-rational Phase-I simplex with Bland's anti-cycling rule (zero floats).
    Returns:
      - `DualConeMembership` with exact rational `weights` if feasible;
      - `DualConeRefutation` with exact Farkas certificate `alpha^T A >= 0`, `alpha^T q < 0`
        if infeasible.
    """
    m = len(A)
    n = len(A[0]) if m > 0 else 0
    A_f = [[_to_frac(x) for x in row] for row in A]
    q_f = [_to_frac(x) for x in q]

    if basis is None:
        basis = compute_signed_basis(A_f)

    # First verify consistency of q with the row space of A (must lie in W^*).
    # For any non-pivot row i, express row i in pivot rows and check q[i].
    r = basis.rank
    piv_rows = basis.row_pivots
    for i in range(m):
        if i in piv_rows:
            continue
        coeffs = express_in_generators([A_f[p] for p in piv_rows], A_f[i])
        assert coeffs is not None
        expected_q = sum((coeffs[a] * q_f[piv_rows[a]] for a in range(r)), Fraction(0))
        if expected_q != q_f[i]:
            alpha = [Fraction(0)] * m
            alpha[i] = Fraction(1)
            for a in range(r):
                alpha[piv_rows[a]] = -coeffs[a]
            if expected_q < q_f[i]:
                alpha = [-x for x in alpha]
            return _build_refutation(A_f, q_f, alpha, label="inconsistent_linear_relation")

    # Reduce to the r independent pivot rows M x = rhs, x >= 0.
    # Also ensure normalization row (sum x_j = 1) is implied by the reduced system.
    M_red = [list(A_f[i]) for i in piv_rows]
    rhs = [q_f[i] for i in piv_rows]

    # Flip rows with negative rhs so artificial variables start feasible.
    row_signs = [1] * r
    for i in range(r):
        if rhs[i] < 0:
            row_signs[i] = -1
            rhs[i] = -rhs[i]
            M_red[i] = [-x for x in M_red[i]]

    # Build Phase-I simplex tableau with original vars 0..n-1 and artificial vars n..n+r-1.
    # Minimize sum_{i=0}^{r-1} a_i  <=>  maximize -sum a_i.
    # Maintain inverse basis transform T (r x r) applied to the flipped M_red so that
    # when Phase I ends with optimal value > 0, the dual multipliers y = c_B^T B^{-1} give
    # the exact Farkas ray directly!
    num_vars = n + r
    tab: list[list[Fraction]] = []
    T_mat: list[list[Fraction]] = []
    for i in range(r):
        row = M_red[i] + [Fraction(1 if k == i else 0) for k in range(r)] + [rhs[i]]
        tab.append(row)
        T_mat.append([Fraction(1 if k == i else 0) for k in range(r)])

    var_basis = [n + i for i in range(r)]

    # Objective row: minimize sum a_i. Since a_i are initially basic, reduce obj row:
    # obj = sum a_i - sum_i (row_i)  =>  obj[j] = -sum_i M_red[i][j] for j < n, 0 for art, rhs = -sum rhs_i
    # We keep row `obj_val = sum a_i`, reduced cost `rc[j] = c_j - c_B^T B^{-1} A_j`.
    # In minimization, we enter the smallest index j with rc[j] < 0 (Bland's rule).
    rc = [Fraction(0)] * (num_vars + 1)
    y_vec = [Fraction(1)] * r  # c_B^T B^{-1} (initially c_B = 1, B = I)
    for j in range(n):
        rc[j] = -sum((M_red[i][j] for i in range(r)), Fraction(0))
    rc[num_vars] = -sum(rhs, Fraction(0))

    def _pivot(piv_r: int, piv_c: int) -> None:
        piv_val = tab[piv_r][piv_c]
        inv_p = Fraction(1) / piv_val
        tab[piv_r] = [v * inv_p for v in tab[piv_r]]
        T_mat[piv_r] = [v * inv_p for v in T_mat[piv_r]]
        for i in range(r):
            if i == piv_r:
                continue
            fac = tab[i][piv_c]
            if fac:
                tab[i] = [tab[i][j] - fac * tab[piv_r][j] for j in range(num_vars + 1)]
                T_mat[i] = [T_mat[i][k] - fac * T_mat[piv_r][k] for k in range(r)]
        fac_rc = rc[piv_c]
        if fac_rc:
            for j in range(num_vars + 1):
                rc[j] -= fac_rc * tab[piv_r][j]
            for k in range(r):
                y_vec[k] += fac_rc * T_mat[piv_r][k]
        var_basis[piv_r] = piv_c

    pivots = 0
    while True:
        # Bland's rule: smallest j < n with rc[j] < 0 (we don't re-enter artificials)
        enter = -1
        for j in range(n):
            if rc[j] < 0:
                enter = j
                break
        if enter == -1:
            break
        # Leaving variable: min ratio tab[i][-1] / tab[i][enter] for tab[i][enter] > 0; tie-break by smallest var_basis[i]
        leave = -1
        best_ratio: Fraction | None = None
        for i in range(r):
            col_v = tab[i][enter]
            if col_v > 0:
                ratio = tab[i][num_vars] / col_v
                if (
                    best_ratio is None
                    or ratio < best_ratio
                    or (ratio == best_ratio and var_basis[i] < var_basis[leave])
                ):
                    best_ratio = ratio
                    leave = i
        if leave == -1:
            raise RuntimeError("Unexpected unbounded Phase-I simplex tableau.")
        _pivot(leave, enter)
        pivots += 1
        if pivots > max_pivots:
            raise RuntimeError(f"Phase-I simplex exceeded max_pivots={max_pivots}.")

    # Optimal Phase-I objective is -rc[num_vars] = sum a_i >= 0.
    opt_val = -rc[num_vars]
    if opt_val > 0:
        # Exact Farkas ray: y_vec satisfies y_vec^T M_red >= 0 and y_vec^T rhs > 0?
        # Check sign: rc[j] = 0 - y_vec^T M_red[:, j] >= 0  =>  (-y_vec)^T M_red >= 0!
        # And rc[num_vars] = -y_vec^T rhs < 0  =>  (-y_vec)^T rhs < 0!
        alpha = [Fraction(0)] * m
        for i in range(r):
            alpha[piv_rows[i]] = (-y_vec[i]) * row_signs[i]
        return _build_refutation(A_f, q_f, alpha, label="farkas_simplex")

    # Feasible! Extract primal weights x >= 0.
    weights = [Fraction(0)] * n
    for i in range(r):
        if var_basis[i] < n:
            weights[var_basis[i]] = tab[i][num_vars]
    # Check normalization sum(weights) == 1
    w_sum = sum(weights, Fraction(0))
    if w_sum != 1:
        raise ValueError(f"Feasible solution exists with sum(lambda)={w_sum} != 1; include 1-row in A.")
    w_int, w_den = _clear_denoms_vec(weights)
    return DualConeMembership(weights=tuple(weights), weights_int=tuple(w_int), weights_den=w_den)


# ---------------------------------------------------------------------------
# Asiryan (arXiv:2612.28466v2) S_4 Holden 14-term dual-cone preset
# ---------------------------------------------------------------------------


@dataclass(frozen=True)
class S4HoldenSystem:
    """Exact S_4 incidence cone system and Holden's 48 branch functionals (arXiv:2612.28466v2)."""

    perms: tuple[tuple[int, int, int, int], ...]
    pairs: tuple[tuple[tuple[int, ...], tuple[int, ...]], ...]
    A: tuple[tuple[int, ...], ...]  # (len(pairs) x 24) binary incidence matrix
    basis: SignedBasis
    branches: tuple[tuple[str, tuple[Fraction, ...]], ...]  # 48 (label, alpha) pairs
    branch_evals: tuple[tuple[str, tuple[int, ...]], ...]  # 48 (label, 2*f_{pi,eps} on S_4)

    def check_functional(self, q: Sequence[int | Fraction]) -> DualConeRefutation | None:
        """Check all 48 Holden branches `h_{pi, eps} = -(1/2) l(f_{pi, eps})`; return first positive obstruction."""
        return check_dual_branches(self.A, q, self.branches)

    def solve(self, q: Sequence[int | Fraction]) -> DualConeMembership | DualConeRefutation:
        """Check Holden branches first (O(1) fast path), then run exact simplex if needed."""
        ref = self.check_functional(q)
        if ref is not None:
            return ref
        return solve_dual_cone_exact(self.A, q, basis=self.basis)


def _s4_incidence(sigma: tuple[int, ...], I: tuple[int, ...], J: tuple[int, ...]) -> int:
    return int(tuple(sorted(sigma[i - 1] for i in I)) == J)


def _s4_chi(sigma: tuple[int, ...]) -> int:
    return (
        _s4_incidence(sigma, (1, 2), (1, 3))
        + _s4_incidence(sigma, (1, 2), (2, 4))
        - _s4_incidence(sigma, (1, 3), (1, 2))
        - _s4_incidence(sigma, (1, 3), (3, 4))
    )


def _s4_twice_f(sigma: tuple[int, ...], center: tuple[int, ...], sign: int) -> int:
    rel = tuple(center.index(j) + 1 for j in sigma)
    fix = sum(1 for i, j in zip((1, 2, 3, 4), rel, strict=True) if i == j)
    return fix + sign * _s4_chi(rel)


def s4_holden_system() -> S4HoldenSystem:
    """Build the exact S_4 incidence matrix, minimal signed basis, and all 48 Holden branches."""
    labels = (1, 2, 3, 4)
    perms = tuple(itertools.permutations(labels))
    subsets = [tuple(itertools.combinations(labels, k)) for k in range(5)]
    pairs = tuple(pair for group in subsets for pair in itertools.product(group, repeat=2))
    A = tuple(tuple(_s4_incidence(sigma, I, J) for sigma in perms) for I, J in pairs)
    basis = compute_signed_basis(A)

    branches: list[tuple[str, tuple[Fraction, ...]]] = []
    branch_evals: list[tuple[str, tuple[int, ...]]] = []
    for pi in perms:
        pi_str = "".join(str(x) for x in pi)
        for eps in (1, -1):
            label = f"h_{pi_str}_{'pos' if eps == 1 else 'neg'}"
            vals = tuple(_s4_twice_f(sigma, pi, eps) for sigma in perms)
            # f_{pi, eps} = (1/2) * vals
            alpha = express_in_generators(A, [Fraction(v, 2) for v in vals], basis=basis)
            assert alpha is not None, f"Holden branch {label} not in span(P_{{I,J}})"
            branches.append((label, alpha))
            branch_evals.append((label, vals))

    return S4HoldenSystem(
        perms=perms,
        pairs=pairs,
        A=A,
        basis=basis,
        branches=tuple(branches),
        branch_evals=tuple(branch_evals),
    )


def q_minors_from_int_matrix(
    U_int: Sequence[Sequence[int]],
    scale_sq: int,
    pairs: Sequence[tuple[tuple[int, ...], tuple[int, ...]]],
) -> list[Fraction]:
    """Exact rational squared minors `Q_U(I, J) = (det U[I, J])^2 / scale_sq^|I|` for real `U = U_int / sqrt(scale_sq)`."""
    res: list[Fraction] = []
    for I, J in pairs:
        k = len(I)
        if k == 0:
            res.append(Fraction(1))
            continue
        sub = flint.fmpz_mat([[int(U_int[i - 1][j - 1]) for j in J] for i in I])
        det_val = int(sub.det())
        res.append(Fraction(det_val * det_val, scale_sq**k))
    return res


def asiryan_counterexample_U() -> tuple[list[list[int]], int]:
    """Return `(U_int, 25)` for Asiryan's Section 5 orthogonal matrix `U = U_int / 5`."""
    U_int = [
        [1, -2, -2, -4],
        [2, 1, -4, 2],
        [2, 4, 1, -2],
        [4, -2, 2, 1],
    ]
    return U_int, 25


def drury_u_functional(sys: S4HoldenSystem | None = None) -> list[Fraction]:
    """Return the exact coordinate vector `q` of Drury's external functional `u` on `S_4`."""
    if sys is None:
        sys = s4_holden_system()
    terms = [
        ((3, 2, 1, 4), Fraction(1, 3)),
        ((4, 1, 3, 2), Fraction(1, 3)),
        ((3, 4, 2, 1), Fraction(1, 3)),
        ((2, 3, 4, 1), Fraction(1, 3)),
        ((3, 2, 4, 1), Fraction(-1, 3)),
    ]
    p_idx = {p: idx for idx, p in enumerate(sys.perms)}
    return [
        sum((w * sys.A[i][p_idx[p]] for p, w in terms), Fraction(0)) for i in range(len(sys.pairs))
    ]


# ---------------------------------------------------------------------------
# Zero-dependency pure-kernel Lean 4.36.0 certificate emitters
# ---------------------------------------------------------------------------


def _lean_int(x: int) -> str:
    return f"({x} : Int)" if x < 0 else str(x)


def _lean_list(xs: Sequence[int]) -> str:
    return "[" + ", ".join(_lean_int(x) for x in xs) + "]"


def emit_dual_cone_refutation_lean(
    A: Sequence[Sequence[int]],
    cert: DualConeRefutation,
    *,
    module_name: str = "DualConeRefuteCert",
) -> str:
    """Emit a standalone, zero-dependency, pure-kernel Lean 4.36.0 refutation certificate.

    Proves inside the Lean 4 kernel (zero Mathlib, zero `sorry`, zero `native_decide`,
    strict 3-axiom allowlist `propext`, `Classical.choice`, `Quot.sound`) that NO
    nonnegative integer vector `w : Fin n -> Int` (and hence, clearing denominators,
    NO nonnegative rational probability vector) can satisfy `A * w = q_den_scaled * q`.

    Only the nonzero rows of `cert.alpha_int` are emitted, so `S_4` Holden witnesses
    stay tiny (~2 KB, <1 s compile + `leanchecker --fresh`).
    """
    m = len(A)
    n = len(A[0]) if m > 0 else 0
    if len(cert.alpha_int) != m or len(cert.q_int) != m or len(cert.evals_int) != n:
        raise ValueError("Refutation certificate cleared-integer dimensions do not match A.")

    active_rows = [i for i in range(m) if cert.alpha_int[i] != 0]
    if not active_rows:
        raise ValueError("Refutation alpha_int is identically zero.")

    # Compute exact rhs = sum_{i in active} alpha_int[i] * q_int[i] < 0
    rhs_val = sum(cert.alpha_int[i] * cert.q_int[i] for i in active_rows)
    if rhs_val >= 0:
        raise ValueError(f"Cleared integer dot product is {rhs_val} >= 0.")

    # Verify entrywise: sum_{i in active} alpha_int[i] * A[i][j] == evals_int[j] >= 0
    for j in range(n):
        col_val = sum(cert.alpha_int[i] * int(A[i][j]) for i in active_rows)
        if col_val != cert.evals_int[j] or col_val < 0:
            raise ValueError(f"Invalid dual evaluation at column {j}: {col_val}")

    alpha_active = [cert.alpha_int[i] for i in active_rows]
    q_active = [cert.q_int[i] for i in active_rows]
    rows_lean = ",\n  ".join(_lean_list([int(A[i][j]) for j in range(n)]) for i in active_rows)

    return f"""/-!
# {module_name} — Standalone Pure-Kernel Dual-Cone Refutation Certificate

Zero Mathlib, pure kernel reduction only, strict 3-axiom allowlist.
Dual witness label: `{cert.label or "farkas"}`
Exact rational witness: `alpha^T q = {cert.dot_q}`
Active generator rows: {len(active_rows)} of {m} (columns: {n})
-/

namespace {module_name}

def numRows : Nat := {len(active_rows)}
def numCols : Nat := {n}

def alpha : List Int := {_lean_list(alpha_active)}
def qNum  : List Int := {_lean_list(q_active)}
def evals : List Int := {_lean_list(cert.evals_int)}
def activeRows : List (List Int) := [
  {rows_lean}
]

def dotInt : List Int → List Int → Int
  | [], _ => 0
  | _, [] => 0
  | a :: as, b :: bs => a * b + dotInt as bs

def colCombine : List Int → List (List Int) → List Int
  | [], _ => List.replicate numCols 0
  | _, [] => List.replicate numCols 0
  | a :: as, r :: rs => List.zipWith (fun x y => a * x + y) r (colCombine as rs)

def allNonneg : List Int → Bool
  | [] => true
  | x :: xs => decide (0 ≤ x) && allNonneg xs

theorem evals_match : colCombine alpha activeRows = evals := by
  decide +kernel

theorem evals_nonneg : allNonneg evals = true := by
  decide +kernel

theorem dot_q_neg : dotInt alpha qNum < 0 := by
  decide +kernel

/-- If `w` is nonnegative and `dotInt row w = c` for every active row, then
    `dotInt (colCombine alpha activeRows) w = dotInt alpha qNum`. -/
theorem dot_zipWith_add (a : Int) :
    ∀ (r acc w : List Int), r.length = acc.length →
      dotInt (List.zipWith (fun x y => a * x + y) r acc) w = a * dotInt r w + dotInt acc w
  | [], [], _, _ => by simp [dotInt]
  | x :: xs, y :: ys, [], _ => by simp [dotInt]
  | x :: xs, y :: ys, z :: zs, h => by
    simp only [List.length_cons, Nat.succ.injEq] at h
    simp only [List.zipWith_cons_cons, dotInt]
    have ih := dot_zipWith_add a xs ys zs h
    rw [ih]
    grind

theorem dotInt_replicate_zero : ∀ (k : Nat) (w : List Int), dotInt (List.replicate k 0) w = 0
  | 0, _ => by simp [dotInt]
  | _ + 1, [] => by simp [List.replicate, dotInt]
  | k + 1, _ :: ws => by
    simp only [List.replicate_succ, dotInt, Int.zero_mul, Int.zero_add]
    exact dotInt_replicate_zero k ws

theorem colCombine_length :
    ∀ (as : List Int) (rs : List (List Int)),
      (∀ r ∈ rs, r.length = numCols) → (colCombine as rs).length = numCols
  | [], _, _ => by simp [colCombine]
  | _ :: _, [], _ => by simp [colCombine]
  | a :: as, r :: rs, h => by
    have hr := h r (by simp)
    have ih := colCombine_length as rs (fun r' hr' => h r' (by simp [hr']))
    simp [colCombine, hr, ih]

theorem dot_colCombine_eq :
    ∀ (as : List Int) (rs : List (List Int)) (qs : List Int) (w : List Int),
      as.length = rs.length → rs.length = qs.length →
      (∀ r ∈ rs, r.length = numCols) →
      (∀ p ∈ List.zip rs qs, dotInt p.1 w = p.2) →
      dotInt (colCombine as rs) w = dotInt as qs
  | [], [], [], w, _, _, _, _ => by
    simp only [colCombine, dotInt]
    exact dotInt_replicate_zero numCols w
  | a :: as, r :: rs, q :: qs, w, h1, h2, hlen, hmatch => by
    simp only [List.length_cons, Nat.succ.injEq] at h1 h2
    have hr := hlen r (by simp)
    have hcl := colCombine_length as rs (fun r' hr' => hlen r' (by simp [hr']))
    simp only [colCombine, dotInt]
    rw [dot_zipWith_add a r (colCombine as rs) w (hr.trans hcl.symm)]
    have h0 : dotInt r w = q := hmatch (r, q) (by simp)
    have ih := dot_colCombine_eq as rs qs w h1 h2
      (fun r' hr' => hlen r' (by simp [hr']))
      (fun p hp => hmatch p (by simp [hp]))
    rw [h0, ih]

theorem dot_nonneg_of_allNonneg :
    ∀ (es ws : List Int), allNonneg es = true → allNonneg ws = true → 0 ≤ dotInt es ws
  | [], _, _, _ => by simp [dotInt]
  | _ :: _, [], _, _ => by simp [dotInt]
  | e :: es, w :: ws, he, hw => by
    simp only [allNonneg, Bool.and_eq_true, decide_eq_true_eq] at he hw
    simp only [dotInt]
    have ih := dot_nonneg_of_allNonneg es ws he.2 hw.2
    have hmul : 0 ≤ e * w := Int.mul_nonneg he.1 hw.1
    exact Int.add_nonneg hmul ih

/-- Main impossibility theorem: no nonnegative integer weight vector `w` (and hence,
    after clearing denominators, no nonnegative rational probability vector) can match
    the exported coordinates on the active generator rows. -/
theorem no_nonneg_representation (w : List Int) (hw : allNonneg w = true)
    (hmatch : ∀ p ∈ List.zip activeRows qNum, dotInt p.1 w = p.2) : False := by
  have hlen : ∀ r ∈ activeRows, r.length = numCols := by decide +kernel
  have heq := dot_colCombine_eq alpha activeRows qNum w rfl rfl hlen hmatch
  rw [evals_match] at heq
  have hnn : 0 ≤ dotInt evals w := dot_nonneg_of_allNonneg evals w evals_nonneg hw
  rw [heq] at hnn
  have hneg : dotInt alpha qNum < 0 := dot_q_neg
  omega

end {module_name}
"""


def emit_dual_cone_membership_lean(
    A: Sequence[Sequence[int]],
    q: Sequence[int | Fraction],
    cert: DualConeMembership,
    *,
    module_name: str = "DualConeMemberCert",
) -> str:
    """Emit a standalone pure-kernel Lean 4.36.0 membership certificate proving
    `weights_int >= 0`, `sum weights_int = weights_den > 0`, and
    `A * weights_int = weights_den * q`.
    """
    m = len(A)
    n = len(A[0]) if m > 0 else 0
    q_f = [_to_frac(x) for x in q]
    q_int, q_den = _clear_denoms_vec(q_f)
    if not cert.verify_exact([[Fraction(x) for x in row] for row in A], q_f):
        raise ValueError("Membership certificate failed exact verification.")

    # Scale so weights_den * q is integral: multiply both sides by q_den
    rhs_scaled = [cert.weights_den * qi for qi in q_int]
    w_scaled = [wi * q_den for wi in cert.weights_int]
    den_scaled = cert.weights_den * q_den
    rows_lean = ",\n  ".join(_lean_list([int(A[i][j]) for j in range(n)]) for i in range(m))

    return f"""/-!
# {module_name} — Standalone Pure-Kernel Dual-Cone Membership Certificate

Zero Mathlib, pure kernel reduction only, strict 3-axiom allowlist.
Rows: {m}, Columns: {n}, Common denominator: {den_scaled}
-/

namespace {module_name}

def weights : List Int := {_lean_list(w_scaled)}
def denom : Int := {den_scaled}
def rhs : List Int := {_lean_list(rhs_scaled)}
def rows : List (List Int) := [
  {rows_lean}
]

def dotInt : List Int → List Int → Int
  | [], _ => 0
  | _, [] => 0
  | a :: as, b :: bs => a * b + dotInt as bs

def allNonneg : List Int → Bool
  | [] => true
  | x :: xs => decide (0 ≤ x) && allNonneg xs

theorem denom_pos : 0 < denom := by decide +kernel
theorem weights_nonneg : allNonneg weights = true := by decide +kernel
theorem weights_sum_eq_denom : weights.sum = denom := by decide +kernel
theorem rows_match : rows.map (fun r => dotInt r weights) = rhs := by decide +kernel

end {module_name}
"""


def dual_cone_certificate_summary(obj: DualConeRefutation | DualConeMembership) -> dict[str, Any]:
    """Return a JSON-serializable summary dict for logging or Meshugah bundles."""
    if isinstance(obj, DualConeRefutation):
        return {
            "status": "REFUTED",
            "label": obj.label,
            "dot_q": str(obj.dot_q),
            "active_rows": sum(1 for x in obj.alpha if x != 0),
            "support_evals": sum(1 for x in obj.evals if x > 0),
            "alpha_den": obj.alpha_den,
            "q_den": obj.q_den,
        }
    return {
        "status": "CERTIFIED_IN_P",
        "support_weights": sum(1 for x in obj.weights if x > 0),
        "weights_den": obj.weights_den,
    }
