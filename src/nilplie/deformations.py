"""General adjoint Chevalley-Eilenberg cohomology H^k_CE(g, g) (k = 1, 2, 3) and exact
Gerstenhaber / Nijenhuis-Richardson quadratic obstructions [c, c] in H^3_CE(g, g) over Z and F_p.

Works for arbitrary finite-dimensional Lie algebras (2-step, 3-step, filiform, solvable, etc.)
using exact FLINT linear algebra and the Markowitz +/-1 SNF pre-reducer (zero floats).
"""

from __future__ import annotations

import itertools
from collections import defaultdict
from collections.abc import Sequence

import flint

from nilplie.flint_linalg import (
    nullspace_mod_p,
    nullspace_z,
    rank_mod_p,
    rank_z,
    snf_invariants_sparse,
    sparse_system_rank,
    sparse_to_fmpz_mat,
    sparse_to_nmod_mat,
    torsion_primes_from_snf,
)
from nilplie.tensor import IntegralStructureTensor


def _cochain_basis(d: int, k: int) -> tuple[list[tuple[int, ...]], dict[tuple[int, ...], int]]:
    combos = list(itertools.combinations(range(d), k))
    return combos, {t: idx for idx, t in enumerate(combos)}


def _signed_combo(indices: Sequence[int]) -> tuple[tuple[int, ...], int] | None:
    """Sort `indices` into a strictly increasing tuple with permutation sign (+1/-1),
    or return `None` if any index repeats.
    """
    arr = list(indices)
    if len(set(arr)) < len(arr):
        return None
    inv = 0
    for i in range(len(arr)):
        for j in range(i + 1, len(arr)):
            if arr[i] > arr[j]:
                arr[i], arr[j] = arr[j], arr[i]
                inv += 1
    return tuple(arr), (1 if inv % 2 == 0 else -1)


def ce_adjoint_coboundary_matrix(
    tensor: IntegralStructureTensor,
    degree: int,
) -> tuple[list[dict[int, int]], int, int]:
    """Assemble the exact sparse integer matrix of the adjoint CE coboundary
    d^k : C^k(g, g) -> C^{k+1}(g, g) for k = degree in {1, 2, 3}.

    Returns `(rows, nrows, ncols)` where:
      - `ncols = C(d, k) * d` (domain C^k),
      - `nrows = C(d, k + 1) * d` (codomain C^{k+1}),
      - row index for `(sorted_(k+1)_tuple, out)` is `tuple_idx * d + out`.
    """
    if tensor.arity != 2:
        raise ValueError("Adjoint CE complex requires arity=2.")
    if degree not in (1, 2, 3):
        raise ValueError(f"Supported degrees are 1, 2, 3 (got {degree}).")
    d = tensor.dim
    bt = tensor.bracket_table()
    dom_combos, dom_idx = _cochain_basis(d, degree)
    cod_combos, _ = _cochain_basis(d, degree + 1)
    ncols = len(dom_combos) * d
    nrows = len(cod_combos) * d

    rows: list[dict[int, int]] = []
    for tup in cod_combos:
        by_out: dict[int, dict[int, int]] = defaultdict(lambda: defaultdict(int))
        # Term 1: sum_{a=0}^k (-1)^a [e_{i_a}, phi(e_{i_0}, ..., hat{e_{i_a}}, ..., e_{i_k})]
        for a in range(degree + 1):
            sgn_a = 1 if a % 2 == 0 else -1
            xa = tup[a]
            rest = tup[:a] + tup[a + 1 :]
            r_idx = dom_idx[rest]
            for mid in range(d):
                for out, c in bt.get((xa, mid), {}).items():
                    by_out[out][r_idx * d + mid] += sgn_a * c
        # Term 2: sum_{0 <= a < b <= k} (-1)^{a+b} phi([e_{i_a}, e_{i_b}], ..., hat{a}, ..., hat{b}, ...)
        for a in range(degree + 1):
            for b in range(a + 1, degree + 1):
                sgn_ab = 1 if (a + b) % 2 == 0 else -1
                br = bt.get((tup[a], tup[b]))
                if not br:
                    continue
                rem = tup[:a] + tup[a + 1 : b] + tup[b + 1 :]
                for mid, c in br.items():
                    sc = _signed_combo((mid,) + rem)
                    if sc is None:
                        continue
                    sorted_t, perm_sgn = sc
                    t_idx = dom_idx[sorted_t]
                    coeff = sgn_ab * perm_sgn * c
                    for out in range(d):
                        by_out[out][t_idx * d + out] += coeff
        for out in range(d):
            nz = {col: val for col, val in by_out[out].items() if val != 0}
            rows.append(nz)
    return rows, nrows, ncols


def ce_adjoint_cohomology(
    tensor: IntegralStructureTensor,
    degree: int,
    *,
    p: int | None = None,
    with_snf: bool = False,
) -> dict[str, object]:
    """Compute exact adjoint Chevalley-Eilenberg cohomology H^k_CE(g, g) for k in {1, 2}
    (or k = 3 via d^2 and d^3) over Q (`p=None`) or F_p.

    When `with_snf=True`, uses the Markowitz +/-1 pre-reducer + FLINT SNF on `d^{k-1}` and `d^k`
    to expose ALL torsion primes and exact p^r-torsion invariant factors over Z.
    """
    if degree not in (1, 2, 3):
        raise ValueError(f"Supported cohomology degrees are 1, 2, 3 (got {degree}).")
    d = tensor.dim
    c_k_dim = len(list(itertools.combinations(range(d), degree))) * d

    # d^{k-1}
    if degree == 1:
        # d^0 : g -> C^1(g, g), (d^0 x)(y) = [y, x] = -ad(x)(y)
        bt = tensor.bracket_table()
        d_prev_rows: list[dict[int, int]] = []
        for y in range(d):
            for out in range(d):
                rd = {x: bt.get((y, x), {}).get(out, 0) for x in range(d)}
                nz = {k: v for k, v in rd.items() if v != 0}
                if nz:
                    d_prev_rows.append(nz)
        d_prev_cols = d
    else:
        d_prev_rows, _, d_prev_cols = ce_adjoint_coboundary_matrix(tensor, degree - 1)
        d_prev_rows = [r for r in d_prev_rows if r]

    d_cur_rows_full, _, _ = ce_adjoint_coboundary_matrix(tensor, degree)
    d_cur_rows = [r for r in d_cur_rows_full if r]

    if with_snf:
        snf_prev = snf_invariants_sparse(d_prev_rows)
        snf_cur = snf_invariants_sparse(d_cur_rows)
        t_primes = sorted(set(torsion_primes_from_snf(snf_prev)) | set(torsion_primes_from_snf(snf_cur)))
        return {
            "degree": degree,
            "dim_Q": c_k_dim - len(snf_cur) - len(snf_prev),
            "rank_d_prev": len(snf_prev),
            "rank_d_cur": len(snf_cur),
            "snf_d_prev": snf_prev,
            "snf_d_cur": snf_cur,
            "torsion_primes": t_primes,
        }

    r_prev = sparse_system_rank(len(d_prev_rows), d_prev_cols, d_prev_rows, p=p)
    r_cur = sparse_system_rank(len(d_cur_rows), c_k_dim, d_cur_rows, p=p)
    return {
        "degree": degree,
        "dim": c_k_dim - r_cur - r_prev,
        "rank_d_prev": r_prev,
        "rank_d_cur": r_cur,
    }


def _eval_cochain2(d: int, pair_idx: dict[tuple[int, ...], int], c_vec: Sequence[int], a: int, b: int) -> dict[int, int]:
    if a == b:
        return {}
    sgn = 1 if a < b else -1
    key = (a, b) if a < b else (b, a)
    base = pair_idx[key] * d
    out: dict[int, int] = {}
    for w in range(d):
        v = c_vec[base + w]
        if v:
            out[w] = sgn * v
    return out


def gerstenhaber_square(
    tensor: IntegralStructureTensor,
    c_vec: Sequence[int],
    *,
    p: int | None = None,
) -> list[int]:
    """Compute the exact primary Gerstenhaber / Nijenhuis-Richardson quadratic obstruction
    Sq(c) in C^3(g, g) (exact in ALL characteristics including char 2!):

        Sq(c)(x, y, z) = c(c(x, y), z) + c(c(y, z), x) + c(c(z, x), y).

    Over Z / char != 2, [c, c]_NR = 2 * Sq(c). Whenever d^2(c) = 0, Sq(c) is automatically a
    3-cocycle (d^3(Sq(c)) = 0), and c integrates to order 2 iff [Sq(c)] = 0 in H^3_CE(g, g).
    """
    d = tensor.dim
    _, pair_idx = _cochain_basis(d, 2)
    triples, _ = _cochain_basis(d, 3)
    out_vec = [0] * (len(triples) * d)
    for t_i, (x, y, z) in enumerate(triples):
        base = t_i * d
        for a, b, c_arg in ((x, y, z), (y, z, x), (z, x, y)):
            ab_vals = _eval_cochain2(d, pair_idx, c_vec, a, b)
            for mid, v1 in ab_vals.items():
                for w, v2 in _eval_cochain2(d, pair_idx, c_vec, mid, c_arg).items():
                    out_vec[base + w] += v1 * v2
    if p is not None:
        out_vec = [v % p for v in out_vec]
    return out_vec


def nijenhuis_richardson_bracket(
    tensor: IntegralStructureTensor,
    c1: Sequence[int],
    c2: Sequence[int],
    *,
    p: int | None = None,
) -> list[int]:
    """Compute the exact Nijenhuis-Richardson / Gerstenhaber bracket [c1, c2]_NR in C^3(g, g):
        [c1, c2]_NR(x, y, z) = sum_{cyc(x,y,z)} (c1(c2(x, y), z) + c2(c1(x, y), z)).
    """
    d = tensor.dim
    _, pair_idx = _cochain_basis(d, 2)
    triples, _ = _cochain_basis(d, 3)
    out_vec = [0] * (len(triples) * d)
    for t_i, (x, y, z) in enumerate(triples):
        base = t_i * d
        for a, b, c_arg in ((x, y, z), (y, z, x), (z, x, y)):
            for f_outer, f_inner in ((c1, c2), (c2, c1)):
                ab_vals = _eval_cochain2(d, pair_idx, f_inner, a, b)
                for mid, v1 in ab_vals.items():
                    for w, v2 in _eval_cochain2(d, pair_idx, f_outer, mid, c_arg).items():
                        out_vec[base + w] += v1 * v2
    if p is not None:
        out_vec = [v % p for v in out_vec]
    return out_vec


def check_obstruction_witness(
    tensor: IntegralStructureTensor,
    c_vec: Sequence[int],
    *,
    p: int | None = None,
) -> dict[str, object]:
    """Check whether a 2-cocycle `c_vec` in C^2(g, g) has nonzero primary Gerstenhaber obstruction
    [Sq(c)] != 0 in H^3_CE(g, g) over Q (`p=None`) or F_p.

    When obstructed, also computes an explicit dual annihilator `dual_lambda` in (im d^2)^perp
    satisfying `dual_lambda^T * d^2 == 0` and `dual_lambda^T * Sq(c) != 0` (directly certifiable
    in pure-kernel Lean 4!).
    """
    d2_rows, nrows3, ncols2 = ce_adjoint_coboundary_matrix(tensor, 2)
    if len(c_vec) != ncols2:
        raise ValueError(f"Expected c_vec of length {ncols2}, got {len(c_vec)}.")

    # Verify d^2(c) == 0
    for rd in d2_rows:
        s = sum(v * c_vec[col] for col, v in rd.items())
        if (s % p if p is not None else s) != 0:
            raise ValueError("Input c_vec is not a 2-cocycle (d^2(c) != 0).")

    sq = gerstenhaber_square(tensor, c_vec, p=p)
    if not any(sq):
        return {"obstructed": False, "sq_vec": sq, "dual_lambda": None}

    if p is None:
        M = sparse_to_fmpz_mat(nrows3, ncols2, d2_rows)
        # Dual annihilator space ker_Q(M^T)
        ann_basis = nullspace_z(M.transpose())
        for lam in ann_basis:
            dot = sum(lam[i] * sq[i] for i in range(nrows3))
            if dot != 0:
                return {
                    "obstructed": True,
                    "sq_vec": sq,
                    "dual_lambda": lam,
                    "pairing": dot,
                }
        return {"obstructed": False, "sq_vec": sq, "dual_lambda": None}

    M_p = sparse_to_nmod_mat(nrows3, ncols2, d2_rows, p)
    ann_basis_p = nullspace_mod_p(M_p.transpose(), p)
    for lam in ann_basis_p:
        dot = sum(lam[i] * sq[i] for i in range(nrows3)) % p
        if dot != 0:
            return {
                "obstructed": True,
                "sq_vec": sq,
                "dual_lambda": lam,
                "pairing": dot,
            }
    return {"obstructed": False, "sq_vec": sq, "dual_lambda": None}


def _quotient_h2_basis(
    tensor: IntegralStructureTensor,
    p: int | None = None,
) -> tuple[list[list[int]], int, list[dict[int, int]], int]:
    """Compute a concrete basis of H^2_CE(g, g) = Z^2 / B^2 over Q (p=None) or F_p."""
    d1_rows, nrows2, ncols1 = ce_adjoint_coboundary_matrix(tensor, 1)
    d2_rows, nrows3, ncols2 = ce_adjoint_coboundary_matrix(tensor, 2)
    assert nrows2 == ncols2

    if p is None:
        M2 = sparse_to_fmpz_mat(nrows3, ncols2, d2_rows)
        z2_basis = nullspace_z(M2)
        # Column space of d^1 in C^2
        M1 = sparse_to_fmpz_mat(nrows2, ncols1, d1_rows)
        b2_cols = [[int(M1[r, c]) for r in range(nrows2)] for c in range(ncols1)]
        # Select subset of z2_basis independent modulo b2_cols
        cur_rows = [row for row in b2_cols if any(row)]
        cur_rank = rank_z(cur_rows) if cur_rows else 0
        h2_reps: list[list[int]] = []
        for vec in z2_basis:
            cand = cur_rows + [vec]
            new_r = rank_z(cand)
            if new_r > cur_rank:
                cur_rows = cand
                cur_rank = new_r
                h2_reps.append(vec)
        return h2_reps, nrows3, d2_rows, ncols2

    M2_p = sparse_to_nmod_mat(nrows3, ncols2, d2_rows, p)
    z2_basis_p = nullspace_mod_p(M2_p, p)
    M1_p = sparse_to_nmod_mat(nrows2, ncols1, d1_rows, p)
    b2_cols_p = [[int(M1_p[r, c]) for r in range(nrows2)] for c in range(ncols1)]
    cur_rows_p = [row for row in b2_cols_p if any(row)]
    cur_rank_p = rank_mod_p(flint.nmod_mat(cur_rows_p, p), p) if cur_rows_p else 0
    h2_reps_p: list[list[int]] = []
    for vec in z2_basis_p:
        cand = cur_rows_p + [vec]
        new_r = rank_mod_p(flint.nmod_mat(cand, p), p)
        if new_r > cur_rank_p:
            cur_rows_p = cand
            cur_rank_p = new_r
            h2_reps_p.append(vec)
    return h2_reps_p, nrows3, d2_rows, ncols2


def find_obstructed_cocycle(
    tensor: IntegralStructureTensor,
    *,
    p: int | None = None,
) -> dict[str, object]:
    """Search a concrete basis of H^2_CE(g, g) (single basis vectors and pairwise sums)
    for a genuinely obstructed 2-cocycle c with [Sq(c)] != 0 in H^3_CE(g, g).

    Returns exact `dim_H2`, `obstructed: bool`, and when obstructed, the exact witness
    (`c_vec`, `sq_vec`, `dual_lambda`, `pairing`) ready for Lean 4 certificate emission.
    """
    h2_reps, nrows3, d2_rows, ncols2 = _quotient_h2_basis(tensor, p=p)
    if not h2_reps:
        return {"dim_H2": 0, "obstructed": False}

    # Precompute dual annihilator basis ker((d^2)^T) ONCE for fast exact obstruction checks
    if p is None:
        M2 = sparse_to_fmpz_mat(nrows3, ncols2, d2_rows)
        ann_basis = nullspace_z(M2.transpose())
    else:
        M2_p = sparse_to_nmod_mat(nrows3, ncols2, d2_rows, p)
        ann_basis = nullspace_mod_p(M2_p.transpose(), p)

    def test_vec(vec: list[int], label: str) -> dict[str, object] | None:
        sq = gerstenhaber_square(tensor, vec, p=p)
        if not any(sq):
            return None
        for lam in ann_basis:
            dot = sum(lam[i] * sq[i] for i in range(nrows3))
            if p is not None:
                dot %= p
            if dot != 0:
                return {
                    "dim_H2": len(h2_reps),
                    "obstructed": True,
                    "source": label,
                    "c_vec": vec,
                    "sq_vec": sq,
                    "dual_lambda": lam,
                    "pairing": dot,
                }
        return None

    # 1. Single basis elements
    for i, vec in enumerate(h2_reps):
        hit = test_vec(vec, f"basis[{i}]")
        if hit is not None:
            return hit

    # 2. Pairwise sums c_i + c_j (catches nonzero off-diagonal [c_i, c_j]_NR!)
    for i in range(len(h2_reps)):
        for j in range(i + 1, len(h2_reps)):
            s_vec = [(h2_reps[i][k] + h2_reps[j][k]) % p if p is not None else (h2_reps[i][k] + h2_reps[j][k]) for k in range(ncols2)]
            hit = test_vec(s_vec, f"basis[{i}]+basis[{j}]")
            if hit is not None:
                return hit

    return {"dim_H2": len(h2_reps), "obstructed": False}
