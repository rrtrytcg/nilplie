"""Exact-FLINT Bilinear Slice Rank g_1(B), F_p-vs-F_{p^d} Base-Change Gaps, and
Determinant / Pfaffian Degeneracy Locus Discriminator.

Zero floating-point arithmetic:
- Exact projective enumeration over F_p and F_{p^d} (`flint.nmod_mat`, `flint.fq_default_ctx`).
- Exact symbolic generic rank g_1^{geom}(B) = rank_{F_p(x_1,...,x_m)} M_B(x) via
  fraction-free Bareiss elimination over `flint.nmod_mpoly`.
- Exact determinant polynomial det(M_B(x)) and (for skew-symmetric slices, even n)
  exact Pfaffian polynomial Pf(M_B(x)) over `flint.nmod_mpoly`, including in char 2,
  plus exact irreducible factorization profile via `nmod_mpoly.factor()`.
"""

from __future__ import annotations

import itertools
from collections.abc import Iterator, Sequence
from typing import Any

import flint

from nilplie.constructors import GraphLieModel
from nilplie.flint_linalg import rank_mod_p
from nilplie.tensor import IntegralStructureTensor


def slices_from_2step_tensor(
    tensor: IntegralStructureTensor,
    v_indices: Sequence[int],
    e_indices: Sequence[int],
) -> list[list[list[int]]]:
    """Extract the m = |e_indices| integer n x n slice matrices S_k of V x V -> E."""
    if tensor.arity != 2:
        raise ValueError(f"Expected arity=2 tensor, got arity={tensor.arity}.")
    v_list = list(v_indices)
    e_list = list(e_indices)
    n, m = len(v_list), len(e_list)
    v_pos = {v: i for i, v in enumerate(v_list)}
    e_pos = {e: k for k, e in enumerate(e_list)}
    slices = [[[0] * n for _ in range(n)] for _ in range(m)]
    for (i, j, out), val in tensor.entries.items():
        vi, vj, ek = v_pos.get(i), v_pos.get(j), e_pos.get(out)
        if vi is not None and vj is not None and ek is not None:
            slices[ek][vi][vj] += int(val)
    return slices


def slices_from_graph_model(model: GraphLieModel) -> list[list[list[int]]]:
    """Extract the m = |E(G)| skew-symmetric n x n bracket slices of a GraphLieModel."""
    return slices_from_2step_tensor(model.tensor, model.v_indices, model.e_indices)


def _is_skew_mod_p(slices: Sequence[Sequence[Sequence[int]]], p: int) -> bool:
    if not slices:
        return True
    n = len(slices[0])
    for S in slices:
        for i in range(n):
            if int(S[i][i]) % p != 0:
                return False
            for j in range(i + 1, n):
                if (int(S[i][j]) + int(S[j][i])) % p != 0:
                    return False
    return True


def _projective_points_fp(m: int, p: int) -> Iterator[tuple[int, ...]]:
    """Yield one canonical representative per point of P^{m-1}(F_p) (first nonzero entry == 1)."""
    for lead in range(m):
        prefix = (0,) * lead + (1,)
        for tail in itertools.product(range(p), repeat=m - 1 - lead):
            yield prefix + tail


def max_slice_rank_mod_p(
    slices: Sequence[Sequence[Sequence[int]]],
    p: int,
) -> dict[str, Any]:
    """Exact max bilinear slice rank g_1(B; F_p) and projective rank histogram over F_p."""
    m = len(slices)
    if m == 0:
        return {"p": p, "m": 0, "n": 0, "g1_fp": 0, "witness_fp": [], "proj_rank_counts": {}}
    n = len(slices[0])
    if n == 0:
        return {"p": p, "m": m, "n": 0, "g1_fp": 0, "witness_fp": [], "proj_rank_counts": {}}

    s_mod = [[[int(x) % p for x in row] for row in S] for S in slices]
    best_r = -1
    best_pt: list[int] = [0] * m
    proj_counts: dict[int, int] = {}

    if p == 2:
        # Fast exact GF(2) bitmask elimination over all nonzero vectors (projective = nonzero in F_2)
        s_masks: list[list[int]] = []
        for S in s_mod:
            rm: list[int] = []
            for i in range(n):
                mask = 0
                for j in range(n):
                    if S[i][j] & 1:
                        mask |= 1 << j
                rm.append(mask)
            s_masks.append(rm)

        cur = [0] * n
        prev_g = 0
        for step in range(1, 1 << m):
            g = step ^ (step >> 1)
            bit = (g ^ prev_g).bit_length() - 1
            sm = s_masks[bit]
            for i in range(n):
                cur[i] ^= sm[i]
            basis: dict[int, int] = {}
            for x in cur:
                v = x
                while v:
                    lead = v.bit_length() - 1
                    if lead in basis:
                        v ^= basis[lead]
                    else:
                        basis[lead] = v
                        break
            r = len(basis)
            proj_counts[r] = proj_counts.get(r, 0) + 1
            if r > best_r:
                best_r = r
                best_pt = [(g >> k) & 1 for k in range(m)]
            prev_g = g
    else:
        for pt in _projective_points_fp(m, p):
            mat_rows = [[0] * n for _ in range(n)]
            for k, c in enumerate(pt):
                if c == 0:
                    continue
                Sk = s_mod[k]
                for i in range(n):
                    ri = mat_rows[i]
                    ski = Sk[i]
                    for j in range(n):
                        if ski[j]:
                            ri[j] = (ri[j] + c * ski[j]) % p
            r = rank_mod_p(flint.nmod_mat(mat_rows, p), p)
            proj_counts[r] = proj_counts.get(r, 0) + 1
            if r > best_r:
                best_r = r
                best_pt = list(pt)

    return {
        "p": p,
        "m": m,
        "n": n,
        "g1_fp": max(best_r, 0),
        "witness_fp": best_pt,
        "proj_rank_counts": dict(sorted(proj_counts.items())),
    }


def _all_fq_elements(ctx: flint.fq_default_ctx, p: int, d: int) -> list[flint.fq_default]:
    """Enumerate all p^d elements of F_{p^d} deterministically."""
    z = ctx.gen()
    powers = [ctx(1)]
    for _ in range(1, d):
        powers.append(powers[-1] * z)
    elems: list[flint.fq_default] = []
    for coeffs in itertools.product(range(p), repeat=d):
        acc = ctx(0)
        for c, pw in zip(coeffs, powers, strict=True):
            if c:
                acc = acc + ctx(c) * pw
        elems.append(acc)
    return elems


def _rank_fq_matrix(rows: list[list[flint.fq_default]], ctx: flint.fq_default_ctx) -> int:
    """Exact Gaussian elimination rank over F_{p^d} using `flint.fq_default`."""
    nrows = len(rows)
    if nrows == 0:
        return 0
    ncols = len(rows[0])
    M = [list(r) for r in rows]
    zero = ctx(0)
    rank = 0
    for col in range(ncols):
        piv = -1
        for r in range(rank, nrows):
            if M[r][col] != zero:
                piv = r
                break
        if piv == -1:
            continue
        if piv != rank:
            M[rank], M[piv] = M[piv], M[rank]
        inv_p = M[rank][col] ** (-1)
        piv_row = M[rank]
        for j in range(col, ncols):
            piv_row[j] = piv_row[j] * inv_p
        for r in range(rank + 1, nrows):
            factor = M[r][col]
            if factor != zero:
                cur_row = M[r]
                for j in range(col, ncols):
                    cur_row[j] = cur_row[j] - factor * piv_row[j]
        rank += 1
        if rank == nrows:
            break
    return rank


def max_slice_rank_fq(
    slices: Sequence[Sequence[Sequence[int]]],
    p: int,
    d: int,
    *,
    target_rank: int | None = None,
    max_points: int = 50_000,
) -> dict[str, Any]:
    """Compute exact g_1(B; F_{p^d}) over P^{m-1}(F_{p^d}) (or stop early on hitting `target_rank`)."""
    m = len(slices)
    if m == 0:
        return {"p": p, "d": d, "q": p**d, "g1_fq": 0, "witness_fq": [], "exhaustive": True}
    n = len(slices[0])
    ctx = flint.fq_default_ctx(p, d)
    elems = _all_fq_elements(ctx, p, d)
    q = len(elems)
    s_fq = [[[ctx(int(x) % p) for x in row] for row in S] for S in slices]
    zero = ctx(0)
    one = ctx(1)

    total_proj = (q**m - 1) // (q - 1) if q > 1 else 0
    exhaustive = total_proj <= max_points

    best_r = -1
    best_pt: list[str] = []
    checked = 0

    for lead in range(m):
        prefix = [zero] * lead + [one]
        for tail in itertools.product(elems, repeat=m - 1 - lead):
            pt = prefix + list(tail)
            mat = [[zero] * n for _ in range(n)]
            for k, c in enumerate(pt):
                if c == zero:
                    continue
                Sk = s_fq[k]
                for i in range(n):
                    ri = mat[i]
                    ski = Sk[i]
                    for j in range(n):
                        if ski[j] != zero:
                            ri[j] = ri[j] + c * ski[j]
            r = _rank_fq_matrix(mat, ctx)
            checked += 1
            if r > best_r:
                best_r = r
                best_pt = [str(c) for c in pt]
                if target_rank is not None and best_r >= target_rank:
                    return {
                        "p": p,
                        "d": d,
                        "q": q,
                        "g1_fq": best_r,
                        "witness_fq": best_pt,
                        "checked_points": checked,
                        "exhaustive": False,
                        "target_hit": True,
                    }
            if checked >= max_points:
                return {
                    "p": p,
                    "d": d,
                    "q": q,
                    "g1_fq": max(best_r, 0),
                    "witness_fq": best_pt,
                    "checked_points": checked,
                    "exhaustive": False,
                    "target_hit": False,
                }

    return {
        "p": p,
        "d": d,
        "q": q,
        "g1_fq": max(best_r, 0),
        "witness_fq": best_pt,
        "checked_points": checked,
        "exhaustive": exhaustive,
        "target_hit": (target_rank is not None and best_r >= target_rank),
    }


def _pfaffian_mpoly(
    M: list[list[flint.nmod_mpoly]],
    ctx: flint.nmod_mpoly_ctx,
    p: int,
    memo: dict[tuple[int, ...], flint.nmod_mpoly] | None = None,
    indices: tuple[int, ...] | None = None,
) -> flint.nmod_mpoly:
    """Exact recursive Pfaffian over F_p[x_1, ..., x_m] (valid in ALL characteristics including p = 2)."""
    if indices is None:
        indices = tuple(range(len(M)))
    if memo is None:
        memo = {}
    if indices in memo:
        return memo[indices]
    k = len(indices)
    if k == 0:
        return ctx.constant(1)
    if k % 2 == 1:
        return ctx.constant(0)
    if k == 2:
        val = M[indices[0]][indices[1]]
        memo[indices] = val
        return val
    i0 = indices[0]
    acc = ctx.constant(0)
    for pos in range(1, k):
        ij = indices[pos]
        entry = M[i0][ij]
        if entry == 0:
            continue
        sub = indices[1:pos] + indices[pos + 1 :]
        sub_pf = _pfaffian_mpoly(M, ctx, p, memo, sub)
        if sub_pf == 0:
            continue
        term = entry * sub_pf
        if (pos - 1) % 2 == 1 and p != 2:
            acc = acc - term
        else:
            acc = acc + term
    memo[indices] = acc
    return acc


def _bareiss_rank_and_det_mpoly(
    M_in: list[list[flint.nmod_mpoly]],
    ctx: flint.nmod_mpoly_ctx,
) -> tuple[int, flint.nmod_mpoly]:
    """Fraction-free Bareiss elimination over the UFD F_p[x_1, ..., x_m].

    Returns `(generic_rank, det_poly)` where `generic_rank == rank_{F_p(x)}(M_in)`
    is 100% exact and `det_poly` is the exact determinant when `generic_rank == n`
    (else `0`).
    """
    n = len(M_in)
    if n == 0:
        return 0, ctx.constant(1)
    A = [list(row) for row in M_in]
    zero = ctx.constant(0)
    prev_piv = ctx.constant(1)
    sign = 1
    rank = 0

    for k in range(n):
        # Find a nonzero pivot in the remaining (n - rank) x (n - k) submatrix
        piv_r, piv_c = -1, -1
        for c in range(k, n):
            for r in range(rank, n):
                if A[r][c] != zero:
                    piv_r, piv_c = r, c
                    break
            if piv_r != -1:
                break
        if piv_r == -1:
            break
        if piv_r != rank:
            A[rank], A[piv_r] = A[piv_r], A[rank]
            sign = -sign
        if piv_c != rank:
            for r in range(n):
                A[r][rank], A[r][piv_c] = A[r][piv_c], A[r][rank]
            sign = -sign

        piv = A[rank][rank]
        for r in range(rank + 1, n):
            for c in range(rank + 1, n):
                num = piv * A[r][c] - A[r][rank] * A[rank][c]
                if rank > 0:
                    q_div, rem = divmod(num, prev_piv)
                    if rem != zero:
                        raise RuntimeError("Bareiss exact division failed unexpectedly.")
                    A[r][c] = q_div
                else:
                    A[r][c] = num
            A[r][rank] = zero
        prev_piv = piv
        rank += 1

    if rank < n:
        return rank, zero
    det_poly = A[n - 1][n - 1]
    if sign < 0:
        det_poly = -det_poly
    return n, det_poly


def _factor_profile(poly: flint.nmod_mpoly) -> dict[str, Any]:
    """Return canonical irreducible factorization signature over F_p[x_1,...,x_m]."""
    if poly == 0:
        return {"is_zero": True, "degree": -1, "factors": [], "deg_mult_profile": []}
    lead_c, facs = poly.factor()
    fac_list: list[dict[str, Any]] = []
    deg_mult: list[tuple[int, int]] = []
    for f_poly, mult in facs:
        deg = int(f_poly.total_degree())
        fac_list.append({"poly": str(f_poly), "degree": deg, "multiplicity": int(mult)})
        deg_mult.append((deg, int(mult)))
    fac_list.sort(key=lambda d: (d["degree"], d["multiplicity"], d["poly"]))
    deg_mult.sort()
    return {
        "is_zero": False,
        "lead_coeff": int(lead_c),
        "degree": int(poly.total_degree()),
        "poly": str(poly),
        "factors": fac_list,
        "deg_mult_profile": deg_mult,
    }


def symbolic_slice_invariants(
    slices: Sequence[Sequence[Sequence[int]]],
    p: int,
    *,
    var_names: Sequence[str] | None = None,
) -> dict[str, Any]:
    """Compute exact geometric max slice rank g_1^{geom}(B), determinant polynomial/locus,
    and (when skew-symmetric, even n) Pfaffian polynomial/locus over F_p[x_1, ..., x_m].
    """
    m = len(slices)
    if m == 0:
        return {"p": p, "m": 0, "n": 0, "g1_geom": 0, "is_skew": True, "det": None, "pfaffian": None}
    n = len(slices[0])
    names = list(var_names) if var_names is not None else [f"x{k}" for k in range(m)]
    if len(names) != m:
        raise ValueError(f"Expected {m} variable names, got {len(names)}.")

    ctx = flint.nmod_mpoly_ctx.get(names, p)
    gens = ctx.gens()
    zero = ctx.constant(0)

    M = [[zero for _ in range(n)] for _ in range(n)]
    for k, S in enumerate(slices):
        xk = gens[k]
        for i in range(n):
            for j in range(n):
                c = int(S[i][j]) % p
                if c:
                    M[i][j] = M[i][j] + ctx.constant(c) * xk

    g1_geom, det_poly = _bareiss_rank_and_det_mpoly(M, ctx)
    skew = _is_skew_mod_p(slices, p)

    pf_info = None
    if skew and n % 2 == 0 and n <= 12:
        pf_poly = _pfaffian_mpoly(M, ctx, p)
        pf_info = _factor_profile(pf_poly)

    return {
        "p": p,
        "m": m,
        "n": n,
        "is_skew": skew,
        "g1_geom": g1_geom,
        "det": _factor_profile(det_poly),
        "pfaffian": pf_info,
    }


def analyze_slice_basechange(
    slices: Sequence[Sequence[Sequence[int]]],
    p: int,
    *,
    max_ext_deg: int = 4,
    var_names: Sequence[str] | None = None,
) -> dict[str, Any]:
    """Full exact bilinear slice-rank & base-change gap analysis over F_p -> F_{p^d} -> F_p-bar.

    Flags `has_basechange_gap = True` whenever `g1_fp < g1_geom`, and searches extensions
    F_{p^2}, ..., F_{p^max_ext_deg} for the minimal degree witness exceeding `g1_fp`.
    """
    fp_res = max_slice_rank_mod_p(slices, p)
    sym_res = symbolic_slice_invariants(slices, p, var_names=var_names)
    g1_fp = int(fp_res["g1_fp"])
    g1_geom = int(sym_res["g1_geom"])
    gap = g1_geom - g1_fp

    ext_witness: dict[str, Any] | None = None
    if gap > 0:
        for d in range(2, max_ext_deg + 1):
            fq_res = max_slice_rank_fq(slices, p, d, target_rank=g1_geom)
            if int(fq_res["g1_fq"]) > g1_fp:
                ext_witness = fq_res
                break

    return {
        "p": p,
        "n": fp_res["n"],
        "m": fp_res["m"],
        "is_skew": sym_res["is_skew"],
        "g1_fp": g1_fp,
        "g1_geom": g1_geom,
        "basechange_gap": gap,
        "has_basechange_gap": gap > 0,
        "witness_fp": fp_res["witness_fp"],
        "proj_rank_counts_fp": fp_res["proj_rank_counts"],
        "ext_witness": ext_witness,
        "det": sym_res["det"],
        "pfaffian": sym_res["pfaffian"],
    }
