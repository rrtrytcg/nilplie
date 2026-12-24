"""Track 2.1 (nilplie v0.4.0): Exact Order-4 Partition Rank, Shadow-Defect Classifier,
4-Partite Contraction Invariants, Lovett Analytic-Rank Lower Bounds, and Native CaDiCaL F_2 SAT Oracle.

Strict engineering invariants:
  - ZERO floats (no float literals, no `float()` calls, no NumPy/SciPy imports).
  - Exact integer / modular arithmetic via `python-flint` and Python arbitrary-precision `int`.
  - Every SAT witness returned by `cadical` is independently re-evaluated over F_2 in pure Python.
"""

from __future__ import annotations

import hashlib
import itertools
import math
import shutil
import subprocess
import tempfile
import time
from collections import Counter
from collections.abc import Sequence
from fractions import Fraction
from pathlib import Path
from typing import Any

import flint

from nilplie.constructors import (
    HypergraphLieModel,
    from_hypergraph,
    hypergraph_disjoint_triple_twist,
    hypergraph_link_quad_twist,
)
from nilplie.dual_cone import (
    DualConeMembership,
    DualConeRefutation,
    SignedBasis,
    check_dual_branches,
    compute_signed_basis,
    dual_cone_certificate_summary,
    emit_dual_cone_membership_lean,
    emit_dual_cone_refutation_lean,
    solve_dual_cone_exact,
)
from nilplie.enumeration import decode_hypergraph_canon
from nilplie.flattenings import (
    BALANCED_2V2_CUTS,
    tensor_mode4_slice_rank_profile_mod_p,
)
from nilplie.flint_linalg import rank_mod_p
from nilplie.tensor import IntegralStructureTensor

# All 7 non-trivial bipartitions of modes {0, 1, 2, 3} for order-4 partition rank
ORDER4_BIPARTITIONS: tuple[tuple[tuple[int, ...], tuple[int, ...]], ...] = (
    ((0,), (1, 2, 3)),
    ((1,), (0, 2, 3)),
    ((2,), (0, 1, 3)),
    ((3,), (0, 1, 2)),
    ((0, 1), (2, 3)),
    ((0, 2), (1, 3)),
    ((0, 3), (1, 2)),
)


# =====================================================================
# 1. Exact Mod-p 1-Shadow & 2-Shadow Defect Classifier
# =====================================================================


def _gf2_bitmask_rank(rows: Sequence[int]) -> int:
    """Exact rank over F_2 of a list of integer bitmask rows."""
    basis: dict[int, int] = {}
    for x in rows:
        v = x
        while v:
            lead = v.bit_length() - 1
            if lead in basis:
                v ^= basis[lead]
            else:
                basis[lead] = v
                break
    return len(basis)


def is_shifted_hypergraph(hmodel: HypergraphLieModel) -> bool:
    """Test whether a k-uniform hypergraph `hmodel` is shifted (Borel-fixed up to vertex relabeling).

    A k-uniform hypergraph H is shifted iff its link-vicinal shift preorder
        `u <= v  <=>  forall e in H with u in e, v not in e: (e \\ {u}) union {v} in H`
    is a total preorder (every pair of vertices is comparable).

    By the Borel-Iwasawa / Hermite Normal Form factorization `GL_n(Q) = GL_n(Z) * B_n^+(Q)`
    (equivalently `GL_n(Q) = B_n^-(Q) * GL_n(Z)` in the dual lattice / row-pullback convention),
    every shifted k-uniform hypergraph has slice subspace `S_H` stabilized by the Borel subgroup,
    so EVERY graded commutator-saturated rational Z-form `Sat_Z(Lambda^k(G) S_H)` (`G in GL_n(Q)`
    of arbitrary determinant and exponent) is unconditionally `GL_n(Z)`-isomorphic to `g_H(Z)`.
    """
    n = hmodel.n
    eset = set(hmodel.hyperedges)
    # Precompute for each vertex u the set of (k-1)-tuples in Link_H(u)
    links: list[set[tuple[int, ...]]] = [set() for _ in range(n)]
    for he in eset:
        for idx, u in enumerate(he):
            links[u].add(he[:idx] + he[idx + 1 :])

    for u in range(n):
        lu = links[u]
        for v in range(u + 1, n):
            lv = links[v]
            u_le_v = all(face in lv for face in lu if v not in face)
            v_le_u = all(face in lu for face in lv if u not in face)
            if not (u_le_v or v_le_u):
                return False
    return True


def order4_dense_f2(
    tensor: IntegralStructureTensor,
    axis_indices: Sequence[Sequence[int]],
) -> list[list[list[list[int]]]]:
    """Extract a dense 4D binary array `arr[i][j][k][l] in {0, 1}` over F_2 from an order-4 tensor."""
    if tensor.order != 4 or len(axis_indices) != 4:
        raise ValueError("order4_dense_f2 requires an order-4 tensor and 4 axis index lists.")
    dims = [len(ax) for ax in axis_indices]
    pos = [{v: i for i, v in enumerate(ax)} for ax in axis_indices]
    arr = [[[[0] * dims[3] for _ in range(dims[2])] for _ in range(dims[1])] for _ in range(dims[0])]
    for idx, val in tensor.entries.items():
        if (val & 1) and idx[0] in pos[0] and idx[1] in pos[1] and idx[2] in pos[2] and idx[3] in pos[3]:
            arr[pos[0][idx[0]]][pos[1][idx[1]]][pos[2][idx[2]]][pos[3][idx[3]]] ^= 1
    return arr


def _shadow2_count(hyperedges: Sequence[tuple[int, ...]]) -> int:
    pairs: set[tuple[int, int]] = set()
    for he in hyperedges:
        for a, b in itertools.combinations(he, 2):
            pairs.add((a, b))
    return len(pairs)


def shadow_defects_mod_p(
    tensor: IntegralStructureTensor,
    v_indices: Sequence[int],
    e_indices: Sequence[int],
    p: int,
    *,
    sh1_q: int | None = None,
    sh2_q: int | None = None,
) -> tuple[int, int]:
    """Compute exact mod-p 1-shadow and 2-shadow defects `(delta_1, delta_2)` of a k=3 (order-4)
    alternating structure tensor `T in Lambda^3(V^*) (x) E`:

      - `delta_1 = rank_Q(M_{1|234}) - rank_{F_p}(M_{1|234})`:
            `delta_1 > 0` iff the 1-vs-3 flattening SNFs have p-torsion.
      - `delta_2 = rank_Q(M_{12|34}) - rank_{F_p}(M_{12|34})`:
            `delta_2 > 0` iff the balanced 2-vs-2 flattening SNFs have p-torsion.

    For a 3-uniform hypergraph twist L_H(d) with `p | d`, `sh1_q = |partial_1(H)|` (non-isolated
    vertices) and `sh2_q = |partial_2(H)|` (2-shadow edges). Passing them avoids computing Q-ranks.
    """
    if tensor.order != 4:
        raise ValueError(f"shadow_defects_mod_p requires an order-4 tensor (got order={tensor.order}).")
    if p < 2:
        raise ValueError(f"Prime p must be >= 2 (got {p}).")

    n = len(v_indices)
    m = len(e_indices)
    v_pos = {v: i for i, v in enumerate(v_indices)}
    e_pos = {e: i for i, e in enumerate(e_indices)}
    pairs = list(itertools.combinations(range(n), 2))
    pair_idx = {pr: i for i, pr in enumerate(pairs)}
    num_pairs = len(pairs)

    if sh1_q is None or sh2_q is None:
        axes = [v_indices, v_indices, v_indices, e_indices]
        if sh1_q is None:
            m1 = tensor.mode_flattening(1, axis_indices=axes)
            sh1_q = int(flint.fmpz_mat(m1).rank()) if m1 and m1[0] else 0
        if sh2_q is None:
            m22 = tensor.matricization((1, 2), (3, 4), axis_indices=axes)
            sh2_q = int(flint.fmpz_mat(m22).rank()) if m22 and m22[0] else 0

    if n == 0 or m == 0:
        return sh1_q, sh2_q

    if p == 2:
        r1 = [0] * n
        r2 = [0] * num_pairs
        for idx, val in tensor.entries.items():
            if val & 1:
                a, b, c, e = idx
                if a in v_pos and b in v_pos and c in v_pos and e in e_pos:
                    ia, ib, ic, ie = v_pos[a], v_pos[b], v_pos[c], e_pos[e]
                    if ib < ic:
                        r1[ia] ^= 1 << (pair_idx[(ib, ic)] * m + ie)
                    if ia < ib:
                        r2[pair_idx[(ia, ib)]] ^= 1 << (ic * m + ie)
        rk1 = _gf2_bitmask_rank(r1)
        rk2 = _gf2_bitmask_rank(r2)
        return sh1_q - rk1, sh2_q - rk2

    # General prime p: exact flint.nmod_mat
    mat1 = [[0] * (num_pairs * m) for _ in range(n)]
    mat2 = [[0] * (n * m) for _ in range(num_pairs)]
    for idx, val in tensor.entries.items():
        mv = val % p
        if mv == 0:
            continue
        a, b, c, e = idx
        if a in v_pos and b in v_pos and c in v_pos and e in e_pos:
            ia, ib, ic, ie = v_pos[a], v_pos[b], v_pos[c], e_pos[e]
            if ib < ic:
                col1 = pair_idx[(ib, ic)] * m + ie
                mat1[ia][col1] = (mat1[ia][col1] + mv) % p
            if ia < ib:
                col2 = ic * m + ie
                mat2[pair_idx[(ia, ib)]][col2] = (mat2[pair_idx[(ia, ib)]][col2] + mv) % p

    rk1 = rank_mod_p(flint.nmod_mat(mat1, p), p) if mat1 and mat1[0] else 0
    rk2 = rank_mod_p(flint.nmod_mat(mat2, p), p) if mat2 and mat2[0] else 0
    return sh1_q - rk1, sh2_q - rk2


# =====================================================================
# 2. Mode-4 vs. Balanced-2|2 Slice Profiles & 4-Partite Contraction Cuts
# =====================================================================


def balanced_2v2_slice_rank_profile_mod_p(
    tensor: IntegralStructureTensor,
    v_indices: Sequence[int],
    e_indices: Sequence[int],
    p: int,
) -> dict[int, int]:
    """Exact rank histogram over ALL p^m F_p-linear combinations of the m order-3 slices in Lambda^3(V^*),
    each viewed as its balanced 2-vs-1 contraction map `Lambda^2(V) -> V^*` (equivalently the n x C(n,2)
    flattening of each 3-form slice).

    Notice that for an alternating 3-form w in Lambda^3(F_p^n), the rank of its n x C(n,2) 1|2
    contraction map equals the rank of its n x n^2 mode-1 flattening; this routine additionally
    verifies exact consistency over Lambda^2(V) without redundant diagonal/symmetric columns.
    """
    if tensor.order != 4:
        raise ValueError(f"balanced_2v2_slice_rank_profile_mod_p requires order 4 (got {tensor.order}).")
    if p < 2:
        raise ValueError(f"Prime p must be >= 2 (got {p}).")

    n = len(v_indices)
    m = len(e_indices)
    if m == 0:
        return {0: 1}
    if n < 3:
        return {0: p**m}

    v_pos = {v: i for i, v in enumerate(v_indices)}
    e_pos = {e: i for i, e in enumerate(e_indices)}
    pairs = list(itertools.combinations(range(n), 2))
    pair_idx = {pr: i for i, pr in enumerate(pairs)}
    num_pairs = len(pairs)

    if p == 2:
        s_masks = [[0] * n for _ in range(m)]
        for idx, val in tensor.entries.items():
            if val & 1:
                a, b, c, e = idx
                if a in v_pos and b in v_pos and c in v_pos and e in e_pos:
                    ia, ib, ic, ie = v_pos[a], v_pos[b], v_pos[c], e_pos[e]
                    if ib < ic:
                        s_masks[ie][ia] ^= 1 << pair_idx[(ib, ic)]
        cur = [0] * n
        counts: dict[int, int] = {0: 1}
        prev_g = 0
        for step in range(1, 1 << m):
            g = step ^ (step >> 1)
            bit = (g ^ prev_g).bit_length() - 1
            sm = s_masks[bit]
            for i in range(n):
                cur[i] ^= sm[i]
            r = _gf2_bitmask_rank(cur)
            counts[r] = counts.get(r, 0) + 1
            prev_g = g
        return dict(sorted(counts.items()))

    s_mats: list[flint.nmod_mat] = []
    for _ in range(m):
        s_mats.append(flint.nmod_mat(n, num_pairs, p))
    raw = [[[0] * num_pairs for _ in range(n)] for _ in range(m)]
    for idx, val in tensor.entries.items():
        mv = val % p
        if mv == 0:
            continue
        a, b, c, e = idx
        if a in v_pos and b in v_pos and c in v_pos and e in e_pos:
            ia, ib, ic, ie = v_pos[a], v_pos[b], v_pos[c], e_pos[e]
            if ib < ic:
                col = pair_idx[(ib, ic)]
                raw[ie][ia][col] = (raw[ie][ia][col] + mv) % p
    s_mats = [flint.nmod_mat(mat, p) for mat in raw]
    cur_mat = flint.nmod_mat(n, num_pairs, p)
    coeffs = [0] * m
    counts = {0: 1}
    for _ in range(1, p**m):
        pos = 0
        while True:
            coeffs[pos] += 1
            cur_mat = cur_mat + s_mats[pos]
            if coeffs[pos] < p:
                break
            coeffs[pos] = 0
            pos += 1
        r = rank_mod_p(cur_mat, p)
        counts[r] = counts.get(r, 0) + 1
    return dict(sorted(counts.items()))


def four_partite_contraction_profile_mod_p(
    tensor: IntegralStructureTensor,
    v_indices: Sequence[int] | None = None,
    e_indices: Sequence[int] | None = None,
    p: int = 2,
    *,
    axis_indices: Sequence[Sequence[int]] | None = None,
    contract_mode: int = 1,
    slice_mode: int = 4,
) -> dict[tuple[tuple[int, int], ...], int]:
    """Exact UNCONSTRAINED `GL_{n_1}(F_p) x GL_{n_2}(F_p) x GL_{n_3}(F_p) x GL_{n_4}(F_p)`-invariant
    4-partite restriction-cut profile over F_p for an arbitrary (not necessarily skew-symmetric)
    order-4 tensor `T in F_p^{n_1 x n_2 x n_3 x n_4}`.

    Mathematical invariance proof:
      - Fix distinct modes `c = contract_mode` (dim `n_c`) and `s = slice_mode` (dim `n_s`), leaving
        two matrix legs `(a, b)` of dims `(n_a, n_b)`.
      - For every nonzero `v in F_p^{n_c} \\ {0}`, contract leg `c` against `v` to obtain an `n_s`-tuple
        of `n_a x n_b` matrices over F_p, and compute the exact rank histogram over all `p^{n_s}`
        linear combinations along leg `s`.
      - Under any independent `(A_1, A_2, A_3, A_4) in GL_{n_1} x GL_{n_2} x GL_{n_3} x GL_{n_4}`:
          * `A_c` bijectively permutes `F_p^{n_c} \\ {0}` (preserving the outer multiset),
          * `A_s` bijectively permutes `F_p^{n_s}` (preserving each inner rank histogram),
          * `(A_a, A_b)` maps each `n_a x n_b` slice `M |-> A_a^T M A_b` (preserving exact matrix rank).

    Consequently, separating two tensors via `four_partite_contraction_profile_mod_p` proves they
    are NON-ISOMORPHIC EVEN AS UNCONSTRAINED ORDER-4 TENSORS (forgetting skew-symmetry completely)!
    """
    if tensor.order != 4:
        raise ValueError(f"four_partite_contraction_profile_mod_p requires order 4 (got {tensor.order}).")
    if p < 2:
        raise ValueError(f"Prime p must be >= 2 (got {p}).")
    if contract_mode not in (1, 2, 3, 4) or slice_mode not in (1, 2, 3, 4) or contract_mode == slice_mode:
        raise ValueError(f"contract_mode ({contract_mode}) and slice_mode ({slice_mode}) must be distinct in 1..4.")

    if axis_indices is not None:
        if len(axis_indices) != 4:
            raise ValueError("axis_indices must have length 4 for an order-4 tensor.")
        axes = [list(ax) for ax in axis_indices]
    else:
        if v_indices is None or e_indices is None:
            raise ValueError("Provide either (v_indices, e_indices) or axis_indices.")
        axes = [list(v_indices), list(v_indices), list(v_indices), list(e_indices)]

    cm = contract_mode - 1
    sm_idx = slice_mode - 1
    rem_modes = [idx for idx in range(4) if idx not in (cm, sm_idx)]
    m_row, m_col = rem_modes[0], rem_modes[1]

    nc = len(axes[cm])
    ns = len(axes[sm_idx])
    nr = len(axes[m_row])
    ncol = len(axes[m_col])

    if nc == 0:
        return {}
    if ns == 0:
        return {((0, 1),): p**nc - 1}
    if nr == 0 or ncol == 0:
        return {((0, p**ns),): p**nc - 1}

    pos = [{v: i for i, v in enumerate(ax)} for ax in axes]

    if p == 2:
        # Store T_bits[c_i][s_i][r_i] as ncol-bit row mask over F_2 for Gray-code contraction
        t_bits = [[[0] * nr for _ in range(ns)] for _ in range(nc)]
        for idx, val in tensor.entries.items():
            if (val & 1) and idx[0] in pos[0] and idx[1] in pos[1] and idx[2] in pos[2] and idx[3] in pos[3]:
                ic = pos[cm][idx[cm]]
                is_ = pos[sm_idx][idx[sm_idx]]
                ir = pos[m_row][idx[m_row]]
                icol = pos[m_col][idx[m_col]]
                t_bits[ic][is_][ir] ^= 1 << icol

        cur_slices = [[0] * nr for _ in range(ns)]
        hist: Counter[tuple[tuple[int, int], ...]] = Counter()
        prev_v = 0
        for step in range(1, 1 << nc):
            gv = step ^ (step >> 1)
            vbit = (gv ^ prev_v).bit_length() - 1
            tv = t_bits[vbit]
            for s in range(ns):
                cs = cur_slices[s]
                tvs = tv[s]
                for r in range(nr):
                    cs[r] ^= tvs[r]

            acc = [0] * nr
            counts: dict[int, int] = {0: 1}
            prev_s = 0
            for sstep in range(1, 1 << ns):
                gs = sstep ^ (sstep >> 1)
                sbit = (gs ^ prev_s).bit_length() - 1
                sm = cur_slices[sbit]
                for r in range(nr):
                    acc[r] ^= sm[r]
                rk = _gf2_bitmask_rank(acc)
                counts[rk] = counts.get(rk, 0) + 1
                prev_s = gs

            hist[tuple(sorted(counts.items()))] += 1
            prev_v = gv
        return dict(sorted(hist.items()))

    # Odd prime p: exact odometer over F_p^{nc} \ {0} using flint.nmod_mat for rectangular nr x ncol slices
    t_mod = [[[[0] * ncol for _ in range(nr)] for _ in range(ns)] for _ in range(nc)]
    for idx, val in tensor.entries.items():
        mv = val % p
        if mv == 0:
            continue
        if idx[0] in pos[0] and idx[1] in pos[1] and idx[2] in pos[2] and idx[3] in pos[3]:
            ic = pos[cm][idx[cm]]
            is_ = pos[sm_idx][idx[sm_idx]]
            ir = pos[m_row][idx[m_row]]
            icol = pos[m_col][idx[m_col]]
            t_mod[ic][is_][ir][icol] = (t_mod[ic][is_][ir][icol] + mv) % p

    hist = Counter()
    coeffs = [0] * nc
    for _ in range(1, p**nc):
        cpos = 0
        while True:
            coeffs[cpos] += 1
            if coeffs[cpos] < p:
                break
            coeffs[cpos] = 0
            cpos += 1
        s_mats = []
        for s in range(ns):
            mat = [[0] * ncol for _ in range(nr)]
            for c_i, cv in enumerate(coeffs):
                if cv == 0:
                    continue
                tcs = t_mod[c_i][s]
                for r in range(nr):
                    for col in range(ncol):
                        if tcs[r][col]:
                            mat[r][col] = (mat[r][col] + cv * tcs[r][col]) % p
            s_mats.append(flint.nmod_mat(mat, p))
        cur_mat = flint.nmod_mat(nr, ncol, p)
        s_coeffs = [0] * ns
        counts = {0: 1}
        for _ in range(1, p**ns):
            spos = 0
            while True:
                s_coeffs[spos] += 1
                cur_mat = cur_mat + s_mats[spos]
                if s_coeffs[spos] < p:
                    break
                s_coeffs[spos] = 0
                spos += 1
            rk = rank_mod_p(cur_mat, p)
            counts[rk] = counts.get(rk, 0) + 1
        hist[tuple(sorted(counts.items()))] += 1
    return dict(sorted(hist.items()))


# =====================================================================
# 3. Exact Integer Analytic Rank & Lovett Partition-Rank Lower Bound
# =====================================================================


def _ceil_log_p_ratio(num: int, den: int, p: int) -> int:
    """Exact smallest integer r >= 0 such that `den * p^r >= num` (zero floats)."""
    if den <= 0 or num <= 0:
        raise ValueError("num and den must be positive integers.")
    r = 0
    lhs = den
    while lhs < num:
        lhs *= p
        r += 1
    return r


def exact_analytic_rank_data_mod_p(
    tensor: IntegralStructureTensor,
    axis_indices: Sequence[Sequence[int]],
    p: int,
) -> dict[str, Any]:
    """Compute exact integer analytic-rank bias over F_p for an order-4 tensor:

        Z(T) = |{ (x_1, x_2, x_3) in F_p^{n_1} x F_p^{n_2} x F_p^{n_3} : T(x_1, x_2, x_3, .) = 0 }|

    By Lovett's Theorem (2019), `arank_{F_p}(T) = log_p(p^{n_1+n_2+n_3} / Z(T)) <= prank_{F_p}(T)`,
    yielding the unconditional integer lower bound:

        prank_{F_p}(T) >= ceil_log_p(p^{n_1+n_2+n_3} / Z(T))

    computed in 100% pure exact integer arithmetic (zero floats).
    """
    if tensor.order != 4 or len(axis_indices) != 4:
        raise ValueError("exact_analytic_rank_data_mod_p requires an order-4 tensor and 4 axis index lists.")
    if p < 2:
        raise ValueError(f"Prime p must be >= 2 (got {p}).")

    n1, n2, n3, n4 = (len(ax) for ax in axis_indices)
    pos = [{v: i for i, v in enumerate(ax)} for ax in axis_indices]
    total_pts = p ** (n1 + n2 + n3)

    if n1 == 0 or n2 == 0 or n3 == 0 or n4 == 0:
        return {
            "p": p,
            "zero_count": total_pts,
            "total_points": total_pts,
            "bias_num": 1,
            "bias_den": 1,
            "lovett_prank_lower_bound": 0,
        }

    if p == 2:
        t_bits = [[[0] * n3 for _ in range(n2)] for _ in range(n1)]
        for idx, val in tensor.entries.items():
            if val & 1:
                a, b, c, d = idx
                if a in pos[0] and b in pos[1] and c in pos[2] and d in pos[3]:
                    t_bits[pos[0][a]][pos[1][b]][pos[2][c]] ^= 1 << pos[3][d]

        total_z = 0
        # Traverse x1 in Gray-code order maintaining A[b][c] = sum_{a in x1} T[a][b][c]
        cur_a = [[0] * n3 for _ in range(n2)]
        prev_g1 = 0
        for step1 in range(1 << n1):
            if step1 > 0:
                g1 = step1 ^ (step1 >> 1)
                bit1 = (g1 ^ prev_g1).bit_length() - 1
                tb1 = t_bits[bit1]
                for b in range(n2):
                    ab = cur_a[b]
                    t1b = tb1[b]
                    for c in range(n3):
                        ab[c] ^= t1b[c]
                prev_g1 = g1

            # Traverse x2 in Gray-code order maintaining cols[c] = sum_{b in x2} A[b][c]
            cols = [0] * n3
            prev_g2 = 0
            total_z += 1 << n3  # x2 = 0 => linear map is 0 => 2^{n3} solutions
            for step2 in range(1, 1 << n2):
                g2 = step2 ^ (step2 >> 1)
                bit2 = (g2 ^ prev_g2).bit_length() - 1
                ab = cur_a[bit2]
                for c in range(n3):
                    cols[c] ^= ab[c]
                rk = _gf2_bitmask_rank(cols)
                total_z += 1 << (n3 - rk)
                prev_g2 = g2
    else:
        t_mod = [[[[0] * n4 for _ in range(n3)] for _ in range(n2)] for _ in range(n1)]
        for idx, val in tensor.entries.items():
            mv = val % p
            if mv == 0:
                continue
            a, b, c, d = idx
            if a in pos[0] and b in pos[1] and c in pos[2] and d in pos[3]:
                ia, ib, ic, id_ = pos[0][a], pos[1][b], pos[2][c], pos[3][d]
                t_mod[ia][ib][ic][id_] = (t_mod[ia][ib][ic][id_] + mv) % p

        total_z = 0
        for x1 in itertools.product(range(p), repeat=n1):
            # A[b][c][d]
            a_mat = [[[0] * n4 for _ in range(n3)] for _ in range(n2)]
            for ia, c1 in enumerate(x1):
                if c1 == 0:
                    continue
                t1 = t_mod[ia]
                for b in range(n2):
                    for c in range(n3):
                        for d in range(n4):
                            if t1[b][c][d]:
                                a_mat[b][c][d] = (a_mat[b][c][d] + c1 * t1[b][c][d]) % p
            for x2 in itertools.product(range(p), repeat=n2):
                m_rows = [[0] * n4 for _ in range(n3)]
                for ib, c2 in enumerate(x2):
                    if c2 == 0:
                        continue
                    ab = a_mat[ib]
                    for c in range(n3):
                        for d in range(n4):
                            if ab[c][d]:
                                m_rows[c][d] = (m_rows[c][d] + c2 * ab[c][d]) % p
                rk = rank_mod_p(flint.nmod_mat(m_rows, p), p)
                total_z += p ** (n3 - rk)

    g = math.gcd(total_z, total_pts)
    lb = _ceil_log_p_ratio(total_pts, total_z, p)
    return {
        "p": p,
        "zero_count": total_z,
        "total_points": total_pts,
        "bias_num": total_z // g,
        "bias_den": total_pts // g,
        "lovett_prank_lower_bound": lb,
    }


def order4_partition_rank_bounds_mod_p(
    tensor: IntegralStructureTensor,
    axis_indices: Sequence[Sequence[int]],
    p: int,
) -> dict[str, Any]:
    """Compute exact algebraic lower and upper bounds on `prank_{F_p}(T)` and `srank_{F_p}(T)`:

      - Lower bound: Lovett's theorem `lovett_prank_lower_bound <= prank_{F_p}(T) <= srank_{F_p}(T)`.
      - Upper bounds:
          * `srank_{F_p}(T) <= min_{j in {1..4}} rank_{F_p}(M_{j | rest})`
          * `prank_{F_p}(T) <= min(srank_ub, min_{A|B in 2|2} rank_{F_p}(M_{A|B}))`
    """
    if tensor.order != 4 or len(axis_indices) != 4:
        raise ValueError("order4_partition_rank_bounds_mod_p requires order 4 and 4 axis lists.")

    ranks_1v3: dict[int, int] = {}
    for mode in range(1, 5):
        mat = tensor.mode_flattening(mode, axis_indices=axis_indices)
        ranks_1v3[mode] = rank_mod_p(flint.nmod_mat([[x % p for x in r] for r in mat], p), p) if mat and mat[0] else 0

    ranks_2v2: dict[tuple[tuple[int, int], tuple[int, int]], int] = {}
    for rm, cm in BALANCED_2V2_CUTS:
        mat = tensor.matricization(rm, cm, axis_indices=axis_indices)
        ranks_2v2[(rm, cm)] = (
            rank_mod_p(flint.nmod_mat([[x % p for x in r] for r in mat], p), p) if mat and mat[0] else 0
        )

    analytic = exact_analytic_rank_data_mod_p(tensor, axis_indices, p)
    srank_ub = min(ranks_1v3.values())
    prank_ub = min(srank_ub, min(ranks_2v2.values()))
    return {
        "p": p,
        "prank_lower_bound": analytic["lovett_prank_lower_bound"],
        "prank_upper_bound": prank_ub,
        "srank_upper_bound": srank_ub,
        "flattening_ranks_1v3": ranks_1v3,
        "flattening_ranks_2v2": {f"{rm}|{cm}": rk for (rm, cm), rk in ranks_2v2.items()},
        "analytic": analytic,
    }


# =====================================================================
# 4. Native CaDiCaL DIMACS CNF F_2 SAT Oracle (with Independent Verifier)
# =====================================================================


def discover_cadical_binary() -> Path | None:
    """Locate `cadical` on PATH or bundled inside the active Lean 4 toolchain (`<lean --print-prefix>/bin`)."""
    on_path = shutil.which("cadical")
    if on_path:
        return Path(on_path)
    lean_bin = shutil.which("lean")
    if lean_bin:
        try:
            res = subprocess.run(
                [lean_bin, "--print-prefix"],
                capture_output=True,
                text=True,
                timeout=10,
                check=False,
            )
            if res.returncode == 0 and res.stdout.strip():
                prefix = Path(res.stdout.strip())
                for name in ("cadical.exe", "cadical"):
                    cand = prefix / "bin" / name
                    if cand.is_file():
                        return cand
        except OSError:
            pass
    return None


class _CNFBuilder:
    """Exact Tseitin DIMACS CNF encoder over F_2 (AND + arbitrary-arity XOR parity chains)."""

    def __init__(self) -> None:
        self.num_vars: int = 0
        self.clauses: list[tuple[int, ...]] = []

    def new_var(self) -> int:
        self.num_vars += 1
        return self.num_vars

    def add_clause(self, *lits: int) -> None:
        self.clauses.append(tuple(lits))

    def add_and(self, x: int, y: int) -> int:
        """Return fresh variable `z` constrained to `z <-> (x AND y)`."""
        z = self.new_var()
        self.add_clause(-x, -y, z)
        self.add_clause(x, -z)
        self.add_clause(y, -z)
        return z

    def _add_xor3_eq(self, a: int, b: int, c: int, target: int) -> None:
        """Constrain `a XOR b XOR c = target` (`target in {0, 1}`)."""
        if target == 0:
            self.add_clause(-a, -b, -c)
            self.add_clause(-a, b, c)
            self.add_clause(a, -b, c)
            self.add_clause(a, b, -c)
        else:
            self.add_clause(a, b, c)
            self.add_clause(a, -b, -c)
            self.add_clause(-a, b, -c)
            self.add_clause(-a, -b, c)

    def add_xor_eq(self, vars_list: Sequence[int], target: int) -> None:
        """Constrain `XOR(vars_list) = target (mod 2)`."""
        tgt = target & 1
        k = len(vars_list)
        if k == 0:
            if tgt == 1:
                v = self.new_var()
                self.add_clause(v)
                self.add_clause(-v)
            return
        if k == 1:
            self.add_clause(vars_list[0] if tgt == 1 else -vars_list[0])
            return
        if k == 2:
            a, b = vars_list[0], vars_list[1]
            if tgt == 0:
                self.add_clause(-a, b)
                self.add_clause(a, -b)
            else:
                self.add_clause(a, b)
                self.add_clause(-a, -b)
            return
        if k == 3:
            self._add_xor3_eq(vars_list[0], vars_list[1], vars_list[2], tgt)
            return
        # Chain into ternary XOR gates using fresh auxiliary variables
        cur = list(vars_list)
        while len(cur) > 3:
            a, b = cur[0], cur[1]
            t = self.new_var()
            # t = a XOR b  <=>  a XOR b XOR t = 0
            self._add_xor3_eq(a, b, t, 0)
            cur = [t, *cur[2:]]
        self._add_xor3_eq(cur[0], cur[1], cur[2], tgt)

    def add_lex_le(self, xs: Sequence[int], ys: Sequence[int], *, strict: bool = False) -> None:
        """Constrain bitvector `xs <=_lex ys` (or `xs <_lex ys` when `strict=True`), MSB first.

        Sound symmetry-breaking constraint eliminating `r!` summand permutation symmetries in
        `O(len(xs))` variables and clauses.
        """
        if len(xs) != len(ys):
            raise ValueError(f"Lex comparison length mismatch: {len(xs)} vs {len(ys)}")
        n = len(xs)
        if n == 0:
            if strict:
                v = self.new_var()
                self.add_clause(v)
                self.add_clause(-v)
            return

        # eq_prev = True means prefix [0..i-1] is equal so far
        eq_prev: int | None = None
        for i in range(n):
            x, y = xs[i], ys[i]
            # eq_prev -> (x -> y)  i.e.  (!eq_prev OR !x OR y)
            if eq_prev is None:
                self.add_clause(-x, y)
            else:
                self.add_clause(-eq_prev, -x, y)

            if i < n - 1 or strict:
                # eq_next <-> (eq_prev AND (x <-> y))
                eq_next = self.new_var()
                if eq_prev is None:
                    self.add_clause(-eq_next, -x, y)
                    self.add_clause(-eq_next, x, -y)
                    self.add_clause(eq_next, x, y)
                    self.add_clause(eq_next, -x, -y)
                else:
                    self.add_clause(-eq_next, eq_prev)
                    self.add_clause(-eq_next, -x, y)
                    self.add_clause(-eq_next, x, -y)
                    self.add_clause(eq_next, -eq_prev, x, y)
                    self.add_clause(eq_next, -eq_prev, -x, -y)
                eq_prev = eq_next
        if strict and eq_prev is not None:
            self.add_clause(-eq_prev)

    def add_rref_symmetry_breaking(self, rows: Sequence[Sequence[int]]) -> None:
        """Enforce Reduced Row Echelon Form (RREF) on an `r x W` binary factor matrix `rows`.

        Mathematical soundness (GL_r(F_2) quotient):
        Any rank-`<= r` bilinear sum `sum_{i=0}^{r-1} rows[i] (x) mate[i]` over F_2 can be
        transformed by an invertible `G in GL_r(F_2)` (`rows' = G * rows`, `mate' = G^{-T} * mate`)
        so that `rows'` is in unique Reduced Row Echelon Form:
          1. Nonzero rows have strictly increasing leading-1 (pivot) column indices `p_0 < p_1 < ...`.
          2. Every other row `k != i` has `0` in column `p_i`.
          3. Any all-zero rows appear at the bottom (and we may forbid them only when exact rank is fixed;
             here zero rows are permitted at the bottom so `<= r` remains 100% sound!).

        Eliminates the entire `|GL_r(F_2)|` basis symmetry group (e.g. `168x` for `r=3`, `9.99M x` for `r=5`).
        """
        r = len(rows)
        if r == 0:
            return
        w = len(rows[0])
        if w == 0 or r == 1:
            return

        # pref_nz[i][j] <-> OR_{c <= j} rows[i][c]  ("row i has a 1 at or before column j")
        pref_nz: list[list[int]] = []
        piv: list[list[int]] = []
        for i in range(r):
            p_row: list[int] = []
            piv_row: list[int] = []
            for j in range(w):
                x = rows[i][j]
                if j == 0:
                    p_row.append(x)
                    piv_row.append(x)
                else:
                    prev = p_row[j - 1]
                    cur = self.new_var()
                    # cur <-> prev OR x
                    self.add_clause(-prev, cur)
                    self.add_clause(-x, cur)
                    self.add_clause(prev, x, -cur)
                    p_row.append(cur)

                    # piv[i][j] <-> (!prev AND x)
                    pv = self.new_var()
                    self.add_clause(-pv, -prev)
                    self.add_clause(-pv, x)
                    self.add_clause(pv, prev, -x)
                    piv_row.append(pv)
            pref_nz.append(p_row)
            piv.append(piv_row)

        # 1. Strictly increasing pivot columns for consecutive rows (with zero rows allowed at bottom):
        #    If row i has a 1 at or before col j (pref_nz[i][j]), then row i-1 MUST have a 1 strictly before col j:
        #    - For j = 0: row i >= 1 cannot have a 1 in col 0 -> rows[i][0] = 0 (since row i-1 can't precede col 0)
        #    - For j >= 1: pref_nz[i][j] -> pref_nz[i-1][j-1]
        for i in range(1, r):
            for j in range(min(i, w)):
                self.add_clause(-rows[i][j])
            for j in range(i, w):
                self.add_clause(-pref_nz[i][j], pref_nz[i - 1][j - 1])

        # 2. RREF column clearing: if piv[i][j] is true, then rows[k][j] = 0 for all k != i.
        #    (Note: for k > i, condition 1 already forces rows[k][j] = 0; for k < i, this clears above pivots.)
        for i in range(1, r):
            for j in range(i, w):
                pv = piv[i][j]
                for k in range(i):
                    self.add_clause(-pv, -rows[k][j])


def exact_crossing_prank_f2_sat(
    n: int,
    r: int,
    s: int,
    *,
    symmetry_breaking: str = "full",
    timeout_sec: int = 30,
    cadical_bin: str | Path | None = None,
    proof_path: str | Path | None = None,
    proof_format: str = "lrat",
) -> dict[str, object]:
    """Exact F_2 SAT check for Naslund's crossing tensor `S_n = B + C` with `rank(B) <= r`, `rank(R(C)) <= s`.

    `symmetry_breaking` modes:
      - `"full"` (default): Simultaneous RREF on both blocks (`GL_r(F_2) x GL_s(F_2)` quotient)
        + `r == s` block-swap lex-ordering (`x2 <-> x3` invariance)
        + `Sym(n)` diagonal-orbit canonical pinning on row 0 (`a[0][0][0]` or off-diagonal `a[0][0][1]`,
          plus `Sym(n-1)` stabilizer pinning on `a[0][1][1]`).
      - `"rref"`: RREF on both blocks only.
      - `"lex"`: Lex-ordering on summands only.
      - `"none"`: No symmetry breaking.

    When `proof_path` is provided, CaDiCaL emits an independently checkable LRAT (`proof_format="lrat"`)
    or DRAT (`proof_format="drat"`) refutation proof on UNSAT.
    """
    cnf = _CNFBuilder()
    a = [[[cnf.new_var() for _ in range(n)] for _ in range(n)] for _ in range(r)]
    b = [[[cnf.new_var() for _ in range(n)] for _ in range(n)] for _ in range(r)]
    c = [[[cnf.new_var() for _ in range(n)] for _ in range(n)] for _ in range(s)]
    d = [[[cnf.new_var() for _ in range(n)] for _ in range(n)] for _ in range(s)]

    for x1 in range(n):
        for x2 in range(n):
            for x3 in range(n):
                for x4 in range(n):
                    tgt = 1 if (x1 == x4 and x2 == x3) else 0
                    terms = [cnf.add_and(a[i][x1][x2], b[i][x3][x4]) for i in range(r)]
                    terms += [cnf.add_and(c[j][x1][x3], d[j][x2][x4]) for j in range(s)]
                    cnf.add_xor_eq(terms, tgt)

    a_rows = [[a[i][x1][x2] for x1 in range(n) for x2 in range(n)] for i in range(r)]
    c_rows = [[c[j][x1][x3] for x1 in range(n) for x3 in range(n)] for j in range(s)]
    if symmetry_breaking in ("rref", "full"):
        cnf.add_rref_symmetry_breaking(a_rows)
        cnf.add_rref_symmetry_breaking(c_rows)
        if symmetry_breaking == "full":
            # 1. Block-swap symmetry when r == s (invariance under x2 <-> x3)
            if r == s and r > 0:
                cnf.add_lex_le(a_rows[0], c_rows[0])
            # 2. Sym(n) diagonal-orbit canonical pinning on the A-block (invariance under diagonal sigma in Sym(n))
            if n >= 2 and r >= 1:
                # If a[0][0][0] = 0, then NO row in A has any diagonal 1 (otherwise swapping (0 u) puts a 1 at col 0)
                for i in range(r):
                    for u in range(n):
                        cnf.add_clause(a[0][0][0], -a[i][u][u])
                # And if a[0][0][0] = 0 and a_rows[0] is nonzero, some off-diagonal (u, v) maps to (0, 1)
                for x1 in range(n):
                    for x2 in range(n):
                        if (x1, x2) not in ((0, 0), (0, 1)):
                            cnf.add_clause(a[0][0][0], a[0][0][1], -a[0][x1][x2])
                # 3. Sym(n-1) stabilizer of 0: if a[0][0][0] = 1 and a[0] has any other diagonal 1, map it to (1, 1)
                if n >= 3:
                    for u in range(2, n):
                        cnf.add_clause(-a[0][0][0], a[0][1][1], -a[0][u][u])
    elif symmetry_breaking == "lex":
        for i in range(r - 1):
            cnf.add_lex_le(a_rows[i], a_rows[i + 1])
        for j in range(s - 1):
            cnf.add_lex_le(c_rows[j], c_rows[j + 1])
    elif symmetry_breaking != "none":
        raise ValueError(f"Unknown symmetry_breaking mode: {symmetry_breaking!r}")

    t0 = time.perf_counter_ns()
    status, model = solve_dimacs_cnf(
        cnf.num_vars,
        cnf.clauses,
        timeout_sec=timeout_sec,
        cadical_bin=cadical_bin,
        proof_path=proof_path,
        proof_format=proof_format,
    )
    elapsed_ms = int((time.perf_counter_ns() - t0) // 1_000_000)

    verified = False
    if status == "SAT" and model is not None:
        ok = True
        for x1 in range(n):
            for x2 in range(n):
                for x3 in range(n):
                    for x4 in range(n):
                        lhs = sum(
                            (1 if model.get(a[i][x1][x2], 0) else 0)
                            * (1 if model.get(b[i][x3][x4], 0) else 0)
                            for i in range(r)
                        ) + sum(
                            (1 if model.get(c[j][x1][x3], 0) else 0)
                            * (1 if model.get(d[j][x2][x4], 0) else 0)
                            for j in range(s)
                        )
                        if (lhs & 1) != (1 if (x1 == x4 and x2 == x3) else 0):
                            ok = False
                            break
        verified = ok

    out: dict[str, object] = {
        "n": n,
        "r": r,
        "s": s,
        "sum": r + s,
        "symmetry_breaking": symmetry_breaking,
        "status": status,
        "verified": verified,
        "elapsed_ms": elapsed_ms,
        "num_vars": cnf.num_vars,
        "num_clauses": len(cnf.clauses),
    }
    if proof_path is not None and status == "UNSAT":
        pp = Path(proof_path)
        if pp.is_file():
            raw_bytes = pp.read_bytes()
            out["proof_path"] = str(pp)
            out["proof_format"] = proof_format
            out["proof_bytes"] = len(raw_bytes)
            out["proof_sha256"] = hashlib.sha256(raw_bytes).hexdigest()
    return out


def _lrat_has_negative_hint(proof_path: Path) -> bool:
    """Return True if an ASCII LRAT file contains any negative hint ID (RAT step)."""
    with proof_path.open("r", encoding="utf-8", errors="replace") as fh:
        for raw in fh:
            toks = raw.split()
            if len(toks) < 2 or toks[1] == "d":
                continue
            # Format: <id> <lits...> 0 <hints...> 0
            try:
                sep = toks.index("0", 1)
            except ValueError:
                continue
            for htok in toks[sep + 1 :]:
                if htok == "0":
                    break
                if htok.startswith("-"):
                    return True
    return False


def build_crossing_prank_cnf(
    n: int,
    r: int,
    s: int,
    *,
    symmetry_breaking: str = "full",
) -> tuple[int, list[tuple[int, ...]]]:
    """Build the exact DIMACS CNF `(num_vars, clauses)` for Naslund's crossing tensor `S_n`."""
    cnf = _CNFBuilder()
    a = [[[cnf.new_var() for _ in range(n)] for _ in range(n)] for _ in range(r)]
    b = [[[cnf.new_var() for _ in range(n)] for _ in range(n)] for _ in range(r)]
    c = [[[cnf.new_var() for _ in range(n)] for _ in range(n)] for _ in range(s)]
    d = [[[cnf.new_var() for _ in range(n)] for _ in range(n)] for _ in range(s)]

    for x1 in range(n):
        for x2 in range(n):
            for x3 in range(n):
                for x4 in range(n):
                    tgt = 1 if (x1 == x4 and x2 == x3) else 0
                    terms = [cnf.add_and(a[i][x1][x2], b[i][x3][x4]) for i in range(r)]
                    terms += [cnf.add_and(c[j][x1][x3], d[j][x2][x4]) for j in range(s)]
                    cnf.add_xor_eq(terms, tgt)

    a_rows = [[a[i][x1][x2] for x1 in range(n) for x2 in range(n)] for i in range(r)]
    c_rows = [[c[j][x1][x3] for x1 in range(n) for x3 in range(n)] for j in range(s)]
    if symmetry_breaking in ("rref", "full"):
        cnf.add_rref_symmetry_breaking(a_rows)
        cnf.add_rref_symmetry_breaking(c_rows)
        if symmetry_breaking == "full":
            if r == s and r > 0:
                cnf.add_lex_le(a_rows[0], c_rows[0])
            if n >= 2 and r >= 1:
                for i in range(r):
                    for u in range(n):
                        cnf.add_clause(a[0][0][0], -a[i][u][u])
                for x1 in range(n):
                    for x2 in range(n):
                        if (x1, x2) not in ((0, 0), (0, 1)):
                            cnf.add_clause(a[0][0][0], a[0][0][1], -a[0][x1][x2])
                if n >= 3:
                    for u in range(2, n):
                        cnf.add_clause(-a[0][0][0], a[0][1][1], -a[0][u][u])
    elif symmetry_breaking == "lex":
        for i in range(r - 1):
            cnf.add_lex_le(a_rows[i], a_rows[i + 1])
        for j in range(s - 1):
            cnf.add_lex_le(c_rows[j], c_rows[j + 1])
    elif symmetry_breaking != "none":
        raise ValueError(f"Unknown symmetry_breaking mode: {symmetry_breaking!r}")
    return cnf.num_vars, cnf.clauses


def build_order3_slice_rank_cnf(
    tensor_f2: Sequence[Sequence[Sequence[int]]],
    r1: int,
    r2: int,
    r3: int,
) -> tuple[int, list[tuple[int, ...]]]:
    """Build the exact DIMACS CNF `(num_vars, clauses)` for an `(r1, r2, r3)` order-3 slice decomposition."""
    n1 = len(tensor_f2)
    n2 = len(tensor_f2[0]) if n1 else 0
    n3 = len(tensor_f2[0][0]) if n2 else 0
    cnf = _CNFBuilder()
    u1 = [[cnf.new_var() for _ in range(n1)] for _ in range(r1)]
    m1 = [[[cnf.new_var() for _ in range(n3)] for _ in range(n2)] for _ in range(r1)]
    u2 = [[cnf.new_var() for _ in range(n2)] for _ in range(r2)]
    m2 = [[[cnf.new_var() for _ in range(n3)] for _ in range(n1)] for _ in range(r2)]
    u3 = [[cnf.new_var() for _ in range(n3)] for _ in range(r3)]
    m3 = [[[cnf.new_var() for _ in range(n2)] for _ in range(n1)] for _ in range(r3)]

    for i in range(n1):
        for j in range(n2):
            for k in range(n3):
                prods: list[int] = []
                for t in range(r1):
                    prods.append(cnf.add_and(u1[t][i], m1[t][j][k]))
                for t in range(r2):
                    prods.append(cnf.add_and(u2[t][j], m2[t][i][k]))
                for t in range(r3):
                    prods.append(cnf.add_and(u3[t][k], m3[t][i][j]))
                cnf.add_xor_eq(prods, int(tensor_f2[i][j][k]) & 1)
    return cnf.num_vars, cnf.clauses


def solve_dimacs_cnf(
    num_vars: int,
    clauses: Sequence[tuple[int, ...]],
    *,
    timeout_sec: int = 30,
    cadical_bin: str | Path | None = None,
    proof_path: str | Path | None = None,
    proof_format: str = "lrat",
    rup_only: bool = False,
) -> tuple[str, dict[int, int] | None]:
    """Solve a DIMACS CNF instance via native `cadical` (`exit 10` = SAT, `exit 20` = UNSAT).

    When `proof_path` is provided, CaDiCaL writes an ASCII LRAT (`proof_format="lrat"`) or
    DRAT (`proof_format="drat"`) proof artifact for independent UNSAT checking.
    When `rup_only=True` with `proof_format="lrat"`, disables RAT-emitting inprocessing
    (falling back once to `--plain` if a negative hint ID still appears).
    """
    binary = Path(cadical_bin) if cadical_bin is not None else discover_cadical_binary()
    if binary is None or not binary.is_file():
        raise FileNotFoundError("CaDiCaL binary not found on PATH or inside Lean 4 toolchain.")

    lines = [f"p cnf {max(num_vars, 1)} {len(clauses)}"]
    for cl in clauses:
        lines.append(" ".join(str(x) for x in cl) + " 0")
    cnf_text = "\n".join(lines) + "\n"

    with tempfile.TemporaryDirectory(prefix="nilplie_sat_") as td:
        cnf_path = Path(td) / "problem.cnf"
        cnf_path.write_text(cnf_text, encoding="ascii", newline="\n")

        def _invoke(extra_flags: list[str]) -> tuple[str, dict[int, int] | None]:
            cmd = [str(binary), "-q", *extra_flags]
            if proof_path is not None:
                pp = Path(proof_path)
                pp.parent.mkdir(parents=True, exist_ok=True)
                fmt = proof_format.strip().lower()
                if fmt == "lrat":
                    cmd.extend(["--lrat=true", "--binary=false", str(cnf_path), str(pp)])
                elif fmt == "drat":
                    cmd.extend(["--binary=false", str(cnf_path), str(pp)])
                else:
                    raise ValueError(f"Unsupported proof_format: {proof_format!r} (expected 'lrat' or 'drat').")
            else:
                cmd.append(str(cnf_path))
            try:
                res = subprocess.run(
                    cmd,
                    capture_output=True,
                    text=True,
                    timeout=timeout_sec,
                    check=False,
                )
            except subprocess.TimeoutExpired:
                return "TIMEOUT", None
            if res.returncode == 20:
                return "UNSAT", None
            if res.returncode == 10:
                model: dict[int, int] = {}
                for line in res.stdout.splitlines():
                    s = line.strip()
                    if s.startswith("v ") or s == "v":
                        for tok in s[1:].split():
                            lit = int(tok)
                            if lit == 0:
                                continue
                            model[abs(lit)] = 1 if lit > 0 else 0
                return "SAT", model
            return f"ERROR_{res.returncode}", None

        if proof_path is not None and rup_only:
            fmt = proof_format.strip().lower()
            if fmt != "lrat":
                raise ValueError("rup_only=True requires proof_format='lrat'.")
            flags = [
                "--elim=false",
                "--block=false",
                "--cover=false",
                "--condition=false",
            ]
            status, model = _invoke(flags)
            pp = Path(proof_path)
            if status == "UNSAT" and pp.is_file() and _lrat_has_negative_hint(pp):
                status, model = _invoke(["--plain"])
                if status == "UNSAT" and pp.is_file() and _lrat_has_negative_hint(pp):
                    raise ValueError(
                        f"CaDiCaL emitted a RAT step (negative hint ID) even with --plain: {pp}"
                    )
            return status, model

        return _invoke([])


def _check_order3_slice_rank_r_f2_sat(
    tensor_f2: Sequence[Sequence[Sequence[int]]],
    r1: int,
    r2: int,
    r3: int,
    *,
    timeout_sec: int = 30,
    cadical_bin: str | Path | None = None,
) -> tuple[str, dict[str, Any] | None]:
    """Test whether an n1 x n2 x n3 F_2 tensor admits a slice-rank decomposition with
    exactly `(r1, r2, r3)` slices along modes `(1, 2, 3)`. Independently verifies any SAT witness.
    """
    n1 = len(tensor_f2)
    n2 = len(tensor_f2[0]) if n1 else 0
    n3 = len(tensor_f2[0][0]) if n2 else 0

    cnf = _CNFBuilder()
    # Mode 1 terms: u1[t][i] * M1[t][j][k]
    u1 = [[cnf.new_var() for _ in range(n1)] for _ in range(r1)]
    m1 = [[[cnf.new_var() for _ in range(n3)] for _ in range(n2)] for _ in range(r1)]
    # Mode 2 terms: u2[t][j] * M2[t][i][k]
    u2 = [[cnf.new_var() for _ in range(n2)] for _ in range(r2)]
    m2 = [[[cnf.new_var() for _ in range(n3)] for _ in range(n1)] for _ in range(r2)]
    # Mode 3 terms: u3[t][k] * M3[t][i][j]
    u3 = [[cnf.new_var() for _ in range(n3)] for _ in range(r3)]
    m3 = [[[cnf.new_var() for _ in range(n2)] for _ in range(n1)] for _ in range(r3)]

    for i in range(n1):
        for j in range(n2):
            for k in range(n3):
                prods: list[int] = []
                for t in range(r1):
                    prods.append(cnf.add_and(u1[t][i], m1[t][j][k]))
                for t in range(r2):
                    prods.append(cnf.add_and(u2[t][j], m2[t][i][k]))
                for t in range(r3):
                    prods.append(cnf.add_and(u3[t][k], m3[t][i][j]))
                cnf.add_xor_eq(prods, int(tensor_f2[i][j][k]) & 1)

    status, model = solve_dimacs_cnf(cnf.num_vars, cnf.clauses, timeout_sec=timeout_sec, cadical_bin=cadical_bin)
    if status != "SAT" or model is None:
        return status, None

    # Extract and INDEPENDENTLY verify the decomposition over F_2!
    def _val(v: int) -> int:
        return model.get(v, 0) & 1

    terms_1 = [
        ([_val(u1[t][i]) for i in range(n1)], [[_val(m1[t][j][k]) for k in range(n3)] for j in range(n2)])
        for t in range(r1)
    ]
    terms_2 = [
        ([_val(u2[t][j]) for j in range(n2)], [[_val(m2[t][i][k]) for k in range(n3)] for i in range(n1)])
        for t in range(r2)
    ]
    terms_3 = [
        ([_val(u3[t][k]) for k in range(n3)], [[_val(m3[t][i][j]) for j in range(n2)] for i in range(n1)])
        for t in range(r3)
    ]

    for i in range(n1):
        for j in range(n2):
            for k in range(n3):
                acc = 0
                for u, mat in terms_1:
                    acc ^= u[i] & mat[j][k]
                for u, mat in terms_2:
                    acc ^= u[j] & mat[i][k]
                for u, mat in terms_3:
                    acc ^= u[k] & mat[i][j]
                if acc != (int(tensor_f2[i][j][k]) & 1):
                    raise RuntimeError("SAT witness failed independent F_2 verification!")

    return "SAT", {
        "split": (r1, r2, r3),
        "mode1_terms": terms_1,
        "mode2_terms": terms_2,
        "mode3_terms": terms_3,
    }


def exact_order3_slice_rank_f2_sat(
    tensor_f2: Sequence[Sequence[Sequence[int]]],
    *,
    max_rank: int | None = None,
    timeout_sec: int = 30,
    cadical_bin: str | Path | None = None,
) -> dict[str, Any]:
    """Compute exact F_2 slice rank of a small order-3 tensor via native CaDiCaL SAT solving."""
    t0 = time.perf_counter_ns()
    n1 = len(tensor_f2)
    n2 = len(tensor_f2[0]) if n1 else 0
    n3 = len(tensor_f2[0][0]) if n2 else 0
    if all((int(tensor_f2[i][j][k]) & 1) == 0 for i in range(n1) for j in range(n2) for k in range(n3)):
        return {"exact_slice_rank": 0, "witness": {"split": (0, 0, 0)}, "status": "EXACT", "elapsed_ms": 0}

    ub = min(n1, n2, n3) if max_rank is None else min(max_rank, n1, n2, n3)
    for r in range(1, ub + 1):
        any_timeout = False
        for r1 in range(r + 1):
            for r2 in range(r - r1 + 1):
                r3 = r - r1 - r2
                st, wit = _check_order3_slice_rank_r_f2_sat(
                    tensor_f2, r1, r2, r3, timeout_sec=timeout_sec, cadical_bin=cadical_bin
                )
                if st == "SAT" and wit is not None:
                    return {
                        "exact_slice_rank": r,
                        "witness": wit,
                        "status": "EXACT",
                        "elapsed_ms": int((time.perf_counter_ns() - t0) // 1_000_000),
                    }
                if st != "UNSAT":
                    any_timeout = True
        if any_timeout:
            return {
                "exact_slice_rank": None,
                "lower_bound": r,
                "status": "TIMEOUT",
                "elapsed_ms": int((time.perf_counter_ns() - t0) // 1_000_000),
            }
    return {
        "exact_slice_rank": None,
        "lower_bound": ub + 1,
        "status": "LOWER_BOUND_ONLY",
        "elapsed_ms": int((time.perf_counter_ns() - t0) // 1_000_000),
    }



def _check_order4_partition_signature_f2_sat(
    tensor_f2: Sequence[Sequence[Sequence[Sequence[int]]]],
    counts_by_cut: Sequence[int],
    *,
    timeout_sec: int = 30,
    cadical_bin: str | Path | None = None,
) -> tuple[str, dict[str, Any] | None]:
    """Test whether an order-4 F_2 tensor admits a partition-rank decomposition with `counts_by_cut[c]`
    terms along `ORDER4_BIPARTITIONS[c]` (`c = 0..6`). Independently verifies any SAT witness over F_2.
    """
    if len(counts_by_cut) != 7:
        raise ValueError("counts_by_cut must have length 7 matching ORDER4_BIPARTITIONS.")
    dims = (
        len(tensor_f2),
        len(tensor_f2[0]),
        len(tensor_f2[0][0]),
        len(tensor_f2[0][0][0]),
    )
    cnf = _CNFBuilder()

    # For each bipartition (A, B) and each term t, allocate factor variables indexed by tuples over A and B
    cut_vars: list[list[tuple[dict[tuple[int, ...], int], dict[tuple[int, ...], int]]]] = []
    for cut_idx, (a_modes, b_modes) in enumerate(ORDER4_BIPARTITIONS):
        a_tuples = list(itertools.product(*(range(dims[m]) for m in a_modes)))
        b_tuples = list(itertools.product(*(range(dims[m]) for m in b_modes)))
        terms_for_cut: list[tuple[dict[tuple[int, ...], int], dict[tuple[int, ...], int]]] = []
        for _ in range(counts_by_cut[cut_idx]):
            va = {at: cnf.new_var() for at in a_tuples}
            vb = {bt: cnf.new_var() for bt in b_tuples}
            terms_for_cut.append((va, vb))
        cut_vars.append(terms_for_cut)

    for coords in itertools.product(*(range(d) for d in dims)):
        prods: list[int] = []
        for cut_idx, (a_modes, b_modes) in enumerate(ORDER4_BIPARTITIONS):
            a_key = tuple(coords[m] for m in a_modes)
            b_key = tuple(coords[m] for m in b_modes)
            for va, vb in cut_vars[cut_idx]:
                prods.append(cnf.add_and(va[a_key], vb[b_key]))
        target = int(tensor_f2[coords[0]][coords[1]][coords[2]][coords[3]]) & 1
        cnf.add_xor_eq(prods, target)

    status, model = solve_dimacs_cnf(cnf.num_vars, cnf.clauses, timeout_sec=timeout_sec, cadical_bin=cadical_bin)
    if status != "SAT" or model is None:
        return status, None

    def _val(v: int) -> int:
        return model.get(v, 0) & 1

    extracted: list[dict[str, Any]] = []
    for cut_idx, (a_modes, b_modes) in enumerate(ORDER4_BIPARTITIONS):
        for va, vb in cut_vars[cut_idx]:
            a_map = {k: _val(v) for k, v in va.items() if _val(v)}
            b_map = {k: _val(v) for k, v in vb.items() if _val(v)}
            extracted.append({"cut": (a_modes, b_modes), "left": a_map, "right": b_map})

    # Independent pure-Python F_2 verification of the full order-4 tensor!
    for coords in itertools.product(*(range(d) for d in dims)):
        acc = 0
        for term in extracted:
            a_modes, b_modes = term["cut"]
            a_key = tuple(coords[m] for m in a_modes)
            b_key = tuple(coords[m] for m in b_modes)
            if a_key in term["left"] and b_key in term["right"]:
                acc ^= 1
        expected = int(tensor_f2[coords[0]][coords[1]][coords[2]][coords[3]]) & 1
        if acc != expected:
            raise RuntimeError("Order-4 SAT partition witness failed independent F_2 verification!")

    return "SAT", {"counts_by_cut": tuple(counts_by_cut), "terms": extracted}


def _compositions(total: int, k: int) -> list[tuple[int, ...]]:
    if k == 1:
        return [(total,)]
    out: list[tuple[int, ...]] = []
    for first in range(total + 1):
        for rest in _compositions(total - first, k - 1):
            out.append((first, *rest))
    return out


def _s3_orbit_representatives(sigs: Sequence[tuple[int, ...]]) -> list[tuple[int, ...]]:
    """Deduplicate 7-cut partition signatures modulo S_3 permuting modes {0, 1, 2}."""
    pair_to_idx = {frozenset((0, 1)): 4, frozenset((0, 2)): 5, frozenset((1, 2)): 6}
    perms = [
        (
            p[0],
            p[1],
            p[2],
            3,
            pair_to_idx[frozenset((p[0], p[1]))],
            pair_to_idx[frozenset((p[0], p[2]))],
            pair_to_idx[frozenset((p[1], p[2]))],
        )
        for p in itertools.permutations((0, 1, 2))
    ]
    seen: set[tuple[int, ...]] = set()
    out: list[tuple[int, ...]] = []
    for sig in sigs:
        canon = min(tuple(sig[pm[i]] for i in range(7)) for pm in perms)
        if canon not in seen:
            seen.add(canon)
            out.append(canon)
    return out


def exact_order4_partition_rank_f2_sat(
    tensor_f2: Sequence[Sequence[Sequence[Sequence[int]]]],
    *,
    max_rank: int = 3,
    allow_balanced_2v2: bool = True,
    symmetric_first_three_modes: bool = False,
    timeout_sec: int = 30,
    cadical_bin: str | Path | None = None,
) -> dict[str, Any]:
    """Compute exact F_2 partition rank (or slice rank when `allow_balanced_2v2=False`) of a small
    order-4 tensor via native CaDiCaL SAT solving with independent pure-Python verification.

    Set `symmetric_first_three_modes=True` when the tensor is symmetric/alternating under S_3
    on modes `(0, 1, 2)` (all k=3 hypergraph tensors over F_2) for an exact ~5x orbit speedup.
    """
    t0 = time.perf_counter_ns()
    dims = (
        len(tensor_f2),
        len(tensor_f2[0]),
        len(tensor_f2[0][0]),
        len(tensor_f2[0][0][0]),
    )
    if all(
        (int(tensor_f2[i][j][k][l]) & 1) == 0
        for i in range(dims[0])
        for j in range(dims[1])
        for k in range(dims[2])
        for l in range(dims[3])
    ):
        return {
            "exact_rank": 0,
            "mode": "partition_rank" if allow_balanced_2v2 else "slice_rank",
            "status": "EXACT",
            "witness": {"counts_by_cut": (0,) * 7, "terms": []},
            "elapsed_ms": 0,
        }

    n_cuts = 7 if allow_balanced_2v2 else 4
    for r in range(1, max_rank + 1):
        any_timeout = False
        raw_sigs = [
            comp if n_cuts == 7 else (*comp, 0, 0, 0)
            for comp in _compositions(r, n_cuts)
        ]
        sigs = _s3_orbit_representatives(raw_sigs) if symmetric_first_three_modes else raw_sigs
        for sig in sigs:
            st, wit = _check_order4_partition_signature_f2_sat(
                tensor_f2, sig, timeout_sec=timeout_sec, cadical_bin=cadical_bin
            )
            if st == "SAT" and wit is not None:
                return {
                    "exact_rank": r,
                    "mode": "partition_rank" if allow_balanced_2v2 else "slice_rank",
                    "status": "EXACT",
                    "witness": wit,
                    "elapsed_ms": int((time.perf_counter_ns() - t0) // 1_000_000),
                }
            if st != "UNSAT":
                any_timeout = True
        if any_timeout:
            return {
                "exact_rank": None,
                "lower_bound": r,
                "mode": "partition_rank" if allow_balanced_2v2 else "slice_rank",
                "status": "TIMEOUT",
                "elapsed_ms": int((time.perf_counter_ns() - t0) // 1_000_000),
            }
    return {
        "exact_rank": None,
        "lower_bound": max_rank + 1,
        "mode": "partition_rank" if allow_balanced_2v2 else "slice_rank",
        "status": "LOWER_BOUND_ONLY",
        "elapsed_ms": int((time.perf_counter_ns() - t0) // 1_000_000),
    }



# =====================================================================
# 5. Exact Structural Classification of the k=3 Hypergraph Twist Hierarchy
# =====================================================================


def classify_k3_twist_tier(
    hmodel: HypergraphLieModel,
    twist_tensor: IntegralStructureTensor,
    *,
    p: int = 2,
    std_mode4_profile: dict[int, int] | None = None,
    std_contraction_profile: dict[tuple[tuple[int, int], ...], int] | None = None,
    check_analytic_rank: bool = False,
) -> dict[str, Any]:
    """Classify a twisted integral 3-form `twist_tensor` of a 3-uniform hypergraph `hmodel` into the
    exact 5-tier integral separation hierarchy at prime `p`:

      - `tier0_1v3_caught`:               1-shadow defect `delta_1 > 0` (1-vs-3 SNF torsion)
      - `tier1_2v2_caught`:               `delta_1 == 0` and 2-shadow defect `delta_2 > 0` (balanced 2|2 SNF torsion)
      - `tier2_7flat_blind_mode4_sep`:    `delta_1 == delta_2 == 0` (all 7 SNFs match T_H), separated by mode-4 slice profile
      - `tier3_mode4_blind_contraction_sep`: all 7 SNFs AND mode-4 slice profile match T_H, separated by 4-partite contraction
      - `tier4_contraction_blind`:        all 7 SNFs, mode-4 slice profile, AND 4-partite contraction match T_H
    """
    sh1_q = len(hmodel.non_isolated_vertices)
    sh2_q = _shadow2_count(hmodel.hyperedges)
    d1, d2 = shadow_defects_mod_p(twist_tensor, hmodel.v_indices, hmodel.e_indices, p, sh1_q=sh1_q, sh2_q=sh2_q)

    result: dict[str, Any] = {
        "p": p,
        "sh1_q": sh1_q,
        "sh2_q": sh2_q,
        "delta_1": d1,
        "delta_2": d2,
    }
    if d1 > 0:
        result["tier"] = "tier0_1v3_caught"
        return result
    if d2 > 0:
        result["tier"] = "tier1_2v2_caught"
        return result

    s_prof = (
        std_mode4_profile
        if std_mode4_profile is not None
        else tensor_mode4_slice_rank_profile_mod_p(hmodel.tensor, hmodel.v_indices, hmodel.e_indices, p)
    )
    t_prof = tensor_mode4_slice_rank_profile_mod_p(twist_tensor, hmodel.v_indices, hmodel.e_indices, p)
    if t_prof != s_prof:
        result["tier"] = "tier2_7flat_blind_mode4_sep"
        result["std_mode4_profile"] = s_prof
        result["twist_mode4_profile"] = t_prof
        return result

    s_cont = (
        std_contraction_profile
        if std_contraction_profile is not None
        else four_partite_contraction_profile_mod_p(hmodel.tensor, hmodel.v_indices, hmodel.e_indices, p)
    )
    t_cont = four_partite_contraction_profile_mod_p(twist_tensor, hmodel.v_indices, hmodel.e_indices, p)
    if check_analytic_rank:
        axes = [hmodel.v_indices, hmodel.v_indices, hmodel.v_indices, hmodel.e_indices]
        std_ar = exact_analytic_rank_data_mod_p(hmodel.tensor, axes, p)
        tw_ar = exact_analytic_rank_data_mod_p(twist_tensor, axes, p)
        result["std_analytic"] = std_ar
        result["twist_analytic"] = tw_ar
        result["analytic_rank_blind"] = std_ar["zero_count"] == tw_ar["zero_count"]

    if t_cont != s_cont:
        result["tier"] = "tier3_mode4_blind_contraction_sep"
        return result

    result["tier"] = "tier4_contraction_blind"
    return result


def _enumerate_bad_link_quads_and_disjoint_triples(
    hmodel: HypergraphLieModel,
    *,
    cap_link_quads: int | None = None,
    only_first_disjoint: bool = False,
    include_quad_probe_fallback: bool = False,
) -> list[tuple[str, tuple[int, ...]]]:
    """Enumerate all bad-link-quad (`{2K_2, P_4, C_4}` in Link_H(v)) and disjoint-triple (`2K_3`)
    twist targets for a 3-uniform hypergraph.
    """
    from nilplie.census import _find_bad_quads_for_graph

    n = hmodel.n
    cands: list[tuple[str, tuple[int, ...]]] = []
    seen: set[tuple[str, tuple[int, ...]]] = set()

    for v in range(n):
        link_edges = [tuple(x for x in he if x != v) for he in hmodel.hyperedges if v in he]
        if len(link_edges) < 2:
            continue
        for qkind, quad in _find_bad_quads_for_graph(n, [(e[0], e[1]) for e in link_edges]):
            key = (f"link_{qkind}", quad)
            if key not in seen:
                seen.add(key)
                cands.append(key)
            if cap_link_quads is not None and len(cands) >= cap_link_quads:
                break
        if cap_link_quads is not None and len(cands) >= cap_link_quads:
            break

    if n >= 6:
        for e1, e2 in itertools.combinations(hmodel.hyperedges, 2):
            if set(e1).isdisjoint(e2):
                sext = (e1[0], e1[1], e1[2], e2[0], e2[1], e2[2])
                key = ("disjoint_2K3", sext)
                if key not in seen:
                    seen.add(key)
                    cands.append(key)
                if only_first_disjoint:
                    break

    if include_quad_probe_fallback and not cands:
        for quad in itertools.combinations(range(n), 4):
            key = ("quad_probe", quad)
            if key not in seen:
                seen.add(key)
                cands.append(key)
            if len(cands) >= 10:
                break

    return cands


def classify_k3_hypergraph_census(
    census_rows: Sequence[dict[str, Any]],
    *,
    max_edges: int = 6,
    p: int = 2,
    d: int = 2,
    check_analytic_on_tier3: bool = True,
) -> dict[str, Any]:
    """Run the exact 2-shadow-defect + 4-partite-contraction structural classifier across the
    complete n <= 6 3-uniform hypergraph census (`2,177` hypergraphs).

    Produces BOTH:
      1. `v030_parity`: exact reproduction of the v0.3.0 `48` balanced-2|2-caught vs. `159`
         7-flattening-blind split using ONLY the algebraic 2-shadow defect `delta_2 > 0`
         (zero SNF computations), verifying 100% agreement across all 2,177 rows.
      2. `full_hierarchy`: uncapped classification of every hypergraph with `n >= 5, 2 <= m <= max_edges`
         into the exact structural partition (link-threshold+intersecting vs. purely 2|2-caught vs.
         admitting 7-flattening-blind Tier-2 vs. admitting Tier-3 flattening-blind + mode-4-slice-blind
         + analytic-rank-blind twists separated ONLY by 4-partite contraction!).
    """
    t0 = time.perf_counter_ns()
    v030_exact_matches = 0
    v030_mismatches: list[str] = []
    v030_caught_repro = 0
    v030_blind_repro = 0

    full_buckets: Counter[str] = Counter()
    purely_2v2_caught_ids: list[str] = []
    tier3_witnesses: list[dict[str, Any]] = []
    twist_tier_counts: Counter[str] = Counter()
    in_scope_count = 0

    for row in census_rows:
        cid = str(row["canon_id"])
        k, n, edges = decode_hypergraph_canon(cid)
        m = len(edges)
        if n < 5 or m < 2 or m > max_edges:
            # Verify out-of-scope rows match v0.3.0 False/False flags if present
            if "caught_by_2v2_only" in row and "seven_flattening_blind_twist" in row:
                if not row["caught_by_2v2_only"] and not row["seven_flattening_blind_twist"]:
                    v030_exact_matches += 1
                else:
                    v030_mismatches.append(cid)
            continue

        in_scope_count += 1
        hm = from_hypergraph(n, edges, k=k, name=cid)
        sh1_q = len(hm.non_isolated_vertices)
        sh2_q = _shadow2_count(hm.hyperedges)
        std_mode4 = tensor_mode4_slice_rank_profile_mod_p(hm.tensor, hm.v_indices, hm.e_indices, p)
        std_cont: dict[tuple[tuple[int, int], ...], int] | None = None

        # --- Pass A: Exact v0.3.0 parity verification via pure 2-shadow defect ---
        if "caught_by_2v2_only" in row and "seven_flattening_blind_twist" in row:
            cands_v030 = _enumerate_bad_link_quads_and_disjoint_triples(
                hm, cap_link_quads=24, only_first_disjoint=True, include_quad_probe_fallback=True
            )
            c_flag = False
            b_flag = False
            for fam, verts in cands_v030:
                tw = (
                    hypergraph_disjoint_triple_twist(hm, verts, d=d)  # type: ignore[arg-type]
                    if fam == "disjoint_2K3"
                    else hypergraph_link_quad_twist(hm, verts, d=d)  # type: ignore[arg-type]
                )
                d1, d2 = shadow_defects_mod_p(tw, hm.v_indices, hm.e_indices, p, sh1_q=sh1_q, sh2_q=sh2_q)
                if d1 > 0:
                    continue
                if d2 > 0:
                    c_flag = True
                    continue
                if tensor_mode4_slice_rank_profile_mod_p(tw, hm.v_indices, hm.e_indices, p) != std_mode4:
                    b_flag = True
                    break
            if c_flag:
                v030_caught_repro += 1
            if b_flag:
                v030_blind_repro += 1
            if c_flag == bool(row["caught_by_2v2_only"]) and b_flag == bool(row["seven_flattening_blind_twist"]):
                v030_exact_matches += 1
            else:
                v030_mismatches.append(cid)

        # --- Pass B: Full uncapped structural hierarchy ---
        cands_full = _enumerate_bad_link_quads_and_disjoint_triples(
            hm, cap_link_quads=None, only_first_disjoint=False, include_quad_probe_fallback=False
        )
        if not cands_full:
            full_buckets["link_threshold_and_intersecting"] += 1
            continue

        has_t1 = False
        has_t2 = False
        has_t3 = False
        for fam, verts in cands_full:
            tw = (
                hypergraph_disjoint_triple_twist(hm, verts, d=d)  # type: ignore[arg-type]
                if fam == "disjoint_2K3"
                else hypergraph_link_quad_twist(hm, verts, d=d)  # type: ignore[arg-type]
            )
            d1, d2 = shadow_defects_mod_p(tw, hm.v_indices, hm.e_indices, p, sh1_q=sh1_q, sh2_q=sh2_q)
            if d1 > 0:
                twist_tier_counts["tier0_1v3_caught"] += 1
                continue
            if d2 > 0:
                twist_tier_counts["tier1_2v2_caught"] += 1
                has_t1 = True
                continue
            tw_prof = tensor_mode4_slice_rank_profile_mod_p(tw, hm.v_indices, hm.e_indices, p)
            if tw_prof != std_mode4:
                twist_tier_counts["tier2_7flat_blind_mode4_sep"] += 1
                has_t2 = True
                continue
            if std_cont is None:
                std_cont = four_partite_contraction_profile_mod_p(hm.tensor, hm.v_indices, hm.e_indices, p)
            tw_cont = four_partite_contraction_profile_mod_p(tw, hm.v_indices, hm.e_indices, p)
            if tw_cont != std_cont:
                twist_tier_counts["tier3_mode4_blind_contraction_sep"] += 1
                has_t3 = True
                entry: dict[str, Any] = {
                    "canon_id": cid,
                    "n": n,
                    "m": m,
                    "family": fam,
                    "vertices": list(verts),
                }
                if check_analytic_on_tier3:
                    axes = [hm.v_indices, hm.v_indices, hm.v_indices, hm.e_indices]
                    std_ar = exact_analytic_rank_data_mod_p(hm.tensor, axes, p)
                    tw_ar = exact_analytic_rank_data_mod_p(tw, axes, p)
                    entry["analytic_rank_blind"] = std_ar["zero_count"] == tw_ar["zero_count"]
                    entry["zero_count"] = std_ar["zero_count"]
                    entry["total_points"] = std_ar["total_points"]
                    entry["lovett_prank_lower_bound"] = std_ar["lovett_prank_lower_bound"]
                tier3_witnesses.append(entry)
            else:
                twist_tier_counts["tier4_contraction_blind"] += 1

        if has_t1 and not has_t2 and not has_t3:
            full_buckets["purely_2v2_caught"] += 1
            purely_2v2_caught_ids.append(cid)
        elif has_t3:
            full_buckets["admits_tier3_mode4_blind_contraction_sep"] += 1
        elif has_t1 and has_t2:
            full_buckets["mixed_2v2_and_7flat_blind"] += 1
        elif has_t2:
            full_buckets["purely_7flat_blind_mode4_sep"] += 1
        else:
            full_buckets["other"] += 1

    return {
        "total_census_rows": len(census_rows),
        "in_scope_n_ge_5_m_2_to_max": in_scope_count,
        "max_edges": max_edges,
        "prime": p,
        "v030_parity": {
            "exact_matches": v030_exact_matches,
            "mismatches": v030_mismatches,
            "reproduced_caught_by_2v2_only": v030_caught_repro,
            "reproduced_seven_flattening_blind": v030_blind_repro,
        },
        "full_hierarchy": {
            "hypergraph_buckets": dict(sorted(full_buckets.items())),
            "twist_tier_counts": dict(sorted(twist_tier_counts.items())),
            "purely_2v2_caught_ids": purely_2v2_caught_ids,
            "tier3_witness_count": len(tier3_witnesses),
            "tier3_analytic_blind_count": sum(1 for w in tier3_witnesses if w.get("analytic_rank_blind")),
            "tier3_witnesses": tier3_witnesses,
        },
        "elapsed_ms": int((time.perf_counter_ns() - t0) // 1_000_000),
    }


# =====================================================================
# 6. Exact 2|2 Cut-Rank, Bond-Dimension, Cut-Subspace, and All-Power
#    Compression-Algebra Obstructions (Zero-Float, Arbitrary Prime p)
# =====================================================================


def _normalize_2v2_cut(
    cut: tuple[int, int] | tuple[tuple[int, int], tuple[int, int]],
) -> tuple[tuple[int, int], tuple[int, int], tuple[int, int, int, int]]:
    """Normalize a 1-indexed balanced 2|2 cut `(a, b)` or `((a, b), (c, d))` into
    `(row_modes_1idx, col_modes_1idx, (a0, b0, c0, d0))` with 0-indexed coordinates.
    """
    if len(cut) != 2:
        raise ValueError(f"Expected a 2|2 cut specification, got {cut!r}.")
    if isinstance(cut[0], int) and isinstance(cut[1], int):
        row_modes = (int(cut[0]), int(cut[1]))
        if row_modes[0] == row_modes[1] or not (1 <= row_modes[0] <= 4 and 1 <= row_modes[1] <= 4):
            raise ValueError(f"Invalid 1-indexed row modes {row_modes!r} for order-4 tensor.")
        rem = tuple(m for m in (1, 2, 3, 4) if m not in row_modes)
        col_modes = (rem[0], rem[1])
    else:
        rm, cm = cut
        if not (isinstance(rm, tuple) and isinstance(cm, tuple) and len(rm) == 2 and len(cm) == 2):
            raise ValueError(f"Invalid balanced 2|2 cut {cut!r}.")
        row_modes = (int(rm[0]), int(rm[1]))
        col_modes = (int(cm[0]), int(cm[1]))
        if set(row_modes) | set(col_modes) != {1, 2, 3, 4}:
            raise ValueError(f"Balanced 2|2 cut must partition {{1,2,3,4}}, got {cut!r}.")
    a0, b0, c0, d0 = row_modes[0] - 1, row_modes[1] - 1, col_modes[0] - 1, col_modes[1] - 1
    return row_modes, col_modes, (a0, b0, c0, d0)


def _extract_order4_mod_p_array(
    tensor: IntegralStructureTensor,
    axis_indices: Sequence[Sequence[int]],
    p: int,
    modes_0idx: tuple[int, int, int, int],
) -> tuple[list[list[list[list[int]]]], tuple[int, int, int, int]]:
    """Extract dense 4D array `T[ia][ib][ic][id] in {0..p-1}` permuted into `(a, b, c, d)` order."""
    if tensor.order != 4 or len(axis_indices) != 4:
        raise ValueError("Balanced 2|2 obstruction invariants require an order-4 tensor and 4 axis lists.")
    if p < 2:
        raise ValueError(f"Prime modulus p must be >= 2, got {p}.")
    a, b, c, d = modes_0idx
    da, db, dc, dd = len(axis_indices[a]), len(axis_indices[b]), len(axis_indices[c]), len(axis_indices[d])
    pos = [{v: i for i, v in enumerate(ax)} for ax in axis_indices]
    arr = [[[[0] * dd for _ in range(dc)] for _ in range(db)] for _ in range(da)]
    for idx, val in tensor.entries.items():
        mv = val % p
        if mv == 0:
            continue
        if idx[a] in pos[a] and idx[b] in pos[b] and idx[c] in pos[c] and idx[d] in pos[d]:
            ia, ib, ic, id_ = pos[a][idx[a]], pos[b][idx[b]], pos[c][idx[c]], pos[d][idx[d]]
            arr[ia][ib][ic][id_] = (arr[ia][ib][ic][id_] + mv) % p
    return arr, (da, db, dc, dd)


def _extract_2v2_slice_bases_mod_p(
    arr: Sequence[Sequence[Sequence[Sequence[int]]]],
    dims: tuple[int, int, int, int],
    p: int,
) -> tuple[list[list[list[int]]], list[list[list[int]]]]:
    """Return exact linearly independent bases over F_p for the two 2|2 cut image matrix subspaces:
      - `basis_right`: basis of M_{ab|cd}(T) <= F_p^{dc x dd}
      - `basis_left`:  basis of M_{cd|ab}(T) <= F_p^{da x db}
    """
    da, db, dc, dd = dims

    def _select_basis(raw_mats: list[list[list[int]]], nrows: int, ncols: int) -> list[list[list[int]]]:
        if nrows == 0 or ncols == 0:
            return []
        if p == 2:
            pivots_f2: dict[int, int] = {}
            out_f2: list[list[list[int]]] = []
            for mat in raw_mats:
                flat = 0
                for r_i in range(nrows):
                    row = mat[r_i]
                    for c_i in range(ncols):
                        if row[c_i] & 1:
                            flat |= 1 << (r_i * ncols + c_i)
                v = flat
                while v:
                    lead = v.bit_length() - 1
                    if lead in pivots_f2:
                        v ^= pivots_f2[lead]
                    else:
                        pivots_f2[lead] = v
                        out_f2.append(mat)
                        break
            return out_f2

        # General prime p: exact Gaussian elimination on flattened vectors over F_p
        pivots_fp: dict[int, list[int]] = {}
        out_fp: list[list[list[int]]] = []
        width = nrows * ncols
        for mat in raw_mats:
            vec = [mat[r_i][c_i] % p for r_i in range(nrows) for c_i in range(ncols)]
            for idx in range(width):
                val = vec[idx]
                if val == 0:
                    continue
                if idx in pivots_fp:
                    prow = pivots_fp[idx]
                    for j in range(idx, width):
                        if prow[j]:
                            vec[j] = (vec[j] - val * prow[j]) % p
                else:
                    inv = pow(val, p - 2, p)
                    pivots_fp[idx] = [(x * inv) % p for x in vec]
                    out_fp.append(mat)
                    break
        return out_fp

    raw_right = [
        [[arr[ia][ib][ic][id_] for id_ in range(dd)] for ic in range(dc)]
        for ia in range(da)
        for ib in range(db)
    ]
    raw_left = [
        [[arr[ia][ib][ic][id_] for ib in range(db)] for ia in range(da)]
        for ic in range(dc)
        for id_ in range(dd)
    ]
    return _select_basis(raw_right, dc, dd), _select_basis(raw_left, da, db)


def _mat_to_f2_bitmasks(mat: Sequence[Sequence[int]]) -> list[int]:
    out: list[int] = []
    for row in mat:
        mask = 0
        for c_i, val in enumerate(row):
            if val & 1:
                mask |= 1 << c_i
        out.append(mask)
    return out


def _rank_dense_mod_p(mat: Sequence[Sequence[int]], p: int) -> int:
    if not mat or not mat[0]:
        return 0
    if p == 2:
        return _gf2_bitmask_rank(_mat_to_f2_bitmasks(mat))
    return rank_mod_p(flint.nmod_mat([[x % p for x in r] for r in mat], p), p)


def _projective_vectors_mod_p(n: int, p: int) -> list[tuple[int, ...]]:
    """All normalized projective representatives in P^{n-1}(F_p) (first nonzero entry equals 1)."""
    out: list[tuple[int, ...]] = []
    for lead in range(n):
        prefix = (0,) * lead + (1,)
        if lead == n - 1:
            out.append(prefix)
        else:
            for tail in itertools.product(range(p), repeat=n - 1 - lead):
                out.append(prefix + tail)
    return out


def balanced_2v2_product_bond_profile_mod_p(
    tensor: IntegralStructureTensor,
    axis_indices: Sequence[Sequence[int]],
    p: int,
    *,
    cut: tuple[int, int] | tuple[tuple[int, int], tuple[int, int]] = ((1, 2), (3, 4)),
) -> dict[str, Any]:
    """Compute exact product-input 2|2 bond-dimension histograms over F_p for a balanced cut `(a,b)|(c,d)`:

      - `right_profile`: histogram of `rk_{F_p}(M_{ab|cd}(T)(u otimes v))` over all nonzero
        `(u, v) in (F_p^{d_a} \\ {0}) x (F_p^{d_b} \\ {0})`.
      - `left_profile`:  histogram of `rk_{F_p}(M_{cd|ab}(T)(x otimes y))` over all nonzero
        `(x, y) in (F_p^{d_c} \\ {0}) x (F_p^{d_d} \\ {0})`.
      - `max_bond_dim_right`, `max_bond_dim_left`, `cut_rank`: strictly monotone under
        arbitrary (not-necessarily-invertible) unconstrained linear restriction `T' <=_{F_p} T`.

    Strictly invariant under unconstrained `GL_{d_1}(F_p) x GL_{d_2}(F_p) x GL_{d_3}(F_p) x GL_{d_4}(F_p)`.
    """
    row_modes, col_modes, modes_0 = _normalize_2v2_cut(cut)
    arr, dims = _extract_order4_mod_p_array(tensor, axis_indices, p, modes_0)
    da, db, dc, dd = dims
    basis_r, _ = _extract_2v2_slice_bases_mod_p(arr, dims, p)
    cut_rank = len(basis_r)

    def _prod_hist_f2(
        s_masks: list[list[list[int]]],
        d1: int,
        d2: int,
        nrows: int,
    ) -> dict[int, int]:
        if d1 == 0 or d2 == 0:
            return {}
        hist: Counter[int] = Counter()
        for m1 in range(1, 1 << d1):
            u_rows = [[0] * nrows for _ in range(d2)]
            for i1 in range(d1):
                if (m1 >> i1) & 1:
                    s_i1 = s_masks[i1]
                    for i2 in range(d2):
                        si = s_i1[i2]
                        ur = u_rows[i2]
                        for r in range(nrows):
                            ur[r] ^= si[r]
            cur = [0] * nrows
            prev_g = 0
            for step in range(1, 1 << d2):
                g = step ^ (step >> 1)
                bit = (g ^ prev_g).bit_length() - 1
                ur = u_rows[bit]
                for r in range(nrows):
                    cur[r] ^= ur[r]
                hist[_gf2_bitmask_rank(cur)] += 1
                prev_g = g
        return dict(sorted(hist.items()))

    def _prod_hist_fp(
        s_mats: list[list[list[list[int]]]],
        d1: int,
        d2: int,
        nrows: int,
        ncols: int,
    ) -> dict[int, int]:
        if d1 == 0 or d2 == 0:
            return {}
        # By homogeneity rk(M((c1 u) otimes (c2 v))) = rk(M(u otimes v)) for nonzero scalars c1, c2 in F_p^*,
        # we iterate over projective representatives P^{d1-1}(F_p) x P^{d2-1}(F_p) and multiply counts by (p-1)^2!
        scale = (p - 1) * (p - 1)
        proj1 = _projective_vectors_mod_p(d1, p)
        proj2 = _projective_vectors_mod_p(d2, p)
        hist: Counter[int] = Counter()
        for u in proj1:
            u_slices = [[[0] * ncols for _ in range(nrows)] for _ in range(d2)]
            for i1, c1 in enumerate(u):
                if c1 == 0:
                    continue
                s1 = s_mats[i1]
                for i2 in range(d2):
                    src = s1[i2]
                    dst = u_slices[i2]
                    for r in range(nrows):
                        srow = src[r]
                        drow = dst[r]
                        for c_i in range(ncols):
                            if srow[c_i]:
                                drow[c_i] = (drow[c_i] + c1 * srow[c_i]) % p
            for v in proj2:
                mat = [[0] * ncols for _ in range(nrows)]
                for i2, c2 in enumerate(v):
                    if c2 == 0:
                        continue
                    src = u_slices[i2]
                    for r in range(nrows):
                        srow = src[r]
                        drow = mat[r]
                        for c_i in range(ncols):
                            if srow[c_i]:
                                drow[c_i] = (drow[c_i] + c2 * srow[c_i]) % p
                rk = rank_mod_p(flint.nmod_mat(mat, p), p) if nrows and ncols else 0
                hist[rk] += scale
        return dict(sorted(hist.items()))

    if p == 2:
        s_right_f2 = [
            [[sum(((arr[ia][ib][ic][id_] & 1) << id_) for id_ in range(dd)) for ic in range(dc)] for ib in range(db)]
            for ia in range(da)
        ]
        s_left_f2 = [
            [[sum(((arr[ia][ib][ic][id_] & 1) << ib) for ib in range(db)) for ia in range(da)] for id_ in range(dd)]
            for ic in range(dc)
        ]
        right_profile = _prod_hist_f2(s_right_f2, da, db, dc)
        left_profile = _prod_hist_f2(s_left_f2, dc, dd, da)
    else:
        s_right_fp = [
            [[[arr[ia][ib][ic][id_] for id_ in range(dd)] for ic in range(dc)] for ib in range(db)]
            for ia in range(da)
        ]
        s_left_fp = [
            [[[arr[ia][ib][ic][id_] for ib in range(db)] for ia in range(da)] for id_ in range(dd)]
            for ic in range(dc)
        ]
        right_profile = _prod_hist_fp(s_right_fp, da, db, dc, dd)
        left_profile = _prod_hist_fp(s_left_fp, dc, dd, da, db)

    return {
        "cut": (row_modes, col_modes),
        "p": p,
        "dims": dims,
        "cut_rank": cut_rank,
        "max_bond_dim_right": max(right_profile) if right_profile else 0,
        "max_bond_dim_left": max(left_profile) if left_profile else 0,
        "right_profile": right_profile,
        "left_profile": left_profile,
    }


def _subspace_rank_profile_from_basis_mod_p(
    basis: Sequence[Sequence[Sequence[int]]],
    nrows: int,
    ncols: int,
    p: int,
    *,
    max_subspace_states: int = 16384,
) -> dict[int, int] | None:
    """Exact rank histogram over ALL p^R elements of a matrix subspace spanned by `basis` over F_p."""
    rdim = len(basis)
    if rdim == 0:
        return {0: 1}
    if p**rdim > max_subspace_states:
        return None
    if nrows == 0 or ncols == 0:
        return {0: p**rdim}

    if p == 2:
        b_masks = [_mat_to_f2_bitmasks(m) for m in basis]
        cur = [0] * nrows
        counts: dict[int, int] = {0: 1}
        prev_g = 0
        for step in range(1, 1 << rdim):
            g = step ^ (step >> 1)
            bit = (g ^ prev_g).bit_length() - 1
            bm = b_masks[bit]
            for r in range(nrows):
                cur[r] ^= bm[r]
            rk = _gf2_bitmask_rank(cur)
            counts[rk] = counts.get(rk, 0) + 1
            prev_g = g
        return dict(sorted(counts.items()))

    # General prime p: iterate over projective rays P^{rdim-1}(F_p) and weight by (p-1)
    counts_fp: dict[int, int] = {0: 1}
    scale = p - 1
    for coeffs in _projective_vectors_mod_p(rdim, p):
        mat = [[0] * ncols for _ in range(nrows)]
        for b_i, cf in enumerate(coeffs):
            if cf == 0:
                continue
            bm = basis[b_i]
            for r in range(nrows):
                brow = bm[r]
                mrow = mat[r]
                for c_i in range(ncols):
                    if brow[c_i]:
                        mrow[c_i] = (mrow[c_i] + cf * brow[c_i]) % p
        rk = rank_mod_p(flint.nmod_mat(mat, p), p)
        counts_fp[rk] = counts_fp.get(rk, 0) + scale
    return dict(sorted(counts_fp.items()))


def balanced_2v2_cut_subspace_profile_mod_p(
    tensor: IntegralStructureTensor,
    axis_indices: Sequence[Sequence[int]],
    p: int,
    *,
    cut: tuple[int, int] | tuple[tuple[int, int], tuple[int, int]] = ((1, 2), (3, 4)),
    max_subspace_states: int = 16384,
) -> dict[str, Any]:
    """Compute exact matrix-rank histograms across ALL `p^R` operators in the two 2|2 cut image
    subspaces `M_{ab|cd}(T) <= F_p^{d_c x d_d}` and `M_{cd|ab}(T) <= F_p^{d_a x d_b}`.

    Strictly invariant even under the larger merged-leg group `GL_{d_a d_b} x GL_{d_c} x GL_{d_d}`
    (for `right_subspace_profile`) and `GL_{d_c d_d} x GL_{d_a} x GL_{d_b}` (for `left_subspace_profile`).
    """
    row_modes, col_modes, modes_0 = _normalize_2v2_cut(cut)
    arr, dims = _extract_order4_mod_p_array(tensor, axis_indices, p, modes_0)
    da, db, dc, dd = dims
    basis_r, basis_l = _extract_2v2_slice_bases_mod_p(arr, dims, p)
    r_hist = _subspace_rank_profile_from_basis_mod_p(
        basis_r, dc, dd, p, max_subspace_states=max_subspace_states
    )
    l_hist = _subspace_rank_profile_from_basis_mod_p(
        basis_l, da, db, p, max_subspace_states=max_subspace_states
    )
    return {
        "cut": (row_modes, col_modes),
        "p": p,
        "dims": dims,
        "cut_rank": len(basis_r),
        "right_subspace_profile": r_hist,
        "left_subspace_profile": l_hist,
        "right_max_rank": max(r_hist) if r_hist else None,
        "left_max_rank": max(l_hist) if l_hist else None,
    }


def _max_rank_radical_from_basis_mod_p(
    basis: Sequence[Sequence[Sequence[int]]],
    nrows: int,
    ncols: int,
    p: int,
    *,
    max_radical_states: int = 4096,
) -> dict[str, Any]:
    """Compute the exact max-rank translation radical of a matrix subspace M = span(basis) over F_p:
        N_max(M) = { B in M : forall X in M, rk(X + B) == r_max <=> rk(X) == r_max }.
    """
    rdim = len(basis)
    if rdim == 0:
        return {
            "computed": True,
            "max_rank": 0,
            "radical_dim": 0,
            "is_square_invertibility_radical": False,
            "radical_basis": [],
        }
    if p**rdim > max_radical_states:
        return {
            "computed": False,
            "max_rank": None,
            "radical_dim": None,
            "is_square_invertibility_radical": False,
            "radical_basis": [],
        }

    if p == 2:
        b_masks = [_mat_to_f2_bitmasks(m) for m in basis]
        n_states = 1 << rdim
        ranks = [0] * n_states
        cur = [0] * nrows
        prev_g = 0
        max_rk = 0
        for step in range(1, n_states):
            g = step ^ (step >> 1)
            bit = (g ^ prev_g).bit_length() - 1
            bm = b_masks[bit]
            for r in range(nrows):
                cur[r] ^= bm[r]
            rk = _gf2_bitmask_rank(cur)
            ranks[g] = rk
            max_rk = max(max_rk, rk)
            prev_g = g

        is_max = [rk == max_rk for rk in ranks]
        if max_rk == 0:
            rad_masks = list(range(n_states))
        else:
            x0 = next(x for x, fl in enumerate(is_max) if fl)
            rad_masks = [0]
            for bmask in range(1, n_states):
                if is_max[bmask] or not is_max[x0 ^ bmask]:
                    continue
                ok = True
                for xmask in range(n_states):
                    if is_max[xmask ^ bmask] != is_max[xmask]:
                        ok = False
                        break
                if ok:
                    rad_masks.append(bmask)

        # Extract basis matrices for rad_masks
        piv: dict[int, int] = {}
        rad_basis: list[list[list[int]]] = []
        for bm in rad_masks:
            v = bm
            while v:
                lead = v.bit_length() - 1
                if lead in piv:
                    v ^= piv[lead]
                else:
                    piv[lead] = v
                    mat = [[0] * ncols for _ in range(nrows)]
                    for b_i in range(rdim):
                        if (bm >> b_i) & 1:
                            src = basis[b_i]
                            for r in range(nrows):
                                for c_i in range(ncols):
                                    mat[r][c_i] ^= src[r][c_i] & 1
                    rad_basis.append(mat)
                    break

        return {
            "computed": True,
            "max_rank": max_rk,
            "radical_dim": len(rad_basis),
            "is_square_invertibility_radical": (nrows == ncols and max_rk == nrows),
            "radical_basis": rad_basis,
        }

    # General prime p: enumerate all p^rdim coordinate tuples directly
    coords_list = list(itertools.product(range(p), repeat=rdim))
    ranks_map: dict[tuple[int, ...], int] = {}
    max_rk = 0
    for cvec in coords_list:
        mat = [[0] * ncols for _ in range(nrows)]
        for b_i, cf in enumerate(cvec):
            if cf == 0:
                continue
            src = basis[b_i]
            for r in range(nrows):
                for c_i in range(ncols):
                    if src[r][c_i]:
                        mat[r][c_i] = (mat[r][c_i] + cf * src[r][c_i]) % p
        rk = rank_mod_p(flint.nmod_mat(mat, p), p) if nrows and ncols else 0
        ranks_map[cvec] = rk
        max_rk = max(max_rk, rk)

    is_max_map = {cvec: (rk == max_rk) for cvec, rk in ranks_map.items()}
    if max_rk == 0:
        rad_vecs = list(coords_list)
    else:
        x0 = next(cvec for cvec, fl in is_max_map.items() if fl)
        rad_vecs = [(0,) * rdim]
        for bvec in coords_list:
            if not any(bvec):
                continue
            x0_plus_b = tuple((x0[i] + bvec[i]) % p for i in range(rdim))
            if is_max_map[bvec] or not is_max_map[x0_plus_b]:
                continue
            ok = True
            for xvec in coords_list:
                x_plus_b = tuple((xvec[i] + bvec[i]) % p for i in range(rdim))
                if is_max_map[x_plus_b] != is_max_map[xvec]:
                    ok = False
                    break
            if ok:
                rad_vecs.append(bvec)

    # Extract F_p basis of rad_vecs
    piv_fp: dict[int, list[int]] = {}
    rad_basis_fp: list[list[list[int]]] = []
    for bvec in rad_vecs:
        vec = list(bvec)
        for idx in range(rdim):
            val = vec[idx]
            if val == 0:
                continue
            if idx in piv_fp:
                prow = piv_fp[idx]
                for j in range(idx, rdim):
                    if prow[j]:
                        vec[j] = (vec[j] - val * prow[j]) % p
            else:
                inv = pow(val, p - 2, p)
                piv_fp[idx] = [(x * inv) % p for x in vec]
                mat = [[0] * ncols for _ in range(nrows)]
                for b_i, cf in enumerate(bvec):
                    if cf == 0:
                        continue
                    src = basis[b_i]
                    for r in range(nrows):
                        for c_i in range(ncols):
                            if src[r][c_i]:
                                mat[r][c_i] = (mat[r][c_i] + cf * src[r][c_i]) % p
                rad_basis_fp.append(mat)
                break

    return {
        "computed": True,
        "max_rank": max_rk,
        "radical_dim": len(rad_basis_fp),
        "is_square_invertibility_radical": (nrows == ncols and max_rk == nrows),
        "radical_basis": rad_basis_fp,
    }


def balanced_2v2_cut_radical_mod_p(
    tensor: IntegralStructureTensor,
    axis_indices: Sequence[Sequence[int]],
    p: int,
    *,
    cut: tuple[int, int] | tuple[tuple[int, int], tuple[int, int]] = ((1, 2), (3, 4)),
    max_radical_states: int = 4096,
) -> dict[str, Any]:
    """Compute exact max-rank / invertibility radicals of both 2|2 cut image subspaces
    `M_{ab|cd}(T) <= F_p^{d_c x d_d}` and `M_{cd|ab}(T) <= F_p^{d_a x d_b}`.

    Strictly invariant under merged-leg `GL_{d_a d_b} x GL_{d_c} x GL_{d_d}` (right)
    and `GL_{d_c d_d} x GL_{d_a} x GL_{d_b}` (left).
    """
    row_modes, col_modes, modes_0 = _normalize_2v2_cut(cut)
    arr, dims = _extract_order4_mod_p_array(tensor, axis_indices, p, modes_0)
    da, db, dc, dd = dims
    basis_r, basis_l = _extract_2v2_slice_bases_mod_p(arr, dims, p)
    rad_r = _max_rank_radical_from_basis_mod_p(basis_r, dc, dd, p, max_radical_states=max_radical_states)
    rad_l = _max_rank_radical_from_basis_mod_p(basis_l, da, db, p, max_radical_states=max_radical_states)
    return {
        "cut": (row_modes, col_modes),
        "p": p,
        "dims": dims,
        "cut_rank": len(basis_r),
        "right": rad_r,
        "left": rad_l,
    }


def _find_invertible_in_basis_span_mod_p(
    basis: Sequence[Sequence[Sequence[int]]],
    n: int,
    p: int,
    *,
    max_search_states: int = 16384,
) -> flint.nmod_mat | None:
    """Deterministically find an invertible n x n matrix `S_0` in `span_{F_p}(basis)` if one exists."""
    rdim = len(basis)
    if rdim == 0 or n == 0:
        return None
    # Fast check on individual basis matrices and pairwise sums first
    for m in basis:
        if _rank_dense_mod_p(m, p) == n:
            return flint.nmod_mat([[x % p for x in r] for r in m], p)

    if p == 2:
        if (1 << rdim) > max_search_states:
            return None
        b_masks = [_mat_to_f2_bitmasks(m) for m in basis]
        cur = [0] * n
        prev_g = 0
        for step in range(1, 1 << rdim):
            g = step ^ (step >> 1)
            bit = (g ^ prev_g).bit_length() - 1
            bm = b_masks[bit]
            for r in range(n):
                cur[r] ^= bm[r]
            if _gf2_bitmask_rank(cur) == n:
                return flint.nmod_mat([[(cur[r] >> c) & 1 for c in range(n)] for r in range(n)], 2)
            prev_g = g
        return None

    if p**rdim > max_search_states:
        return None
    for coeffs in _projective_vectors_mod_p(rdim, p):
        mat = [[0] * n for _ in range(n)]
        for b_i, cf in enumerate(coeffs):
            if cf == 0:
                continue
            src = basis[b_i]
            for r in range(n):
                for c_i in range(n):
                    if src[r][c_i]:
                        mat[r][c_i] = (mat[r][c_i] + cf * src[r][c_i]) % p
        fm = flint.nmod_mat(mat, p)
        if rank_mod_p(fm, p) == n:
            return fm
    return None


def _analyze_square_cut_compression_algebra_mod_p(
    basis: Sequence[Sequence[Sequence[int]]],
    n: int,
    p: int,
    *,
    max_search_states: int = 16384,
    max_projective_vectors: int = 65536,
) -> dict[str, Any]:
    """Compute the normalized left-multiplication algebra `Alg_{F_p}(S_0^{-1} M)` and exact
    equal-dimension compression-pair status (`0 < dim U = dim W < n` with `M(U) <= W`) for a square
    matrix subspace `M <= M_n(F_p)`.

    All-Power N >= 1 Theorem:
      - If `is_full_matrix_algebra == True` (`dim Alg(S_0^{-1} M) == n^2`), then for EVERY N >= 1
        and EVERY field extension L / F_p (including algebraic closure), `M^{otimes N} otimes L`
        generates `M_{n^N}(L)` and admits NO equal-dimension compression pair.
      - If `is_square_reducible == True` with verified compression pair `(U, W)` (`0 < dim U = dim W < n`,
        `M(U) <= W`), then for EVERY N >= 1 and EVERY field extension L / F_p, `M^{otimes N} otimes L`
        maps `(U otimes L) otimes (L^n)^{otimes (N-1)}` into `(W otimes L) otimes (L^n)^{otimes (N-1)}`,
        hence IS square-reducible.
    """
    s0 = _find_invertible_in_basis_span_mod_p(basis, n, p, max_search_states=max_search_states)
    if s0 is None:
        return {
            "is_square": True,
            "dim_n": n,
            "has_invertible": False,
            "alg_dim": None,
            "is_full_matrix_algebra": False,
            "is_square_reducible": None,
            "compression_subspace_dim": None,
            "compression_u_basis": None,
            "compression_w_basis": None,
        }

    s0_inv = s0.inv()
    a_gens = [s0_inv * flint.nmod_mat([[x % p for x in r] for r in m], p) for m in basis]

    # Exact multiplicative closure of Alg_{F_p}(S_0^{-1} M) inside M_n(F_p)
    width = n * n
    span: list[flint.nmod_mat] = []
    queue: list[flint.nmod_mat] = list(a_gens)

    if p == 2:
        piv_f2: dict[int, int] = {}
        while queue:
            m = queue.pop(0)
            flat = 0
            for r in range(n):
                for c_i in range(n):
                    if int(m[r, c_i]) & 1:
                        flat |= 1 << (r * n + c_i)
            v = flat
            while v:
                lead = v.bit_length() - 1
                if lead in piv_f2:
                    v ^= piv_f2[lead]
                else:
                    piv_f2[lead] = v
                    span.append(m)
                    if len(span) == width:
                        queue.clear()
                        break
                    for prev in span:
                        queue.append(prev * m)
                        queue.append(m * prev)
                    break
    else:
        piv_fp: dict[int, list[int]] = {}
        while queue:
            m = queue.pop(0)
            vec = [int(m[r, c_i]) % p for r in range(n) for c_i in range(n)]
            inserted = False
            for idx in range(width):
                val = vec[idx]
                if val == 0:
                    continue
                if idx in piv_fp:
                    prow = piv_fp[idx]
                    for j in range(idx, width):
                        if prow[j]:
                            vec[j] = (vec[j] - val * prow[j]) % p
                else:
                    inv = pow(val, p - 2, p)
                    piv_fp[idx] = [(x * inv) % p for x in vec]
                    span.append(m)
                    inserted = True
                    break
            if inserted:
                if len(span) == width:
                    break
                for prev in span:
                    queue.append(prev * m)
                    queue.append(m * prev)

    alg_dim = len(span)
    is_full = alg_dim == width
    if is_full:
        return {
            "is_square": True,
            "dim_n": n,
            "has_invertible": True,
            "alg_dim": alg_dim,
            "is_full_matrix_algebra": True,
            "is_square_reducible": False,
            "compression_subspace_dim": None,
            "compression_u_basis": None,
            "compression_w_basis": None,
        }

    # Check exact irreducibility over F_p by testing cyclic submodules Alg(S_0^{-1} M) * v over P^{n-1}(F_p)
    num_proj = (p**n - 1) // (p - 1)
    if num_proj > max_projective_vectors:
        return {
            "is_square": True,
            "dim_n": n,
            "has_invertible": True,
            "alg_dim": alg_dim,
            "is_full_matrix_algebra": False,
            "is_square_reducible": None,
            "compression_subspace_dim": None,
            "compression_u_basis": None,
            "compression_w_basis": None,
        }

    min_dim = n
    best_u_basis: list[list[int]] | None = None

    if p == 2:
        span_rows = [[sum(((int(m[r, c_i]) & 1) << c_i) for c_i in range(n)) for r in range(n)] for m in span]
        for vmask in range(1, 1 << n):
            piv_v: dict[int, int] = {}
            for mr in span_rows:
                out_mask = 0
                for r in range(n):
                    if (mr[r] & vmask).bit_count() & 1:
                        out_mask |= 1 << r
                x = out_mask
                while x:
                    lead = x.bit_length() - 1
                    if lead in piv_v:
                        x ^= piv_v[lead]
                    else:
                        piv_v[lead] = x
                        break
            if 0 < len(piv_v) < min_dim:
                min_dim = len(piv_v)
                best_u_basis = [[(mask >> i) & 1 for i in range(n)] for mask in sorted(piv_v.values())]
    else:
        span_dense = [[[int(m[r, c_i]) % p for c_i in range(n)] for r in range(n)] for m in span]
        for vvec in _projective_vectors_mod_p(n, p):
            piv_v_fp: dict[int, list[int]] = {}
            raw_u: list[list[int]] = []
            for md in span_dense:
                out_v = [sum(md[r][c_i] * vvec[c_i] for c_i in range(n)) % p for r in range(n)]
                work = list(out_v)
                for idx in range(n):
                    val = work[idx]
                    if val == 0:
                        continue
                    if idx in piv_v_fp:
                        prow = piv_v_fp[idx]
                        for j in range(idx, n):
                            if prow[j]:
                                work[j] = (work[j] - val * prow[j]) % p
                    else:
                        inv = pow(val, p - 2, p)
                        piv_v_fp[idx] = [(x * inv) % p for x in work]
                        raw_u.append(out_v)
                        break
                if len(raw_u) >= min_dim:
                    break
            if 0 < len(raw_u) < min_dim:
                min_dim = len(raw_u)
                best_u_basis = raw_u

    if best_u_basis is None:
        return {
            "is_square": True,
            "dim_n": n,
            "has_invertible": True,
            "alg_dim": alg_dim,
            "is_full_matrix_algebra": False,
            "is_square_reducible": False,
            "compression_subspace_dim": None,
            "compression_u_basis": None,
            "compression_w_basis": None,
        }

    # Independently compute W = span{ B * u : B in basis, u in U } and verify dim(W) == dim(U) directly!
    w_vecs: list[list[int]] = []
    for bm in basis:
        for uvec in best_u_basis:
            w_vecs.append([sum(bm[r][c_i] * uvec[c_i] for c_i in range(n)) % p for r in range(n)])
    # Extract exact basis of W over F_p
    w_piv: dict[int, list[int]] = {}
    w_basis: list[list[int]] = []
    for wv in w_vecs:
        work = list(wv)
        for idx in range(n):
            val = work[idx]
            if val == 0:
                continue
            if idx in w_piv:
                prow = w_piv[idx]
                for j in range(idx, n):
                    if prow[j]:
                        work[j] = (work[j] - val * prow[j]) % p
            else:
                inv = pow(val, p - 2, p)
                w_piv[idx] = [(x * inv) % p for x in work]
                w_basis.append(wv)
                break

    if len(w_basis) != len(best_u_basis):
        raise RuntimeError(
            f"Internal compression-pair verification failed: dim(U)={len(best_u_basis)} vs dim(M(U))={len(w_basis)}."
        )

    return {
        "is_square": True,
        "dim_n": n,
        "has_invertible": True,
        "alg_dim": alg_dim,
        "is_full_matrix_algebra": False,
        "is_square_reducible": True,
        "compression_subspace_dim": len(best_u_basis),
        "compression_u_basis": best_u_basis,
        "compression_w_basis": w_basis,
    }


def balanced_2v2_cut_compression_algebra_mod_p(
    tensor: IntegralStructureTensor,
    axis_indices: Sequence[Sequence[int]],
    p: int,
    *,
    cut: tuple[int, int] | tuple[tuple[int, int], tuple[int, int]] = ((1, 2), (3, 4)),
    max_search_states: int = 16384,
    max_projective_vectors: int = 65536,
) -> dict[str, Any]:
    """Inspect square 2|2 cut image subspaces `M_{ab|cd}(T)` (when `d_c == d_d`) and `M_{cd|ab}(T)`
    (when `d_a == d_b`) for the Full-Matrix-Algebra vs. Square-Reducible Compression-Pair dichotomy.

    Whenever one tensor generates the full matrix algebra `M_n(F_p)` and the other admits a verified
    compression pair `(U, W)` (`0 < dim U = dim W < n`), this certifies `T_1^{otimes N} !~ T_2^{otimes N}`
    for EVERY tensor power `N >= 1` and over EVERY field extension `L / F_p` (even under the merged-leg
    group `GL_{(d_a d_b)^N} x GL_{n^N} x GL_{n^N}` or `GL_{(d_c d_d)^N} x GL_{n^N} x GL_{n^N}`).
    """
    row_modes, col_modes, modes_0 = _normalize_2v2_cut(cut)
    arr, dims = _extract_order4_mod_p_array(tensor, axis_indices, p, modes_0)
    da, db, dc, dd = dims
    basis_r, basis_l = _extract_2v2_slice_bases_mod_p(arr, dims, p)

    right_info: dict[str, Any] = (
        _analyze_square_cut_compression_algebra_mod_p(
            basis_r,
            dc,
            p,
            max_search_states=max_search_states,
            max_projective_vectors=max_projective_vectors,
        )
        if dc == dd
        else {"is_square": False, "dims": (dc, dd)}
    )
    left_info: dict[str, Any] = (
        _analyze_square_cut_compression_algebra_mod_p(
            basis_l,
            da,
            p,
            max_search_states=max_search_states,
            max_projective_vectors=max_projective_vectors,
        )
        if da == db
        else {"is_square": False, "dims": (da, db)}
    )
    return {
        "cut": (row_modes, col_modes),
        "p": p,
        "dims": dims,
        "cut_rank": len(basis_r),
        "right": right_info,
        "left": left_info,
    }


def balanced_2v2_obstruction_report_mod_p(
    t_left: IntegralStructureTensor,
    t_right: IntegralStructureTensor,
    axis_indices: Sequence[Sequence[int]],
    p: int,
    *,
    cuts: Sequence[tuple[tuple[int, int], tuple[int, int]]] = BALANCED_2V2_CUTS,
    max_subspace_states: int = 16384,
    max_radical_states: int = 4096,
) -> dict[str, Any]:
    """Run the full 2|2 cut-rank, product bond-dimension, merged-leg cut-subspace, cut-radical,
    and all-power compression-algebra obstruction suite comparing two order-4 tensors `t_left` and `t_right`.
    """
    per_cut: dict[str, dict[str, Any]] = {}
    separated = False
    merged_leg_cuts: list[str] = []
    restriction_obstructions: list[dict[str, Any]] = []
    all_power_cuts: list[dict[str, Any]] = []
    all_power_directions: set[str] = set()

    for cut in cuts:
        row_modes, col_modes, _ = _normalize_2v2_cut(cut)
        cut_key = f"{row_modes}|{col_modes}"

        pb_l = balanced_2v2_product_bond_profile_mod_p(t_left, axis_indices, p, cut=cut)
        pb_r = balanced_2v2_product_bond_profile_mod_p(t_right, axis_indices, p, cut=cut)

        sp_l = balanced_2v2_cut_subspace_profile_mod_p(
            t_left, axis_indices, p, cut=cut, max_subspace_states=max_subspace_states
        )
        sp_r = balanced_2v2_cut_subspace_profile_mod_p(
            t_right, axis_indices, p, cut=cut, max_subspace_states=max_subspace_states
        )

        rad_l = balanced_2v2_cut_radical_mod_p(
            t_left, axis_indices, p, cut=cut, max_radical_states=max_radical_states
        )
        rad_r = balanced_2v2_cut_radical_mod_p(
            t_right, axis_indices, p, cut=cut, max_radical_states=max_radical_states
        )

        comp_l = balanced_2v2_cut_compression_algebra_mod_p(
            t_left, axis_indices, p, cut=cut, max_search_states=max_subspace_states
        )
        comp_r = balanced_2v2_cut_compression_algebra_mod_p(
            t_right, axis_indices, p, cut=cut, max_search_states=max_subspace_states
        )

        # Restriction obstructions (monotone under unconstrained T' <=_{F_p} T)
        for metric_name, val_l, val_r in [
            ("cut_rank", pb_l["cut_rank"], pb_r["cut_rank"]),
            ("max_bond_dim_right", pb_l["max_bond_dim_right"], pb_r["max_bond_dim_right"]),
            ("max_bond_dim_left", pb_l["max_bond_dim_left"], pb_r["max_bond_dim_left"]),
        ]:
            if val_l > val_r:
                restriction_obstructions.append(
                    {
                        "cut": cut_key,
                        "metric": metric_name,
                        "left_value": val_l,
                        "right_value": val_r,
                        "conclusion": "left_not_restrictable_from_right",
                    }
                )
            elif val_r > val_l:
                restriction_obstructions.append(
                    {
                        "cut": cut_key,
                        "metric": metric_name,
                        "left_value": val_l,
                        "right_value": val_r,
                        "conclusion": "right_not_restrictable_from_left",
                    }
                )

        # Merged-leg separation flags
        subsp_sep = (
            (sp_l["right_subspace_profile"] is not None and sp_l["right_subspace_profile"] != sp_r["right_subspace_profile"])
            or (sp_l["left_subspace_profile"] is not None and sp_l["left_subspace_profile"] != sp_r["left_subspace_profile"])
        )
        rad_sep = (
            (rad_l["right"]["computed"] and rad_r["right"]["computed"] and rad_l["right"]["radical_dim"] != rad_r["right"]["radical_dim"])
            or (rad_l["left"]["computed"] and rad_r["left"]["computed"] and rad_l["left"]["radical_dim"] != rad_r["left"]["radical_dim"])
        )
        prod_sep = (
            pb_l["right_profile"] != pb_r["right_profile"]
            or pb_l["left_profile"] != pb_r["left_profile"]
            or pb_l["cut_rank"] != pb_r["cut_rank"]
        )

        # All-power N >= 1 compression dichotomy
        cut_all_power = False
        for side in ("left", "right"):
            cl = comp_l[side]
            cr = comp_r[side]
            if not (cl.get("is_square") and cr.get("is_square")):
                continue
            if cl.get("is_full_matrix_algebra") and cr.get("is_square_reducible"):
                all_power_cuts.append(
                    {
                        "cut": cut_key,
                        "side": side,
                        "dim_n": cl["dim_n"],
                        "full_matrix_algebra_side": "left_tensor",
                        "reducible_side": "right_tensor",
                        "reducible_compression_dim": cr["compression_subspace_dim"],
                    }
                )
                all_power_directions.add("left_full_right_reducible")
                cut_all_power = True
            elif cr.get("is_full_matrix_algebra") and cl.get("is_square_reducible"):
                all_power_cuts.append(
                    {
                        "cut": cut_key,
                        "side": side,
                        "dim_n": cr["dim_n"],
                        "full_matrix_algebra_side": "right_tensor",
                        "reducible_side": "left_tensor",
                        "reducible_compression_dim": cl["compression_subspace_dim"],
                    }
                )
                all_power_directions.add("right_full_left_reducible")
                cut_all_power = True

        if subsp_sep or rad_sep or cut_all_power or pb_l["cut_rank"] != pb_r["cut_rank"]:
            merged_leg_cuts.append(cut_key)
        if prod_sep or subsp_sep or rad_sep or cut_all_power:
            separated = True

        per_cut[cut_key] = {
            "cut_rank": (pb_l["cut_rank"], pb_r["cut_rank"]),
            "product_bond_separated": prod_sep,
            "subspace_profile_separated": subsp_sep,
            "radical_separated": rad_sep,
            "all_power_compression_separated": cut_all_power,
            "left_product_bond": pb_l,
            "right_product_bond": pb_r,
            "left_subspace": sp_l,
            "right_subspace": sp_r,
            "left_radical": {
                "right_dim": rad_l["right"]["radical_dim"],
                "left_dim": rad_l["left"]["radical_dim"],
                "right_is_inv": rad_l["right"]["is_square_invertibility_radical"],
                "left_is_inv": rad_l["left"]["is_square_invertibility_radical"],
            },
            "right_radical": {
                "right_dim": rad_r["right"]["radical_dim"],
                "left_dim": rad_r["left"]["radical_dim"],
                "right_is_inv": rad_r["right"]["is_square_invertibility_radical"],
                "left_is_inv": rad_r["left"]["is_square_invertibility_radical"],
            },
            "left_compression_algebra": comp_l,
            "right_compression_algebra": comp_r,
        }

    all_6_oriented = len(cuts) == 3 and len(all_power_cuts) == 6 and len(all_power_directions) == 1

    # Equal-power N >= 1 border-restriction (degeneration) and Z-restriction certificates:
    # Because square-reducibility (M(U) <= W with 0 < dim U = dim W < n) is Zariski-closed
    # (equivalently preserved under DVR saturation over R = K[[eps]]) and equal square dimensions
    # force A_a(eps), A_b(eps) in GL_{n^N}(F), full-matrix-algebra CANNOT degenerate from square-reducible!
    all_power_border_obstructions: list[dict[str, Any]] = []
    for hit in all_power_cuts:
        full_side = hit["full_matrix_algebra_side"]
        all_power_border_obstructions.append(
            {
                "cut": hit["cut"],
                "side": hit["side"],
                "dim_n": hit["dim_n"],
                "conclusion": (
                    "left_tensor_all_power_not_degenerable_from_right_tensor"
                    if full_side == "left_tensor"
                    else "right_tensor_all_power_not_degenerable_from_left_tensor"
                ),
                "implies_z_non_restriction_all_n": True,
                "field_scope": f"all_extensions_of_F_{p}_including_algebraic_closure",
            }
        )

    return {
        "p": p,
        "separated": separated,
        "unconstrained_gl4_non_isomorphic": separated,
        "merged_leg_non_isomorphic_cuts": merged_leg_cuts,
        "restriction_obstructions": restriction_obstructions,
        "all_power_non_isomorphic_cuts": all_power_cuts,
        "all_power_border_restriction_obstructions": all_power_border_obstructions,
        "all_6_oriented_cuts_all_power": all_6_oriented,
        "per_cut": per_cut,
    }


def _bipartition_index_for_2v2_cut(cut: tuple[int, int] | tuple[tuple[int, int], tuple[int, int]]) -> int:
    """Map a 1-indexed balanced 2|2 cut to its index (4, 5, or 6) in `ORDER4_BIPARTITIONS`."""
    row_modes, col_modes, _ = _normalize_2v2_cut(cut)
    target = frozenset((frozenset(m - 1 for m in row_modes), frozenset(m - 1 for m in col_modes)))
    for idx in (4, 5, 6):
        a_m, b_m = ORDER4_BIPARTITIONS[idx]
        if frozenset((frozenset(a_m), frozenset(b_m))) == target:
            return idx
    raise ValueError(f"Cut {cut!r} is not one of the three balanced 2|2 cuts.")


def balanced_2v2_two_cut_coupling_mod_p(
    tensor: IntegralStructureTensor,
    axis_indices: Sequence[Sequence[int]],
    p: int,
    *,
    cut1: tuple[int, int] | tuple[tuple[int, int], tuple[int, int]] = ((1, 2), (3, 4)),
    cut2: tuple[int, int] | tuple[tuple[int, int], tuple[int, int]] = ((1, 3), (2, 4)),
    compute_joint_product_bonds: bool = True,
) -> dict[str, Any]:
    """Simultaneously evaluate two distinct balanced 2|2 cuts `C_1 = (a,b)|(c,d)` and
    `C_2 = (a,c)|(b,d)` (mirroring Figure 2.3's space-cut vs. time-cut geometry), zero floats:

      1. `cut1_rank`, `cut2_rank`: exact flattening ranks across both cuts.
      2. `shared_mode_triple_rank_profile`: over all nonzero `u_a in F_p^{d_a} \\ {0}` on the
         shared mode `a`, records the simultaneous triple of flattening ranks
         `(rk_{b|cd}(T_{u_a}), rk_{c|bd}(T_{u_a}), rk_{d|bc}(T_{u_a}))` of the order-3 slice `T_{u_a}`
         (strictly GL^4-invariant; couples all 3 cuts simultaneously).
      3. `joint_product_bond_profile` & `pareto_max_bond_pairs`: over all nonzero `(u_a, u_b, u_c)`,
         pairs `(rk(M_{C_1}(u_a otimes u_b)), rk(M_{C_2}(u_a otimes u_c)))` anchored on the SAME
         `u_a`! The Pareto frontier of achievable pairs `(r_1, r_2)` is strictly monotone under
         arbitrary unconstrained linear restriction `T' <=_{F_p} T`.
    """
    r1, c1, _ = _normalize_2v2_cut(cut1)
    r2, c2, _ = _normalize_2v2_cut(cut2)
    if frozenset((frozenset(r1), frozenset(c1))) == frozenset((frozenset(r2), frozenset(c2))):
        raise ValueError("cut1 and cut2 must be two DISTINCT balanced 2|2 cuts.")

    # Orient cut2 so r1 and r2 share exactly one mode `a`, with c1 and c2 sharing opposite mode `d`
    s_r1, s_r2, s_c2 = set(r1), set(r2), set(c2)
    if len(s_r1 & s_r2) != 1:
        r2, c2 = c2, r2
        s_r2, s_c2 = set(r2), set(c2)
    shared_a = next(iter(s_r1 & s_r2))
    only_b = next(iter(s_r1 - {shared_a}))
    only_c = next(iter(s_r2 - {shared_a}))
    opp_d = next(iter(set(c1) & s_c2))
    modes_0 = (shared_a - 1, only_b - 1, only_c - 1, opp_d - 1)

    arr, dims = _extract_order4_mod_p_array(tensor, axis_indices, p, modes_0)
    da, db, dc, dd = dims

    # Exact ranks of C_1 = (a,b)|(c,d) and C_2 = (a,c)|(b,d)
    basis_c1, _ = _extract_2v2_slice_bases_mod_p(arr, dims, p)
    cut1_rank = len(basis_c1)
    # Permute arr from (a,b,c,d) to (a,c,b,d) for cut2 rank
    arr_c2 = [[[[arr[ia][ib][ic][id_] for id_ in range(dd)] for ib in range(db)] for ic in range(dc)] for ia in range(da)]
    basis_c2, _ = _extract_2v2_slice_bases_mod_p(arr_c2, (da, dc, db, dd), p)
    cut2_rank = len(basis_c2)

    # 1. Shared-mode simultaneous order-3 slice triple-rank profile
    triple_hist: Counter[tuple[int, int, int]] = Counter()
    scale_a = p - 1
    proj_a = _projective_vectors_mod_p(da, p)

    # Precompute bitmask / dense slices per mode-a coordinate
    for ua in proj_a:
        # Order-3 slice S[ib][ic][id]
        sl = [[[0] * dd for _ in range(dc)] for _ in range(db)]
        for ia, ca in enumerate(ua):
            if ca == 0:
                continue
            ta = arr[ia]
            for ib in range(db):
                for ic in range(dc):
                    for id_ in range(dd):
                        if ta[ib][ic][id_]:
                            sl[ib][ic][id_] = (sl[ib][ic][id_] + ca * ta[ib][ic][id_]) % p

        if p == 2:
            # Mode b vs (c, d)
            m_b = [
                sum(((sl[ib][ic][id_] & 1) << (ic * dd + id_)) for ic in range(dc) for id_ in range(dd))
                for ib in range(db)
            ]
            # Mode c vs (b, d)
            m_c = [
                sum(((sl[ib][ic][id_] & 1) << (ib * dd + id_)) for ib in range(db) for id_ in range(dd))
                for ic in range(dc)
            ]
            # Mode d vs (b, c)
            m_d = [
                sum(((sl[ib][ic][id_] & 1) << (ib * dc + ic)) for ib in range(db) for ic in range(dc))
                for id_ in range(dd)
            ]
            tr = (_gf2_bitmask_rank(m_b), _gf2_bitmask_rank(m_c), _gf2_bitmask_rank(m_d))
        else:
            m_b_fp = [[sl[ib][ic][id_] for ic in range(dc) for id_ in range(dd)] for ib in range(db)]
            m_c_fp = [[sl[ib][ic][id_] for ib in range(db) for id_ in range(dd)] for ic in range(dc)]
            m_d_fp = [[sl[ib][ic][id_] for ib in range(db) for ic in range(dc)] for id_ in range(dd)]
            tr = (
                rank_mod_p(flint.nmod_mat(m_b_fp, p), p) if db and dc and dd else 0,
                rank_mod_p(flint.nmod_mat(m_c_fp, p), p) if db and dc and dd else 0,
                rank_mod_p(flint.nmod_mat(m_d_fp, p), p) if db and dc and dd else 0,
            )
        triple_hist[tr] += scale_a

    # 2. Simultaneous two-cut product-bond coupling anchored on shared mode a:
    # For each nonzero u_a, compute the distributions of rk(M_{C1}(u_a x u_b)) over u_b != 0
    # and rk(M_{C2}(u_a x u_c)) over u_c != 0, then take their exact outer-product count!
    # Notice: for fixed u_a, u_b and u_c vary independently, so computing both 1D histograms
    # per u_a gives the EXACT 3-variable joint histogram over ALL (u_a, u_b, u_c) in O(p^{da} (p^{db} + p^{dc}))!
    joint_hist: Counter[tuple[int, int]] = Counter()
    pareto_pairs: list[tuple[int, int]] = []
    if compute_joint_product_bonds and da > 0 and db > 0 and dc > 0:
        if p == 2:
            for ua_mask in range(1, 1 << da):
                # Contract mode a -> S[ib][ic][id] as bitmasks
                # For C1: rows indexed by ic (dd-bit), per ib
                s_c1 = [[0] * dc for _ in range(db)]
                # For C2: rows indexed by ib (dd-bit), per ic
                s_c2 = [[0] * db for _ in range(dc)]
                for ia in range(da):
                    if (ua_mask >> ia) & 1:
                        ta = arr[ia]
                        for ib in range(db):
                            for ic in range(dc):
                                row_mask = 0
                                for id_ in range(dd):
                                    if ta[ib][ic][id_] & 1:
                                        row_mask |= 1 << id_
                                if row_mask:
                                    s_c1[ib][ic] ^= row_mask
                                    s_c2[ic][ib] ^= row_mask

                h1: Counter[int] = Counter()
                cur1 = [0] * dc
                prev_g = 0
                for step in range(1, 1 << db):
                    g = step ^ (step >> 1)
                    bit = (g ^ prev_g).bit_length() - 1
                    sb = s_c1[bit]
                    for ic in range(dc):
                        cur1[ic] ^= sb[ic]
                    h1[_gf2_bitmask_rank(cur1)] += 1
                    prev_g = g

                h2: Counter[int] = Counter()
                cur2 = [0] * db
                prev_g = 0
                for step in range(1, 1 << dc):
                    g = step ^ (step >> 1)
                    bit = (g ^ prev_g).bit_length() - 1
                    sc = s_c2[bit]
                    for ib in range(db):
                        cur2[ib] ^= sc[ib]
                    h2[_gf2_bitmask_rank(cur2)] += 1
                    prev_g = g

                for k1, v1 in h1.items():
                    for k2, v2 in h2.items():
                        joint_hist[(k1, k2)] += v1 * v2
        else:
            proj_b = _projective_vectors_mod_p(db, p)
            proj_c = _projective_vectors_mod_p(dc, p)
            scale_3 = (p - 1) ** 3
            for ua in proj_a:
                sl = [[[0] * dd for _ in range(dc)] for _ in range(db)]
                for ia, ca in enumerate(ua):
                    if ca == 0:
                        continue
                    ta = arr[ia]
                    for ib in range(db):
                        for ic in range(dc):
                            for id_ in range(dd):
                                if ta[ib][ic][id_]:
                                    sl[ib][ic][id_] = (sl[ib][ic][id_] + ca * ta[ib][ic][id_]) % p

                h1_fp: Counter[int] = Counter()
                for ub in proj_b:
                    mat1 = [[0] * dd for _ in range(dc)]
                    for ib, cb in enumerate(ub):
                        if cb == 0:
                            continue
                        for ic in range(dc):
                            for id_ in range(dd):
                                if sl[ib][ic][id_]:
                                    mat1[ic][id_] = (mat1[ic][id_] + cb * sl[ib][ic][id_]) % p
                    h1_fp[rank_mod_p(flint.nmod_mat(mat1, p), p) if dc and dd else 0] += 1

                h2_fp: Counter[int] = Counter()
                for uc in proj_c:
                    mat2 = [[0] * dd for _ in range(db)]
                    for ic, cc in enumerate(uc):
                        if cc == 0:
                            continue
                        for ib in range(db):
                            for id_ in range(dd):
                                if sl[ib][ic][id_]:
                                    mat2[ib][id_] = (mat2[ib][id_] + cc * sl[ib][ic][id_]) % p
                    h2_fp[rank_mod_p(flint.nmod_mat(mat2, p), p) if db and dd else 0] += 1

                for k1, v1 in h1_fp.items():
                    for k2, v2 in h2_fp.items():
                        joint_hist[(k1, k2)] += v1 * v2 * scale_3

        # Compute exact maximal Pareto envelope of achievable (r_1, r_2) pairs
        achieved = sorted(joint_hist.keys())
        for pair in achieved:
            if not any(
                (other[0] >= pair[0] and other[1] >= pair[1] and other != pair)
                for other in achieved
            ):
                pareto_pairs.append(pair)

    return {
        "cut1": ((shared_a, only_b), (only_c, opp_d)),
        "cut2": ((shared_a, only_c), (only_b, opp_d)),
        "shared_mode": shared_a,
        "opposite_mode": opp_d,
        "p": p,
        "cut1_rank": cut1_rank,
        "cut2_rank": cut2_rank,
        "shared_mode_triple_rank_profile": dict(sorted(triple_hist.items())),
        "joint_product_bond_profile": dict(sorted(joint_hist.items())),
        "pareto_max_bond_pairs": pareto_pairs,
    }


def balanced_2v2_two_cut_pareto_f2_sat(
    tensor: IntegralStructureTensor,
    axis_indices: Sequence[Sequence[int]],
    *,
    cut1: tuple[int, int] | tuple[tuple[int, int], tuple[int, int]] = ((1, 2), (3, 4)),
    cut2: tuple[int, int] | tuple[tuple[int, int], tuple[int, int]] = ((1, 3), (2, 4)),
    max_sum: int = 4,
    timeout_sec: int = 15,
    cadical_bin: str | Path | None = None,
) -> dict[str, Any]:
    """Compute the exact F_2 simultaneous two-cut rank tradeoff Pareto frontier via native CaDiCaL SAT:
        Phi_{C_1, C_2}(T) = { (r_1, r_2) : r_1 + r_2 <= max_sum,
                              exists X, Y with T = X + Y, rk_{C_1}(X) <= r_1, rk_{C_2}(Y) <= r_2 }.

    Every SAT witness is independently verified over F_2 in pure Python.
    Strictly monotone under arbitrary unconstrained linear restriction `T' <=_{F_2} T`:
    `T' <=_{F_2} T  ==>  Phi_{C_1, C_2}(T) <= Phi_{C_1, C_2}(T')` and `min_two_cut_sum(T') <= min_two_cut_sum(T)`.
    """
    t0 = time.perf_counter_ns()
    idx1 = _bipartition_index_for_2v2_cut(cut1)
    idx2 = _bipartition_index_for_2v2_cut(cut2)
    if idx1 == idx2:
        raise ValueError("cut1 and cut2 must be two DISTINCT balanced 2|2 cuts.")

    dense = order4_dense_f2(tensor, axis_indices)
    sat_pairs: list[tuple[int, int]] = []
    unsat_pairs: list[tuple[int, int]] = []
    timeout_pairs: list[tuple[int, int]] = []
    min_sum: int | None = None
    min_witness: dict[str, Any] | None = None

    for total in range(max_sum + 1):
        for r1 in range(total + 1):
            r2 = total - r1
            # Skip dominated pairs that are already implied by a strictly smaller SAT pair
            if any(sr1 <= r1 and sr2 <= r2 for sr1, sr2 in sat_pairs):
                sat_pairs.append((r1, r2))
                continue
            counts = [0] * 7
            counts[idx1] = r1
            counts[idx2] = r2
            st, wit = _check_order4_partition_signature_f2_sat(
                dense, counts, timeout_sec=timeout_sec, cadical_bin=cadical_bin
            )
            if st == "SAT" and wit is not None:
                sat_pairs.append((r1, r2))
                if min_sum is None:
                    min_sum = total
                    min_witness = wit
            elif st == "UNSAT":
                unsat_pairs.append((r1, r2))
            else:
                timeout_pairs.append((r1, r2))

    pareto_min: list[tuple[int, int]] = [
        p_pair
        for p_pair in sorted(sat_pairs)
        if not any((o[0] <= p_pair[0] and o[1] <= p_pair[1] and o != p_pair) for o in sat_pairs)
    ]

    return {
        "cut1": _normalize_2v2_cut(cut1)[:2],
        "cut2": _normalize_2v2_cut(cut2)[:2],
        "max_sum_tested": max_sum,
        "min_two_cut_sum": min_sum,
        "lower_bound": (max_sum + 1) if (min_sum is None and not timeout_pairs) else min_sum,
        "pareto_min_pairs": pareto_min,
        "unsat_pairs": unsat_pairs,
        "timeout_pairs": timeout_pairs,
        "min_witness": min_witness,
        "elapsed_ms": int((time.perf_counter_ns() - t0) // 1_000_000),
    }


# =====================================================================
# 6. Exact-Rational Dual-Cone Certificate Bridge (nilplie.dual_cone)
# =====================================================================


def _clear_int_matrix_for_lean(
    A: Sequence[Sequence[int | Fraction]],
    q: Sequence[int | Fraction],
) -> tuple[list[list[int]], list[Fraction]]:
    """Clear denominators row-wise across `(A, q)` so emitted Lean certs stay purely integral."""
    A_int: list[list[int]] = []
    q_scaled: list[Fraction] = []
    for row, qi in zip(A, q, strict=True):
        row_f = [x if isinstance(x, Fraction) else Fraction(int(x)) for x in row]
        q_f = qi if isinstance(qi, Fraction) else Fraction(int(qi))
        den = q_f.denominator
        for x in row_f:
            den = math.lcm(den, x.denominator)
        A_int.append([x.numerator * (den // x.denominator) for x in row_f])
        q_scaled.append(q_f * den)
    return A_int, q_scaled


def certify_slice_combination_in_cone(
    A: Sequence[Sequence[int | Fraction]],
    q: Sequence[int | Fraction],
    *,
    basis: SignedBasis | None = None,
    branches: Sequence[tuple[str, Sequence[Fraction]]] | None = None,
    emit_lean: bool = True,
    module_name: str = "PartitionRankDualConeCert",
) -> dict[str, Any]:
    """Exact-rational dual-cone test for a `partition_rank` slice/profile constraint system.

    Decides whether there exists `lambda in Q_{>=0}^n` with `sum(lambda) = 1` and
    `A @ lambda == q` (zero floats: `Fraction` / `flint.fmpq_mat` throughout).

    When `branches` are supplied, checks them first via `check_dual_branches` as an
    `O(1)` fast path before falling back to Bland's-rule exact Phase-I Farkas simplex
    (`solve_dual_cone_exact`). Automatically emits a standalone zero-import, zero-dep
    Lean 4.36.0 certificate (`emit_dual_cone_refutation_lean` or
    `emit_dual_cone_membership_lean`) when `emit_lean=True`.
    """
    A_f = [[x if isinstance(x, Fraction) else Fraction(int(x)) for x in row] for row in A]
    q_f = [x if isinstance(x, Fraction) else Fraction(int(x)) for x in q]

    if basis is None:
        basis = compute_signed_basis(A_f)

    cert: DualConeMembership | DualConeRefutation | None = None
    if branches is not None:
        cert = check_dual_branches(A_f, q_f, branches)
    if cert is None:
        cert = solve_dual_cone_exact(A_f, q_f, basis=basis)

    lean_code: str | None = None
    if emit_lean:
        A_int, q_scaled = _clear_int_matrix_for_lean(A_f, q_f)
        if isinstance(cert, DualConeRefutation):
            # Re-verify cleared refutation shares the exact same alpha_int / q_int payload.
            # When A is already integral (standard indicator/count cones), emit directly.
            if all(
                (x if isinstance(x, Fraction) else Fraction(int(x))).denominator == 1
                for row in A_f
                for x in row
            ):
                lean_code = emit_dual_cone_refutation_lean(
                    [[int(x) for x in row] for row in A_f],
                    cert,
                    module_name=module_name,
                )
            else:
                ref_scaled = solve_dual_cone_exact(A_int, q_scaled)
                if not isinstance(ref_scaled, DualConeRefutation):
                    raise RuntimeError("Scaled integer cone unexpectedly became feasible.")
                lean_code = emit_dual_cone_refutation_lean(A_int, ref_scaled, module_name=module_name)
        else:
            lean_code = emit_dual_cone_membership_lean(A_int, q_scaled, cert, module_name=module_name)

    return {
        "certificate": cert,
        "summary": dual_cone_certificate_summary(cert),
        "basis": basis,
        "A": A_f,
        "q": q_f,
        "lean_code": lean_code,
    }


def _histogram_to_exact_prob(profile: dict[int, int], ranks: Sequence[int]) -> list[Fraction]:
    total = sum(int(v) for v in profile.values())
    if total <= 0:
        raise ValueError("Slice-rank histogram must have positive total count.")
    return [Fraction(int(profile.get(r, 0)), total) for r in ranks]


def certify_2v2_slice_profile_convex_hull_mod_p(
    target_profile: dict[int, int],
    generator_profiles: Sequence[dict[int, int]],
    *,
    basis: SignedBasis | None = None,
    branches: Sequence[tuple[str, Sequence[Fraction]]] | None = None,
    emit_lean: bool = True,
    module_name: str = "SliceProfileConeCert",
) -> dict[str, Any]:
    """Certify whether an exact mod-`p` balanced `2|2` slice-rank histogram lies in the
    convex hull of a finite family of generator histograms, using exact rational
    dual-cone arithmetic and standalone Lean 4.36.0 certificate emission.

    Constructs the exact normalization row `[1, ..., 1]` together with integer-scaled
    probability rows (over the common LCM denominator) so the resulting constraint matrix
    `A` is purely integral and directly consumable by `emit_dual_cone_*_lean`.
    """
    if not generator_profiles:
        raise ValueError("generator_profiles must be nonempty.")
    ranks = sorted(
        set(target_profile.keys()).union(*(gp.keys() for gp in generator_profiles))
    )
    t_prob = _histogram_to_exact_prob(target_profile, ranks)
    g_probs = [_histogram_to_exact_prob(gp, ranks) for gp in generator_profiles]

    # Normalization row ensures sum(lambda) = 1.
    A: list[list[int]] = [[1] * len(g_probs)]
    q: list[Fraction] = [Fraction(1)]
    for idx in range(len(ranks)):
        den = t_prob[idx].denominator
        for gp in g_probs:
            den = math.lcm(den, gp[idx].denominator)
        A.append([gp[idx].numerator * (den // gp[idx].denominator) for gp in g_probs])
        q.append(t_prob[idx] * den)

    result = certify_slice_combination_in_cone(
        A,
        q,
        basis=basis,
        branches=branches,
        emit_lean=emit_lean,
        module_name=module_name,
    )
    result["ranks"] = ranks
    return result
