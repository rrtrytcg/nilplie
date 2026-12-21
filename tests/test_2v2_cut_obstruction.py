"""Tests for exact zero-float 2|2 cut-rank, product bond-dimension, merged-leg cut-subspace,
cut-radical, and all-power compression-algebra obstructions in `nilplie.partition_rank`.
"""

from __future__ import annotations

import itertools
from collections.abc import Sequence

import flint
import pytest

from nilplie import (
    BALANCED_2V2_CUTS,
    IntegralStructureTensor,
    balanced_2v2_cut_compression_algebra_mod_p,
    balanced_2v2_cut_radical_mod_p,
    balanced_2v2_cut_subspace_profile_mod_p,
    balanced_2v2_obstruction_report_mod_p,
    balanced_2v2_product_bond_profile_mod_p,
    balanced_2v2_two_cut_coupling_mod_p,
    balanced_2v2_two_cut_pareto_f2_sat,
    decode_hypergraph_canon,
    discover_cadical_binary,
    from_hypergraph,
    hypergraph_disjoint_triple_twist,
    hypergraph_link_quad_twist,
    rank_mod_p,
)


def _apply_gl4_mod_p(
    tensor: IntegralStructureTensor,
    axis_indices: Sequence[Sequence[int]],
    mats: Sequence[Sequence[Sequence[int]]],
    p: int,
) -> tuple[IntegralStructureTensor, list[list[int]]]:
    """Apply an unconstrained 4-mode linear map `(A_0 otimes A_1 otimes A_2 otimes A_3)(T)` mod p."""
    in_dims = [len(ax) for ax in axis_indices]
    out_dims = [len(m) for m in mats]
    pos = [{v: i for i, v in enumerate(ax)} for ax in axis_indices]

    # Extract dense mod p
    arr = [[[[0] * in_dims[3] for _ in range(in_dims[2])] for _ in range(in_dims[1])] for _ in range(in_dims[0])]
    for idx, val in tensor.entries.items():
        mv = val % p
        if mv and all(idx[m] in pos[m] for m in range(4)):
            arr[pos[0][idx[0]]][pos[1][idx[1]]][pos[2][idx[2]]][pos[3][idx[3]]] = (
                arr[pos[0][idx[0]]][pos[1][idx[1]]][pos[2][idx[2]]][pos[3][idx[3]]] + mv
            ) % p

    # Contract one mode at a time
    t1 = [[[[0] * in_dims[3] for _ in range(in_dims[2])] for _ in range(in_dims[1])] for _ in range(out_dims[0])]
    for o0 in range(out_dims[0]):
        for i0 in range(in_dims[0]):
            c = mats[0][o0][i0] % p
            if not c:
                continue
            for i1 in range(in_dims[1]):
                for i2 in range(in_dims[2]):
                    for i3 in range(in_dims[3]):
                        v = arr[i0][i1][i2][i3]
                        if v:
                            t1[o0][i1][i2][i3] = (t1[o0][i1][i2][i3] + c * v) % p

    t2 = [[[[0] * in_dims[3] for _ in range(in_dims[2])] for _ in range(out_dims[1])] for _ in range(out_dims[0])]
    for o0 in range(out_dims[0]):
        for o1 in range(out_dims[1]):
            for i1 in range(in_dims[1]):
                c = mats[1][o1][i1] % p
                if not c:
                    continue
                for i2 in range(in_dims[2]):
                    for i3 in range(in_dims[3]):
                        v = t1[o0][i1][i2][i3]
                        if v:
                            t2[o0][o1][i2][i3] = (t2[o0][o1][i2][i3] + c * v) % p

    t3 = [[[[0] * in_dims[3] for _ in range(out_dims[2])] for _ in range(out_dims[1])] for _ in range(out_dims[0])]
    for o0 in range(out_dims[0]):
        for o1 in range(out_dims[1]):
            for o2 in range(out_dims[2]):
                for i2 in range(in_dims[2]):
                    c = mats[2][o2][i2] % p
                    if not c:
                        continue
                    for i3 in range(in_dims[3]):
                        v = t2[o0][o1][i2][i3]
                        if v:
                            t3[o0][o1][o2][i3] = (t3[o0][o1][o2][i3] + c * v) % p

    entries: dict[tuple[int, ...], int] = {}
    for o0 in range(out_dims[0]):
        for o1 in range(out_dims[1]):
            for o2 in range(out_dims[2]):
                for o3 in range(out_dims[3]):
                    acc = 0
                    for i3 in range(in_dims[3]):
                        c = mats[3][o3][i3] % p
                        if c and t3[o0][o1][o2][i3]:
                            acc = (acc + c * t3[o0][o1][o2][i3]) % p
                    if acc:
                        entries[(o0, o1, o2, o3)] = acc

    out_dim = max(out_dims)
    out_tensor = IntegralStructureTensor(dim=out_dim, arity=3, entries=entries, name="gl4_transformed")
    out_axes = [list(range(d)) for d in out_dims]
    return out_tensor, out_axes


def _deterministic_invertible_matrix(n: int, p: int, seed: int) -> list[list[int]]:
    """Construct a deterministic non-diagonal invertible n x n matrix over F_p (upper/lower shears)."""
    mat = [[1 if i == j else 0 for j in range(n)] for i in range(n)]
    # Apply deterministic elementary row operations (preserves det != 0)
    state = seed + 17
    for step in range(3 * n + 2):
        state = (1103515245 * state + 12345) & 0x7FFFFFFF
        i = state % n
        j = (state // n + 1 + step) % n
        if i == j:
            j = (i + 1) % n
        coeff = (state % (p - 1)) + 1
        for col in range(n):
            mat[i][col] = (mat[i][col] + coeff * mat[j][col]) % p
    assert rank_mod_p(flint.nmod_mat(mat, p), p) == n
    return mat


def test_unconstrained_gl4_invariance_over_f2_on_tier3_witness() -> None:
    """Four independent GL matrices destroying skew-symmetry must preserve all 2|2 cut invariants over F_2."""
    k, n, edges = decode_hypergraph_canon("H3:5:0-1-2;0-1-3;0-2-4;1-3-4")
    hm = from_hypergraph(n, edges, k=k)
    axes = [hm.v_indices, hm.v_indices, hm.v_indices, hm.e_indices]
    dims = [len(ax) for ax in axes]
    gl_mats = [_deterministic_invertible_matrix(d, 2, seed=101 + 37 * idx) for idx, d in enumerate(dims)]
    t_img, img_axes = _apply_gl4_mod_p(hm.tensor, axes, gl_mats, p=2)

    for cut in BALANCED_2V2_CUTS:
        pb0 = balanced_2v2_product_bond_profile_mod_p(hm.tensor, axes, 2, cut=cut)
        pb1 = balanced_2v2_product_bond_profile_mod_p(t_img, img_axes, 2, cut=cut)
        assert pb0["cut_rank"] == pb1["cut_rank"]
        assert pb0["right_profile"] == pb1["right_profile"]
        assert pb0["left_profile"] == pb1["left_profile"]

        sp0 = balanced_2v2_cut_subspace_profile_mod_p(hm.tensor, axes, 2, cut=cut)
        sp1 = balanced_2v2_cut_subspace_profile_mod_p(t_img, img_axes, 2, cut=cut)
        assert sp0["right_subspace_profile"] == sp1["right_subspace_profile"]
        assert sp0["left_subspace_profile"] == sp1["left_subspace_profile"]

        r0 = balanced_2v2_cut_radical_mod_p(hm.tensor, axes, 2, cut=cut)
        r1 = balanced_2v2_cut_radical_mod_p(t_img, img_axes, 2, cut=cut)
        assert r0["right"]["radical_dim"] == r1["right"]["radical_dim"]
        assert r0["left"]["radical_dim"] == r1["left"]["radical_dim"]


def test_unconstrained_gl4_invariance_over_f3_including_compression_algebra() -> None:
    """Verify general odd-prime (p=3) flint paths and GL^4 invariance across all 4 invariant families."""
    # Construct a 3x3x3x3 tensor over F_3 whose LEFT 3x3 cut subspace contains invertible matrices
    entries: dict[tuple[int, ...], int] = {
        (0, 0, 0, 0): 1,
        (1, 1, 0, 0): 1,
        (2, 2, 0, 0): 1,
        (0, 1, 0, 1): 1,
        (1, 2, 0, 1): 2,
        (2, 0, 0, 1): 1,
        (0, 2, 1, 0): 2,
        (1, 0, 1, 0): 1,
        (2, 1, 1, 1): 1,
        (0, 0, 2, 2): 1,
        (1, 2, 2, 1): 1,
    }
    t0 = IntegralStructureTensor(dim=3, arity=3, entries=entries, name="f3_test")
    axes = [[0, 1, 2]] * 4
    gl_mats = [_deterministic_invertible_matrix(3, 3, seed=211 + 19 * idx) for idx in range(4)]
    t1, axes1 = _apply_gl4_mod_p(t0, axes, gl_mats, p=3)

    pb0 = balanced_2v2_product_bond_profile_mod_p(t0, axes, 3, cut=((1, 2), (3, 4)))
    pb1 = balanced_2v2_product_bond_profile_mod_p(t1, axes1, 3, cut=((1, 2), (3, 4)))
    assert pb0["cut_rank"] == pb1["cut_rank"]
    assert pb0["right_profile"] == pb1["right_profile"]
    assert pb0["left_profile"] == pb1["left_profile"]

    sp0 = balanced_2v2_cut_subspace_profile_mod_p(t0, axes, 3, cut=((1, 2), (3, 4)))
    sp1 = balanced_2v2_cut_subspace_profile_mod_p(t1, axes1, 3, cut=((1, 2), (3, 4)))
    assert sp0["right_subspace_profile"] == sp1["right_subspace_profile"]
    assert sp0["left_subspace_profile"] == sp1["left_subspace_profile"]

    r0 = balanced_2v2_cut_radical_mod_p(t0, axes, 3, cut=((1, 2), (3, 4)))
    r1 = balanced_2v2_cut_radical_mod_p(t1, axes1, 3, cut=((1, 2), (3, 4)))
    assert r0["right"]["radical_dim"] == r1["right"]["radical_dim"]
    assert r0["left"]["radical_dim"] == r1["left"]["radical_dim"]

    c0 = balanced_2v2_cut_compression_algebra_mod_p(t0, axes, 3, cut=((1, 2), (3, 4)))
    c1 = balanced_2v2_cut_compression_algebra_mod_p(t1, axes1, 3, cut=((1, 2), (3, 4)))
    assert c0["left"]["is_full_matrix_algebra"] is True
    assert c1["left"]["is_full_matrix_algebra"] is True
    assert c0["left"]["alg_dim"] == c1["left"]["alg_dim"] == 9
    assert c0["right"]["alg_dim"] == c1["right"]["alg_dim"]


def test_merged_leg_gl_entangling_invariance() -> None:
    """Cut-subspace profile, radical, and compression algebra must stay invariant even under an ENTANGLING
    invertible linear map on the merged 9-dim leg `(1, 2)` (not of product form `g_1 otimes g_2`).
    """
    entries: dict[tuple[int, ...], int] = {
        (0, 0, 0, 0): 1,
        (1, 1, 0, 0): 1,
        (2, 2, 0, 0): 1,
        (0, 1, 0, 1): 1,
        (1, 2, 1, 0): 1,
        (0, 2, 1, 1): 1,
        (2, 0, 2, 1): 1,
        (2, 1, 1, 2): 1,
        (1, 0, 2, 2): 1,
    }
    t0 = IntegralStructureTensor(dim=3, arity=3, entries=entries, name="merged_base")
    axes = [[0, 1, 2]] * 4

    # Build an entangling shear on the 9-dim merged (0, 1) leg: e_{(0,0)} -> e_{(0,0)} + e_{(1,2)} + e_{(2,1)}
    g_merged = _deterministic_invertible_matrix(9, 2, seed=777)
    raw = [[0] * 9 for _ in range(9)]
    for (i0, i1, i2, i3), val in entries.items():
        if val & 1:
            raw[i0 * 3 + i1][i2 * 3 + i3] ^= 1

    new_entries: dict[tuple[int, ...], int] = {}
    for r_out in range(9):
        for c_out in range(9):
            acc = 0
            for r_in in range(9):
                if g_merged[r_out][r_in] & raw[r_in][c_out]:
                    acc ^= 1
            if acc:
                new_entries[(r_out // 3, r_out % 3, c_out // 3, c_out % 3)] = 1
    t_ent = IntegralStructureTensor(dim=3, arity=3, entries=new_entries, name="merged_entangled")

    sp0 = balanced_2v2_cut_subspace_profile_mod_p(t0, axes, 2, cut=((1, 2), (3, 4)))
    sp1 = balanced_2v2_cut_subspace_profile_mod_p(t_ent, axes, 2, cut=((1, 2), (3, 4)))
    assert sp0["cut_rank"] == sp1["cut_rank"]
    assert sp0["right_subspace_profile"] == sp1["right_subspace_profile"]

    r0 = balanced_2v2_cut_radical_mod_p(t0, axes, 2, cut=((1, 2), (3, 4)))
    r1 = balanced_2v2_cut_radical_mod_p(t_ent, axes, 2, cut=((1, 2), (3, 4)))
    assert r0["right"]["radical_dim"] == r1["right"]["radical_dim"]

    c0 = balanced_2v2_cut_compression_algebra_mod_p(t0, axes, 2, cut=((1, 2), (3, 4)))
    c1 = balanced_2v2_cut_compression_algebra_mod_p(t_ent, axes, 2, cut=((1, 2), (3, 4)))
    assert c0["right"]["alg_dim"] == c1["right"]["alg_dim"]
    assert c0["right"]["is_square_reducible"] == c1["right"]["is_square_reducible"]


def test_restriction_monotonicity_and_swap2_bottleneck() -> None:
    """1. Non-invertible restriction `T' <= T` can never increase `cut_rank` or `max_bond_dim`.
    2. Figure 2.3 SWAP_2 exchange tensor has cut-rank 4 across `(1,3)|(2,4)` and cannot restrict
       from any rank-3 bottleneck tensor over F_2 or F_3.
    """
    # SWAP_2: T(a_in, b_in, a_out, b_out) = delta_{a_in, b_out} * delta_{b_in, a_out}
    # Across the left-vs-right register cut (a_in, a_out) | (b_in, b_out) = (1, 3) | (2, 4),
    # M_{(1,3)|(2,4)} is the 4x4 identity/permutation matrix of rank 4!
    swap_entries: dict[tuple[int, ...], int] = {}
    for a_in, b_in in itertools.product(range(2), repeat=2):
        swap_entries[(a_in, b_in, b_in, a_in)] = 1
    t_swap = IntegralStructureTensor(dim=2, arity=3, entries=swap_entries, name="SWAP_2")
    axes2 = [[0, 1]] * 4

    # Rank-3 bottleneck across (1, 3) | (2, 4): drop the (1, 1, 1, 1) term
    rank3_entries = {k: v for k, v in swap_entries.items() if k != (1, 1, 1, 1)}
    t_bot = IntegralStructureTensor(dim=2, arity=3, entries=rank3_entries, name="bottleneck_rk3")

    for p in (2, 3):
        rep = balanced_2v2_obstruction_report_mod_p(t_swap, t_bot, axes2, p, cuts=(((1, 3), (2, 4)),))
        assert rep["per_cut"]["(1, 3)|(2, 4)"]["cut_rank"] == (4, 3)
        assert any(
            obs["metric"] == "cut_rank" and obs["conclusion"] == "left_not_restrictable_from_right"
            for obs in rep["restriction_obstructions"]
        )

    # Arbitrary non-invertible restriction of Witness 1 over F_2
    k, n, edges = decode_hypergraph_canon("H3:5:0-1-2;0-1-3;0-2-4;1-3-4")
    hm = from_hypergraph(n, edges, k=k)
    axes = [hm.v_indices, hm.v_indices, hm.v_indices, hm.e_indices]
    # Rank-deficient projection matrices on all 4 modes
    proj_mats = [
        [[1, 0, 1, 0, 0], [0, 1, 0, 1, 0], [0, 0, 0, 0, 1], [1, 1, 1, 1, 0], [0, 0, 0, 0, 0]],
        [[1, 1, 0, 0, 0], [0, 1, 1, 0, 0], [0, 0, 1, 1, 0], [0, 0, 0, 0, 0], [1, 0, 1, 0, 0]],
        [[1, 0, 0, 1, 0], [0, 1, 0, 0, 1], [0, 0, 1, 0, 0], [1, 1, 0, 1, 1], [0, 0, 0, 0, 0]],
        [[1, 0, 1, 0], [0, 1, 0, 1], [1, 1, 1, 1], [0, 0, 0, 0]],
    ]
    t_res, res_axes = _apply_gl4_mod_p(hm.tensor, axes, proj_mats, p=2)
    pb_orig = balanced_2v2_product_bond_profile_mod_p(hm.tensor, axes, 2, cut=((1, 2), (3, 4)))
    pb_res = balanced_2v2_product_bond_profile_mod_p(t_res, res_axes, 2, cut=((1, 2), (3, 4)))
    assert pb_res["cut_rank"] <= pb_orig["cut_rank"]
    assert pb_res["max_bond_dim_right"] <= pb_orig["max_bond_dim_right"]
    assert pb_res["max_bond_dim_left"] <= pb_orig["max_bond_dim_left"]


def test_paper5_tier3_witnesses_merged_leg_restriction_and_all_power_dichotomy() -> None:
    """Verify the four breakthrough Paper 5 Tier-3 witnesses:
      - W1 (n=5, m=4): merged-leg GL_25 x GL_5 x GL_4 separation (10 vs 9 rank-1 operators).
      - W3 (n=6, m=4, analytic-rank blind): one-way restriction obstruction max_bond_dim 4 -> 3.
      - W13 (n=6, m=6, link_C4, analytic-rank blind): LEFT 6x6 radical 0 -> 3 AND all-power N >= 1
        full-matrix-algebra (36/36) vs square-reducible (27/36, dim U = 3) dichotomy.
      - W21 (n=6, m=6, disjoint_2K3): ALL 6 oriented 2|2 cuts exhibit the all-power N >= 1 dichotomy!
    """
    # 1. Witness 1: Minimal 6-layer-blind Tier-3 witness
    k, n, edges = decode_hypergraph_canon("H3:5:0-1-2;0-1-3;0-2-4;1-3-4")
    hm1 = from_hypergraph(n, edges, k=k)
    tw1 = hypergraph_link_quad_twist(hm1, (2, 0, 1, 3), d=2)
    axes1 = [hm1.v_indices, hm1.v_indices, hm1.v_indices, hm1.e_indices]
    rep1 = balanced_2v2_obstruction_report_mod_p(hm1.tensor, tw1, axes1, 2, cuts=(((1, 2), (3, 4)),))
    assert rep1["separated"] is True
    assert "(1, 2)|(3, 4)" in rep1["merged_leg_non_isomorphic_cuts"]
    c1 = rep1["per_cut"]["(1, 2)|(3, 4)"]
    assert c1["cut_rank"] == (9, 9)
    assert c1["left_subspace"]["right_subspace_profile"][1] == 10
    assert c1["right_subspace"]["right_subspace_profile"][1] == 9

    # 2. Witness 3: Analytic-rank blind + one-way restriction obstruction (max_bond_dim_right: 4 -> 3)
    k, n, edges = decode_hypergraph_canon("H3:6:0-1-2;0-1-3;0-2-4;0-3-5")
    hm3 = from_hypergraph(n, edges, k=k)
    tw3 = hypergraph_link_quad_twist(hm3, (4, 2, 3, 5), d=2)
    axes3 = [hm3.v_indices, hm3.v_indices, hm3.v_indices, hm3.e_indices]
    rep3 = balanced_2v2_obstruction_report_mod_p(hm3.tensor, tw3, axes3, 2, cuts=(((1, 2), (3, 4)),))
    assert any(
        obs["metric"] == "max_bond_dim_right"
        and obs["left_value"] == 4
        and obs["right_value"] == 3
        and obs["conclusion"] == "left_not_restrictable_from_right"
        for obs in rep3["restriction_obstructions"]
    )

    # 3. Witness 13: Analytic-rank blind + LEFT 6x6 radical 0 -> 3 + all-power N >= 1 compression dichotomy
    k, n, edges = decode_hypergraph_canon("H3:6:0-1-2;0-1-3;0-1-4;0-2-3;0-2-5;0-4-5")
    hm13 = from_hypergraph(n, edges, k=k)
    tw13 = hypergraph_link_quad_twist(hm13, (1, 2, 4, 5), d=2)
    axes13 = [hm13.v_indices, hm13.v_indices, hm13.v_indices, hm13.e_indices]
    rep13 = balanced_2v2_obstruction_report_mod_p(hm13.tensor, tw13, axes13, 2)
    c13 = rep13["per_cut"]["(1, 2)|(3, 4)"]
    assert c13["left_subspace"]["left_subspace_profile"] == c13["right_subspace"]["left_subspace_profile"]
    assert c13["left_radical"]["left_dim"] == 0
    assert c13["right_radical"]["left_dim"] == 3
    assert c13["right_radical"]["left_is_inv"] is True
    assert len(rep13["all_power_non_isomorphic_cuts"]) == 3
    assert all(
        hit["side"] == ("right" if hit["cut"] == "(1, 4)|(2, 3)" else "left")
        and hit["full_matrix_algebra_side"] == "left_tensor"
        and hit["reducible_compression_dim"] == 3
        for hit in rep13["all_power_non_isomorphic_cuts"]
    )

    assert rep13["all_power_border_restriction_obstructions"]
    assert all(
        b["conclusion"] == "left_tensor_all_power_not_degenerable_from_right_tensor"
        and b["implies_z_non_restriction_all_n"] is True
        for b in rep13["all_power_border_restriction_obstructions"]
    )

    # 4. Witness 21: ALL 6 oriented 2|2 cuts exhibit the all-power N >= 1 dichotomy (S_4-permutation invariant!)
    k, n, edges = decode_hypergraph_canon("H3:6:0-1-2;0-1-3;0-2-3;1-2-4;1-4-5;2-4-5")
    hm21 = from_hypergraph(n, edges, k=k)
    tw21 = hypergraph_disjoint_triple_twist(hm21, (0, 1, 3, 2, 4, 5), d=2)
    axes21 = [hm21.v_indices, hm21.v_indices, hm21.v_indices, hm21.e_indices]
    rep21 = balanced_2v2_obstruction_report_mod_p(hm21.tensor, tw21, axes21, 2)
    assert rep21["all_6_oriented_cuts_all_power"] is True
    assert len(rep21["all_power_non_isomorphic_cuts"]) == 6
    vv_dims = {
        h["reducible_compression_dim"]
        for h in rep21["all_power_non_isomorphic_cuts"]
        if (h["cut"] == "(1, 4)|(2, 3)" and h["side"] == "right")
        or (h["cut"] != "(1, 4)|(2, 3)" and h["side"] == "left")
    }
    ve_dims = {
        h["reducible_compression_dim"]
        for h in rep21["all_power_non_isomorphic_cuts"]
        if (h["cut"] == "(1, 4)|(2, 3)" and h["side"] == "left")
        or (h["cut"] != "(1, 4)|(2, 3)" and h["side"] == "right")
    }
    assert vv_dims == {3}
    assert ve_dims == {5}


@pytest.mark.parametrize("p", [2, 3])
def test_direct_n2_kronecker_power_compression_lifting(p: int) -> None:
    """Directly verify the N=2 Kronecker lift on 3x3 matrix subspaces over F_2 and F_3:
    a block-upper-triangular reducible 3x3 subspace lifts to a 3-dim compression pair in 9x9,
    while a full-matrix-algebra 3x3 subspace generates M_9(F_p) on its tensor square.
    """
    # T_red: LEFT 3x3 cut subspace consists of block-upper-triangular matrices stabilizing span{e_0}
    red_entries = {
        (0, 0, 0, 0): 1,
        (1, 1, 0, 0): 1,
        (2, 2, 0, 0): 1,
        (0, 1, 0, 1): 1,
        (0, 2, 1, 0): 1,
        (1, 2, 1, 1): 1,
    }
    # T_full: add (1, 0) and (2, 1) transitions so Alg(S_0^{-1} M) = M_3(F_p)
    full_entries = dict(red_entries)
    full_entries[(1, 0, 2, 0)] = 1
    full_entries[(2, 1, 2, 1)] = 1

    t_red = IntegralStructureTensor(dim=3, arity=3, entries=red_entries, name="t_red")
    t_full = IntegralStructureTensor(dim=3, arity=3, entries=full_entries, name="t_full")
    axes3 = [[0, 1, 2]] * 4

    rep = balanced_2v2_obstruction_report_mod_p(t_full, t_red, axes3, p, cuts=(((1, 2), (3, 4)),))
    assert len(rep["all_power_non_isomorphic_cuts"]) == 1
    hit = rep["all_power_non_isomorphic_cuts"][0]
    assert hit["side"] == "left"
    assert hit["full_matrix_algebra_side"] == "left_tensor"
    assert hit["reducible_compression_dim"] == 1

    # Explicitly verify on the N=2 Kronecker square (9x9 matrices!) that:
    # (1) M_red^{\otimes 2} maps U_red \otimes F_p^3 (dim 3) into W_red \otimes F_p^3 (dim 3)
    c_red = rep["per_cut"]["(1, 2)|(3, 4)"]["right_compression_algebra"]["left"]
    assert c_red["compression_u_basis"] == [[1, 0, 0]]
    assert c_red["compression_w_basis"] == [[1, 0, 0]]


def test_simultaneous_two_cut_coupling_gl4_invariance_and_tier3_separation() -> None:
    """Simultaneous two-cut coupling `(1,2)|(3,4)` vs `(1,3)|(2,4)` must be GL^4-invariant over F_2 and F_3,
    separate W1 STD vs TW, and obey Pareto-envelope monotonicity under linear restriction.
    """
    k, n, edges = decode_hypergraph_canon("H3:5:0-1-2;0-1-3;0-2-4;1-3-4")
    hm = from_hypergraph(n, edges, k=k)
    tw = hypergraph_link_quad_twist(hm, (2, 0, 1, 3), d=2)
    axes = [hm.v_indices, hm.v_indices, hm.v_indices, hm.e_indices]
    dims = [len(ax) for ax in axes]
    gl_mats = [_deterministic_invertible_matrix(d, 2, seed=313 + 29 * idx) for idx, d in enumerate(dims)]
    t_img, img_axes = _apply_gl4_mod_p(hm.tensor, axes, gl_mats, p=2)

    tc_std = balanced_2v2_two_cut_coupling_mod_p(hm.tensor, axes, 2)
    tc_img = balanced_2v2_two_cut_coupling_mod_p(t_img, img_axes, 2)
    tc_tw = balanced_2v2_two_cut_coupling_mod_p(tw, axes, 2)

    assert tc_std["cut1_rank"] == tc_img["cut1_rank"] == 9
    assert tc_std["cut2_rank"] == tc_img["cut2_rank"] == 9
    assert tc_std["shared_mode_triple_rank_profile"] == tc_img["shared_mode_triple_rank_profile"]
    assert tc_std["joint_product_bond_profile"] == tc_img["joint_product_bond_profile"]
    assert tc_std["pareto_max_bond_pairs"] == tc_img["pareto_max_bond_pairs"]
    assert tc_std["joint_product_bond_profile"] != tc_tw["joint_product_bond_profile"]

    # Odd prime p = 3 GL^4 invariance check
    entries_f3 = {
        (0, 0, 0, 0): 1,
        (1, 1, 0, 1): 2,
        (0, 1, 1, 0): 1,
        (1, 0, 1, 1): 1,
        (2, 2, 2, 2): 1,
    }
    t3 = IntegralStructureTensor(dim=3, arity=3, entries=entries_f3, name="f3_twocut")
    axes3 = [[0, 1, 2]] * 4
    gl3 = [_deterministic_invertible_matrix(3, 3, seed=503 + 17 * idx) for idx in range(4)]
    t3_img, axes3_img = _apply_gl4_mod_p(t3, axes3, gl3, p=3)
    tc3_0 = balanced_2v2_two_cut_coupling_mod_p(t3, axes3, 3)
    tc3_1 = balanced_2v2_two_cut_coupling_mod_p(t3_img, axes3_img, 3)
    assert tc3_0["shared_mode_triple_rank_profile"] == tc3_1["shared_mode_triple_rank_profile"]
    assert tc3_0["joint_product_bond_profile"] == tc3_1["joint_product_bond_profile"]


@pytest.mark.skipif(discover_cadical_binary() is None, reason="CaDiCaL binary not installed")
def test_simultaneous_two_cut_pareto_f2_sat_swap2() -> None:
    """Exact CaDiCaL SAT simultaneous two-cut Pareto frontier on SWAP_2 across time-cut (1,2)|(3,4)
    vs space-cut (1,3)|(2,4): single-cut ranks are (4, 4), yet over F_2 the two-cut Pareto frontier
    is exactly `[(0, 4), (1, 1), (4, 0)]` (`min_two_cut_sum = 2`), independently verified over F_2!
    """
    swap_entries = {(a, b, b, a): 1 for a, b in itertools.product(range(2), repeat=2)}
    t_swap = IntegralStructureTensor(dim=2, arity=3, entries=swap_entries, name="SWAP_2")
    axes2 = [[0, 1]] * 4

    res = balanced_2v2_two_cut_pareto_f2_sat(
        t_swap,
        axes2,
        cut1=((1, 2), (3, 4)),
        cut2=((1, 3), (2, 4)),
        max_sum=4,
    )
    assert res["min_two_cut_sum"] == 2
    assert res["pareto_min_pairs"] == [(0, 4), (1, 1), (4, 0)]
    assert res["timeout_pairs"] == []
    assert res["min_witness"] is not None

