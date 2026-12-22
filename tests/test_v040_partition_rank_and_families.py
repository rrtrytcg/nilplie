"""Tests for nilplie v0.4.0 (Track 2 — The Engine Room):
1. Strict zero-float AST compliance & zero-shebang parity across all `src/nilplie/` modules.
2. Track 2.1 (`partition_rank.py`):
   - Exact mod-p 1-shadow and 2-shadow defects `(delta_1, delta_2)` cracking the 48 vs. 159 split.
   - Balanced 2|2 slice-rank profile vs. mode-4 slice-rank profile.
   - 4-partite mode-1 contraction invariant separating Tier-3 (7-flattening-blind + mode-4-slice-blind
     + analytic-rank-blind) twists.
   - Exact integer Lovett analytic-rank lower bounds (`arank <= prank <= srank`).
   - Native CaDiCaL F_2 SAT oracle (`exact_order3_slice_rank_f2_sat`, `exact_order4_partition_rank_f2_sat`).
   - Complete 2,177-hypergraph n <= 6 census parity & structural hierarchy classification.
3. Track 2.2 (`families.py`, `sniper.py`, `independent_verifier.py`, `cli.py`):
   - Parametric k-Lie Plucker families B_{k+2} (B_4, B_5, B_6) & A_{k+5}.
   - Parametric non-Lie varieties: right Leibniz, omega-Lie, Z_2-graded Lie superalgebras.
   - Lexicographic `nilplie snipe --family` with stdlib `independent_verifier.py` cross-check,
     standalone `REFUTATION_BUNDLE/` emission, and live zero-dep Lean 4.36.0 3-axiom verification.
"""

from __future__ import annotations

import ast
import itertools
import json
import random
import shutil
import subprocess
import sys
from pathlib import Path

import pytest

from nilplie import (
    ALLOWED_LEAN_AXIOMS,
    BALANCED_2V2_CUTS,
    IntegralStructureTensor,
    __version__,
    all_flattening_snfs,
    balanced_2v2_flattening_snfs,
    balanced_2v2_slice_rank_profile_mod_p,
    center_dim,
    check_filippov,
    check_jacobi,
    check_omega_jacobi,
    check_right_leibniz,
    classify_k3_hypergraph_census,
    classify_k3_twist_tier,
    discover_cadical_binary,
    exact_analytic_rank_data_mod_p,
    exact_order3_slice_rank_f2_sat,
    exact_order4_partition_rank_f2_sat,
    four_partite_contraction_profile_mod_p,
    from_hypergraph,
    hypergraph_disjoint_triple_twist,
    hypergraph_link_quad_twist,
    hypergraph_twisted_zform,
    is_shifted_hypergraph,
    k_lie_qder_and_pure_systems,
    omega_lie_family,
    order4_dense_f2,
    order4_partition_rank_bounds_mod_p,
    plucker_ak5_family,
    plucker_bk2_family,
    right_leibniz_family,
    shadow_defects_mod_p,
    snipe_family,
    super_heisenberg_family,
    tensor_mode4_slice_rank_profile_mod_p,
)
from nilplie.cli import main as cli_main
from nilplie.enumeration import decode_hypergraph_canon

HAS_LEAN = shutil.which("lake") is not None and shutil.which("leanchecker") is not None
HAS_CADICAL = discover_cadical_binary() is not None


# =====================================================================
# 1. Version, Zero-Float AST Audit & Zero-Shebang Windows/Linux Parity
# =====================================================================


def test_version_and_strict_zero_float_ast_audit() -> None:
    assert __version__ == "0.5.1"
    src_root = Path(__file__).resolve().parents[1] / "src" / "nilplie"
    forbidden_modules = {"numpy", "scipy", "mpmath"}
    py_files = sorted(src_root.rglob("*.py"))
    assert len(py_files) >= 15

    for p in py_files:
        text = p.read_text(encoding="utf-8")
        assert not text.startswith("#!"), f"Shebang forbidden for Windows-to-Linux parity: {p}"
        tree = ast.parse(text, filename=str(p))
        for node in ast.walk(tree):
            if isinstance(node, ast.Constant):
                assert not isinstance(node.value, float), f"Float literal {node.value!r} forbidden in {p}:{node.lineno}"
            if isinstance(node, ast.Name):
                assert node.id != "float", f"`float` reference forbidden in {p}:{node.lineno}"
            if isinstance(node, ast.Import):
                for alias in node.names:
                    assert alias.name.split(".")[0] not in forbidden_modules, f"Forbidden import {alias.name} in {p}"
            if isinstance(node, ast.ImportFrom) and node.module:
                assert (
                    node.module.split(".")[0] not in forbidden_modules
                ), f"Forbidden import from {node.module} in {p}"


# =====================================================================
# 2. Track 2.1 — Shadow Defects, Contraction Cuts, Analytic Rank, SAT
# =====================================================================


def test_shadow_defects_and_tier_hierarchy_on_canonical_witnesses() -> None:
    # Tier 1: Balanced 2|2 caught (delta_1 == 0, delta_2 == 1)
    k, n, edges = decode_hypergraph_canon("H3:5:0-1-2;0-1-3;0-1-4;2-3-4")
    hm1 = from_hypergraph(n, edges, k=k)
    tw1 = hypergraph_link_quad_twist(hm1, (0, 1, 3, 4), d=2)
    t1 = classify_k3_twist_tier(hm1, tw1, p=2)
    assert t1["tier"] == "tier1_2v2_caught"
    assert (t1["delta_1"], t1["delta_2"]) == (0, 1)
    # Over odd prime p=3, d=2 twist is invertible so zero shadow defects!
    assert shadow_defects_mod_p(tw1, hm1.v_indices, hm1.e_indices, 3, sh1_q=5, sh2_q=10) == (0, 0)
    # Exact match with balanced 2|2 SNF torsion
    axes1 = [hm1.v_indices, hm1.v_indices, hm1.v_indices, hm1.e_indices]
    snf1 = balanced_2v2_flattening_snfs(tw1, axis_indices=axes1)
    assert any(any(d > 1 for d in invs) for invs in snf1.values())

    # Tier 2: 7-flattening-blind, separated by mod-2 mode-4 slice profile (Sunflower_5)
    k, n, edges = decode_hypergraph_canon("H3:5:0-1-2;0-3-4")
    hm2 = from_hypergraph(n, edges, k=k)
    tw2 = hypergraph_link_quad_twist(hm2, (1, 2, 3, 4), d=2)
    t2 = classify_k3_twist_tier(hm2, tw2, p=2)
    assert t2["tier"] == "tier2_7flat_blind_mode4_sep"
    assert (t2["delta_1"], t2["delta_2"]) == (0, 0)
    # Balanced 2|2 slice-rank profile agrees with mode-4 slice-rank profile over F_2 and F_3
    for p in (2, 3):
        assert balanced_2v2_slice_rank_profile_mod_p(hm2.tensor, hm2.v_indices, hm2.e_indices, p) == (
            tensor_mode4_slice_rank_profile_mod_p(hm2.tensor, hm2.v_indices, hm2.e_indices, p)
        )

    # Tier 3: 7-flattening-blind AND mode-4-slice-blind AND analytic-rank-blind,
    # separated ONLY by our 4-partite mode-1 contraction invariant!
    for cid, quad in (
        ("H3:5:0-1-2;0-1-3;0-2-4;1-3-4", (2, 0, 1, 3)),
        ("H3:6:0-1-2;0-1-3;0-1-4;0-2-3;0-2-5;0-4-5", (1, 2, 4, 5)),
    ):
        k, n, edges = decode_hypergraph_canon(cid)
        hm3 = from_hypergraph(n, edges, k=k)
        tw3 = hypergraph_link_quad_twist(hm3, quad, d=2)
        t3 = classify_k3_twist_tier(hm3, tw3, p=2, check_analytic_rank=True)
        assert t3["tier"] == "tier3_mode4_blind_contraction_sep"
        assert (t3["delta_1"], t3["delta_2"]) == (0, 0)
        assert t3["analytic_rank_blind"] is True
        c_std = four_partite_contraction_profile_mod_p(hm3.tensor, hm3.v_indices, hm3.e_indices, 2)
        c_tw = four_partite_contraction_profile_mod_p(tw3, hm3.v_indices, hm3.e_indices, 2)
        assert c_std != c_tw


def test_exact_analytic_rank_and_partition_rank_bounds() -> None:
    k, n, edges = decode_hypergraph_canon("H3:5:0-1-2;0-3-4")
    hm = from_hypergraph(n, edges, k=k)
    axes = [hm.v_indices, hm.v_indices, hm.v_indices, hm.e_indices]
    bounds2 = order4_partition_rank_bounds_mod_p(hm.tensor, axes, p=2)
    assert bounds2["prank_lower_bound"] == 2
    assert bounds2["prank_upper_bound"] == 2
    assert bounds2["srank_upper_bound"] == 2
    assert bounds2["analytic"]["zero_count"] == 15296
    assert bounds2["analytic"]["total_points"] == 32768

    # Check odd prime p=3 analytic rank consistency (smaller 4-vertex tensor for speed)
    hm4 = from_hypergraph(4, [(0, 1, 2), (0, 1, 3)], k=3)
    axes4 = [hm4.v_indices, hm4.v_indices, hm4.v_indices, hm4.e_indices]
    ar3 = exact_analytic_rank_data_mod_p(hm4.tensor, axes4, p=3)
    assert 0 < ar3["zero_count"] < ar3["total_points"]
    assert ar3["lovett_prank_lower_bound"] >= 1


@pytest.mark.skipif(not HAS_CADICAL, reason="CaDiCaL SAT solver not installed")
def test_cadical_f2_sat_order3_slice_rank_and_order4_partition_rank() -> None:
    # 3x3x3 diagonal tensor I_3 over F_2 has exact slice rank 3 (Tao 2016)
    t3_id = [[[1 if i == j == k else 0 for k in range(3)] for j in range(3)] for i in range(3)]
    res3 = exact_order3_slice_rank_f2_sat(t3_id, max_rank=3)
    assert res3["status"] == "EXACT"
    assert res3["exact_slice_rank"] == 3

    # 2x2x2x2 balanced tensor T[i,j,k,l] = delta_{i,j} * delta_{k,l} has prank = 1 < srank = 2!
    t4_bal = [[[[1 if (i == j and k == l) else 0 for l in range(2)] for k in range(2)] for j in range(2)] for i in range(2)]
    res_p = exact_order4_partition_rank_f2_sat(t4_bal, max_rank=2, allow_balanced_2v2=True)
    res_s = exact_order4_partition_rank_f2_sat(t4_bal, max_rank=2, allow_balanced_2v2=False)
    assert res_p["status"] == "EXACT" and res_p["exact_rank"] == 1
    assert res_s["status"] == "EXACT" and res_s["exact_rank"] == 2


def test_unconstrained_gl4_invariance_of_four_partite_contraction_profile() -> None:
    """Verify `four_partite_contraction_profile_mod_p` is invariant under FOUR INDEPENDENT
    invertible matrices `(A_1, A_2, A_3, A_4) in GL_5(F_2)^3 x GL_4(F_2)` that completely destroy
    skew-symmetry — proving Tier-3 separation holds for unconstrained order-4 integral tensors!
    """
    k, n, edges = decode_hypergraph_canon("H3:5:0-1-2;0-1-3;0-2-4;1-3-4")
    hm = from_hypergraph(n, edges, k=k)
    tw = hypergraph_link_quad_twist(hm, (2, 0, 1, 3), d=2)
    axes = [hm.v_indices, hm.v_indices, hm.v_indices, hm.e_indices]
    m = hm.m

    rng = random.Random(20261219)

    def _rand_gl_f2(dim: int) -> list[list[int]]:
        mat = [[1 if i == j else 0 for j in range(dim)] for i in range(dim)]
        for _ in range(4 * dim):
            i, j = rng.sample(range(dim), 2)
            for c in range(dim):
                mat[i][c] ^= mat[j][c]
        return mat

    def _transform_order4_f2(
        arr: list[list[list[list[int]]]],
        a1: list[list[int]],
        a2: list[list[int]],
        a3: list[list[int]],
        a4: list[list[int]],
    ) -> IntegralStructureTensor:
        # Four sequential mode contractions (fast O(n^4)):
        t1 = [
            [[[0] * m for _ in range(n)] for _ in range(n)]
            for _ in range(n)
        ]
        for i in range(n):
            for i2 in range(n):
                if a1[i][i2]:
                    for j in range(n):
                        for kk in range(n):
                            for l_i in range(m):
                                t1[i][j][kk][l_i] ^= arr[i2][j][kk][l_i]
        t2 = [[[[0] * m for _ in range(n)] for _ in range(n)] for _ in range(n)]
        for i in range(n):
            for j in range(n):
                for j2 in range(n):
                    if a2[j][j2]:
                        for kk in range(n):
                            for l_i in range(m):
                                t2[i][j][kk][l_i] ^= t1[i][j2][kk][l_i]
        t3 = [[[[0] * m for _ in range(n)] for _ in range(n)] for _ in range(n)]
        for i in range(n):
            for j in range(n):
                for kk in range(n):
                    for k2 in range(n):
                        if a3[kk][k2]:
                            for l_i in range(m):
                                t3[i][j][kk][l_i] ^= t2[i][j][k2][l_i]
        entries: dict[tuple[int, int, int, int], int] = {}
        for i in range(n):
            for j in range(n):
                for kk in range(n):
                    for l_i in range(m):
                        val = 0
                        for l2 in range(m):
                            if a4[l_i][l2] and t3[i][j][kk][l2]:
                                val ^= 1
                        if val:
                            entries[(i, j, kk, n + l_i)] = 1
        return IntegralStructureTensor(dim=n + m, arity=3, entries=entries, name="gl4_transformed")

    a1, a2, a3, a4 = _rand_gl_f2(n), _rand_gl_f2(n), _rand_gl_f2(n), _rand_gl_f2(m)
    assert a1 != a2 and a2 != a3

    p_std = four_partite_contraction_profile_mod_p(hm.tensor, axis_indices=axes, p=2)
    p_tw = four_partite_contraction_profile_mod_p(tw, axis_indices=axes, p=2)
    assert p_std != p_tw

    tr_std = _transform_order4_f2(order4_dense_f2(hm.tensor, axes), a1, a2, a3, a4)
    tr_tw = _transform_order4_f2(order4_dense_f2(tw, axes), a1, a2, a3, a4)
    assert not tr_std.is_alternating()  # skew-symmetry completely destroyed!
    assert four_partite_contraction_profile_mod_p(tr_std, axis_indices=axes, p=2) == p_std
    assert four_partite_contraction_profile_mod_p(tr_tw, axis_indices=axes, p=2) == p_tw


@pytest.mark.skipif(not HAS_CADICAL, reason="CaDiCaL SAT solver not installed")
def test_cadical_exact_prank_equals_4_on_both_minimal_tier3_tensors() -> None:
    """Prove via CaDiCaL SAT (with S_3 orbit reduction, 0 timeouts) that BOTH T_std and T_tw on
    the minimal Tier-3 witness `H3:5:0-1-2;0-1-3;0-2-4;1-3-4` (Q=(2,0,1,3)) satisfy
        prank_{F_2}(T_std) == srank_{F_2}(T_std) == 4 == prank_{F_2}(T_tw) == srank_{F_2}(T_tw),
    so even exact F_2 partition rank fails to separate them — only 4-partite contraction does!
    """
    k, n, edges = decode_hypergraph_canon("H3:5:0-1-2;0-1-3;0-2-4;1-3-4")
    hm = from_hypergraph(n, edges, k=k)
    tw = hypergraph_link_quad_twist(hm, (2, 0, 1, 3), d=2)
    axes = [hm.v_indices, hm.v_indices, hm.v_indices, hm.e_indices]

    for tensor in (hm.tensor, tw):
        arr = order4_dense_f2(tensor, axes)
        # UNSAT for all prank <= 3 (all 23 S_3 orbits) => exact lower bound prank >= 4 == m!
        res = exact_order4_partition_rank_f2_sat(
            arr, max_rank=3, allow_balanced_2v2=True, symmetric_first_three_modes=True, timeout_sec=15
        )
        assert res["status"] == "LOWER_BOUND_ONLY"
        assert res["lower_bound"] == 4


def test_shifted_borel_iwasawa_rigidity_vs_link_threshold_intersecting() -> None:
    # All shifted hypergraphs are Borel-fixed => unconditionally Z-form rigid!
    # In particular, at n=6, m=11, shiftedness strictly extends link-threshold & intersecting
    # (includes non-intersecting shifted hypergraphs whose disjoint-2K3 twist collapses to (0, 0)):
    cid_m11 = "H3:6:0-1-2;0-1-3;0-1-4;0-1-5;0-2-3;0-2-4;0-2-5;0-3-4;0-3-5;0-4-5;1-2-3"
    k, n, edges = decode_hypergraph_canon(cid_m11)
    hm11 = from_hypergraph(n, edges, k=k)
    assert is_shifted_hypergraph(hm11) is True
    tw11 = hypergraph_disjoint_triple_twist(hm11, (0, 4, 5, 1, 2, 3), d=2)
    assert shadow_defects_mod_p(tw11, hm11.v_indices, hm11.e_indices, 2, sh1_q=6, sh2_q=15) == (0, 0)

    # Cone(C_4) on n=5, m=4 is non-shifted (admits 7-flattening-blind twists even though 1-step torsion-free)
    k, n, edges = decode_hypergraph_canon("H3:5:0-1-2;0-1-3;0-2-4;0-3-4")
    hm_c4 = from_hypergraph(n, edges, k=k)
    assert is_shifted_hypergraph(hm_c4) is False


def test_hr_exact_2v2_snf_complete_classification() -> None:
    """Verify the exact local balanced 2|2 SNF complete classification theorem on H_r (r=3, 4):
      - All four 1|3 SNFs remain unimodular (1^r) across every twist;
      - The balanced 2|2 SNF injects (k_{r-1}, k_r) across all 4 disjoint regimes over p in {2, 3}.
    """
    for r in (3, 4):
        n = r + 2
        n_pairs = n * (n - 1) // 2
        edges = [(0, 1, b) for b in range(2, n)] + list(itertools.combinations(range(2, n), 3))
        hm = from_hypergraph(n, edges, k=3, name=f"H_{r}")
        assert is_shifted_hypergraph(hm) is False
        axes = [hm.v_indices, hm.v_indices, hm.v_indices, hm.e_indices]
        std_1v3 = all_flattening_snfs(hm.tensor, axis_indices=axes)

        for p in (2, 3):
            for k1, k2 in ((0, 0), (0, 1), (1, 1), (1, 2), (2, 2)):
                g_mat = [[0] * n for _ in range(n)]
                g_mat[0][0] = 1
                g_mat[1][1] = 1
                for i in range(2, r):
                    g_mat[i][i] = 1
                if k1 > 0:
                    g_mat[r][0] = 1
                g_mat[r][r] = p**k1
                if k2 > 0:
                    g_mat[r + 1][1] = 1
                g_mat[r + 1][r + 1] = p**k2

                tw = hypergraph_twisted_zform(hm, g_mat)
                assert all_flattening_snfs(tw, axis_indices=axes) == std_1v3
                got = balanced_2v2_flattening_snfs(tw, axis_indices=axes)[BALANCED_2V2_CUTS[0]]
                if k1 == 0 and k2 == 0:
                    exp = [1] * n_pairs
                elif k1 == 0 < k2:
                    exp = [1] * (n_pairs - (r - 1)) + [p**k2] * (r - 1)
                elif 1 <= k1 < k2:
                    exp = [1] * (n_pairs - (r - 1)) + [p ** (k2 - k1)] * (r - 2) + [p**k2]
                else:
                    exp = [1] * (n_pairs - 1) + [p**k2]
                assert got == exp


def test_full_n6_census_48_vs_159_structural_classifier() -> None:
    repo_root = Path(__file__).resolve().parents[1]
    candidates = (
        repo_root / "census" / "hypergraphs_k3_census.jsonl",
        repo_root.parent / "outputs" / "v030_census" / "hypergraphs_k3_census.jsonl",
    )
    census_path = next((p for p in candidates if p.is_file()), None)
    if census_path is None:
        pytest.skip("v0.3.0 census dataset not present in repo or parent workspace")
    rows = [json.loads(line) for line in census_path.read_text(encoding="utf-8").splitlines()]
    assert len(rows) == 2177

    rep = classify_k3_hypergraph_census(rows, max_edges=6, p=2, d=2, check_analytic_on_tier3=True)
    parity = rep["v030_parity"]
    assert parity["exact_matches"] == 2177
    assert parity["mismatches"] == []
    assert parity["reproduced_caught_by_2v2_only"] == 48
    assert parity["reproduced_seven_flattening_blind"] == 159

    hier = rep["full_hierarchy"]
    assert hier["hypergraph_buckets"]["purely_2v2_caught"] == 10
    assert hier["hypergraph_buckets"]["link_threshold_and_intersecting"] == 22
    assert hier["tier3_witness_count"] == 22
    assert hier["tier3_analytic_blind_count"] == 14


# =====================================================================
# 3. Track 2.2 — Parametric Families, Stdlib Verifier, Bundles & Lean 4
# =====================================================================


def test_plucker_bk2_and_ak5_families() -> None:
    for k in (2, 3, 4):
        bk = plucker_bk2_family(k)
        assert bk.dim == k + 2
        assert bk.arity == k
        assert bk.is_alternating()
        assert check_filippov(bk)
        assert center_dim(bk, p=3) == 0
        info3 = k_lie_qder_and_pure_systems(bk, p=3)
        info2 = k_lie_qder_and_pure_systems(bk, p=2)
        assert info3["im_mu_dim"] == 3
        assert info3["gap"] == 3
        assert info2["gap"] == 1
        assert info3["e00_in_pure"] is True and info3["e00_in_qder"] is False
        assert info2["e00_in_pure"] is True and info2["e00_in_qder"] is False

    a7 = plucker_ak5_family(2)
    assert a7.dim == 7 and check_filippov(a7)
    info_a7 = k_lie_qder_and_pure_systems(a7, p=3)
    assert info_a7["im_mu_dim"] == 3
    assert info_a7["gap"] > 0


def test_non_lie_variety_families_axioms_and_snipe(tmp_path: Path) -> None:
    # 1. Right Leibniz family
    for n in (3, 4, 5):
        lb = right_leibniz_family(n)
        assert not lb.is_alternating()
        assert check_right_leibniz(lb)
        assert check_right_leibniz(lb, p=3)
    r_leib = snipe_family("right_leibniz", "qcent_eq_cent", min_n=3, max_n=5, arities=(2,), primes=(3,))
    assert r_leib["refuted"] is True
    assert r_leib["counterexample"]["n"] == 3
    assert r_leib["counterexample"]["independent_verifier"]["verified"] is True

    # 2. omega-Lie family
    for n in (3, 4, 5):
        om, omega = omega_lie_family(n)
        assert check_omega_jacobi(om, omega)
        assert check_omega_jacobi(om, omega, p=3)
        assert not check_jacobi(om, p=3)
    r_om = snipe_family("omega_lie", "omega_is_lie", min_n=3, max_n=5, arities=(2,), primes=(3,))
    assert r_om["refuted"] is True
    assert r_om["counterexample"]["n"] == 3
    assert r_om["counterexample"]["independent_verifier"]["verified"] is True

    # 3. Z_2-graded Lie superalgebra family (char-2 center jump!)
    for n in (3, 4, 5):
        sup = super_heisenberg_family(n)
        assert sup.is_super_skew()
        assert sup.check_super_jacobi()
        assert sup.check_super_jacobi(p=2)
        assert sup.check_super_jacobi(p=3)
    r_sup = snipe_family(
        "super_lie",
        "super_center_char_independent",
        min_n=3,
        max_n=5,
        arities=(2,),
        primes=(2, 3),
        bundle_dir=tmp_path / "BUNDLE_SUPER",
    )
    assert r_sup["refuted"] is True
    assert r_sup["counterexample"]["prime"] == 2
    assert r_sup["counterexample"]["independent_verifier"]["verified"] is True
    assert r_sup["refutation_bundle"]["standalone_replay_ok"] is True


def test_cli_snipe_family_plucker_bk2_threshold_and_bundle(tmp_path: Path, capsys: pytest.CaptureFixture[str]) -> None:
    bundle = tmp_path / "REFUTATION_BUNDLE_BK2"
    rc = cli_main(
        [
            "snipe",
            "--family",
            "plucker_bk2",
            "--claim",
            "qder_eq_pure",
            "--min-n",
            "4",
            "--max-n",
            "6",
            "--arities",
            "2,3,4",
            "--primes",
            "3,5",
            "--all-arities",
            "--bundle-dir",
            str(bundle),
        ]
    )
    assert rc == 0
    out = json.loads(capsys.readouterr().out)
    assert out["refuted"] is True
    # Reproduces the exact (k+2, 3) Plucker threshold across B_4 (k=2), B_5 (k=3), B_6 (k=4)!
    witnesses = out["all_witnesses"]
    assert [(w["n"], w["k"], w["prime"]) for w in witnesses] == [(4, 2, 3), (5, 3, 3), (6, 4, 3)]
    for w in witnesses:
        assert w["details"]["im_mu_dim"] == 3
        assert w["details"]["gap"] == 3
        assert w["independent_verifier"]["verified"] is True

    # Verify standalone REFUTATION_BUNDLE/ files exist and replay cleanly in pure Python stdlib
    assert (bundle / "witness.json").is_file()
    assert (bundle / "reproduce_standalone.py").is_file()
    assert (bundle / "VERIFY.log").is_file()
    assert len(list(bundle.glob("*.lean"))) == 3

    replay = subprocess.run(
        [sys.executable, str(bundle / "reproduce_standalone.py")],
        capture_output=True,
        text=True,
        timeout=30,
        check=False,
    )
    assert replay.returncode == 0
    rep_json = json.loads(replay.stdout)
    assert rep_json["all_verified"] is True
    assert len(rep_json["reports"]) == 3


@pytest.mark.skipif(not HAS_LEAN, reason="Lean 4.36.0 lake/leanchecker not installed")
def test_snipe_family_plucker_bk2_live_lean4_3axiom_receipt(tmp_path: Path) -> None:
    res = snipe_family(
        "plucker_bk2",
        "qder_eq_pure",
        min_n=4,
        max_n=4,
        arities=(2,),
        primes=(3,),
        bundle_dir=tmp_path / "REFUTATION_BUNDLE_B4",
        verify_lean=True,
        verify_dir=tmp_path / "lake_b4",
    )
    assert res["refuted"] is True
    lv = res["lean_verification"]
    assert lv is not None
    assert lv["ok"] is True
    assert lv["leanchecker_fresh_ok"] is True
    assert set(lv["axioms_used"]).issubset(ALLOWED_LEAN_AXIOMS)  # type: ignore[arg-type]
