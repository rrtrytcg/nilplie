"""Tests for nilplie v0.3.0:
1. Sparse +/-1 Markowitz SNF pre-reducer (`snf_invariants_sparse`) exactness & speed.
2. Universal structure-constant ingestion (GAP/LieAlgDB, Magma, JSON, Leibniz, Lie superalgebras).
3. General adjoint CE cohomology H^k(g, g) & Gerstenhaber / Nijenhuis-Richardson obstructions.
4. Necropotence v0.2 -> `nilplie certify` auto-refutation pipe (`snipe_conjecture` & `nilplie snipe`)
   with live zero-dep Lean 4.36.0 `lake build` + 3-axiom + `leanchecker --fresh` verification.
"""

from __future__ import annotations

import shutil
from pathlib import Path

import pytest

from nilplie.certificates import (
    ALLOWED_LEAN_AXIOMS,
    emit_gerstenhaber_obstruction_cert,
    verify_lean_cert_code,
)
from nilplie.cli import main as cli_main
from nilplie.cohomology import ce_h2_adjoint_graded, ce_h2_adjoint_weight_neg2_matrix
from nilplie.constructors import complete_graph, from_graph6
from nilplie.deformations import (
    ce_adjoint_coboundary_matrix,
    ce_adjoint_cohomology,
    check_obstruction_witness,
    find_obstructed_cocycle,
    gerstenhaber_square,
    nijenhuis_richardson_bracket,
)
from nilplie.enumeration import stream_geng
from nilplie.flint_linalg import snf_invariants, snf_invariants_sparse, sparse_to_fmpz_mat
from nilplie.ingestion import (
    SuperStructureTensor,
    check_right_leibniz,
    filiform_model,
    free_nilpotent_2_3,
    from_gap_sc_table,
    from_json_sc_table,
    from_magma_sc_table,
    heisenberg_super,
    leibniz_cyclic_3,
    osp_1_2,
    solvable_aff1,
    vergne_filiform,
)
from nilplie.interop import to_gap, to_magma
from nilplie.sniper import eval_safe_predicate, load_algebra_file, snipe_conjecture

HAS_LEAN = shutil.which("lake") is not None and shutil.which("leanchecker") is not None


# =====================================================================
# 1. Markowitz +/-1 SNF Pre-Reducer Exactness & Scale
# =====================================================================


def test_snf_invariants_sparse_matches_dense_all_v_le_4() -> None:
    for n in range(2, 5):
        for g6, _edges in stream_geng(n):
            gm = from_graph6(g6)
            rows, ncols = ce_h2_adjoint_weight_neg2_matrix(gm)
            if rows and ncols > 0:
                sparse_inv = snf_invariants_sparse(rows)
                dense_inv = snf_invariants(sparse_to_fmpz_mat(len(rows), ncols, rows))
                assert sparse_inv == dense_inv, f"SNF mismatch on {g6}"


def test_snf_invariants_sparse_k5_k6_and_dense_6torsion() -> None:
    # Paper 3: K_5 and K_6 have ZERO integral torsion in H^2_CE_{-2} (dim = C(n+1, 2) = 15, 21),
    # now proved unconditionally over Z (including all p >= 5) in milliseconds via Markowitz SNF!
    k5 = ce_h2_adjoint_graded(complete_graph(5), weight=-2, p=None, with_snf=True)
    assert k5["dim"] == 15
    assert k5["torsion_primes"] == []
    assert all(d == 1 for d in k5["snf_d2"])  # type: ignore[union-attr]

    k6 = ce_h2_adjoint_graded(complete_graph(6), weight=-2, p=None, with_snf=True)
    assert k6["dim"] == 21
    assert k6["torsion_primes"] == []
    assert all(d == 1 for d in k6["snf_d2"])  # type: ignore[union-attr]

    # Dense m = 8 graph E~a? (|V| = 6) with simultaneous 2- and 3-torsion (invariant factors [2^5, 6^6])
    g6_dense = from_graph6("E~a?")
    dz = ce_h2_adjoint_graded(g6_dense, weight=-2, p=None, with_snf=True)
    nontriv = [d for d in dz["snf_d2"] if d > 1]  # type: ignore[union-attr]
    assert dz["dim"] == 20
    assert nontriv == [2] * 5 + [6] * 6
    assert dz["torsion_primes"] == [2, 3]
    assert ce_h2_adjoint_graded(g6_dense, weight=-2, p=2)["dim"] == 31
    assert ce_h2_adjoint_graded(g6_dense, weight=-2, p=3)["dim"] == 26
    assert ce_h2_adjoint_graded(g6_dense, weight=-2, p=5)["dim"] == 20


# =====================================================================
# 2. Universal Structure-Constant Ingestion (GAP / Magma / JSON / Super / Leibniz)
# =====================================================================


def test_classical_non_2step_lie_leibniz_super_axioms() -> None:
    for alg in (solvable_aff1(), filiform_model(4), free_nilpotent_2_3(), vergne_filiform(6)):
        assert alg.is_alternating()
        assert alg.check_jacobi()

    leib = leibniz_cyclic_3()
    assert not leib.is_alternating()
    assert check_right_leibniz(leib)

    for sup in (heisenberg_super(1, 2), osp_1_2()):
        assert sup.is_super_skew()
        assert sup.check_super_jacobi()
        assert sup.check_super_jacobi(p=2)
        assert sup.check_super_jacobi(p=3)


def test_gap_magma_json_ingestion_and_roundtrip(tmp_path: Path) -> None:
    k3 = complete_graph(3).tensor
    # Round-trip through nilplie's own GAP and Magma exporters
    gap_rt = from_gap_sc_table(to_gap(k3), name="K3_gap")
    mag_rt = from_magma_sc_table(to_magma(k3), name="K3_mag")
    assert dict(gap_rt.entries) == dict(k3.entries)
    assert dict(mag_rt.entries) == dict(k3.entries)

    # Raw GAP LieAlgDB nested list format
    raw_gap = (
        "[ [ [[], []], [[3], [1]], [[], []] ], "
        "[ [[3], [-1]], [[], []], [[], []] ], "
        "[ [[], []], [[], []], [[], []] ], -1, 0 ]"
    )
    h_raw = from_gap_sc_table(raw_gap, name="heis_raw")
    assert h_raw.bracket_table()[(0, 1)] == {2: 1}
    assert h_raw.bracket_table()[(1, 0)] == {2: -1}

    # Magma upper-triangular shorthand (auto-antisymmetrizes)
    mag_short = "L := LieAlgebra<Rationals(), 3 | [<1, 2, 3, 1>] >;"
    h_mag = from_magma_sc_table(mag_short)
    assert h_mag.bracket_table()[(0, 1)] == {2: 1}
    assert h_mag.bracket_table()[(1, 0)] == {2: -1}

    # Universal JSON for both ordinary Lie and Z_2-graded Lie superalgebra
    j_lie = from_json_sc_table(
        '{"name": "heis", "dim": 3, "antisymmetric": true, "entries": [[0, 1, 2, 1]]}'
    )
    assert j_lie.bracket_table()[(0, 1)] == {2: 1}
    assert j_lie.bracket_table()[(1, 0)] == {2: -1}

    j_sup = from_json_sc_table(
        {
            "name": "h_0_1",
            "dim": 2,
            "parities": [1, 0],
            "entries": [[0, 0, 1, 2]],
        }
    )
    assert isinstance(j_sup, SuperStructureTensor)
    assert j_sup.is_super_skew() and j_sup.check_super_jacobi()

    # File loader round-trip (.g, .m, .json)
    gfile = tmp_path / "q6.g"
    gfile.write_text(to_gap(vergne_filiform(6)), encoding="utf-8")
    loaded = load_algebra_file(gfile)
    assert dict(loaded.entries) == dict(vergne_filiform(6).entries)


# =====================================================================
# 3. General Adjoint CE Cohomology & Gerstenhaber Obstructions
# =====================================================================


def test_ce_complex_differentials_and_char5_torsion() -> None:
    for alg in (solvable_aff1(), filiform_model(4), free_nilpotent_2_3(), vergne_filiform(6)):
        r1, nr1, _ = ce_adjoint_coboundary_matrix(alg, 1)
        r2, nr2, nc2 = ce_adjoint_coboundary_matrix(alg, 2)
        r3, _, nc3 = ce_adjoint_coboundary_matrix(alg, 3)
        assert nc2 == nr1 and nc3 == nr2
        # Verify d^2 * d^1 = 0 and d^3 * d^2 = 0 exactly over Z
        for rows_a, rows_b in ((r2, r1), (r3, r2)):
            for ra in rows_a:
                acc: dict[int, int] = {}
                for k, va in ra.items():
                    for c, vb in rows_b[k].items():
                        acc[c] = acc.get(c, 0) + va * vb
                assert all(v == 0 for v in acc.values())

    # Exact char-5 torsion in 3-step free nilpotent F_{2,3} and Vergne filiform Q_6!
    f23 = free_nilpotent_2_3()
    h2_f23_z = ce_adjoint_cohomology(f23, 2, with_snf=True)
    assert h2_f23_z["dim_Q"] == 9
    assert h2_f23_z["torsion_primes"] == [5]
    assert ce_adjoint_cohomology(f23, 2, p=5)["dim"] == 11

    q6 = vergne_filiform(6)
    h2_q6_z = ce_adjoint_cohomology(q6, 2, with_snf=True)
    assert h2_q6_z["dim_Q"] == 7
    assert h2_q6_z["torsion_primes"] == [2, 5]
    assert ce_adjoint_cohomology(q6, 2, p=2)["dim"] == 9
    assert ce_adjoint_cohomology(q6, 2, p=5)["dim"] == 8


def test_gerstenhaber_obstructions_over_z_f2_f3() -> None:
    q6 = vergne_filiform(6)
    r3, _, _ = ce_adjoint_coboundary_matrix(q6, 3)
    for mod in (None, 2, 3):
        obs = find_obstructed_cocycle(q6, p=mod)
        assert obs["obstructed"] is True
        c_vec = obs["c_vec"]
        sq_vec = obs["sq_vec"]
        # Cross-check [c, c]_NR = 2 * Sq(c) over Z
        if mod is None:
            nr = nijenhuis_richardson_bracket(q6, c_vec, c_vec)  # type: ignore[arg-type]
            assert nr == [2 * x for x in gerstenhaber_square(q6, c_vec)]  # type: ignore[arg-type]
        # Verify d^3(Sq(c)) == 0
        for rd in r3:
            s = sum(v * sq_vec[col] for col, v in rd.items())  # type: ignore[index]
            assert (s % mod if mod is not None else s) == 0
        # Verify dual annihilator check
        w = check_obstruction_witness(q6, c_vec, p=mod)  # type: ignore[arg-type]
        assert w["obstructed"] is True


# =====================================================================
# 4. Safe AST Predicate & Necropotence Auto-Refutation Pipe (+ Lean 4!)
# =====================================================================


def test_safe_predicate_evaluator() -> None:
    assert eval_safe_predicate("dim_QCent == dim_Comm", {"dim_QCent": 4, "dim_Comm": 4}) is True
    assert eval_safe_predicate("dim_QCent == dim_Comm", {"dim_QCent": 6, "dim_Comm": 4}) is False
    assert eval_safe_predicate("n + m >= 3 and not threshold", {"n": 2, "m": 1, "threshold": False}) is True
    with pytest.raises(ValueError):
        eval_safe_predicate("1.5 == 1.5", {})
    with pytest.raises(ValueError):
        eval_safe_predicate("__import__('os')", {})


def test_snipe_fast_all_three_domains(tmp_path: Path) -> None:
    r_g = snipe_conjecture("qcent_eq_comm", domain="graphs", primes=(2, 3))
    assert r_g["refuted"] is True
    assert r_g["counterexample"]["graph6"] == "A_"
    assert r_g["counterexample"]["prime"] == 2

    r_custom = snipe_conjecture("custom", domain="graphs", expr="dim_QCent == dim_Comm", primes=(2,))
    assert r_custom["refuted"] is True
    assert r_custom["counterexample"]["graph6"] == "A_"

    r_h = snipe_conjecture("k3_1v3_implies_2v2_trivial", domain="hypergraphs", min_n=5, max_n=5)
    assert r_h["refuted"] is True
    assert r_h["counterexample"]["canon_id"] == "H3:5:0-1-2;0-1-3;0-1-4;2-3-4"

    r_a = snipe_conjecture("h2_ce_torsion_free", domain="algebras", primes=(5, 7))
    assert r_a["refuted"] is True
    assert r_a["counterexample"]["algebra"] == "F_2_3"
    assert r_a["counterexample"]["prime"] == 5

    # CLI smoke test writing standalone .lean output
    out_lean = tmp_path / "RefuteCLI.lean"
    rc = cli_main(
        [
            "snipe",
            "--domain",
            "graphs",
            "--expr",
            "dim_QCent == dim_Comm",
            "--primes",
            "2",
            "--out",
            str(out_lean),
        ]
    )
    assert rc == 0
    text = out_lean.read_text(encoding="utf-8")
    assert "ModPNullityDiffCert" in text
    assert "native_decide" not in text
    assert "sorry" not in text


@pytest.mark.skipif(not HAS_LEAN, reason="lake / leanchecker not on PATH")
def test_snipe_end_to_end_lean4_verified_all_domains() -> None:
    # 1. Graph auto-refutation: dim_{F_2} QCent(K_2) = 6 != 4 = dim_{F_2} Comm(K_2)
    r_g = snipe_conjecture("qcent_eq_comm", domain="graphs", primes=(2,), verify_lean=True)
    assert r_g["refuted"] is True
    lv_g = r_g["lean_verification"]
    assert lv_g["ok"] is True and lv_g["leanchecker_fresh_ok"] is True
    assert set(lv_g["axioms_used"]).issubset(ALLOWED_LEAN_AXIOMS)

    # 2. General algebra auto-refutation: Vergne Q_6 obstructed cocycle over F_2 (in-kernel Sq(c)!)
    q6 = vergne_filiform(6)
    obs = find_obstructed_cocycle(q6, p=2)
    assert obs["obstructed"] is True
    code, thms = emit_gerstenhaber_obstruction_cert(
        q6, obs["c_vec"], p=2, module_name="TestQ6ObsF2", standalone=True  # type: ignore[arg-type]
    )
    lv_a = verify_lean_cert_code(code, thms, module_name="TestQ6ObsF2")
    assert lv_a["ok"] is True and lv_a["leanchecker_fresh_ok"] is True
    assert set(lv_a["axioms_used"]).issubset(ALLOWED_LEAN_AXIOMS)

    # 3. 3-step free nilpotent F_{2,3} char-5 H^2 torsion auto-refutation!
    r_t5 = snipe_conjecture(
        "h2_ce_torsion_free",
        domain="algebras",
        algebras=[free_nilpotent_2_3()],
        primes=(5,),
        verify_lean=True,
    )
    assert r_t5["refuted"] is True
    lv_t5 = r_t5["lean_verification"]
    assert lv_t5["ok"] is True and lv_t5["leanchecker_fresh_ok"] is True
    assert set(lv_t5["axioms_used"]).issubset(ALLOWED_LEAN_AXIOMS)
