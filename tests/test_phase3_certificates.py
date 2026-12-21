"""Phase 3 tests: Track 1 right-inverse/factorization, Track 2 Markowitz extended SNF,
exact mod-p rank certificates, and end-to-end `nilplie certify` -> pure-kernel Lean 4.36.0
compilation with strict 3-axiom allowlist (zero `native_decide`, zero `sorryAx`).
"""

from __future__ import annotations

import shutil
import subprocess
from pathlib import Path

import pytest

from nilplie import (
    ce_h2_adjoint_weight_neg2_matrix,
    complete_graph,
    extended_snf_z,
    from_hypergraph,
    hypergraph_link_quad_twist,
    mod_p_rank_certificate,
    right_inverse_z,
    trivial_snf_factorization_z,
)
from nilplie.cli import main as cli_main

ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}


def _check_lean_file_pure_kernel(lean_path: Path, theorem_names: list[str]) -> None:
    """Compile `lean_path` with `lean.exe` and verify zero `native_decide`, zero `sorry`,
    and strict 3-axiom allowlist on every emitted theorem.
    """
    src = lean_path.read_text(encoding="utf-8")
    assert "native_decide" not in src
    assert "sorry" not in src

    audit_path = lean_path.with_name(lean_path.stem + "_audit.lean")
    audit_src = src + "\n" + "\n".join(f"#print axioms {t}" for t in theorem_names) + "\n"
    audit_path.write_text(audit_src, encoding="utf-8", newline="\n")

    proc = subprocess.run(["lean", str(audit_path)], check=False, capture_output=True, text=True)
    assert proc.returncode == 0, f"Lean compilation failed:\nSTDOUT:\n{proc.stdout}\nSTDERR:\n{proc.stderr}"
    for line in proc.stdout.splitlines():
        if "depends on axioms:" in line:
            inner = line.split("[", 1)[1].rsplit("]", 1)[0].strip()
            used = {tok.strip() for tok in inner.split(",") if tok.strip()}
            forbidden = used - ALLOWED_AXIOMS
            assert not forbidden, f"Forbidden axioms in {line}: {forbidden}"


def test_track1_right_inverse_and_factorization_and_mod_p_cert() -> None:
    sf = from_hypergraph(5, [(0, 1, 2), (0, 3, 4)], k=3)
    axes = [sf.v_indices, sf.v_indices, sf.v_indices, sf.e_indices]

    # Full-row-rank mode-1 flattening -> single right-inverse M * R = I_5
    m1 = sf.tensor.mode_flattening(1, axis_indices=axes)
    R = right_inverse_z(m1)
    assert len(R) == 50 and len(R[0]) == 5

    # Rank-deficient balanced 2|2 cut (25 x 10, rank 6) -> Track 1 factorization
    m22 = sf.tensor.matricization((1, 2), (3, 4), axis_indices=axes)
    P, Lp, Q, Rq = trivial_snf_factorization_z(m22)
    assert len(P) == 25 and len(P[0]) == 6
    assert len(Lp) == 6 and len(Lp[0]) == 25
    assert len(Q) == 6 and len(Q[0]) == 10
    assert len(Rq) == 10 and len(Rq[0]) == 6

    # Exact mod-2 rank certificate on a rank-3 matrix
    mat = [[1, 0, 1, 0], [0, 1, 1, 0], [1, 1, 0, 0], [0, 0, 0, 1]]
    cert = mod_p_rank_certificate(mat, 2)
    assert cert["rank"] == 3
    assert len(cert["pivot_rows"]) == 3
    assert len(cert["left_kernel"]) == 1


def test_track2_extended_snf_on_h3_5_4_and_k3() -> None:
    # H3:5:0-1-2;0-1-3;0-1-4;2-3-4 twisted 2|2 cut has exact SNF [1^9, 2]
    hm = from_hypergraph(5, [(0, 1, 2), (0, 1, 3), (0, 1, 4), (2, 3, 4)], k=3)
    tw = hypergraph_link_quad_twist(hm, (0, 1, 2, 3), d=2)
    axes = [hm.v_indices, hm.v_indices, hm.v_indices, hm.e_indices]
    m22 = tw.matricization((1, 2), (3, 4), axis_indices=axes)
    U, U_inv, diag, V, V_inv = extended_snf_z(m22)
    assert diag == [1] * 9 + [2]
    assert len(U) == 25 and len(U_inv) == 25 and len(V) == 20 and len(V_inv) == 20

    # K_3 weight -2 coboundary matrix has exact SNF [1^27, 3, 3, 3]
    rows, ncols = ce_h2_adjoint_weight_neg2_matrix(complete_graph(3))
    M = [[0] * ncols for _ in range(len(rows))]
    for r_idx, rd in enumerate(rows):
        for c_idx, val in rd.items():
            M[r_idx][c_idx] = val
    _, _, diag_k3, _, _ = extended_snf_z(M)
    assert diag_k3 == [1] * 27 + [3, 3, 3]


@pytest.mark.skipif(shutil.which("lean") is None, reason="Lean 4 not installed on PATH")
def test_nilplie_certify_cli_emits_pure_kernel_lean4(tmp_path: Path) -> None:
    # 1. Binary graph CLI: K_3 ("Bw") with Track 1 flattenings + Track 2 H^2_CE_{-2} char-3 torsion
    k3_out = tmp_path / "K3Standalone.lean"
    rc = cli_main(["certify", "--graph", "Bw", "--h2-neg2", "--prime", "3", "--out", str(k3_out)])
    assert rc == 0 and k3_out.exists()
    _check_lean_file_pure_kernel(
        k3_out,
        [
            "NilplieCert.K3Standalone.std_m1_snf_trivial",
            "NilplieCert.K3Standalone.std_m3_snf_trivial",
            "NilplieCert.K3Standalone.d2_neg2_extended_snf",
            "NilplieCert.K3Standalone.h2_neg2_nullity_Q",
            "NilplieCert.K3Standalone.h2_neg2_nullity_F3",
        ],
    )

    # 2. k=3 hypergraph CLI: Sunflower_5 with Track 1 all-7-cuts trivial + mod-2 separation!
    sf_out = tmp_path / "Sunflower5Standalone.lean"
    rc = cli_main(
        [
            "certify",
            "--hypergraph",
            "H3:5:0-1-2;0-3-4",
            "--twist-quad",
            "1,2,3,4",
            "--out",
            str(sf_out),
        ]
    )
    assert rc == 0 and sf_out.exists()
    _check_lean_file_pure_kernel(
        sf_out,
        [
            "NilplieCert.Sunflower5Standalone.tw_m1_snf_trivial",
            "NilplieCert.Sunflower5Standalone.tw_cut2v2_1_snf_trivial",
            "NilplieCert.Sunflower5Standalone.sep_no_mod2_rank_preserving_equiv",
        ],
    )


@pytest.mark.skipif(
    shutil.which("lean") is None or shutil.which("leanchecker") is None,
    reason="Lean 4 / leanchecker not installed on PATH",
)
def test_v050_textbook_bridge_and_standalone_paranoid_verifier() -> None:
    """Verify v0.5.0 upgrades:
    1. Zero-Lake standalone `lean -o` + `LEAN_PATH` + `--paranoid` multi-kernel replay.
    2. `NilplieCert.Prelude` TextbookBridge semantic soundness theorems (`toDense_sparseMul`,
       `TrivialSNFRightInvCert.dense_right_inv`, `TrivialSNFFactorizationCert.dense_sound`,
       `ExtendedSNFCert.dense_sound`) strictly within the 3-axiom allowlist.
    """
    from nilplie.certificates import emit_graph_cert_standalone, verify_lean_cert_code

    code, thms = emit_graph_cert_standalone(
        "Bw", include_h2_neg2=True, prime=3, module_name="K3BridgeCheck"
    )
    bridge_thms = [
        *thms,
        "NilplieCert.toDense_sparseMul",
        "NilplieCert.isIdentityMat_toDense",
        "NilplieCert.isZeroMat_toDense",
        "NilplieCert.isDiagMat_toDense",
        "NilplieCert.TrivialSNFRightInvCert.dense_right_inv",
        "NilplieCert.TrivialSNFFactorizationCert.dense_sound",
        "NilplieCert.ExtendedSNFCert.dense_sound",
    ]
    res = verify_lean_cert_code(
        code,
        bridge_thms,
        module_name="K3BridgeCheck",
        use_lake=False,
        paranoid=True,
    )
    assert res["ok"] is True
    assert res["build_mode"] == "standalone_olean"
    assert res["leanchecker_fresh_ok"] is True
    assert res["paranoid"] is True
    assert set(res["axioms_used"]).issubset(ALLOWED_AXIOMS)  # type: ignore[arg-type]
