"""Tests for nilplie.dual_cone: minimal signed basis, exact-rational Farkas /
dual-cone obstruction certificates, Asiryan S_4 Holden-14 preset, and standalone
zero-dependency pure-kernel Lean 4.36.0 certificate emission & verification.
"""

from __future__ import annotations

import os
import shutil
import subprocess
from fractions import Fraction
from pathlib import Path

import pytest

from nilplie import (
    ALLOWED_LEAN_AXIOMS,
    DualConeMembership,
    DualConeRefutation,
    asiryan_counterexample_U,
    balanced_2v2_slice_rank_profile_mod_p,
    certify_2v2_slice_profile_convex_hull_mod_p,
    certify_slice_combination_in_cone,
    compute_signed_basis,
    drury_u_functional,
    dual_cone_certificate_summary,
    emit_dual_cone_membership_lean,
    emit_dual_cone_refutation_lean,
    express_in_generators,
    from_hypergraph,
    hypergraph_link_quad_twist,
    q_minors_from_int_matrix,
    s4_holden_system,
    solve_dual_cone_exact,
)


def _verify_standalone_lean(tmp_path: Path, name: str, code: str, theorems: list[str]) -> None:
    if shutil.which("lean") is None:
        pytest.skip("lean binary not installed")
    assert "native_decide" not in code
    assert "sorry" not in code
    lean_file = tmp_path / f"{name}.lean"
    lean_file.write_text(code, encoding="utf-8", newline="\n")
    comp = subprocess.run(
        ["lean", "-o", f"{name}.olean", f"{name}.lean"],
        check=False,
        capture_output=True,
        text=True,
        cwd=str(tmp_path),
    )
    assert comp.returncode == 0, f"lean -o failed:\n{comp.stdout}\n{comp.stderr}"

    # Check axioms strictly inside {propext, Classical.choice, Quot.sound}
    audit_file = tmp_path / f"{name}_axioms.lean"
    audit_file.write_text(
        code + "\n" + "\n".join(f"#print axioms {t}" for t in theorems) + "\n",
        encoding="utf-8",
        newline="\n",
    )
    ax_proc = subprocess.run(
        ["lean", f"{name}_axioms.lean"],
        check=False,
        capture_output=True,
        text=True,
        cwd=str(tmp_path),
    )
    assert ax_proc.returncode == 0, f"axiom check failed:\n{ax_proc.stdout}\n{ax_proc.stderr}"
    seen = 0
    for line in ax_proc.stdout.splitlines():
        if "does not depend on any axioms" in line:
            seen += 1
        elif "depends on axioms:" in line:
            seen += 1
            inner = line.split("[", 1)[1].rsplit("]", 1)[0].strip()
            used = {tok.strip() for tok in inner.split(",") if tok.strip()}
            assert used <= ALLOWED_LEAN_AXIOMS, f"Disallowed axioms in {line}: {used - ALLOWED_LEAN_AXIOMS}"
    assert seen == len(theorems), f"Expected {len(theorems)} axiom reports, got {seen}:\n{ax_proc.stdout}"

    if shutil.which("leanchecker") is not None:
        env = dict(os.environ, LEAN_PATH=str(tmp_path))
        lc = subprocess.run(
            ["leanchecker", "--fresh", name],
            check=False,
            capture_output=True,
            text=True,
            env=env,
            cwd=str(tmp_path),
        )
        assert lc.returncode == 0, f"leanchecker failed:\n{lc.stdout}\n{lc.stderr}"


def test_generic_dual_cone_membership_and_refutation(tmp_path: Path) -> None:
    # Triangle in R^2 with normalization row [1, 1, 1]
    A = [
        [1, 1, 1],
        [0, 1, 0],
        [0, 0, 1],
    ]
    basis = compute_signed_basis(A)
    assert basis.rank == 3

    # Interior point (1/2, 1/3) -> weights (1/6, 1/2, 1/3)
    q_in = [Fraction(1), Fraction(1, 2), Fraction(1, 3)]
    res_in = solve_dual_cone_exact(A, q_in, basis=basis)
    assert isinstance(res_in, DualConeMembership)
    assert res_in.weights == (Fraction(1, 6), Fraction(1, 2), Fraction(1, 3))
    assert res_in.verify_exact([[Fraction(x) for x in r] for r in A], q_in)
    assert dual_cone_certificate_summary(res_in)["status"] == "CERTIFIED_IN_P"

    mem_lean = emit_dual_cone_membership_lean(A, q_in, res_in, module_name="TriMemberCert")
    _verify_standalone_lean(
        tmp_path,
        "TriMemberCert",
        mem_lean,
        [
            "TriMemberCert.denom_pos",
            "TriMemberCert.weights_nonneg",
            "TriMemberCert.weights_sum_eq_denom",
            "TriMemberCert.rows_match",
        ],
    )

    # Exterior point (2/3, 2/3) -> violates x + y <= 1
    q_out = [Fraction(1), Fraction(2, 3), Fraction(2, 3)]
    res_out = solve_dual_cone_exact(A, q_out, basis=basis)
    assert isinstance(res_out, DualConeRefutation)
    assert res_out.verify_exact([[Fraction(x) for x in r] for r in A], q_out)
    assert res_out.dot_q < 0
    assert dual_cone_certificate_summary(res_out)["status"] == "REFUTED"

    ref_lean = emit_dual_cone_refutation_lean(A, res_out, module_name="TriRefuteCert")
    _verify_standalone_lean(
        tmp_path,
        "TriRefuteCert",
        ref_lean,
        [
            "TriRefuteCert.evals_match",
            "TriRefuteCert.evals_nonneg",
            "TriRefuteCert.dot_q_neg",
            "TriRefuteCert.no_nonneg_representation",
        ],
    )


def test_s4_holden_drury_and_asiryan_counterexample(tmp_path: Path) -> None:
    sys = s4_holden_system()
    assert sys.basis.rank == 14
    assert len(sys.branches) == 48

    # 1. Drury's external functional u must violate h_{1243, -1} with f(u) = -1/3
    u_q = drury_u_functional(sys)
    u_ref = sys.check_functional(u_q)
    assert u_ref is not None
    assert u_ref.label == "h_1243_neg"
    assert u_ref.dot_q == Fraction(-1, 3)
    assert u_ref.verify_exact(sys.A, u_q)

    # Independent Farkas simplex also refutes Drury's u without using Holden branches
    u_farkas = solve_dual_cone_exact(sys.A, u_q, basis=sys.basis)
    assert isinstance(u_farkas, DualConeRefutation)
    assert u_farkas.verify_exact(sys.A, u_q)

    # 2. Asiryan's Section 5 counterexample U = U_int / 5
    U_int, scale_sq = asiryan_counterexample_U()
    q_U = q_minors_from_int_matrix(U_int, scale_sq, sys.pairs)
    ref_U = sys.check_functional(q_U)
    assert ref_U is not None
    assert ref_U.label == "h_1234_pos"
    # f_{id,1} = -2 * h_{id,1} = -2 * (7/625) = -14/625
    assert ref_U.dot_q == Fraction(-14, 625)
    assert ref_U.verify_exact(sys.A, q_U)

    # Emit & kernel-verify standalone Lean 4.36.0 refutation certificate for Asiryan's U!
    lean_code = emit_dual_cone_refutation_lean(sys.A, ref_U, module_name="AsiryanRefuteCert")
    assert len(lean_code) < 12000  # compact certificate
    _verify_standalone_lean(
        tmp_path,
        "AsiryanRefuteCert",
        lean_code,
        [
            "AsiryanRefuteCert.evals_match",
            "AsiryanRefuteCert.evals_nonneg",
            "AsiryanRefuteCert.dot_q_neg",
            "AsiryanRefuteCert.no_nonneg_representation",
        ],
    )

    # Negative control: mutating a single coordinate breaks exact verification
    q_bad = list(q_U)
    q_bad[1] += Fraction(1, 100)
    assert not ref_U.verify_exact(sys.A, q_bad)

    # 3. Positive control: valid real orthogonal matrix with tau=(12)(34) (2x2 block swap)
    # Orthogonal matrix in S_4 permutation block form -> MUST lie in P
    U_valid = [
        [3, 0, -4, 0],
        [0, 3, 0, -4],
        [4, 0, 3, 0],
        [0, 4, 0, 3],
    ]
    q_valid = q_minors_from_int_matrix(U_valid, 25, sys.pairs)
    assert sys.check_functional(q_valid) is None
    mem_valid = solve_dual_cone_exact(sys.A, q_valid, basis=sys.basis)
    assert isinstance(mem_valid, DualConeMembership)
    assert mem_valid.verify_exact(sys.A, q_valid)

    # Check express_in_generators rejects a vector outside W
    bad_f = [0] * 24
    bad_f[0] = 1  # single delta e_{1234} is NOT in W (since dim W = 14 < 24)
    assert express_in_generators(sys.A, bad_f, basis=sys.basis) is None


def test_partition_rank_dual_cone_bridge_positive_and_negative_controls(tmp_path: Path) -> None:
    """Verify the exact-rational partition_rank <-> dual_cone bridge:
      1. A feasible slice combination emits a verified DualConeMembership
         (and standalone Lean 4.36.0 proof with 0 imports, 0 forbidden tokens).
      2. A perturbed/infeasible target (and a real twisted hypergraph slice profile
         outside the untwisted cone) emits a verified DualConeRefutation that
         replays cleanly through `lean -o` and `leanchecker --fresh`.
    """
    # Real order-4 slice-rank profiles over F_2 from H3:5:0-1-2;0-1-3;0-1-4;2-3-4
    hm = from_hypergraph(5, [(0, 1, 2), (0, 1, 3), (0, 1, 4), (2, 3, 4)], k=3)
    tw = hypergraph_link_quad_twist(hm, (0, 1, 2, 3), d=2)
    prof_std = balanced_2v2_slice_rank_profile_mod_p(hm.tensor, hm.v_indices, hm.e_indices, p=2)
    prof_tw = balanced_2v2_slice_rank_profile_mod_p(tw, hm.v_indices, hm.e_indices, p=2)
    assert prof_std != prof_tw

    # Positive control: feasible slice-profile convex combination (exact midpoint of std and tw)
    gen_profiles = [prof_std, prof_tw]
    ranks = sorted(set(prof_std) | set(prof_tw))
    mid_profile = {r: prof_std.get(r, 0) + prof_tw.get(r, 0) for r in ranks}
    res_feas = certify_2v2_slice_profile_convex_hull_mod_p(
        mid_profile,
        gen_profiles,
        emit_lean=True,
        module_name="SliceMixMemberCert",
    )
    cert_feas = res_feas["certificate"]
    assert isinstance(cert_feas, DualConeMembership)
    assert cert_feas.weights == (Fraction(1, 2), Fraction(1, 2))
    assert cert_feas.verify_exact(res_feas["A"], res_feas["q"])
    assert res_feas["lean_code"] is not None
    assert "import " not in res_feas["lean_code"]
    _verify_standalone_lean(
        tmp_path,
        "SliceMixMemberCert",
        res_feas["lean_code"],
        [
            "SliceMixMemberCert.denom_pos",
            "SliceMixMemberCert.weights_nonneg",
            "SliceMixMemberCert.weights_sum_eq_denom",
            "SliceMixMemberCert.rows_match",
        ],
    )

    # Negative control 1: real twisted slice profile is OUTSIDE conv({prof_std})
    res_infeas = certify_2v2_slice_profile_convex_hull_mod_p(
        prof_tw,
        [prof_std],
        emit_lean=True,
        module_name="SliceTwRefuteCert",
    )
    cert_infeas = res_infeas["certificate"]
    assert isinstance(cert_infeas, DualConeRefutation)
    assert cert_infeas.verify_exact(res_infeas["A"], res_infeas["q"])
    assert cert_infeas.dot_q < 0
    assert res_infeas["lean_code"] is not None
    assert "import " not in res_infeas["lean_code"]
    _verify_standalone_lean(
        tmp_path,
        "SliceTwRefuteCert",
        res_infeas["lean_code"],
        [
            "SliceTwRefuteCert.evals_match",
            "SliceTwRefuteCert.evals_nonneg",
            "SliceTwRefuteCert.dot_q_neg",
            "SliceTwRefuteCert.no_nonneg_representation",
        ],
    )

    # Negative control 2: direct certify_slice_combination_in_cone with perturbed infeasible target
    # (1-row normalization + two indicator constraints where q_1 + q_2 > 1)
    A_slice = [[1, 1, 1], [1, 0, 0], [0, 1, 0]]
    q_pert = [Fraction(1), Fraction(3, 5), Fraction(3, 5)]
    res_pert = certify_slice_combination_in_cone(
        A_slice,
        q_pert,
        emit_lean=True,
        module_name="SlicePertRefuteCert",
    )
    cert_pert = res_pert["certificate"]
    assert isinstance(cert_pert, DualConeRefutation)
    assert cert_pert.verify_exact(res_pert["A"], res_pert["q"])
    assert res_pert["lean_code"] is not None
    assert "import " not in res_pert["lean_code"]
    _verify_standalone_lean(
        tmp_path,
        "SlicePertRefuteCert",
        res_pert["lean_code"],
        [
            "SlicePertRefuteCert.evals_match",
            "SlicePertRefuteCert.evals_nonneg",
            "SlicePertRefuteCert.dot_q_neg",
            "SlicePertRefuteCert.no_nonneg_representation",
        ],
    )

