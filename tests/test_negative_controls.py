"""Solver-level negative-control tests (modeled on bsd-rank/check.py).

Whereas `meshugah/test_validator_mutants.py` mutates *certificate data*, these
tests poison the *solver / verifier primitives themselves* via `patch.dict` on
`f.__globals__` and assert that every verification routine rejects the mutant.
This guards against silent vacuity in exact-arithmetic assertions.
"""

from __future__ import annotations

import io
import runpy
from contextlib import redirect_stdout
from pathlib import Path
from unittest.mock import patch

import pytest

from nilplie.cohomology import ce_h2_adjoint_weight_neg2_matrix
from nilplie.constructors import complete_graph
from nilplie.flint_linalg import det_z, rank_mod_p, snf_invariants_sparse, sparse_rank_mod_p
from nilplie.necropotence import independent_verifier as iv
from nilplie.operators import comm_dim, qcent_dim

REPO_ROOT = Path(__file__).resolve().parents[1]
REPLAY_SCRIPT = REPO_ROOT / "scripts" / "replay_exact.py"


def _load_replay_namespace() -> dict:
    buf = io.StringIO()
    with redirect_stdout(buf):
        return runpy.run_path(str(REPLAY_SCRIPT), run_name="replay_exact_mod")


def _assert_rejected_by_replay(ns: dict, fn_name: str, **mutants) -> None:
    fn = ns[fn_name]
    with patch.dict(fn.__globals__, mutants), pytest.raises((AssertionError, KeyError, ValueError)):
        buf = io.StringIO()
        with redirect_stdout(buf):
            fn()


def test_replay_rejects_repeated_row_mutant() -> None:
    ns = _load_replay_namespace()
    real_elim = ns["eliminate"]

    def repeated_row_elim(rows, p):
        if len(rows) >= 2:
            return real_elim([rows[1], *rows[1:]], p)
        return real_elim(rows, p)

    _assert_rejected_by_replay(ns, "_col_perm_det_control", eliminate=repeated_row_elim)
    _assert_rejected_by_replay(ns, "k3_h2_neg2_torsion", eliminate=repeated_row_elim)
    _assert_rejected_by_replay(ns, "k2_qcent_ne_comm", eliminate=repeated_row_elim)


def test_replay_rejects_reversed_det_sign_mutant() -> None:
    ns = _load_replay_namespace()
    real_elim = ns["eliminate"]

    def flipped_det_elim(rows, p):
        rank, det = real_elim(rows, p)
        return rank, (-det) % p

    _assert_rejected_by_replay(ns, "_col_perm_det_control", eliminate=flipped_det_elim)


def test_replay_rejects_truncated_permutation_iterator() -> None:
    ns = _load_replay_namespace()
    real_perms = ns["permutations"]

    def truncated_perms(*args):
        it = iter(real_perms(*args))
        return iter([next(it)])

    _assert_rejected_by_replay(ns, "_col_perm_det_control", permutations=truncated_perms)


def test_replay_rejects_corrupted_nullspace_q_mutant() -> None:
    ns = _load_replay_namespace()
    real_ns = ns["nullspace_q"]

    def dropped_basis_vector(size, rows):
        basis = real_ns(size, rows)
        return basis[:-1] if basis else basis

    def perturbed_basis_vector(size, rows):
        basis = real_ns(size, rows)
        if basis:
            vec = list(basis[0])
            vec[0] += 1
            basis[0] = vec
        return basis

    _assert_rejected_by_replay(ns, "k2_qcent_ne_comm", nullspace_q=dropped_basis_vector)
    _assert_rejected_by_replay(ns, "k3_h2_neg2_torsion", nullspace_q=dropped_basis_vector)
    _assert_rejected_by_replay(ns, "k3_h2_neg2_torsion", nullspace_q=perturbed_basis_vector)


def test_replay_rejects_corrupted_sylvester_mutant() -> None:
    ns = _load_replay_namespace()
    real_sylv = ns["sylvester"]

    def negated_sylvester(f, g):
        return (-1) * real_sylv(f, g)

    _assert_rejected_by_replay(ns, "bivariate_sylvester", sylvester=negated_sylvester)


def test_independent_verifier_catches_poisoned_rank_mod_p() -> None:
    """Poisoning `exact_rank_mod_p` must alter the K_2 QCent!=Comm oracle verdict."""
    # Ground truth: K_2 ('A_') violates qcent_eq_comm over F_2 (6 != 4), so oracle returns False.
    assert iv.independent_oracle_holds("qcent_eq_comm", "A_", "F2") is False
    assert iv.independent_oracle_holds("qcent_eq_comm", "A_", "F3") is True

    real_rank = iv.exact_rank_mod_p

    def constant_zero_rank(rows, p):
        return 0

    def off_by_one_rank(rows, p):
        return max(0, real_rank(rows, p) - 1)

    with patch.dict(iv.independent_oracle_holds.__globals__, {"exact_rank_mod_p": constant_zero_rank}):
        # Must fail to detect the real K_2 F_2 counterexample (proving test is non-vacuous).
        assert iv.independent_oracle_holds("qcent_eq_comm", "A_", "F2") is True

    k3 = complete_graph(3)
    rows, _ = ce_h2_adjoint_weight_neg2_matrix(k3)
    assert iv.exact_rank_mod_p(rows, 3) == 27
    with patch.dict(iv.independent_oracle_holds.__globals__, {"exact_rank_mod_p": off_by_one_rank}):
        # Poisoned oracle primitive must disagree with true K_3 F_3 rank 27.
        assert iv.exact_rank_mod_p(rows, 3) != 27


def test_flint_vs_stdlib_cross_check_rejects_mutants() -> None:
    """Cross-checking python-flint against stdlib replay must catch poisoned primitives."""
    k2 = complete_graph(2)
    k3 = complete_graph(3)
    rows_k3, _ = ce_h2_adjoint_weight_neg2_matrix(k3)

    # Unpoisoned baseline agrees between python-flint and pure stdlib.
    assert qcent_dim(k2.tensor, 2) == 6
    assert comm_dim(k2.tensor, 2) == 4
    assert sparse_rank_mod_p(rows_k3, 3) == iv.exact_rank_mod_p(rows_k3, 3) == 27
    assert [x for x in snf_invariants_sparse(rows_k3) if x != 1] == [3, 3, 3]
    assert det_z([[2, 1, 3], [0, 5, 4], [1, 2, 6]]) % 7 == 5
    assert rank_mod_p([[2, 1, 3], [0, 5, 4], [1, 2, 6]], 7) == 3

    # Mutant: dropping a true pivot row from sparse_rank_mod_p must disagree with stdlib exact_rank_mod_p.
    def drop_row_rank(sparse_rows, p):
        return sparse_rank_mod_p(sparse_rows[1:], p) if sparse_rows else 0

    def check_k3_parity_mod2():
        # Over F_2, K_3 d^2_{-2} has full row rank 30, so dropping row 0 strictly reduces rank.
        assert drop_row_rank(rows_k3, 2) == iv.exact_rank_mod_p(rows_k3, 2)

    with pytest.raises(AssertionError):
        check_k3_parity_mod2()

    # Also drop a known pivot row over F_3 (rank 27 -> 26).
    piv_idx = next(
        i for i in range(len(rows_k3)) if sparse_rank_mod_p(rows_k3[:i] + rows_k3[i + 1 :], 3) < 27
    )

    def check_k3_parity_mod3():
        assert sparse_rank_mod_p(rows_k3[:piv_idx] + rows_k3[piv_idx + 1 :], 3) == iv.exact_rank_mod_p(rows_k3, 3)

    with pytest.raises(AssertionError):
        check_k3_parity_mod3()

    # Mutant: reversing det_z sign must disagree with exact permutation determinant mod 7.
    def check_det_parity():
        assert (-det_z([[2, 1, 3], [0, 5, 4], [1, 2, 6]])) % 7 == 5

    with pytest.raises(AssertionError):
        check_det_parity()
