"""Track 2.2 (nilplie v0.4.0): Parametric Symbolic Dimension-Family Constructors & Variety Checkers.

Supports lexicographic `(n, k, p)` family sweeps across:
  - `plucker_bk2`:   Centerless (k+2)-dim k-Lie family B_{k+2} (k >= 2: B_4, B_5, B_6, ...)
                     separating QDer(A) from the pure-tensor space P(A, mu) at the exact (k+2, 3) threshold.
  - `plucker_ak5`:   2-step nilpotent (k+5)-dim k-Lie family A_{k+5} (k >= 2: A_7, A_8, ...).
  - `right_leibniz`: Parametric n-dim non-Lie cyclic right Leibniz family L_n^{Leib} (n >= 3).
  - `omega_lie`:     Parametric n-dim indecomposable non-Lie omega-Lie family W_n (n >= 3).
  - `super_lie`:     Parametric Z_2-graded Lie superalgebra family sh(1, m) (dim = 2 + m, m >= 1).

Strict engineering invariants:
  - ZERO floats (no float literals, no `float()` calls, no NumPy/SciPy imports).
  - 100% exact integer and mod-p linear algebra via `python-flint`.
"""

from __future__ import annotations

import itertools
from collections import defaultdict
from collections.abc import Iterator, Sequence
from dataclasses import dataclass
from typing import Any

from nilplie.flint_linalg import nullspace_mod_p, rank_mod_p, sparse_to_nmod_mat
from nilplie.ingestion import SuperStructureTensor, check_right_leibniz, heisenberg_super
from nilplie.structure import center_dim, check_filippov, check_jacobi
from nilplie.tensor import IntegralStructureTensor


def _binary_operator_system(tensor: IntegralStructureTensor, space: str) -> tuple[int, list[dict[int, int]]]:
    """Exact full-pair `(i, j) in range(d) x range(d)` defining linear system for binary operator
    spaces (`Der`, `Cent`, `QCent`, `Comm`) without assuming skew-symmetry (exact for Leibniz,
    omega-Lie, Lie superalgebras, and ordinary Lie algebras alike).
    """
    if tensor.arity != 2:
        raise ValueError(f"_binary_operator_system requires arity=2 (got {tensor.arity}).")
    d = tensor.dim
    bt = tensor.bracket_table()
    rows: list[dict[int, int]] = []

    if space == "Der":
        for i in range(d):
            for j in range(d):
                by_out: dict[int, dict[int, int]] = defaultdict(lambda: defaultdict(int))
                for mid, c in bt.get((i, j), {}).items():
                    for out in range(d):
                        by_out[out][out * d + mid] += c
                for m in range(d):
                    for out, c in bt.get((m, j), {}).items():
                        by_out[out][m * d + i] -= c
                    for out, c in bt.get((i, m), {}).items():
                        by_out[out][m * d + j] -= c
                for rdict in by_out.values():
                    nz = {k: v for k, v in rdict.items() if v != 0}
                    if nz:
                        rows.append(nz)
        return d * d, rows

    if space == "Cent":
        # Full centroid for non-skew algebras: phi([x, y]) = [phi(x), y] = [x, phi(y)]
        for i in range(d):
            for j in range(d):
                by_out1: dict[int, dict[int, int]] = defaultdict(lambda: defaultdict(int))
                by_out2: dict[int, dict[int, int]] = defaultdict(lambda: defaultdict(int))
                for mid, c in bt.get((i, j), {}).items():
                    for out in range(d):
                        by_out1[out][out * d + mid] += c
                        by_out2[out][out * d + mid] += c
                for m in range(d):
                    for out, c in bt.get((m, j), {}).items():
                        by_out1[out][m * d + i] -= c
                    for out, c in bt.get((i, m), {}).items():
                        by_out2[out][m * d + j] -= c
                for by_out in (by_out1, by_out2):
                    for rdict in by_out.values():
                        nz = {k: v for k, v in rdict.items() if v != 0}
                        if nz:
                            rows.append(nz)
        return d * d, rows

    if space in ("QCent", "Comm"):
        # QCent: [phi(x), y] - [x, phi(y)] = 0 for all x, y
        for i in range(d):
            for j in range(d):
                by_out = defaultdict(lambda: defaultdict(int))
                for m in range(d):
                    for out, c in bt.get((m, j), {}).items():
                        by_out[out][m * d + i] += c
                    for out, c in bt.get((i, m), {}).items():
                        by_out[out][m * d + j] -= c
                for rdict in by_out.values():
                    nz = {k: v for k, v in rdict.items() if v != 0}
                    if nz:
                        rows.append(nz)
        if space == "Comm":
            # Comm additionally enforces [phi(x), x] = 0 for all basis x
            for i in range(d):
                by_out = defaultdict(lambda: defaultdict(int))
                for m in range(d):
                    for out, c in bt.get((m, i), {}).items():
                        by_out[out][m * d + i] += c
                for rdict in by_out.values():
                    nz = {k: v for k, v in rdict.items() if v != 0}
                    if nz:
                        rows.append(nz)
        return d * d, rows

    raise ValueError(f"Unsupported binary operator space {space!r}.")


def _perm_sign(seq: Sequence[int]) -> int:
    if len(set(seq)) < len(seq):
        return 0
    inv = 0
    for i in range(len(seq)):
        for j in range(i + 1, len(seq)):
            if seq[i] > seq[j]:
                inv += 1
    return -1 if (inv & 1) else 1


@dataclass(frozen=True)
class FamilyMember:
    """Single instance emitted during a lexicographic `(n, k, p)` parametric family sweep."""

    family: str
    variety: str
    name: str
    n: int
    k: int
    p: int
    tensor: IntegralStructureTensor
    omega: tuple[int, ...] | None = None
    super_tensor: SuperStructureTensor | None = None
    metadata: dict[str, Any] | None = None


# =====================================================================
# 1. Plucker k-Lie Families: B_{k+2} and A_{k+5}
# =====================================================================


def plucker_bk2_family(k: int) -> IntegralStructureTensor:
    """Construct the (k+2)-dimensional centerless k-Lie algebra B_{k+2} (k >= 2) achieving the
    exact (k+2, 3) Plucker separation threshold (`im(bar_mu) = 3`, `E_{0,0} in P \\ QDer`):

      U = (4, 5, ..., k+1),
      [e_0, e_1, U] =  e_1,
      [e_2, e_3, U] = -e_1,
      [e_0, e_2, U] =  e_2 + e_3,
      [e_0, e_3, U] =  e_2.
    """
    if k < 2:
        raise ValueError(f"plucker_bk2_family requires arity k >= 2 (got k={k}).")
    n = k + 2
    tail = tuple(range(4, n))
    raw_table: dict[tuple[int, ...], dict[int, int]] = {
        (0, 1) + tail: {1: 1},
        (2, 3) + tail: {1: -1},
        (0, 2) + tail: {2: 1, 3: 1},
        (0, 3) + tail: {2: 1},
    }
    entries: dict[tuple[int, ...], int] = {}
    for base_tup, out_map in raw_table.items():
        for perm in itertools.permutations(base_tup):
            sgn = _perm_sign(perm)
            for out_c, val in out_map.items():
                entries[perm + (out_c,)] = sgn * val
    basis_names = tuple(f"e{i}" for i in range(n))
    return IntegralStructureTensor(
        dim=n,
        arity=k,
        entries=entries,
        basis_names=basis_names,
        name=f"B_{n}(k={k})",
    )


def plucker_ak5_family(k: int) -> IntegralStructureTensor:
    """Construct the (k+5)-dimensional 2-step nilpotent k-Lie algebra A_{k+5} (k >= 2) with
    3-dimensional derived algebra and exact Plucker separation `QDer(A) != P(A, mu)`.
    """
    if k < 2:
        raise ValueError(f"plucker_ak5_family requires arity k >= 2 (got k={k}).")
    n = k + 5
    tail = tuple(range(4, k + 2))
    z0, z1, z2 = k + 2, k + 3, k + 4
    raw_table: dict[tuple[int, ...], dict[int, int]] = {
        (0, 1) + tail: {z0: 1},
        (2, 3) + tail: {z0: -1},
        (0, 2) + tail: {z1: 1},
        (0, 3) + tail: {z2: 1},
    }
    entries: dict[tuple[int, ...], int] = {}
    for base_tup, out_map in raw_table.items():
        for perm in itertools.permutations(base_tup):
            sgn = _perm_sign(perm)
            for out_c, val in out_map.items():
                entries[perm + (out_c,)] = sgn * val
    grading = tuple([1] * (k + 2) + [k] * 3)
    basis_names = tuple([f"e{i}" for i in range(k + 2)] + ["z0", "z1", "z2"])
    return IntegralStructureTensor(
        dim=n,
        arity=k,
        entries=entries,
        grading=grading,
        basis_names=basis_names,
        name=f"A_{n}(k={k})",
    )


def k_lie_qder_and_pure_systems(
    tensor: IntegralStructureTensor,
    p: int,
) -> dict[str, Any]:
    """Build exact sparse F_p linear systems (width `n^2`) for:
      - `QDer(A)`:  `{ D in End(A) : Delta_D(ker bar_mu) = 0 }` (Proposition 1 of plucker_qder_note),
      - `Pure(A)`:  `{ D in End(A) : Delta_D(I) = 0 for all basis k-tuples I in ker(bar_mu) }`,
                    which for B_{k+2} and A_{k+5} equals the exact pure-tensor space `P(A, mu)`.

    Both systems share exact variable ordering `col = a * n + j` for `D(e_j) = sum_a D_{a,j} e_a`,
    so `(qder_rows, pure_rows)` can be passed directly to `emit_mod_p_nullity_diff_cert`.
    """
    if p < 2:
        raise ValueError(f"Prime p must be >= 2 (got {p}).")
    n = tensor.dim
    k = tensor.arity
    n2 = n * n
    basis_k = list(itertools.combinations(range(n), k))
    num_k = len(basis_k)

    # Build bar_mu : Lambda^k(F_p^n) -> F_p^n (n x C(n, k) matrix)
    bar_mu_rows: list[list[int]] = []
    for out_c in range(n):
        row = [tensor.entries.get(tup + (out_c,), 0) % p for tup in basis_k]
        bar_mu_rows.append(row)

    im_dim = rank_mod_p(bar_mu_rows, p)
    ker_basis = nullspace_mod_p(bar_mu_rows, p)

    # Pure basis k-vectors in ker(bar_mu)
    pure_indices = [
        idx
        for idx, tup in enumerate(basis_k)
        if all(tensor.entries.get(tup + (out_c,), 0) % p == 0 for out_c in range(n))
    ]

    def _delta_row_for_kvec(kvec_sparse: Sequence[tuple[int, int]], out_c: int) -> dict[int, int]:
        acc: dict[int, int] = {}
        for idx_k, coeff_k in kvec_sparse:
            tup = basis_k[idx_k]
            for r in range(k):
                col_j = tup[r]
                for a in range(n):
                    sub = tup[:r] + (a,) + tup[r + 1 :]
                    val = tensor.entries.get(sub + (out_c,), 0)
                    if val != 0:
                        col = a * n + col_j
                        acc[col] = (acc.get(col, 0) + coeff_k * val) % p
        return {c: v for c, v in acc.items() if v != 0}

    # System 1: Pure(A) — Delta_D(e_I) = 0 for all decomposable basis k-vectors I in ker(bar_mu)
    pure_rows: list[dict[int, int]] = []
    for idx_k in pure_indices:
        for out_c in range(n):
            rd = _delta_row_for_kvec([(idx_k, 1)], out_c)
            if rd:
                pure_rows.append(rd)

    # System 2: QDer(A) — Delta_D(w) = 0 for all w in ker(bar_mu)
    qder_rows: list[dict[int, int]] = []
    for w in ker_basis:
        kvec = [(idx_k, v % p) for idx_k, v in enumerate(w) if v % p != 0]
        for out_c in range(n):
            rd = _delta_row_for_kvec(kvec, out_c)
            if rd:
                qder_rows.append(rd)

    rk_pure = rank_mod_p(sparse_to_nmod_mat(len(pure_rows), n2, pure_rows, p), p) if pure_rows else 0
    rk_qder = rank_mod_p(sparse_to_nmod_mat(len(qder_rows), n2, qder_rows, p), p) if qder_rows else 0
    dim_pure = n2 - rk_pure
    dim_qder = n2 - rk_qder

    # Check explicit witness E_{0,0} (col = 0 * n + 0 = 0): in ker(M) iff column 0 is zero in every row!
    e00_in_pure = all(rd.get(0, 0) % p == 0 for rd in pure_rows)
    e00_in_qder = all(rd.get(0, 0) % p == 0 for rd in qder_rows)

    return {
        "n": n,
        "k": k,
        "p": p,
        "im_mu_dim": im_dim,
        "ker_mu_dim": num_k - im_dim,
        "pure_ker_basis_count": len(pure_indices),
        "dim_pure": dim_pure,
        "dim_qder": dim_qder,
        "gap": dim_pure - dim_qder,
        "e00_in_pure": e00_in_pure,
        "e00_in_qder": e00_in_qder,
        "pure_rows": pure_rows,
        "qder_rows": qder_rows,
        "ncols": n2,
    }


# =====================================================================
# 2. Non-Lie Variety Parametric Families (Right Leibniz, omega-Lie, Super)
# =====================================================================


def right_leibniz_family(n: int) -> IntegralStructureTensor:
    """Construct the n-dimensional cyclic nilpotent non-Lie right Leibniz algebra L_n^{Leib} (n >= 3):

        [e_0, e_0] = e_1,   [e_i, e_0] = e_{i+1}   (1 <= i <= n - 2).

    Satisfies the exact right Leibniz identity `[[x, y], z] = [[x, z], y] + [x, [y, z]]` over Z
    and every prime field F_p, and is strictly non-Lie (`[e_0, e_0] = e_1 != 0`).
    """
    if n < 3:
        raise ValueError(f"right_leibniz_family requires n >= 3 (got n={n}).")
    entries: dict[tuple[int, int, int], int] = {(0, 0, 1): 1}
    for i in range(1, n - 1):
        entries[(i, 0, i + 1)] = 1
    names = tuple(f"e{i}" for i in range(n))
    return IntegralStructureTensor(
        dim=n,
        arity=2,
        entries=entries,
        basis_names=names,
        name=f"LeibnizCyclic_{n}",
    )


def omega_lie_family(n: int) -> tuple[IntegralStructureTensor, tuple[int, ...]]:
    """Construct an n-dimensional indecomposable non-Lie omega-Lie algebra `(W_n, omega)` (n >= 3):

      - For n == 3 (Nurowski / Zusmanovich C_3):
          [e_0, e_1] = e_1,  [e_0, e_2] = e_2,  [e_1, e_2] = e_0,  omega = (2, 0, 0).
      - For n >= 4:
          [e_0, e_j] = e_j (1 <= j <= n-1),
          [e_1, e_j] = e_{j+1} (2 <= j <= n-2),
          omega = (1, 0, ..., 0).

    Satisfies `[x, y] = -[y, x]` and the exact omega-Jacobi identity:
        [[x, y], z] + [[y, z], x] + [[z, x], y] = omega(x)[y, z] + omega(y)[z, x] + omega(z)[x, y].
    """
    if n < 3:
        raise ValueError(f"omega_lie_family requires n >= 3 (got n={n}).")
    entries: dict[tuple[int, int, int], int] = {}

    def _set_skew(a: int, b: int, c: int, val: int) -> None:
        entries[(a, b, c)] = val
        entries[(b, a, c)] = -val

    if n == 3:
        _set_skew(0, 1, 1, 1)
        _set_skew(0, 2, 2, 1)
        _set_skew(1, 2, 0, 1)
        omega = (2, 0, 0)
    else:
        for j in range(1, n):
            _set_skew(0, j, j, 1)
        for j in range(2, n - 1):
            _set_skew(1, j, j + 1, 1)
        omega = tuple([1] + [0] * (n - 1))

    names = tuple(f"e{i}" for i in range(n))
    tensor = IntegralStructureTensor(
        dim=n,
        arity=2,
        entries=entries,
        basis_names=names,
        name=f"OmegaLie_{n}",
    )
    return tensor, omega


def check_omega_jacobi(
    tensor: IntegralStructureTensor,
    omega: Sequence[int],
    p: int | None = None,
) -> bool:
    """Verify skew-symmetry and the exact omega-Jacobi identity over Z (`p=None`) or F_p."""
    if tensor.arity != 2 or len(omega) != tensor.dim:
        return False
    if not tensor.is_alternating():
        return False
    d = tensor.dim
    br = tensor.bracket_table()

    def _add_br(acc: dict[int, int], a: int, b: int, scale: int) -> None:
        for out_c, val in br.get((a, b), {}).items():
            acc[out_c] = acc.get(out_c, 0) + scale * val

    for x, y, z in itertools.combinations(range(d), 3):
        diff: dict[int, int] = {}
        # LHS: [[x,y],z] + [[y,z],x] + [[z,x],y]
        for a, b, c in ((x, y, z), (y, z, x), (z, x, y)):
            for mid, v1 in br.get((a, b), {}).items():
                _add_br(diff, mid, c, v1)
        # -RHS: -(omega(x)[y,z] + omega(y)[z,x] + omega(z)[x,y])
        for w_idx, a, b in ((x, y, z), (y, z, x), (z, x, y)):
            if omega[w_idx] != 0:
                _add_br(diff, a, b, -omega[w_idx])
        for v in diff.values():
            if (v % p if p is not None else v) != 0:
                return False
    return True


def super_heisenberg_family(n: int) -> SuperStructureTensor:
    """Construct the n-dimensional Z_2-graded Heisenberg Lie superalgebra `sh(1, n - 3)` (n >= 4)
    or `sh(0, 2)` (n == 3), where odd generators satisfy `[y_i, y_i] = 2 z` (exposing a char-2
    degeneration where the odd self-bracket vanishes mod 2).
    """
    if n < 3:
        raise ValueError(f"super_heisenberg_family requires n >= 3 (got n={n}).")
    if n == 3:
        return heisenberg_super(0, 2)
    return heisenberg_super(1, n - 3)


# =====================================================================
# 3. Lexicographic `(n, k, p)` Parametric Family Iterator
# =====================================================================


SUPPORTED_FAMILIES: tuple[str, ...] = (
    "plucker_bk2",
    "plucker_ak5",
    "right_leibniz",
    "omega_lie",
    "super_lie",
)


def iter_parametric_family(
    family: str,
    *,
    min_n: int = 4,
    max_n: int = 10,
    arities: Sequence[int] = (2, 3, 4),
    primes: Sequence[int] = (2, 3, 5, 7),
) -> Iterator[FamilyMember]:
    """Yield `FamilyMember` instances in strict lexicographic `(n, k, p)` order."""
    if family not in SUPPORTED_FAMILIES:
        raise ValueError(f"Unknown family {family!r}; expected one of {SUPPORTED_FAMILIES}.")

    sorted_arities = sorted({int(k) for k in arities})
    sorted_primes = sorted({int(p) for p in primes})

    for n in range(min_n, max_n + 1):
        for k in sorted_arities:
            if family == "plucker_bk2":
                if n != k + 2 or k < 2:
                    continue
                t = plucker_bk2_family(k)
                for p in sorted_primes:
                    if p < 2:
                        continue
                    yield FamilyMember(
                        family=family,
                        variety="k_lie",
                        name=t.name,
                        n=n,
                        k=k,
                        p=p,
                        tensor=t,
                    )
            elif family == "plucker_ak5":
                if n != k + 5 or k < 2:
                    continue
                t = plucker_ak5_family(k)
                for p in sorted_primes:
                    if p < 2:
                        continue
                    yield FamilyMember(
                        family=family,
                        variety="k_lie",
                        name=t.name,
                        n=n,
                        k=k,
                        p=p,
                        tensor=t,
                    )
            elif family == "right_leibniz":
                if k != 2 or n < 3:
                    continue
                t = right_leibniz_family(n)
                for p in sorted_primes:
                    if p < 2:
                        continue
                    yield FamilyMember(
                        family=family,
                        variety="right_leibniz",
                        name=t.name,
                        n=n,
                        k=2,
                        p=p,
                        tensor=t,
                    )
            elif family == "omega_lie":
                if k != 2 or n < 3:
                    continue
                t, omega = omega_lie_family(n)
                for p in sorted_primes:
                    if p < 2:
                        continue
                    yield FamilyMember(
                        family=family,
                        variety="omega_lie",
                        name=t.name,
                        n=n,
                        k=2,
                        p=p,
                        tensor=t,
                        omega=omega,
                    )
            elif family == "super_lie":
                if k != 2 or n < 3:
                    continue
                sup = super_heisenberg_family(n)
                t = sup.to_structure_tensor()
                for p in sorted_primes:
                    if p < 2:
                        continue
                    yield FamilyMember(
                        family=family,
                        variety="lie_superalgebra",
                        name=sup.name,
                        n=n,
                        k=2,
                        p=p,
                        tensor=t,
                        super_tensor=sup,
                    )


def evaluate_family_claim(member: FamilyMember, claim: str) -> dict[str, Any]:
    """Evaluate a variety-aware algebraic claim on a `FamilyMember` and return exact linear systems
    suitable for both `independent_verifier.py` and Lean 4 `ModPNullityDiffCert` / `ModPNullityNeTargetCert`.
    """
    t = member.tensor
    p = member.p
    n = member.n
    k = member.k

    if claim == "qder_eq_pure":
        if member.variety != "k_lie":
            raise ValueError("Claim 'qder_eq_pure' requires a k-Lie family (plucker_bk2 / plucker_ak5).")
        fil_ok = check_filippov(t, p=p)
        z_dim = center_dim(t, p=p)
        info = k_lie_qder_and_pure_systems(t, p)
        holds = info["dim_pure"] == info["dim_qder"]
        return {
            "holds": holds,
            "variety_axiom_ok": fil_ok,
            "center_dim": z_dim,
            "cert_kind": "nullity_diff",
            "label1": "Pure",
            "rows1": info["pure_rows"],
            "ncols1": info["ncols"],
            "dim1": info["dim_pure"],
            "label2": "QDer",
            "rows2": info["qder_rows"],
            "ncols2": info["ncols"],
            "dim2": info["dim_qder"],
            "details": {
                "im_mu_dim": info["im_mu_dim"],
                "ker_mu_dim": info["ker_mu_dim"],
                "gap": info["gap"],
                "e00_in_pure": info["e00_in_pure"],
                "e00_in_qder": info["e00_in_qder"],
                "filippov_ok": fil_ok,
                "center_dim": z_dim,
            },
        }

    if claim == "qcent_eq_cent":
        if member.variety == "right_leibniz":
            ax_ok = check_right_leibniz(t, p=p)
        elif member.variety == "omega_lie" and member.omega is not None:
            ax_ok = check_omega_jacobi(t, member.omega, p=p)
        elif member.variety == "lie_superalgebra" and member.super_tensor is not None:
            ax_ok = member.super_tensor.is_super_skew() and member.super_tensor.check_super_jacobi(p=p)
        else:
            ax_ok = check_jacobi(t, p=p)

        q_nc, q_rows = _binary_operator_system(t, "QCent")
        c_nc, c_rows = _binary_operator_system(t, "Cent")
        dim_q = q_nc - (rank_mod_p(sparse_to_nmod_mat(len(q_rows), q_nc, q_rows, p), p) if q_rows else 0)
        dim_c = c_nc - (rank_mod_p(sparse_to_nmod_mat(len(c_rows), c_nc, c_rows, p), p) if c_rows else 0)
        return {
            "holds": dim_q == dim_c,
            "variety_axiom_ok": ax_ok,
            "cert_kind": "nullity_diff",
            "label1": "QCent",
            "rows1": q_rows,
            "ncols1": q_nc,
            "dim1": dim_q,
            "label2": "Cent",
            "rows2": c_rows,
            "ncols2": c_nc,
            "dim2": dim_c,
            "details": {"dim_QCent": dim_q, "dim_Cent": dim_c, "variety_axiom_ok": ax_ok},
        }

    if claim == "qcent_eq_comm":
        if member.variety == "right_leibniz":
            ax_ok = check_right_leibniz(t, p=p)
        elif member.variety == "omega_lie" and member.omega is not None:
            ax_ok = check_omega_jacobi(t, member.omega, p=p)
        elif member.variety == "lie_superalgebra" and member.super_tensor is not None:
            ax_ok = member.super_tensor.is_super_skew() and member.super_tensor.check_super_jacobi(p=p)
        else:
            ax_ok = check_jacobi(t, p=p)

        q_nc, q_rows = _binary_operator_system(t, "QCent")
        m_nc, m_rows = _binary_operator_system(t, "Comm")
        dim_q = q_nc - (rank_mod_p(sparse_to_nmod_mat(len(q_rows), q_nc, q_rows, p), p) if q_rows else 0)
        dim_m = m_nc - (rank_mod_p(sparse_to_nmod_mat(len(m_rows), m_nc, m_rows, p), p) if m_rows else 0)
        return {
            "holds": dim_q == dim_m,
            "variety_axiom_ok": ax_ok,
            "cert_kind": "nullity_diff",
            "label1": "QCent",
            "rows1": q_rows,
            "ncols1": q_nc,
            "dim1": dim_q,
            "label2": "Comm",
            "rows2": m_rows,
            "ncols2": m_nc,
            "dim2": dim_m,
            "details": {"dim_QCent": dim_q, "dim_Comm": dim_m, "variety_axiom_ok": ax_ok},
        }

    if claim == "omega_is_lie":
        if member.variety != "omega_lie" or member.omega is None:
            raise ValueError("Claim 'omega_is_lie' requires family='omega_lie'.")
        ax_ok = check_omega_jacobi(t, member.omega, p=p)
        is_lie = check_jacobi(t, p=p)
        # Also compute Cent vs Der dimensions for a concrete mod-p nullity certificate
        d_nc, d_rows = _binary_operator_system(t, "Der")
        c_nc, c_rows = _binary_operator_system(t, "Cent")
        dim_d = d_nc - (rank_mod_p(sparse_to_nmod_mat(len(d_rows), d_nc, d_rows, p), p) if d_rows else 0)
        dim_c = c_nc - (rank_mod_p(sparse_to_nmod_mat(len(c_rows), c_nc, c_rows, p), p) if c_rows else 0)
        return {
            "holds": is_lie,
            "variety_axiom_ok": ax_ok,
            "cert_kind": "nullity_diff",
            "label1": "Der",
            "rows1": d_rows,
            "ncols1": d_nc,
            "dim1": dim_d,
            "label2": "Cent",
            "rows2": c_rows,
            "ncols2": c_nc,
            "dim2": dim_c,
            "details": {
                "omega": list(member.omega),
                "omega_jacobi_ok": ax_ok,
                "ordinary_jacobi_ok": is_lie,
                "dim_Der": dim_d,
                "dim_Cent": dim_c,
            },
        }

    if claim == "super_center_char_independent":
        if member.variety != "lie_superalgebra" or member.super_tensor is None:
            raise ValueError("Claim 'super_center_char_independent' requires family='super_lie'.")
        sup = member.super_tensor
        ax_ok = sup.is_super_skew() and sup.check_super_jacobi(p=p)
        # Center of superalgebra: {x : [x, y] = 0 for all y}
        z_rows: list[dict[int, int]] = []
        br = t.bracket_table()
        for y in range(n):
            for out_c in range(n):
                rd: dict[int, int] = {}
                for x in range(n):
                    v = br.get((x, y), {}).get(out_c, 0) % p
                    if v != 0:
                        rd[x] = v
                if rd:
                    z_rows.append(rd)
        dim_z_p = n - (rank_mod_p(sparse_to_nmod_mat(len(z_rows), n, z_rows, p), p) if z_rows else 0)
        # Generic char-0 center dimension is 1 (span of z)
        dim_z_target = 1
        return {
            "holds": dim_z_p == dim_z_target,
            "variety_axiom_ok": ax_ok,
            "cert_kind": "nullity_ne_target",
            "label1": "Center",
            "rows1": z_rows,
            "ncols1": n,
            "dim1": dim_z_p,
            "target": dim_z_target,
            "details": {
                "parities": list(sup.parities),
                "dim_center_mod_p": dim_z_p,
                "dim_center_char0": dim_z_target,
                "super_jacobi_ok": ax_ok,
            },
        }

    raise ValueError(
        f"Unsupported family claim {claim!r} for family={member.family!r} (k={k}); expected one of "
        "('qder_eq_pure', 'qcent_eq_cent', 'qcent_eq_comm', 'omega_is_lie', 'super_center_char_independent')."
    )
