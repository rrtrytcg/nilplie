"""Exact-FLINT 2-Parameter Local Artin Ring Deformation Obstruction Probe.

Tests Lie algebra deformations over multi-tangent local Artin rings
    A_3 = k[e1, e2] / (e1, e2)^3     and     A_4 = k[e1, e2] / (e1, e2)^4
(valid over F_p for ALL primes p including p = 2, using exact Sq(c) and [c1, c2]_NR).

Key capabilities:
1. Exact 1-parameter cubic Massey obstruction check over k[t] / (t^4) on any cocycle c,
   plus exhaustive check across ALL p + 1 lines in P^1(F_p) inside span(c1, c2).
2. Exact 2-parameter A_3 lift solver for (phi_20, phi_11, phi_02) in (C^2)^3 via FLINT.
3. Exact 2-parameter A_4 simultaneous Massey consistency check:
       L(z_20, z_11, z_02) = -Obs^0   in H^3_CE(g, g)^4
   returning either an explicit valid A_4 lift OR an explicit dual Farkas functional
   `(lam_30, lam_21, lam_12, lam_03)` in `(ker (d^2)^T)^4` proving impossibility with
   zero search (directly certifiable in zero-dependency Lean 4).
4. Explicit classification of:
   - `CROSS_A3_OBSTRUCTED`: c1, c2 individually lift to A_3, yet [c1, c2]_NR != 0 in H^3.
   - `INDIV_UNOBSTRUCTED_A4_OBSTRUCTED`: c1, c2 individually lift to k[t]/(t^4) and A_3 succeeds,
     yet simultaneous A_4 lift is obstructed.
   - `DVR_BLIND_A4_OBSTRUCTED`: EVERY 1-parameter F_p-line in span(c1, c2) lifts to F_p[t]/(t^4)
     AND A_3 succeeds, YET the 2-parameter A_4 = F_p[e1, e2]/m^4 lift is OBSTRUCTED!
"""

from __future__ import annotations

from collections.abc import Sequence
from typing import Any

import flint

from nilplie.deformations import (
    _cochain_basis,
    _quotient_h2_basis,
    ce_adjoint_coboundary_matrix,
    gerstenhaber_square,
    nijenhuis_richardson_bracket,
)
from nilplie.flint_linalg import nullspace_mod_p, sparse_to_nmod_mat
from nilplie.tensor import IntegralStructureTensor


def _solve_mod_p(
    A: flint.nmod_mat,
    b: Sequence[int],
    p: int,
) -> list[int] | None:
    """Solve `A * x = b (mod p)` exactly via RREF on `[A | b]`. Returns solution vector or None."""
    nrows, ncols = A.nrows(), A.ncols()
    aug = [[int(A[r, c]) % p for c in range(ncols)] + [int(b[r]) % p] for r in range(nrows)]
    M = flint.nmod_mat(aug, p)
    R, _ = M.rref()

    piv_cols: list[tuple[int, int]] = []
    for r in range(nrows):
        piv = -1
        for c in range(ncols):
            if int(R[r, c]) != 0:
                piv = c
                break
        if piv == -1:
            if int(R[r, ncols]) != 0:
                return None
        else:
            piv_cols.append((r, piv))

    x = [0] * ncols
    for r, piv in piv_cols:
        x[piv] = int(R[r, ncols]) % p
    return x


def _is_consistent_mod_p(
    cols: list[list[int]],
    rhs: list[int],
    p: int,
) -> bool:
    """Fast exact consistency check for `sum_j z_j * cols[j] == rhs (mod p)` via reduced RREF."""
    dim = len(rhs)
    if dim == 0:
        return True
    rhs_nz = [i for i in range(dim) if rhs[i] % p != 0]
    if not rhs_nz:
        return True
    if not cols:
        return False

    # Keep only rows that have at least one nonzero entry in cols or rhs, and nonzero columns
    active_cols = [c for c in cols if any(v % p != 0 for v in c)]
    if not active_cols:
        return False
    active_rows: list[int] = []
    for i in range(dim):
        r_val = rhs[i] % p
        has_col = any(c[i] % p != 0 for c in active_cols)
        if r_val != 0 and not has_col:
            return False
        if has_col:
            active_rows.append(i)

    nrows_a = len(active_rows)
    ncols_a = len(active_cols)
    flat: list[int] = []
    for i in active_rows:
        flat.extend(c[i] % p for c in active_cols)
        flat.append(rhs[i] % p)
    R, _ = flint.nmod_mat(nrows_a, ncols_a + 1, flat, p).rref()
    for r in range(nrows_a):
        if int(R[r, ncols_a]) != 0:
            has_piv = False
            for c in range(ncols_a):
                if int(R[r, c]) != 0:
                    has_piv = True
                    break
            if not has_piv:
                return False
    return True


def _linear_inconsistency_cert_mod_p(
    cols: list[list[int]],
    rhs: list[int],
    p: int,
) -> tuple[bool, list[int] | None]:
    """Check whether `sum_j z_j * cols[j] == rhs (mod p)` is consistent.

    Returns `(consistent, farkas_dual)`:
    - If consistent: `(True, None)`
    - If inconsistent: `(False, w)` where `w^T * cols[j] == 0 (mod p)` for all j
      and `w^T * rhs != 0 (mod p)`.
    """
    dim = len(rhs)
    if dim == 0:
        return True, None
    rhs_nz = [i for i in range(dim) if rhs[i] % p != 0]
    if not rhs_nz:
        return True, None

    active_cols = [c for c in cols if any(v % p != 0 for v in c)]
    if not active_cols:
        w = [0] * dim
        w[rhs_nz[0]] = 1
        return False, w

    active_rows: list[int] = []
    for i in range(dim):
        r_val = rhs[i] % p
        has_col = any(c[i] % p != 0 for c in active_cols)
        if r_val != 0 and not has_col:
            w = [0] * dim
            w[i] = 1
            return False, w
        if has_col:
            active_rows.append(i)

    nrows_a = len(active_rows)
    ncols_a = len(active_cols)
    flat: list[int] = []
    for i in active_rows:
        flat.extend(c[i] % p for c in active_cols)
        flat.append(rhs[i] % p)
    R, _ = flint.nmod_mat(nrows_a, ncols_a + 1, flat, p).rref()
    inconsistent = False
    for r in range(nrows_a):
        if int(R[r, ncols_a]) != 0:
            has_piv = False
            for c in range(ncols_a):
                if int(R[r, c]) != 0:
                    has_piv = True
                    break
            if not has_piv:
                inconsistent = True
                break
    if not inconsistent:
        return True, None

    # Compute Farkas dual on the reduced active submatrix only
    lt_flat: list[int] = []
    for c in active_cols:
        lt_flat.extend(c[i] % p for i in active_rows)
    LT = flint.nmod_mat(ncols_a, nrows_a, lt_flat, p)
    left_ker = nullspace_mod_p(LT, p)
    for w_sub in left_ker:
        dot = sum(w_sub[k] * rhs[active_rows[k]] for k in range(nrows_a)) % p
        if dot != 0:
            w = [0] * dim
            for k, i in enumerate(active_rows):
                w[i] = w_sub[k] % p
            return False, w
    raise RuntimeError("Inconsistent linear system produced no Farkas dual certificate.")


def _sparse_a4_system_check(
    b1_nz: dict[int, list[tuple[int, int]]],
    b2_nz: dict[int, list[tuple[int, int]]],
    rhs_stack: list[int],
    d3: int,
    p: int,
    *,
    need_cert: bool,
) -> tuple[bool, list[int] | None]:
    """Exact consistency check (and optional Farkas dual cert) for the 4-block A_4 system.

    `b1_nz[j]` / `b2_nz[j]` contain `(k, v)` nonzero entries in `[0, d3)` with `v in 1..p-1`.
    Only allocates/reduces the active nonzero rows and columns (zero dense padding).
    """
    dim = 4 * d3
    rhs_nz = [i for i in range(dim) if rhs_stack[i] != 0]
    if not rhs_nz:
        return True, None

    # Build sparse active columns: list of dicts {row: val}
    active_cols: list[dict[int, int]] = []
    # Variables z_20 -> slots (0, 1); z_11 -> (1, 2); z_02 -> (2, 3)
    js = sorted(set(b1_nz) | set(b2_nz))
    for slot in range(3):
        off1 = slot * d3
        off2 = (slot + 1) * d3
        for j in js:
            col: dict[int, int] = {}
            e1 = b1_nz.get(j)
            if e1:
                for k, v in e1:
                    col[off1 + k] = v
            e2 = b2_nz.get(j)
            if e2:
                for k, v in e2:
                    col[off2 + k] = v
            if col:
                active_cols.append(col)

    if not active_cols:
        if not need_cert:
            return False, None
        w = [0] * dim
        w[rhs_nz[0]] = 1
        return False, w

    row_set: set[int] = set()
    for col in active_cols:
        row_set.update(col)
    for i in rhs_nz:
        if i not in row_set:
            if not need_cert:
                return False, None
            w = [0] * dim
            w[i] = 1
            return False, w

    active_rows = sorted(row_set)
    nrows_a = len(active_rows)
    ncols_a = len(active_cols)
    flat: list[int] = []
    for i in active_rows:
        for col in active_cols:
            flat.append(col.get(i, 0))
        flat.append(rhs_stack[i])
    R, _ = flint.nmod_mat(nrows_a, ncols_a + 1, flat, p).rref()
    inconsistent = False
    for r in range(nrows_a):
        if int(R[r, ncols_a]) != 0:
            has_piv = False
            for c in range(ncols_a):
                if int(R[r, c]) != 0:
                    has_piv = True
                    break
            if not has_piv:
                inconsistent = True
                break
    if not inconsistent:
        return True, None
    if not need_cert:
        return False, None

    lt_flat: list[int] = []
    for col in active_cols:
        for i in active_rows:
            lt_flat.append(col.get(i, 0))
    LT = flint.nmod_mat(ncols_a, nrows_a, lt_flat, p)
    left_ker = nullspace_mod_p(LT, p)
    for w_sub in left_ker:
        dot = sum(w_sub[k] * rhs_stack[active_rows[k]] for k in range(nrows_a)) % p
        if dot != 0:
            w = [0] * dim
            for k, i in enumerate(active_rows):
                w[i] = w_sub[k] % p
            return False, w
    raise RuntimeError("Inconsistent sparse A_4 system produced no Farkas dual certificate.")


def _sparse_1d_consistent_mod_p(
    b1_nz: dict[int, list[tuple[int, int]]],
    b2_nz: dict[int, list[tuple[int, int]]],
    alpha: int,
    rhs: list[int],
    p: int,
) -> bool:
    """Fast exact consistency check for `sum_j z_j * (b1_j + alpha * b2_j) == rhs (mod p)`."""
    d3 = len(rhs)
    rhs_nz = [i for i in range(d3) if rhs[i] != 0]
    if not rhs_nz:
        return True
    active_cols: list[dict[int, int]] = []
    for j in set(b1_nz) | set(b2_nz):
        col: dict[int, int] = {}
        e1 = b1_nz.get(j)
        if e1:
            for k, v in e1:
                col[k] = v
        e2 = b2_nz.get(j)
        if e2:
            for k, v in e2:
                nv = (col.get(k, 0) + alpha * v) % p
                if nv:
                    col[k] = nv
                else:
                    col.pop(k, None)
        if col:
            active_cols.append(col)
    if not active_cols:
        return False
    row_set: set[int] = set()
    for col in active_cols:
        row_set.update(col)
    for i in rhs_nz:
        if i not in row_set:
            return False
    active_rows = sorted(row_set)
    nrows_a = len(active_rows)
    ncols_a = len(active_cols)
    flat: list[int] = []
    for i in active_rows:
        for col in active_cols:
            flat.append(col.get(i, 0))
        flat.append(rhs[i])
    R, _ = flint.nmod_mat(nrows_a, ncols_a + 1, flat, p).rref()
    for r in range(nrows_a):
        if int(R[r, ncols_a]) != 0:
            has_piv = False
            for c in range(ncols_a):
                if int(R[r, c]) != 0:
                    has_piv = True
                    break
            if not has_piv:
                return False
    return True


class ArtinDeformationContext:
    """Precomputed exact CE(g, g) linear algebra context over F_p for fast multi-tangent probes."""

    def __init__(self, tensor: IntegralStructureTensor, p: int) -> None:
        if tensor.arity != 2:
            raise ValueError("ArtinDeformationContext currently supports arity=2 Lie algebras.")
        if p < 2:
            raise ValueError(f"Expected prime modulus p >= 2, got {p}.")
        self.tensor = tensor
        self.p = p
        self.d = tensor.dim
        self.h2_basis, self.nrows3, self.d2_rows, self.ncols2 = _quotient_h2_basis(tensor, p=p)
        self.M2 = sparse_to_nmod_mat(self.nrows3, self.ncols2, self.d2_rows, p)
        # Dual basis of H^3_CE(g, g)* = ker((d^2)^T) and sparse row/column representations
        self.ann3 = nullspace_mod_p(self.M2.transpose(), p)
        self.ann3_sparse: list[list[tuple[int, int]]] = [
            [(i, c % p) for i, c in enumerate(lam) if c % p != 0]
            for lam in self.ann3
        ]
        ann3_by_col: list[list[tuple[int, int]]] = [[] for _ in range(self.nrows3)]
        for h_idx, sp in enumerate(self.ann3_sparse):
            for col_i, val in sp:
                ann3_by_col[col_i].append((h_idx, val))
        self._ann3_by_col = ann3_by_col
        self.dim_h2 = len(self.h2_basis)
        self.dim_h3_dual = len(self.ann3)

        # Precompute cochain pair/triple lookup tables once for sparse NR brackets & Sq
        d = self.d
        self._pairs2, _ = _cochain_basis(d, 2)
        triples3, triple_idx = _cochain_basis(d, 3)
        self._triple_idx = triple_idx
        self._n_triples = len(triples3)
        # For any (a, b, c) with a < b and c not in {a, b}, map to (t_idx, sgn_perm)
        t_map: dict[tuple[int, int, int], tuple[int, int]] = {}
        for a in range(d):
            for b in range(a + 1, d):
                for c_arg in range(d):
                    if c_arg < a:
                        t_map[(a, b, c_arg)] = (triple_idx[(c_arg, a, b)], 1)
                    elif a < c_arg < b:
                        t_map[(a, b, c_arg)] = (triple_idx[(a, c_arg, b)], -1)
                    elif c_arg > b:
                        t_map[(a, b, c_arg)] = (triple_idx[(a, b, c_arg)], 1)
        self._triple_perm = t_map

        # Precompute invertible rank(M2) x rank(M2) submatrix for O(rk^2) exact d^2 solves
        Rt, rk_t = self.M2.transpose().rref()
        rk = int(rk_t)
        piv_rows: list[int] = []
        for r in range(rk):
            for c in range(self.nrows3):
                if int(Rt[r, c]) != 0:
                    piv_rows.append(c)
                    break
        self._d2_piv_rows = piv_rows
        self._d2_piv_row_pos = {r: idx for idx, r in enumerate(piv_rows)}
        if rk == 0:
            self._d2_piv_cols: list[int] = []
            self._d2_sub_inv: flint.nmod_mat | None = None
        else:
            M_rows = flint.nmod_mat([[int(self.M2[r, c]) for c in range(self.ncols2)] for r in piv_rows], p)
            Rr, rk_r = M_rows.rref()
            if int(rk_r) != rk:
                raise RuntimeError("Rank mismatch selecting pivot rows of d^2.")
            piv_cols: list[int] = []
            for r in range(rk):
                for c in range(self.ncols2):
                    if int(Rr[r, c]) != 0:
                        piv_cols.append(c)
                        break
            self._d2_piv_cols = piv_cols
            M_sub = flint.nmod_mat([[int(self.M2[r, c]) for c in piv_cols] for r in piv_rows], p)
            self._d2_sub_inv = M_sub.inv()

        # Precompute sparse representations of every H^2 basis cocycle
        self._h2_sp = [self._compile_cochain2(c) for c in self.h2_basis]

        # Precompute symmetric basis-pair NR-bracket projections into H^3_CE(g, g)
        # plus sparse nonzero column maps for zero-padding A_4 linear checks
        br_h3: list[list[list[int]]] = [[[] for _ in range(self.dim_h2)] for _ in range(self.dim_h2)]
        br_h3_nz: list[dict[int, list[tuple[int, int]]]] = [{} for _ in range(self.dim_h2)]
        for i in range(self.dim_h2):
            si = self._h2_sp[i]
            for j in range(i, self.dim_h2):
                sp3 = self._nr_bracket_sparse(si, self._h2_sp[j])
                proj = self._project_h3_sparse(sp3)
                br_h3[i][j] = proj
                br_h3[j][i] = proj
                nz = [(k, v) for k, v in enumerate(proj) if v != 0]
                if nz:
                    br_h3_nz[i][j] = nz
                    if i != j:
                        br_h3_nz[j][i] = nz
        self._br_h3 = br_h3
        self._br_h3_nz = br_h3_nz
        self._r1_cache: dict[int, dict[str, Any]] = {}

    def _compile_cochain2(
        self, c: Sequence[int]
    ) -> tuple[list[tuple[int, int, int, int]], list[list[tuple[int, int, int]]]]:
        """Compile a 2-cochain into `(inner_terms, outer_by_arg)` sparse tables mod p.

        - `inner_terms`: list of `(a, b, mid, val)` with `a < b` and `val in 1..p-1`.
        - `outer_by_arg[mid]`: list of `(c_arg, w, sgn * val mod p)` such that
          `c(mid, c_arg) -> sgn * val * w`.
        """
        p = self.p
        d = self.d
        inner: list[tuple[int, int, int, int]] = []
        outer_by_arg: list[list[tuple[int, int, int]]] = [[] for _ in range(d)]
        for p_idx, (a, b) in enumerate(self._pairs2):
            base = p_idx * d
            for w in range(d):
                v = c[base + w] % p
                if v:
                    inner.append((a, b, w, v))
                    outer_by_arg[a].append((b, w, v))
                    outer_by_arg[b].append((a, w, (-v) % p))
        return inner, outer_by_arg

    def _compose_sparse_into(
        self,
        acc: dict[int, int],
        inner: list[tuple[int, int, int, int]],
        outer_by_arg: list[list[tuple[int, int, int]]],
    ) -> None:
        d = self.d
        p = self.p
        t_perm = self._triple_perm
        for a, b, mid, v1 in inner:
            outs = outer_by_arg[mid]
            if not outs:
                continue
            for c_arg, w, v2 in outs:
                if c_arg == a or c_arg == b:
                    continue
                t_idx, sgn_p = t_perm[(a, b, c_arg)]
                pos = t_idx * d + w
                val = (acc.get(pos, 0) + sgn_p * v1 * v2) % p
                if val:
                    acc[pos] = val
                else:
                    acc.pop(pos, None)

    def _sq_sparse(
        self, sp: tuple[list[tuple[int, int, int, int]], list[list[tuple[int, int, int]]]]
    ) -> dict[int, int]:
        acc: dict[int, int] = {}
        self._compose_sparse_into(acc, sp[0], sp[1])
        return acc

    def _nr_bracket_sparse(
        self,
        sp1: tuple[list[tuple[int, int, int, int]], list[list[tuple[int, int, int]]]],
        sp2: tuple[list[tuple[int, int, int, int]], list[list[tuple[int, int, int]]]],
    ) -> dict[int, int]:
        acc: dict[int, int] = {}
        self._compose_sparse_into(acc, sp2[0], sp1[1])
        self._compose_sparse_into(acc, sp1[0], sp2[1])
        return acc

    def _project_h3_sparse(self, sp3: dict[int, int]) -> list[int]:
        p = self.p
        out = [0] * self.dim_h3_dual
        by_col = self._ann3_by_col
        for pos, val in sp3.items():
            for h_idx, coeff in by_col[pos]:
                out[h_idx] = (out[h_idx] + coeff * val) % p
        return out

    def _solve_d2_sparse(self, rhs_sp: dict[int, int], *, negate: bool = False) -> list[int] | None:
        """Solve `d^2(phi) = (-1 if negate else 1) * rhs_sp (mod p)` in `O(nnz + rk^2)`."""
        if any(self._project_h3_sparse(rhs_sp)):
            return None
        if self._d2_sub_inv is None:
            return [0] * self.ncols2
        p = self.p
        rk = len(self._d2_piv_rows)
        rhs_sub_list = [0] * rk
        row_pos = self._d2_piv_row_pos
        for r, v in rhs_sp.items():
            idx = row_pos.get(r)
            if idx is not None:
                rhs_sub_list[idx] = (-v) % p if negate else v % p
        if not any(rhs_sub_list):
            return [0] * self.ncols2
        rhs_sub = flint.nmod_mat(rk, 1, rhs_sub_list, p)
        sol_sub = self._d2_sub_inv * rhs_sub
        x = [0] * self.ncols2
        for k, col in enumerate(self._d2_piv_cols):
            x[col] = int(sol_sub[k, 0]) % p
        return x

    def project_h3(self, vec3: Sequence[int]) -> list[int]:
        """Project a 3-cochain into the dual-paired coordinate space F_p^{dim(ker (d^2)^T)} in O(nnz)."""
        p = self.p
        return [sum(c * vec3[i] for i, c in sp) % p for sp in self.ann3_sparse]

    def solve_d2(self, rhs3: Sequence[int]) -> list[int] | None:
        """Solve `d^2(phi) = rhs3 (mod p)` exactly using the precomputed pivot submatrix inverse."""
        p = self.p
        rhs_sp = {i: v % p for i, v in enumerate(rhs3) if v % p != 0}
        return self._solve_d2_sparse(rhs_sp, negate=False)

    def _neg_vec(self, v: Sequence[int]) -> list[int]:
        p = self.p
        return [(-x) % p for x in v]

    def _lincomb(self, a: int, v1: Sequence[int], b: int, v2: Sequence[int]) -> list[int]:
        p = self.p
        return [(a * x + b * y) % p for x, y in zip(v1, v2, strict=True)]

    def _lift_farkas_to_c3(self, cert: list[int] | None) -> list[list[int]] | None:
        if cert is None:
            return None
        p = self.p
        d3 = self.dim_h3_dual
        blocks = [cert[0:d3], cert[d3 : 2 * d3], cert[2 * d3 : 3 * d3], cert[3 * d3 : 4 * d3]]
        dual_c3_cert: list[list[int]] = []
        for blk in blocks:
            vec = [0] * self.nrows3
            for idx_a, coeff in enumerate(blk):
                if coeff:
                    for pos, val in self.ann3_sparse[idx_a]:
                        vec[pos] = (vec[pos] + coeff * val) % p
            dual_c3_cert.append(vec)
        return dual_c3_cert

    def _a4_line_checks(
        self,
        p30: list[int],
        p21: list[int],
        p12: list[int],
        p03: list[int],
        b1_nz: dict[int, list[tuple[int, int]]],
        b2_nz: dict[int, list[tuple[int, int]]],
        r1_t4: bool,
        r2_t4: bool,
    ) -> tuple[bool, list[tuple[int, int, str]]]:
        """Check all p+1 F_p-lines in span(c1, c2) at order t^4 using precomputed Massey projections."""
        p = self.p
        all_lines_t4 = r1_t4 and r2_t4
        obstructed_lines: list[tuple[int, int, str]] = []
        if not r1_t4:
            obstructed_lines.append((1, 0, "t4"))
        if not r2_t4:
            obstructed_lines.append((0, 1, "t4"))
        d3 = self.dim_h3_dual
        for alpha in range(1, p):
            a2 = (alpha * alpha) % p
            a3 = (a2 * alpha) % p
            rhs_a = [(-(p30[k] + alpha * p21[k] + a2 * p12[k] + a3 * p03[k])) % p for k in range(d3)]
            if not _sparse_1d_consistent_mod_p(b1_nz, b2_nz, alpha, rhs_a, p):
                all_lines_t4 = False
                obstructed_lines.append((1, alpha, "t4"))
        return all_lines_t4, obstructed_lines

    def check_1param_order4(
        self,
        c: Sequence[int],
        *,
        basis_idx: int | None = None,
    ) -> dict[str, Any]:
        """Check exact liftability of a 2-cocycle `c` over F_p[t]/(t^3) and F_p[t]/(t^4)."""
        if basis_idx is not None and basis_idx in self._r1_cache:
            return self._r1_cache[basis_idx]
        p = self.p
        sp_c = self._h2_sp[basis_idx] if basis_idx is not None else self._compile_cochain2(c)
        sq_sp = self._sq_sparse(sp_c)
        sq_h3 = self._project_h3_sparse(sq_sp)
        phi2 = self._solve_d2_sparse(sq_sp, negate=True)
        if phi2 is None:
            res: dict[str, Any] = {
                "lifts_t3": False,
                "lifts_t4": False,
                "sq_h3": sq_h3,
                "phi2": None,
                "phi2_sp": None,
            }
            if basis_idx is not None:
                self._r1_cache[basis_idx] = res
            return res

        phi2_sp = self._compile_cochain2(phi2)
        obs3_sp = self._nr_bracket_sparse(sp_c, phi2_sp)
        obs3_0_h3 = self._project_h3_sparse(obs3_sp)
        rhs = [(-x) % p for x in obs3_0_h3]
        if basis_idx is not None:
            b_nz = self._br_h3_nz[basis_idx]
            consistent = _sparse_1d_consistent_mod_p(b_nz, {}, 0, rhs, p)
            cert = None
            if not consistent:
                cols = self._br_h3[basis_idx]
                _, cert = _linear_inconsistency_cert_mod_p(cols, rhs, p)
        else:
            cols = [
                self._project_h3_sparse(self._nr_bracket_sparse(sp_c, self._h2_sp[j]))
                for j in range(self.dim_h2)
            ]
            consistent, cert = _linear_inconsistency_cert_mod_p(cols, rhs, p)
        res = {
            "lifts_t3": True,
            "lifts_t4": consistent,
            "sq_h3": sq_h3,
            "phi2": phi2,
            "phi2_sp": phi2_sp,
            "obs3_0_h3": obs3_0_h3,
            "farkas_cert_h3": cert,
        }
        if basis_idx is not None:
            self._r1_cache[basis_idx] = res
        return res

    def _finish_a4_from_sparse_lifts(
        self,
        sp1: tuple[list[tuple[int, int, int, int]], list[list[tuple[int, int, int]]]],
        sp2: tuple[list[tuple[int, int, int, int]], list[list[tuple[int, int, int]]]],
        r1: dict[str, Any],
        r2: dict[str, Any],
        phi11_sp: tuple[list[tuple[int, int, int, int]], list[list[tuple[int, int, int]]]],
        b1_nz: dict[int, list[tuple[int, int]]],
        b2_nz: dict[int, list[tuple[int, int]]],
        *,
        check_all_fp_lines: bool,
        need_cert: bool = True,
    ) -> dict[str, Any]:
        p = self.p
        phi20_sp = r1["phi2_sp"]
        phi02_sp = r2["phi2_sp"]
        assert phi20_sp is not None and phi02_sp is not None

        # Reuse cached cubic obstructions obs30_0 and obs03_0 from check_1param_order4!
        p30 = r1["obs3_0_h3"]
        p03 = r2["obs3_0_h3"]
        obs21_sp: dict[int, int] = {}
        self._compose_sparse_into(obs21_sp, phi11_sp[0], sp1[1])
        self._compose_sparse_into(obs21_sp, sp1[0], phi11_sp[1])
        self._compose_sparse_into(obs21_sp, phi20_sp[0], sp2[1])
        self._compose_sparse_into(obs21_sp, sp2[0], phi20_sp[1])
        p21 = self._project_h3_sparse(obs21_sp)

        obs12_sp: dict[int, int] = {}
        self._compose_sparse_into(obs12_sp, phi02_sp[0], sp1[1])
        self._compose_sparse_into(obs12_sp, sp1[0], phi02_sp[1])
        self._compose_sparse_into(obs12_sp, phi11_sp[0], sp2[1])
        self._compose_sparse_into(obs12_sp, sp2[0], phi11_sp[1])
        p12 = self._project_h3_sparse(obs12_sp)

        rhs_stack = [(-x) % p for x in (p30 + p21 + p12 + p03)]
        lifts_a4, cert = _sparse_a4_system_check(
            b1_nz, b2_nz, rhs_stack, self.dim_h3_dual, p, need_cert=need_cert
        )
        if lifts_a4:
            all_lines_t4 = True
            obstructed_lines: list[tuple[int, int, str]] = []
            cls = "UNOBSTRUCTED_A4"
        else:
            if check_all_fp_lines:
                all_lines_t4, obstructed_lines = self._a4_line_checks(
                    p30, p21, p12, p03, b1_nz, b2_nz, bool(r1["lifts_t4"]), bool(r2["lifts_t4"])
                )
            else:
                all_lines_t4 = bool(r1["lifts_t4"] and r2["lifts_t4"])
                obstructed_lines = []
                if not r1["lifts_t4"]:
                    obstructed_lines.append((1, 0, "t4"))
                if not r2["lifts_t4"]:
                    obstructed_lines.append((0, 1, "t4"))
            if all_lines_t4:
                cls = "DVR_BLIND_A4_OBSTRUCTED"
            elif r1["lifts_t4"] and r2["lifts_t4"]:
                cls = "INDIV_UNOBSTRUCTED_A4_OBSTRUCTED"
            else:
                cls = "A4_OBSTRUCTED_WITH_1PARAM_OBS"

        return {
            "classification": cls,
            "lifts_c1_t3": r1["lifts_t3"],
            "lifts_c2_t3": r2["lifts_t3"],
            "lifts_c1_t4": r1["lifts_t4"],
            "lifts_c2_t4": r2["lifts_t4"],
            "all_fp_lines_t3": True,
            "all_fp_lines_t4": all_lines_t4,
            "lifts_a3": True,
            "lifts_a4": lifts_a4,
            "obstructed_lines": obstructed_lines,
            "farkas_cert_h3": cert,
            "farkas_cert_c3": self._lift_farkas_to_c3(cert) if need_cert else None,
        }

    def check_basis_pair_a3_a4(
        self,
        idx1: int,
        idx2: int,
        *,
        check_all_fp_lines: bool = True,
        need_cert: bool = True,
    ) -> dict[str, Any]:
        """Fast exact 2-parameter Artin lifting oracle for basis pair `(h2_basis[idx1], h2_basis[idx2])`."""
        p = self.p
        c1 = self.h2_basis[idx1]
        c2 = self.h2_basis[idx2]
        r1 = self.check_1param_order4(c1, basis_idx=idx1)
        r2 = self.check_1param_order4(c2, basis_idx=idx2)
        br12_h3 = self._br_h3[idx1][idx2]

        # Fast reject: if [c1, c2]_NR != 0 in H^3, A_3 immediately fails with zero NR/solve calls!
        cross_obstructed = any(br12_h3)
        if not r1["lifts_t3"] or not r2["lifts_t3"] or cross_obstructed:
            all_lines_t3 = bool(r1["lifts_t3"] and r2["lifts_t3"])
            all_lines_t4 = bool(r1["lifts_t4"] and r2["lifts_t4"])
            obstructed_lines: list[tuple[int, int, str]] = []
            if not r1["lifts_t3"]:
                obstructed_lines.append((1, 0, "t3"))
            elif not r1["lifts_t4"]:
                obstructed_lines.append((1, 0, "t4"))
            if not r2["lifts_t3"]:
                obstructed_lines.append((0, 1, "t3"))
            elif not r2["lifts_t4"]:
                obstructed_lines.append((0, 1, "t4"))
            if check_all_fp_lines:
                sq1_h3 = r1["sq_h3"]
                sq2_h3 = r2["sq_h3"]
                for alpha in range(1, p):
                    a2 = (alpha * alpha) % p
                    sq_a = [(sq1_h3[k] + alpha * br12_h3[k] + a2 * sq2_h3[k]) % p for k in range(self.dim_h3_dual)]
                    if any(sq_a):
                        all_lines_t3 = False
                        all_lines_t4 = False
                        obstructed_lines.append((1, alpha, "t3"))
                    else:
                        rc = self.check_1param_order4(self._lincomb(1, c1, alpha, c2))
                        if not rc["lifts_t4"]:
                            all_lines_t4 = False
                            obstructed_lines.append((1, alpha, "t4"))
            cross_only = bool(r1["lifts_t3"] and r2["lifts_t3"] and cross_obstructed)
            return {
                "classification": "CROSS_A3_OBSTRUCTED" if cross_only else "INDIV_A3_OBSTRUCTED",
                "lifts_c1_t3": r1["lifts_t3"],
                "lifts_c2_t3": r2["lifts_t3"],
                "lifts_c1_t4": r1["lifts_t4"],
                "lifts_c2_t4": r2["lifts_t4"],
                "all_fp_lines_t3": all_lines_t3,
                "all_fp_lines_t4": all_lines_t4,
                "lifts_a3": False,
                "lifts_a4": False,
                "cross_br_h3": br12_h3,
                "obstructed_lines": obstructed_lines,
                "farkas_cert_a4": None,
            }

        sp1 = self._h2_sp[idx1]
        sp2 = self._h2_sp[idx2]
        br12_sp = self._nr_bracket_sparse(sp1, sp2)
        phi11 = self._solve_d2_sparse(br12_sp, negate=True)
        assert phi11 is not None
        phi11_sp = self._compile_cochain2(phi11)
        return self._finish_a4_from_sparse_lifts(
            sp1,
            sp2,
            r1,
            r2,
            phi11_sp,
            self._br_h3_nz[idx1],
            self._br_h3_nz[idx2],
            check_all_fp_lines=check_all_fp_lines,
            need_cert=need_cert,
        )

    def check_pair_a3_a4(
        self,
        c1: Sequence[int],
        c2: Sequence[int],
        *,
        check_all_fp_lines: bool = True,
    ) -> dict[str, Any]:
        """Exact 2-parameter Artin lifting oracle for `(c1, c2)` over A_3 and A_4."""
        p = self.p
        r1 = self.check_1param_order4(c1)
        r2 = self.check_1param_order4(c2)

        sp1 = self._compile_cochain2(c1)
        sp2 = self._compile_cochain2(c2)
        br12_sp = self._nr_bracket_sparse(sp1, sp2)
        br12_h3 = self._project_h3_sparse(br12_sp)
        cross_obstructed = any(br12_h3)

        if not r1["lifts_t3"] or not r2["lifts_t3"] or cross_obstructed:
            all_lines_t3 = bool(r1["lifts_t3"] and r2["lifts_t3"])
            all_lines_t4 = bool(r1["lifts_t4"] and r2["lifts_t4"])
            obstructed_lines: list[tuple[int, int, str]] = []
            if not r1["lifts_t3"]:
                obstructed_lines.append((1, 0, "t3"))
            elif not r1["lifts_t4"]:
                obstructed_lines.append((1, 0, "t4"))
            if not r2["lifts_t3"]:
                obstructed_lines.append((0, 1, "t3"))
            elif not r2["lifts_t4"]:
                obstructed_lines.append((0, 1, "t4"))
            if check_all_fp_lines:
                sq1_h3 = r1["sq_h3"]
                sq2_h3 = r2["sq_h3"]
                for alpha in range(1, p):
                    a2 = (alpha * alpha) % p
                    sq_a = [(sq1_h3[k] + alpha * br12_h3[k] + a2 * sq2_h3[k]) % p for k in range(self.dim_h3_dual)]
                    if any(sq_a):
                        all_lines_t3 = False
                        all_lines_t4 = False
                        obstructed_lines.append((1, alpha, "t3"))
                    else:
                        rc = self.check_1param_order4(self._lincomb(1, c1, alpha, c2))
                        if not rc["lifts_t4"]:
                            all_lines_t4 = False
                            obstructed_lines.append((1, alpha, "t4"))
            cross_only = bool(r1["lifts_t3"] and r2["lifts_t3"] and cross_obstructed)
            return {
                "classification": "CROSS_A3_OBSTRUCTED" if cross_only else "INDIV_A3_OBSTRUCTED",
                "lifts_c1_t3": r1["lifts_t3"],
                "lifts_c2_t3": r2["lifts_t3"],
                "lifts_c1_t4": r1["lifts_t4"],
                "lifts_c2_t4": r2["lifts_t4"],
                "all_fp_lines_t3": all_lines_t3,
                "all_fp_lines_t4": all_lines_t4,
                "lifts_a3": False,
                "lifts_a4": False,
                "cross_br_h3": br12_h3,
                "obstructed_lines": obstructed_lines,
                "farkas_cert_a4": None,
            }

        phi11 = self._solve_d2_sparse(br12_sp, negate=True)
        assert phi11 is not None
        phi11_sp = self._compile_cochain2(phi11)
        b1_nz: dict[int, list[tuple[int, int]]] = {}
        b2_nz: dict[int, list[tuple[int, int]]] = {}
        for j in range(self.dim_h2):
            sj = self._h2_sp[j]
            p1 = self._project_h3_sparse(self._nr_bracket_sparse(sp1, sj))
            nz1 = [(k, v) for k, v in enumerate(p1) if v != 0]
            if nz1:
                b1_nz[j] = nz1
            p2 = self._project_h3_sparse(self._nr_bracket_sparse(sp2, sj))
            nz2 = [(k, v) for k, v in enumerate(p2) if v != 0]
            if nz2:
                b2_nz[j] = nz2
        return self._finish_a4_from_sparse_lifts(
            sp1,
            sp2,
            r1,
            r2,
            phi11_sp,
            b1_nz,
            b2_nz,
            check_all_fp_lines=check_all_fp_lines,
            need_cert=True,
        )

    def scan_basis_pairs(
        self,
        *,
        max_pairs: int = 500,
        stop_on_dvr_blind: bool = False,
    ) -> dict[str, Any]:
        """Scan pairs of individually t^3-unobstructed H^2 basis cocycles for A_3/A_4 obstructions."""
        t3_ok: list[int] = []
        for idx, c in enumerate(self.h2_basis):
            r = self.check_1param_order4(c, basis_idx=idx)
            if r["lifts_t3"]:
                t3_ok.append(idx)

        counts: dict[str, int] = {}
        hits_dvr_blind: list[dict[str, Any]] = []
        hits_indiv_a4: list[dict[str, Any]] = []
        hits_cross_a3: list[dict[str, Any]] = []
        checked = 0

        for a_pos in range(len(t3_ok)):
            idx1 = t3_ok[a_pos]
            for b_pos in range(a_pos + 1, len(t3_ok)):
                if checked >= max_pairs:
                    break
                idx2 = t3_ok[b_pos]
                res = self.check_basis_pair_a3_a4(idx1, idx2, check_all_fp_lines=True)
                cls = str(res["classification"])
                counts[cls] = counts.get(cls, 0) + 1
                checked += 1

                entry = {
                    "pair_indices": [idx1, idx2],
                    "classification": cls,
                    "all_fp_lines_t4": res["all_fp_lines_t4"],
                    "lifts_c1_t4": res["lifts_c1_t4"],
                    "lifts_c2_t4": res["lifts_c2_t4"],
                    "obstructed_lines": res["obstructed_lines"],
                }
                if cls == "DVR_BLIND_A4_OBSTRUCTED":
                    hits_dvr_blind.append({**entry, "farkas_cert_h3": res["farkas_cert_h3"]})
                    if stop_on_dvr_blind:
                        return {
                            "p": self.p,
                            "dim_h2": self.dim_h2,
                            "dim_h3_dual": self.dim_h3_dual,
                            "t3_unobstructed_basis": len(t3_ok),
                            "pairs_checked": checked,
                            "counts": counts,
                            "dvr_blind_hits": hits_dvr_blind,
                            "indiv_a4_hits": hits_indiv_a4,
                            "cross_a3_hits": hits_cross_a3[:5],
                        }
                elif cls == "INDIV_UNOBSTRUCTED_A4_OBSTRUCTED":
                    hits_indiv_a4.append({**entry, "farkas_cert_h3": res["farkas_cert_h3"]})
                elif cls == "CROSS_A3_OBSTRUCTED" and len(hits_cross_a3) < 5:
                    hits_cross_a3.append(entry)
            if checked >= max_pairs:
                break

        return {
            "p": self.p,
            "dim_h2": self.dim_h2,
            "dim_h3_dual": self.dim_h3_dual,
            "t3_unobstructed_basis": len(t3_ok),
            "pairs_checked": checked,
            "counts": counts,
            "dvr_blind_hits": hits_dvr_blind,
            "indiv_a4_hits": hits_indiv_a4,
            "cross_a3_hits": hits_cross_a3,
        }


def verify_a4_farkas_certificate(
    tensor: IntegralStructureTensor,
    c1: Sequence[int],
    c2: Sequence[int],
    farkas_c3: Sequence[Sequence[int]],
    p: int,
) -> bool:
    """Independent zero-dependency-style verifier for a 4-tuple A_4 Farkas certificate."""
    d2_rows, nrows3, ncols2 = ce_adjoint_coboundary_matrix(tensor, 2)
    M2 = sparse_to_nmod_mat(nrows3, ncols2, d2_rows, p)

    # 1. Every dual vector lam_k satisfies lam_k^T * d^2 == 0 (mod p)
    for lam in farkas_c3:
        for col in range(ncols2):
            s = sum(lam[r] * int(M2[r, col]) for r in range(nrows3)) % p
            if s != 0:
                return False

    # 2. Compute any particular A_3 lifts
    phi20 = _solve_mod_p(M2, [(-x) % p for x in gerstenhaber_square(tensor, c1, p=p)], p)
    phi02 = _solve_mod_p(M2, [(-x) % p for x in gerstenhaber_square(tensor, c2, p=p)], p)
    phi11 = _solve_mod_p(M2, [(-x) % p for x in nijenhuis_richardson_bracket(tensor, c1, c2, p=p)], p)
    if phi20 is None or phi02 is None or phi11 is None:
        return False

    # 3. Verify all 3 linear orthogonality equations over ALL Z^2 basis vectors
    z2_basis = nullspace_mod_p(M2, p)
    l30, l21, l12, l03 = farkas_c3
    for z in z2_basis:
        b1 = nijenhuis_richardson_bracket(tensor, c1, z, p=p)
        b2 = nijenhuis_richardson_bracket(tensor, c2, z, p=p)
        eq1 = (sum(l30[i] * b1[i] for i in range(nrows3)) + sum(l21[i] * b2[i] for i in range(nrows3))) % p
        eq2 = (sum(l21[i] * b1[i] for i in range(nrows3)) + sum(l12[i] * b2[i] for i in range(nrows3))) % p
        eq3 = (sum(l12[i] * b1[i] for i in range(nrows3)) + sum(l03[i] * b2[i] for i in range(nrows3))) % p
        if eq1 != 0 or eq2 != 0 or eq3 != 0:
            return False

    # 4. Verify nonzero pairing with particular cubic obstructions
    obs30 = nijenhuis_richardson_bracket(tensor, c1, phi20, p=p)
    obs03 = nijenhuis_richardson_bracket(tensor, c2, phi02, p=p)
    obs21 = [
        (a + b) % p
        for a, b in zip(
            nijenhuis_richardson_bracket(tensor, c1, phi11, p=p),
            nijenhuis_richardson_bracket(tensor, c2, phi20, p=p),
            strict=True,
        )
    ]
    obs12 = [
        (a + b) % p
        for a, b in zip(
            nijenhuis_richardson_bracket(tensor, c1, phi02, p=p),
            nijenhuis_richardson_bracket(tensor, c2, phi11, p=p),
            strict=True,
        )
    ]
    total = (
        sum(l30[i] * obs30[i] for i in range(nrows3))
        + sum(l21[i] * obs21[i] for i in range(nrows3))
        + sum(l12[i] * obs12[i] for i in range(nrows3))
        + sum(l03[i] * obs03[i] for i in range(nrows3))
    ) % p
    return total != 0
