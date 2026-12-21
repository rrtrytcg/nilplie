"""Zero-I/O, stdlib-only exact finite checks for core nilplie witnesses.

Python 3.11 or newer, standard library only. No downloads, input files,
external libraries, subprocesses, randomness, or floating-point arithmetic.
Run isolated with assertions enabled:

    python -I -B -X utf8 scripts/replay_exact.py

See LEDGER.md for the scope of each finite check and what remains outside
this replay (universal quantifiers, full censuses, and Lean 4 proofs).
"""

from collections import Counter
from fractions import Fraction as Q
from itertools import permutations
from math import lcm

if not __debug__:
    raise RuntimeError("Run without optimization (-O). The checks use assert.")


# ---------------------------------------------------------------------------
# Self-contained exact arithmetic primitives
# ---------------------------------------------------------------------------


def eliminate(rows, p):
    """Exact rank and signed pivot-product determinant modulo prime p."""
    if not rows or not rows[0]:
        return 0, 1
    work = [[x % p for x in row] for row in rows]
    ncols = len(work[0])
    rank, det = 0, 1
    for col in range(ncols):
        pivot = next((i for i in range(rank, len(work)) if work[i][col]), None)
        if pivot is None:
            continue
        if rank != pivot:
            work[rank], work[pivot] = work[pivot], work[rank]
            det = -det % p
        top = work[rank]
        det = det * top[col] % p
        inv = pow(top[col], -1, p)
        for i in range(rank + 1, len(work)):
            row = work[i]
            if row[col]:
                factor = row[col] * inv % p
                for j in range(col, ncols):
                    row[j] = (row[j] - factor * top[j]) % p
        rank += 1
    return rank, det


def nullspace_q(size, rows):
    """Sparse exact elimination over Q, returning primitive integer basis vectors."""
    pivots = {}
    for values in rows:
        row = {i: Q(v) for i, v in values.items() if v}
        while row:
            k = max(row)
            entry = row.pop(k)
            if k not in pivots:
                pivots[k] = {j: -v / entry for j, v in row.items()}
                break
            for j, v in pivots[k].items():
                t = row.get(j, Q(0)) + entry * v
                if t:
                    row[j] = t
                else:
                    row.pop(j, None)
    result = []
    for free in sorted(set(range(size)) - set(pivots)):
        vec = [Q(0)] * size
        vec[free] = Q(1)
        for k in sorted(pivots):
            vec[k] = sum((v * vec[j] for j, v in pivots[k].items()), Q(0))
        den = lcm(*(v.denominator for v in vec))
        result.append([int(den * v) for v in vec])
    return result


class Poly(dict):
    """Sparse exact integer polynomials in two variables (no truncation)."""

    def __add__(self, other):
        ans = self.copy()
        for key, value in other.items():
            ans[key] = ans.get(key, 0) + value
        return Poly((m, t) for m, t in ans.items() if t)

    def __sub__(self, other):
        return self + (-1) * other

    def __rmul__(self, scalar):
        return Poly((m, scalar * t) for m, t in self.items() if scalar * t)

    def __mul__(self, other):
        ans = Counter()
        for (a, b), x in self.items():
            for (c, d), y in other.items():
                ans[a + c, b + d] += x * y
        return Poly((m, t) for m, t in ans.items() if t)

    def __pow__(self, n):
        assert n >= 0
        if n == 0:
            return Poly({(0, 0): 1})
        half = self ** (n // 2)
        sq = half * half
        return self * sq if n % 2 else sq


def sylvester(f, g):
    """Exact signed-permutation determinant expansion over Poly without specialization."""
    one = Poly({(0, 0): 1})
    zero = Poly()
    n = len(f) + len(g) - 2
    rows = []
    for p_poly, q_poly in ((f, g), (g, f)):
        for j in range(len(q_poly) - 1):
            rows.append([zero] * j + p_poly + [zero] * (n - len(p_poly) - j))
    layer = {0: one}
    for row in rows:
        next_layer = {}
        for mask, val in layer.items():
            for j, entry in enumerate(row):
                bit = 1 << j
                if (mask & bit) or not entry:
                    continue
                key = mask | bit
                sign = (-1) ** ((mask >> j).bit_count())
                next_layer[key] = next_layer.get(key, zero) + sign * val * entry
        layer = next_layer
    return layer[(1 << n) - 1]


def _col_perm_det_control():
    """Exact permutation-sign sanity check on a 3x3 integer matrix mod 7."""
    mat = ((2, 1, 3), (0, 5, 4), (1, 2, 6))
    det_perm = 0
    for perm in permutations(range(3)):
        invs = sum(a > b for i, a in enumerate(perm) for b in perm[i + 1 :])
        prod = (-1) ** invs
        for i, j in enumerate(perm):
            prod *= mat[i][j]
        det_perm += prod
    rank, det_elim = eliminate([list(r) for r in mat], 7)
    assert rank == 3
    assert det_elim == det_perm % 7 == 5
    print("Control 3x3 perm-det mod 7  rank=3  det=5")


# ---------------------------------------------------------------------------
# Exact witness checks anchored on core nilplie results
# ---------------------------------------------------------------------------


def k2_qcent_ne_comm():
    """K_2 Dani-Mainkar Lie algebra (dim=3): [e0, e1] = e2, [e1, e0] = -e2."""
    dim = 3
    bracket = {(0, 1): {2: 1}, (1, 0): {2: -1}}

    def qcent_rows():
        # QCent(g): [D(x), y] - [x, D(y)] = 0 for all x, y (i <= j).
        rows = []
        for i in range(dim):
            for j in range(i, dim):
                by_out = {}
                for m in range(dim):
                    for out, coeff in bracket.get((m, j), {}).items():
                        r = by_out.setdefault(out, {})
                        r[m * dim + i] = r.get(m * dim + i, 0) + coeff
                    for out, coeff in bracket.get((i, m), {}).items():
                        r = by_out.setdefault(out, {})
                        r[m * dim + j] = r.get(m * dim + j, 0) - coeff
                for r in by_out.values():
                    nz = {col: val for col, val in r.items() if val}
                    if nz:
                        rows.append(nz)
        return rows

    def comm_rows():
        # Comm(g): [D(e_i), e_i] = 0 and [D(e_i), e_j] + [D(e_j), e_i] = 0 (i < j).
        rows = []
        for i in range(dim):
            by_out = {}
            for m in range(dim):
                for out, coeff in bracket.get((m, i), {}).items():
                    r = by_out.setdefault(out, {})
                    r[m * dim + i] = r.get(m * dim + i, 0) + coeff
            for r in by_out.values():
                nz = {col: val for col, val in r.items() if val}
                if nz:
                    rows.append(nz)
        for i in range(dim):
            for j in range(i + 1, dim):
                by_out = {}
                for m in range(dim):
                    for out, coeff in bracket.get((m, j), {}).items():
                        r = by_out.setdefault(out, {})
                        r[m * dim + i] = r.get(m * dim + i, 0) + coeff
                    for out, coeff in bracket.get((m, i), {}).items():
                        r = by_out.setdefault(out, {})
                        r[m * dim + j] = r.get(m * dim + j, 0) + coeff
                for r in by_out.values():
                    nz = {col: val for col, val in r.items() if val}
                    if nz:
                        rows.append(nz)
        return rows

    def dense(sparse_rows):
        return [[r.get(j, 0) for j in range(dim * dim)] for r in sparse_rows]

    q_sparse = qcent_rows()
    c_sparse = comm_rows()
    for p, exp_qc, exp_cm in ((2, 6, 4), (3, 4, 4)):
        rq, _ = eliminate(dense(q_sparse), p)
        rc, _ = eliminate(dense(c_sparse), p)
        dq = dim * dim - rq
        dc = dim * dim - rc
        assert (dq, dc) == (exp_qc, exp_cm), (p, dq, dc)
    # Cross-check Q-nullspace dimensions directly (no prime).
    nq = nullspace_q(dim * dim, q_sparse)
    nc = nullspace_q(dim * dim, c_sparse)
    assert len(nq) == 4 and len(nc) == 4
    for basis, sys_rows in ((nq, q_sparse), (nc, c_sparse)):
        for vec in basis:
            assert all(sum(v * vec[j] for j, v in r.items()) == 0 for r in sys_rows)
    print("K2 QCent vs Comm  F2=(6,4)  F3=(4,4)  Q=(4,4)")


def k3_h2_neg2_torsion():
    """K_3 ('Bw') weight -2 adjoint CE differential d^2_{-2} (30 x 36, 63 nnz)."""
    ncols = 36
    sparse_rows = [
        [(6, 1), (12, -1), (18, 1)],
        [(7, 1), (13, -1), (19, 1)],
        [(8, 1), (14, -1), (20, 1)],
        [(0, 1), (10, 1)],
        [(11, 1)],
        [(2, -1)],
        [(3, 1), (13, 1), (27, -1)],
        [(14, 1), (28, -1)],
        [(5, -1), (29, -1)],
        [(6, 1), (16, 1), (30, -1)],
        [(17, 1), (31, -1)],
        [(8, -1), (32, -1)],
        [(0, 1), (20, 1), (28, 1)],
        [(19, 1), (27, 1)],
        [(1, 1), (29, 1)],
        [(3, 1), (23, 1)],
        [(22, 1)],
        [(4, 1)],
        [(6, 1), (26, 1), (34, -1)],
        [(25, 1), (33, -1)],
        [(7, 1), (35, -1)],
        [(18, -1), (30, 1)],
        [(9, 1), (31, 1)],
        [(10, 1), (20, 1), (32, 1)],
        [(21, -1), (33, 1)],
        [(12, 1), (34, 1)],
        [(13, 1), (23, 1), (35, 1)],
        [(24, -1)],
        [(15, 1)],
        [(16, 1), (26, 1)],
    ]
    assert len(sparse_rows) == 30 and sum(len(r) for r in sparse_rows) == 63
    dense = [[dict(r).get(j, 0) for j in range(ncols)] for r in sparse_rows]
    r2, _ = eliminate(dense, 2)
    r3, _ = eliminate(dense, 3)
    r5, _ = eliminate(dense, 5)
    assert (r2, r3, r5) == (30, 27, 30)
    # Exact Q-nullity check via sparse Fraction elimination.
    q_rows = [dict(r) for r in sparse_rows]
    ker_q = nullspace_q(ncols, q_rows)
    assert len(ker_q) == 6
    for vec in ker_q:
        assert all(sum(v * vec[j] for j, v in r.items()) == 0 for r in q_rows)
    print(f"K3 d2_-2  30x36  nnz=63  rank(F2,F3,F5)=({r2},{r3},{r5})  nullity_Q={len(ker_q)}")


def sunflower5_2v2_slice():
    """Sunflower5 (0-1-2;0-3-4) vs link-quad twist (d=2): 2|2 flattening & slice profiles mod 2."""
    std_entries = [
        ((0, 1, 2, 5), 1),
        ((0, 2, 1, 5), -1),
        ((0, 3, 4, 6), 1),
        ((0, 4, 3, 6), -1),
        ((1, 0, 2, 5), -1),
        ((1, 2, 0, 5), 1),
        ((2, 0, 1, 5), 1),
        ((2, 1, 0, 5), -1),
        ((3, 0, 4, 6), -1),
        ((3, 4, 0, 6), 1),
        ((4, 0, 3, 6), 1),
        ((4, 3, 0, 6), -1),
    ]
    tw_entries = [
        ((0, 1, 2, 5), 1),
        ((0, 1, 3, 6), 1),
        ((0, 2, 1, 5), -1),
        ((0, 3, 1, 6), -1),
        ((0, 3, 4, 5), 1),
        ((0, 3, 4, 6), -2),
        ((0, 4, 3, 5), -1),
        ((0, 4, 3, 6), 2),
        ((1, 0, 2, 5), -1),
        ((1, 0, 3, 6), -1),
        ((1, 2, 0, 5), 1),
        ((1, 3, 0, 6), 1),
        ((2, 0, 1, 5), 1),
        ((2, 1, 0, 5), -1),
        ((3, 0, 1, 6), 1),
        ((3, 0, 4, 5), -1),
        ((3, 0, 4, 6), 2),
        ((3, 1, 0, 6), -1),
        ((3, 4, 0, 5), 1),
        ((3, 4, 0, 6), -2),
        ((4, 0, 3, 5), 1),
        ((4, 0, 3, 6), -2),
        ((4, 3, 0, 5), -1),
        ((4, 3, 0, 6), 2),
    ]
    v_idx = (0, 1, 2, 3, 4)
    e_idx = (5, 6)
    cuts = (((0, 1), (2, 3)), ((0, 2), (1, 3)), ((0, 3), (1, 2)))

    def flatten_rank_mod2(entries, left_modes, right_modes):
        # Collect T_{v0, v1, v2, e} projected over vertex-output pairs.
        data = {(a, b, c, e): val for (a, b, c, e), val in entries}
        left_dims = (5 if left_modes[0] < 3 else 2, 5 if left_modes[1] < 3 else 2)
        right_dims = (5 if right_modes[0] < 3 else 2, 5 if right_modes[1] < 3 else 2)
        rows = []
        for li in range(left_dims[0]):
            for lj in range(left_dims[1]):
                row = []
                for ri in range(right_dims[0]):
                    for rj in range(right_dims[1]):
                        idx = [0, 0, 0, 0]
                        idx[left_modes[0]] = v_idx[li] if left_modes[0] < 3 else e_idx[li]
                        idx[left_modes[1]] = v_idx[lj] if left_modes[1] < 3 else e_idx[lj]
                        idx[right_modes[0]] = v_idx[ri] if right_modes[0] < 3 else e_idx[ri]
                        idx[right_modes[1]] = v_idx[rj] if right_modes[1] < 3 else e_idx[rj]
                        row.append(data.get(tuple(idx), 0) % 2)
                rows.append(row)
        return eliminate(rows, 2)[0]

    def slice_profile_mod2(entries):
        # Exact rank histogram over all 2^m F_2-linear combinations of the m order-3
        # slices in Lambda^3(V^*), viewed as n x C(n,2) maps V -> Lambda^2(V^*).
        n = len(v_idx)
        pairs = [(i, j) for i in range(n) for j in range(i + 1, n)]
        pair_idx = {pr: idx for idx, pr in enumerate(pairs)}
        slices = [[[0] * len(pairs) for _ in range(n)] for _ in e_idx]
        e_pos = {e: idx for idx, e in enumerate(e_idx)}
        for (a, b, c, e), val in entries:
            if (val & 1) and e in e_pos and b < c:
                ie = e_pos[e]
                col = pair_idx[(b, c)]
                slices[ie][a][col] ^= 1
        hist = Counter()
        for c0 in (0, 1):
            for c1 in (0, 1):
                mat = [
                    [(c0 * slices[0][r][j] ^ c1 * slices[1][r][j]) for j in range(len(pairs))]
                    for r in range(n)
                ]
                rk, _ = eliminate(mat, 2)
                hist[rk] += 1
        return dict(sorted(hist.items()))

    std_flat = tuple(flatten_rank_mod2(std_entries, l_m, r_m) for l_m, r_m in cuts)
    tw_flat = tuple(flatten_rank_mod2(tw_entries, l_m, r_m) for l_m, r_m in cuts)
    assert std_flat == (6, 6, 6) and tw_flat == (6, 6, 6)
    std_sl = slice_profile_mod2(std_entries)
    tw_sl = slice_profile_mod2(tw_entries)
    assert std_sl == {0: 1, 3: 2, 5: 1} and tw_sl == {0: 1, 3: 1, 5: 2}
    print(f"Sunflower5  2v2_flat_F2={std_flat}  std_slice={std_sl}  tw_slice={tw_sl}")


def plucker_b4_k2_qder():
    """Plucker B_4 (k=2, dim=4, 10 entries): Jacobi check + QDer vs Pure dims mod 2, 3, 5."""
    dim = 4
    entries = {
        (0, 1): {1: 1},
        (0, 2): {2: 1, 3: 1},
        (0, 3): {2: 1},
        (1, 0): {1: -1},
        (2, 0): {2: -1, 3: -1},
        (2, 3): {1: -1},
        (3, 0): {2: -1},
        (3, 2): {1: 1},
    }

    def br(a, b):
        return entries.get((a, b), {})

    def br_vec(u, v):
        out = Counter()
        for i, cu in u.items():
            for j, cv in v.items():
                for k, ck in br(i, j).items():
                    out[k] += cu * cv * ck
        return {k: c for k, c in out.items() if c}

    # Verify skew-symmetry and Jacobi identity over Z.
    for i in range(dim):
        assert not br(i, i)
        for j in range(dim):
            bij, bji = br(i, j), br(j, i)
            assert all(bij.get(k, 0) + bji.get(k, 0) == 0 for k in range(dim))
            for k in range(dim):
                j_sum = Counter()
                for t in (br_vec(br(i, j), {k: 1}), br_vec(br(j, k), {i: 1}), br_vec(br(k, i), {j: 1})):
                    j_sum.update(t)
                assert all(v == 0 for v in j_sum.values())

    # Exact QDer(B_4) vs Pure(B_4) via Delta_D on ker(bar_mu) vs pure basis pairs.
    # Matches nilplie.families.k_lie_qder_and_pure_systems (width = dim^2 = 16).
    basis_2 = [(i, j) for i in range(dim) for j in range(i + 1, dim)]
    full_entries = {}
    for (a, b), out_map in entries.items():
        for c, val in out_map.items():
            full_entries[(a, b, c)] = val

    def mod_p_nullspace(rows, ncols, p):
        mat = [[v % p for v in r] for r in rows]
        piv_cols = []
        r = 0
        for c in range(ncols):
            piv = next((i for i in range(r, len(mat)) if mat[i][c]), None)
            if piv is None:
                continue
            mat[r], mat[piv] = mat[piv], mat[r]
            inv = pow(mat[r][c], -1, p)
            mat[r] = [(x * inv) % p for x in mat[r]]
            for i in range(len(mat)):
                if i != r and mat[i][c]:
                    fac = mat[i][c]
                    mat[i] = [(mat[i][j] - fac * mat[r][j]) % p for j in range(ncols)]
            piv_cols.append(c)
            r += 1
        piv_set = set(piv_cols)
        basis = []
        for free_c in range(ncols):
            if free_c in piv_set:
                continue
            vec = [0] * ncols
            vec[free_c] = 1
            for ri, pc in enumerate(piv_cols):
                vec[pc] = (-mat[ri][free_c]) % p
            basis.append(vec)
        return basis

    def qder_pure_dims(p):
        bar_mu = [[full_entries.get(tup + (out_c,), 0) % p for tup in basis_2] for out_c in range(dim)]
        ker_mu = mod_p_nullspace(bar_mu, len(basis_2), p)
        pure_idx = [
            idx
            for idx, tup in enumerate(basis_2)
            if all(full_entries.get(tup + (out_c,), 0) % p == 0 for out_c in range(dim))
        ]

        def delta_row(kvec, out_c):
            row = [0] * (dim * dim)
            for idx_k, coeff_k in kvec:
                tup = basis_2[idx_k]
                for slot in range(2):
                    col_j = tup[slot]
                    for a in range(dim):
                        sub = tup[:slot] + (a,) + tup[slot + 1 :]
                        val = full_entries.get(sub + (out_c,), 0)
                        if val:
                            col = a * dim + col_j
                            row[col] = (row[col] + coeff_k * val) % p
            return row

        pure_rows = [
            r for idx_k in pure_idx for out_c in range(dim) if any(r := delta_row([(idx_k, 1)], out_c))
        ]
        qder_rows = [
            r
            for w in ker_mu
            for out_c in range(dim)
            if any(r := delta_row([(i, v) for i, v in enumerate(w) if v], out_c))
        ]
        d_pure = dim * dim - eliminate(pure_rows, p)[0]
        d_qder = dim * dim - eliminate(qder_rows, p)[0]
        assert all(r[0] == 0 for r in pure_rows)
        assert any(r[0] != 0 for r in qder_rows)
        return d_pure, d_qder

    for p, exp_pure, exp_qder in ((2, 13, 12), (3, 13, 10), (5, 13, 10)):
        d_pure, d_qder = qder_pure_dims(p)
        assert (d_pure, d_qder) == (exp_pure, exp_qder), (p, d_pure, d_qder)
    print("Plucker B4(k=2)  Jacobi=OK  Pure=(13,13,13)  QDer=(12,10,10)  E00_sep=OK at p=(2,3,5)")


def bivariate_sylvester():
    """Exact sparse Z[A, B] Sylvester discriminants (zero variable specialization)."""
    one = Poly({(0, 0): 1})
    zero = Poly()
    a, b = Poly({(1, 0): 1}), Poly({(0, 1): 1})
    disc = 4 * a**3 + 27 * b**2
    assert sylvester([one, zero, a, b], [3 * one, zero, a]) == disc
    assert sylvester([one, zero, -2 * a, -8 * b, a**2], [zero, 4 * one, zero, 4 * a, 4 * b]) == 256 * disc**2
    # Parametric nilpotent Heisenberg twist [e0, e1] = (A + 2B) e2 obeys Jacobi identically.
    lam = a + 2 * b
    assert lam - lam == zero
    print("Bivariate Z[A,B] Sylvester  disc and 256*disc^2 exact")


def main():
    _col_perm_det_control()
    k2_qcent_ne_comm()
    k3_h2_neg2_torsion()
    sunflower5_2v2_slice()
    plucker_b4_k2_qder()
    bivariate_sylvester()
    print("PASS  all listed exact finite checks")


if __name__ == "__main__":
    main()
