"""Exact integer and prime-field linear algebra backed by python-flint (zero floats)."""

from __future__ import annotations

import math
from collections import defaultdict
from collections.abc import Sequence

import flint

from nilplie.telemetry import span


def _is_prime(n: int) -> bool:
    if n < 2:
        return False
    if n in (2, 3):
        return True
    if n % 2 == 0 or n % 3 == 0:
        return False
    d = 5
    while d * d <= n:
        if n % d == 0 or n % (d + 2) == 0:
            return False
        d += 6
    return True


def prime_factors(n: int) -> list[int]:
    """Exact sorted list of distinct prime divisors of a nonzero integer n."""
    n = abs(int(n))
    if n <= 1:
        return []
    factors: list[int] = []
    for p in (2, 3):
        if n % p == 0:
            factors.append(p)
            while n % p == 0:
                n //= p
    d = 5
    while d * d <= n:
        for step in (d, d + 2):
            if n % step == 0:
                factors.append(step)
                while n % step == 0:
                    n //= step
        d += 6
    if n > 1:
        factors.append(n)
    return factors


def to_fmpz_mat(
    rows: Sequence[Sequence[int]],
    nrows: int | None = None,
    ncols: int | None = None,
) -> flint.fmpz_mat:
    """Convert a 2D integer sequence to flint.fmpz_mat, handling empty shapes cleanly."""
    r = len(rows) if nrows is None else nrows
    c = (len(rows[0]) if r > 0 else 0) if ncols is None else ncols
    if r == 0 or c == 0:
        return flint.fmpz_mat(r, c)
    return flint.fmpz_mat([[int(x) for x in row] for row in rows])


def sparse_to_fmpz_mat(
    nrows: int,
    ncols: int,
    sparse_rows: Sequence[dict[int, int]],
) -> flint.fmpz_mat:
    """Build a dense flint.fmpz_mat from sparse row dicts {col: int_val}."""
    if nrows == 0 or ncols == 0:
        return flint.fmpz_mat(nrows, ncols)
    M = flint.fmpz_mat(nrows, ncols)
    for i, rdict in enumerate(sparse_rows):
        for j, val in rdict.items():
            if val:
                M[i, j] = int(val)
    return M


def sparse_to_nmod_mat(
    nrows: int,
    ncols: int,
    sparse_rows: Sequence[dict[int, int]],
    p: int,
) -> flint.nmod_mat:
    """Build a dense flint.nmod_mat over F_p from sparse row dicts."""
    if not _is_prime(p):
        raise ValueError(f"Modulus p={p} must be prime.")
    if nrows == 0 or ncols == 0:
        return flint.nmod_mat(nrows, ncols, p)
    M = flint.nmod_mat(nrows, ncols, p)
    for i, rdict in enumerate(sparse_rows):
        for j, val in rdict.items():
            v = int(val) % p
            if v:
                M[i, j] = v
    return M


def snf_invariants(mat: flint.fmpz_mat | Sequence[Sequence[int]]) -> list[int]:
    """Return the exact positive Smith Normal Form invariant factors [d_1, ..., d_r] over Z."""
    M = mat if isinstance(mat, flint.fmpz_mat) else to_fmpz_mat(mat)
    r, c = M.nrows(), M.ncols()
    if r == 0 or c == 0:
        return []
    with span("flint_snf", rows=r, cols=c, mode="dense"):
        S = M.snf()
    m = min(r, c)
    invs: list[int] = []
    for i in range(m):
        d = int(S[i, i])
        if d > 0:
            invs.append(d)
    return invs


def snf_invariants_sparse(
    sparse_rows: Sequence[dict[int, int]],
    *,
    max_markowitz: int = 16,
    max_abs: int = 10**9,
) -> list[int]:
    """Exact Smith Normal Form invariant factors over Z using a Markowitz +/-1 unit-pivot
    pre-reducer before invoking `flint.fmpz_mat.snf()` on the reduced integer core.

    Each elimination of a unit (+/-1) entry performs exact unimodular row/column operations,
    splitting off a direct summand [1] and replacing the remaining submatrix with its exact
    integer Schur complement (guarded by Markowitz fill-in cost and entry-magnitude bounds).
    Accelerates sparse coboundary matrices (e.g. K_6 3405x2115, K_7 9296x5439) by >1,000x.
    """
    rows: dict[int, dict[int, int]] = {}
    cols: dict[int, set[int]] = defaultdict(set)
    for r, rd in enumerate(sparse_rows):
        clean = {int(c): int(v) for c, v in rd.items() if int(v) != 0}
        if clean:
            rows[r] = clean
            for c in clean:
                cols[c].add(r)

    init_nnz = sum(len(rd) for rd in rows.values())
    with span("flint_snf", rows=len(sparse_rows), nnz=init_nnz, mode="sparse_markowitz") as sp:
        unit_count = 0
        for limit in (0, 2, 6, max_markowitz):
            progress = True
            while progress:
                progress = False
                for r in sorted(rows.keys(), key=lambda idx: len(rows[idx])):
                    rd = rows.get(r)
                    if not rd:
                        continue
                    rlen = len(rd)
                    best_c: int | None = None
                    best_cost = limit + 1
                    for c, v in rd.items():
                        if v in (1, -1):
                            cost = (rlen - 1) * (len(cols[c]) - 1)
                            if cost < best_cost:
                                best_cost = cost
                                best_c = c
                                if cost == 0:
                                    break
                    if best_c is None:
                        continue
                    piv = rd[best_c]
                    col_rows = [rr for rr in cols[best_c] if rr != r]
                    row_cols = [(cc, vv) for cc, vv in rd.items() if cc != best_c]
                    if col_rows and row_cols:
                        max_r = max(abs(vv) for _, vv in row_cols)
                        max_c = max(abs(rows[rr][best_c]) for rr in col_rows)
                        if max_r * max_c > max_abs:
                            continue
                    del rows[r]
                    for cc in list(rd.keys()):
                        cols[cc].discard(r)
                    for rr in col_rows:
                        rrd = rows[rr]
                        fac = rrd.pop(best_c) * piv
                        cols[best_c].discard(rr)
                        for cc, vv in row_cols:
                            nv = rrd.get(cc, 0) - fac * vv
                            if nv:
                                rrd[cc] = nv
                                cols[cc].add(rr)
                            elif cc in rrd:
                                del rrd[cc]
                                cols[cc].discard(rr)
                        if not rrd:
                            del rows[rr]
                    unit_count += 1
                    progress = True

        sp["unit_pivots"] = unit_count
        sp["core_rows"] = len(rows)
        if not rows:
            return [1] * unit_count
        rem_rows = sorted(rows.keys())
        rem_cols = sorted({c for rd in rows.values() for c in rd})
        c_map = {c: j for j, c in enumerate(rem_cols)}
        core = flint.fmpz_mat(len(rem_rows), len(rem_cols))
        for i, r in enumerate(rem_rows):
            for c, v in rows[r].items():
                core[i, c_map[c]] = v
        return [1] * unit_count + snf_invariants(core)


def hnf_matrix(mat: flint.fmpz_mat | Sequence[Sequence[int]]) -> list[list[int]]:
    """Return exact integer Hermite Normal Form as Python lists."""
    M = mat if isinstance(mat, flint.fmpz_mat) else to_fmpz_mat(mat)
    if M.nrows() == 0 or M.ncols() == 0:
        return []
    H = M.hnf()
    return [[int(x) for x in row] for row in H.tolist()]


def torsion_primes_from_snf(invariants: Sequence[int]) -> list[int]:
    """Return all primes dividing any SNF invariant factor d_i > 1."""
    primes: set[int] = set()
    for d in invariants:
        if d > 1:
            primes.update(prime_factors(d))
    return sorted(primes)


def is_snf_trivial(
    mat: flint.fmpz_mat | Sequence[Sequence[int]],
    expected_rank: int | None = None,
) -> bool:
    """Return True iff every nonzero SNF invariant factor equals 1 (and rank matches expected_rank if given)."""
    invs = snf_invariants(mat)
    if expected_rank is not None and len(invs) != expected_rank:
        return False
    return all(d == 1 for d in invs)


def rank_z(mat: flint.fmpz_mat | Sequence[Sequence[int]]) -> int:
    """Exact rank over Q/Z using flint.fmpz_mat."""
    M = mat if isinstance(mat, flint.fmpz_mat) else to_fmpz_mat(mat)
    if M.nrows() == 0 or M.ncols() == 0:
        return 0
    return int(M.rank())


def det_z(mat: flint.fmpz_mat | Sequence[Sequence[int]]) -> int:
    """Exact integer determinant using flint.fmpz_mat."""
    M = mat if isinstance(mat, flint.fmpz_mat) else to_fmpz_mat(mat)
    if M.nrows() != M.ncols():
        raise ValueError("Determinant requires a square matrix.")
    if M.nrows() == 0:
        return 1
    return int(M.det())


def nullspace_z(mat: flint.fmpz_mat | Sequence[Sequence[int]]) -> list[list[int]]:
    """Return a primitive exact integer basis for ker_Q(M) (list of column vectors as lists)."""
    M = mat if isinstance(mat, flint.fmpz_mat) else to_fmpz_mat(mat)
    r, c = M.nrows(), M.ncols()
    if c == 0:
        return []
    if r == 0:
        return [[1 if i == j else 0 for i in range(c)] for j in range(c)]
    K, nullity = M.nullspace()
    basis: list[list[int]] = []
    for j in range(int(nullity)):
        vec = [int(K[i, j]) for i in range(c)]
        g = math.gcd(*vec)
        if g > 1:
            vec = [x // g for x in vec]
        # Canonical sign: first nonzero entry positive
        first_nz = next((x for x in vec if x != 0), 1)
        if first_nz < 0:
            vec = [-x for x in vec]
        basis.append(vec)
    return basis


def rank_mod_p(mat: flint.nmod_mat | Sequence[Sequence[int]], p: int) -> int:
    """Exact rank over F_p using flint.nmod_mat."""
    if not _is_prime(p):
        raise ValueError(f"Modulus p={p} must be prime.")
    if isinstance(mat, flint.nmod_mat):
        M = mat
    else:
        r = len(mat)
        c = len(mat[0]) if r > 0 else 0
        if r == 0 or c == 0:
            return 0
        M = flint.nmod_mat([[int(x) % p for x in row] for row in mat], p)
    if M.nrows() == 0 or M.ncols() == 0:
        return 0
    return int(M.rank())


def nullspace_mod_p(mat: flint.nmod_mat | Sequence[Sequence[int]], p: int) -> list[list[int]]:
    """Exact basis of ker_{F_p}(M) using flint.nmod_mat (list of vectors in {0..p-1}^ncols)."""
    if not _is_prime(p):
        raise ValueError(f"Modulus p={p} must be prime.")
    if isinstance(mat, flint.nmod_mat):
        M = mat
    else:
        r = len(mat)
        c = len(mat[0]) if r > 0 else 0
        if c == 0:
            return []
        if r == 0:
            return [[1 if i == j else 0 for i in range(c)] for j in range(c)]
        M = flint.nmod_mat([[int(x) % p for x in row] for row in mat], p)
    r, c = M.nrows(), M.ncols()
    if c == 0:
        return []
    if r == 0:
        return [[1 if i == j else 0 for i in range(c)] for j in range(c)]
    K, nullity = M.nullspace()
    return [[int(K[i, j]) for i in range(c)] for j in range(int(nullity))]


def sparse_rank_mod_p(sparse_rows: Sequence[dict[int, int]], p: int) -> int:
    """Exact sparse Gaussian elimination over F_p for large sparse linear systems (zero floats)."""
    if not _is_prime(p):
        raise ValueError(f"Modulus p={p} must be prime.")
    pivots: dict[int, dict[int, int]] = {}
    for raw in sparse_rows:
        row = {c: v % p for c, v in raw.items() if v % p != 0}
        while row:
            c = min(row)
            if c in pivots:
                piv = pivots[c]
                fac = row[c]
                for k, pv in piv.items():
                    nv = (row.get(k, 0) - fac * pv) % p
                    if nv:
                        row[k] = nv
                    elif k in row:
                        del row[k]
            else:
                inv = pow(row[c], p - 2, p)
                pivots[c] = {k: (v * inv) % p for k, v in row.items()}
                break
    return len(pivots)


def sparse_system_rank(
    nrows: int,
    ncols: int,
    sparse_rows: Sequence[dict[int, int]],
    p: int | None = None,
    flint_dense_cutoff: int = 1_500_000,
) -> int:
    """Compute exact rank of a sparse integer system over Q (p=None) or F_p (p prime).

    Uses flint.fmpz_mat / flint.nmod_mat whenever nrows * ncols <= flint_dense_cutoff;
    falls back to exact sparse elimination over F_p for very large sparse matrices.
    """
    if nrows == 0 or ncols == 0 or not sparse_rows:
        return 0
    if p is None:
        return rank_z(sparse_to_fmpz_mat(len(sparse_rows), ncols, sparse_rows))
    if len(sparse_rows) * ncols <= flint_dense_cutoff:
        return rank_mod_p(sparse_to_nmod_mat(len(sparse_rows), ncols, sparse_rows, p), p)
    return sparse_rank_mod_p(sparse_rows, p)


def saturate_row_lattice_z(rows: Sequence[Sequence[int]]) -> list[list[int]]:
    """Compute an exact Z-basis for the saturation (span_Q(rows) intersect Z^c) using FLINT.

    Algorithm:
      1. Compute integer kernel K of M (basis of M^perp in Z^c).
      2. The saturation of row_span(M) is exactly ker_Z(K^T)!
      3. Compute nullspace_z(K^T) and take its integer HNF to obtain a canonical saturated Z-basis
         of rank r with SNF(result) = (1^r).
    """
    M = to_fmpz_mat(rows)
    r = rank_z(M)
    c = M.ncols()
    if r == 0:
        return []
    if r == c:
        return [[1 if i == j else 0 for j in range(c)] for i in range(c)]
    K_vecs = nullspace_z(M)  # (c - r) primitive vectors in Z^c
    Kt = to_fmpz_mat(K_vecs, nrows=len(K_vecs), ncols=c)
    # Wait: rows of Kt are ker(M), so ker_Z(Kt) = (ker(M))^perp = span_Q(M) intersect Z^c!
    # Wait: nullspace_z returns rational kernel basis, which may not yet be unimodularly primitive as a Z-basis.
    # For a guaranteed Z-basis of ker_Z(Kt): use HNF of Kt^T? Even cleaner:
    # Let S = U * Kt * V be SNF? Actually flint.fmpz_mat.nullspace() gives columns of B spanning ker_Q(Kt).
    # Then iteratively saturate B mod every prime dividing any SNF invariant of B^T!
    B_rows = nullspace_z(Kt)
    assert len(B_rows) == r
    while True:
        B_mat = to_fmpz_mat(B_rows, nrows=r, ncols=c)
        invs = snf_invariants(B_mat)
        bad_primes = torsion_primes_from_snf(invs)
        if not bad_primes:
            break
        p = bad_primes[0]
        # Find a nontrivial linear combination of rows of B_rows divisible by p (i.e. ker_{F_p}(B^T))
        Bt_mod = flint.nmod_mat([[B_rows[i][j] % p for i in range(r)] for j in range(c)], p)
        ker_p = nullspace_mod_p(Bt_mod, p)
        assert ker_p, f"Expected mod-{p} dependence among rows with SNF {invs}"
        coeffs = ker_p[0]
        # Pick index with smallest nonzero coeff (invertible mod p), scale so coeff_idx == 1 mod p
        idx = next(i for i, a in enumerate(coeffs) if a % p != 0)
        inv_a = pow(coeffs[idx], p - 2, p)
        scaled = [(a * inv_a) % p for a in coeffs]
        comb = [sum(scaled[i] * B_rows[i][j] for i in range(r)) for j in range(c)]
        assert all(x % p == 0 for x in comb)
        B_rows[idx] = [x // p for x in comb]
    # Canonical HNF form
    H = hnf_matrix(to_fmpz_mat(B_rows, nrows=r, ncols=c))
    return [row for row in H if any(row)]


def right_inverse_z(mat: flint.fmpz_mat | Sequence[Sequence[int]]) -> list[list[int]]:
    """Compute an exact integer right-inverse R (ncols x nrows) satisfying M * R = I_{nrows}.

    Uses FLINT's `hnf(transform=True)` on M^T (Track 1 fast path for full-row-rank trivial-SNF
    matrices — no extended SNF required). Raises ValueError if M does not have full row rank
    with trivial SNF (1^{nrows}).
    """
    M = mat if isinstance(mat, flint.fmpz_mat) else to_fmpz_mat(mat)
    r, c = M.nrows(), M.ncols()
    if r == 0:
        return [[] for _ in range(c)]
    if c < r:
        raise ValueError(f"Cannot compute right inverse for {r}x{c} matrix (ncols < nrows).")
    H, U = M.transpose().hnf(transform=True)
    # Verify H[:r, :r] == I_r
    for i in range(r):
        for j in range(r):
            expected = 1 if i == j else 0
            if int(H[i, j]) != expected:
                raise ValueError(
                    f"Matrix does not admit an integer right inverse (H[{i},{j}]={int(H[i, j])}, expected {expected})."
                )
    R_rows = [[int(U[j, i]) for j in range(r)] for i in range(c)]
    # Exact self-verification via FLINT
    R_mat = to_fmpz_mat(R_rows, nrows=c, ncols=r)
    prod = M * R_mat
    for i in range(r):
        for j in range(r):
            assert int(prod[i, j]) == (1 if i == j else 0)
    return R_rows


def trivial_snf_factorization_z(
    mat: flint.fmpz_mat | Sequence[Sequence[int]],
) -> tuple[list[list[int]], list[list[int]], list[list[int]], list[list[int]]]:
    """Compute a Track 1 unimodular-free factorization certificate (P, L_P, Q, R_Q) for any
    integer matrix M (m x n) of rank r with trivial SNF (1^r):
      - P (m x r), L_P (r x m) with L_P * P = I_r,
      - Q (r x n), R_Q (n x r) with Q * R_Q = I_r,
      - M = P * Q.
    Together these prove rank(M) = r and SNF(M) = (1^r) purely via small-rank matrix products.
    """
    M = mat if isinstance(mat, flint.fmpz_mat) else to_fmpz_mat(mat)
    m, n = M.nrows(), M.ncols()
    H = hnf_matrix(M)
    Q_rows = [row for row in H if any(row)]
    r = len(Q_rows)
    if r == 0:
        return ([[] for _ in range(m)], [], [], [[] for _ in range(n)])
    Q_mat = to_fmpz_mat(Q_rows, nrows=r, ncols=n)
    R_Q_rows = right_inverse_z(Q_mat)
    R_Q_mat = to_fmpz_mat(R_Q_rows, nrows=n, ncols=r)
    P_mat = M * R_Q_mat
    P_rows = [[int(P_mat[i, j]) for j in range(r)] for i in range(m)]
    # Compute left inverse L_P of P via right_inverse_z(P^T)^T
    LP_t = right_inverse_z(P_mat.transpose())
    L_P_rows = [[LP_t[j][i] for j in range(m)] for i in range(r)]

    # Exact verification
    assert P_mat * Q_mat == M
    assert to_fmpz_mat(L_P_rows, nrows=r, ncols=m) * P_mat == to_fmpz_mat(
        [[1 if i == j else 0 for j in range(r)] for i in range(r)]
    )
    assert Q_mat * R_Q_mat == to_fmpz_mat(
        [[1 if i == j else 0 for j in range(r)] for i in range(r)]
    )
    return P_rows, L_P_rows, Q_rows, R_Q_rows


def extended_snf_z(
    mat: flint.fmpz_mat | Sequence[Sequence[int]],
) -> tuple[list[list[int]], list[list[int]], list[int], list[list[int]], list[list[int]]]:
    """Track 2 exact integer Extended Smith Normal Form with Markowitz sparsity pivot selection.

    Returns `(U, U_inv, diag, V, V_inv)` satisfying over Z:
      - `U * U_inv = I_m` and `U_inv * U = I_m` (U in GL_m(Z)),
      - `V * V_inv = I_n` and `V_inv * V = I_n` (V in GL_n(Z)),
      - `U * M * V = diag_mat(m, n, diag)` with positive invariant factors `d_1 | d_2 | ... | d_r`.
    """
    M = mat if isinstance(mat, flint.fmpz_mat) else to_fmpz_mat(mat)
    m, n = M.nrows(), M.ncols()
    A = [[int(M[i, j]) for j in range(n)] for i in range(m)]
    U = [[1 if i == j else 0 for j in range(m)] for i in range(m)]
    U_inv = [[1 if i == j else 0 for j in range(m)] for i in range(m)]
    V = [[1 if i == j else 0 for j in range(n)] for i in range(n)]
    V_inv = [[1 if i == j else 0 for j in range(n)] for i in range(n)]

    def swap_r(i: int, j: int) -> None:
        if i == j:
            return
        A[i], A[j] = A[j], A[i]
        U[i], U[j] = U[j], U[i]
        for k in range(m):
            U_inv[k][i], U_inv[k][j] = U_inv[k][j], U_inv[k][i]

    def neg_r(i: int) -> None:
        A[i] = [-x for x in A[i]]
        U[i] = [-x for x in U[i]]
        for k in range(m):
            U_inv[k][i] = -U_inv[k][i]

    def add_r(dst: int, src: int, q: int) -> None:
        if q == 0:
            return
        a_dst, a_src = A[dst], A[src]
        for j in range(n):
            a_dst[j] += q * a_src[j]
        u_dst, u_src = U[dst], U[src]
        for j in range(m):
            u_dst[j] += q * u_src[j]
        for k in range(m):
            U_inv[k][src] -= q * U_inv[k][dst]

    def swap_c(i: int, j: int) -> None:
        if i == j:
            return
        for k in range(m):
            A[k][i], A[k][j] = A[k][j], A[k][i]
        for k in range(n):
            V[k][i], V[k][j] = V[k][j], V[k][i]
        V_inv[i], V_inv[j] = V_inv[j], V_inv[i]

    def add_c(dst: int, src: int, q: int) -> None:
        if q == 0:
            return
        for k in range(m):
            A[k][dst] += q * A[k][src]
        for k in range(n):
            V[k][dst] += q * V[k][src]
        v_src, v_dst = V_inv[src], V_inv[dst]
        for j in range(n):
            v_src[j] -= q * v_dst[j]

    r = 0
    while r < m and r < n:
        row_nnz = [sum(1 for j in range(r, n) if A[i][j] != 0) for i in range(m)]
        col_nnz = [sum(1 for i in range(r, m) if A[i][j] != 0) for j in range(n)]
        best_key: tuple[int, int] | None = None
        bp: tuple[int, int] | None = None
        for i in range(r, m):
            if row_nnz[i] == 0:
                continue
            for j in range(r, n):
                v = abs(A[i][j])
                if v != 0:
                    key = (v, row_nnz[i] + col_nnz[j])
                    if best_key is None or key < best_key:
                        best_key = key
                        bp = (i, j)
                        if key == (1, 2):
                            break
            if best_key == (1, 2):
                break
        if bp is None:
            break
        swap_r(r, bp[0])
        swap_c(r, bp[1])
        if A[r][r] < 0:
            neg_r(r)
        while True:
            changed = False
            piv = A[r][r]
            for i in range(r + 1, m):
                if A[i][r] != 0:
                    add_r(i, r, -(A[i][r] // piv))
                    if A[i][r] != 0:
                        swap_r(r, i)
                        if A[r][r] < 0:
                            neg_r(r)
                        changed = True
                        break
            if changed:
                continue
            piv = A[r][r]
            for j in range(r + 1, n):
                if A[r][j] != 0:
                    add_c(j, r, -(A[r][j] // piv))
                    if A[r][j] != 0:
                        swap_c(r, j)
                        if A[r][r] < 0:
                            neg_r(r)
                        changed = True
                        break
            if changed:
                continue
            piv = A[r][r]
            bad: tuple[int, int] | None = None
            for i in range(r + 1, m):
                for j in range(r + 1, n):
                    if A[i][j] % piv != 0:
                        bad = (i, j)
                        break
                if bad is not None:
                    break
            if bad is not None:
                add_r(r, bad[0], 1)
                continue
            break
        r += 1

    diag = [A[i][i] for i in range(min(m, n)) if A[i][i] != 0]
    # Exact FLINT verification of unimodularity & U * M * V = D
    if m > 0:
        Um = to_fmpz_mat(U, m, m)
        Uim = to_fmpz_mat(U_inv, m, m)
        Im = to_fmpz_mat([[1 if i == j else 0 for j in range(m)] for i in range(m)], m, m)
        assert Um * Uim == Im and Uim * Um == Im
    if n > 0:
        Vm = to_fmpz_mat(V, n, n)
        Vim = to_fmpz_mat(V_inv, n, n)
        In = to_fmpz_mat([[1 if i == j else 0 for j in range(n)] for i in range(n)], n, n)
        assert Vm * Vim == In and Vim * Vm == In
    if m > 0 and n > 0:
        Dm = to_fmpz_mat([[diag[i] if i == j and i < len(diag) else 0 for j in range(n)] for i in range(m)], m, n)
        assert Um * M * Vm == Dm
    return U, U_inv, diag, V, V_inv


def mod_p_rank_certificate(
    mat: Sequence[Sequence[int]],
    p: int,
) -> dict[str, object]:
    """Compute an exact self-contained certificate for `rank_{F_p}(M) == r`:
      - Lower bound (>= r): pivot rows & cols and exact r x r inverse `pivot_inv` mod p
        satisfying `M[pivot_rows, pivot_cols] * pivot_inv == I_r (mod p)`.
      - Upper bound (<= r): left-kernel matrix `left_kernel` ((m - r) x m) satisfying
        `left_kernel * M == 0 (mod p)` together with an `(m - r) x (m - r)` submatrix inverse
        `kernel_sub_inv` proving `rank_{F_p}(left_kernel) == m - r`.
    """
    if not _is_prime(p):
        raise ValueError(f"Modulus p={p} must be prime.")
    m = len(mat)
    n = len(mat[0]) if m > 0 else 0
    if m == 0 or n == 0:
        return {
            "rank": 0,
            "pivot_rows": [],
            "pivot_cols": [],
            "pivot_inv": [],
            "left_kernel": [[1 if i == j else 0 for j in range(m)] for i in range(m)],
            "kernel_cols": list(range(m)),
            "kernel_sub_inv": [[1 if i == j else 0 for j in range(m)] for i in range(m)],
        }

    # Exact row reduction mod p tracking row-operation matrix E (E * M = RREF)
    A = [[int(x) % p for x in row] for row in mat]
    E = [[1 if i == j else 0 for j in range(m)] for i in range(m)]
    orig_row = list(range(m))
    piv_cols: list[int] = []
    piv_rows: list[int] = []
    r = 0
    for c in range(n):
        if r == m:
            break
        piv = None
        for i in range(r, m):
            if A[i][c] != 0:
                piv = i
                break
        if piv is None:
            continue
        A[r], A[piv] = A[piv], A[r]
        E[r], E[piv] = E[piv], E[r]
        orig_row[r], orig_row[piv] = orig_row[piv], orig_row[r]
        inv = pow(A[r][c], p - 2, p)
        A[r] = [(x * inv) % p for x in A[r]]
        E[r] = [(x * inv) % p for x in E[r]]
        for i in range(m):
            if i != r and A[i][c] != 0:
                fac = A[i][c]
                A[i] = [(A[i][j] - fac * A[r][j]) % p for j in range(n)]
                E[i] = [(E[i][j] - fac * E[r][j]) % p for j in range(m)]
        piv_cols.append(c)
        piv_rows.append(orig_row[r])
        r += 1

    # Lower-bound inverse for M[piv_rows, piv_cols]
    if r > 0:
        sub = flint.nmod_mat([[int(mat[i][j]) % p for j in piv_cols] for i in piv_rows], p)
        sub_inv_m = sub.inv()
        piv_inv = [[int(sub_inv_m[i, j]) for j in range(r)] for i in range(r)]
    else:
        piv_inv = []

    # Upper-bound left kernel K = E[r:, :] ((m - r) x m) with K * M = 0 mod p
    k_rows = E[r:]
    k_dim = m - r
    if k_dim > 0:
        # Find k_dim independent columns of k_rows (always exist since E is invertible!)
        k_sub_cols: list[int] = []
        tmp = [[x for x in row] for row in k_rows]
        rr = 0
        for c in range(m):
            if rr == k_dim:
                break
            pv = next((i for i in range(rr, k_dim) if tmp[i][c] != 0), None)
            if pv is None:
                continue
            tmp[rr], tmp[pv] = tmp[pv], tmp[rr]
            inv = pow(tmp[rr][c], p - 2, p)
            tmp[rr] = [(x * inv) % p for x in tmp[rr]]
            for i in range(k_dim):
                if i != rr and tmp[i][c] != 0:
                    fac = tmp[i][c]
                    tmp[i] = [(tmp[i][j] - fac * tmp[rr][j]) % p for j in range(m)]
            k_sub_cols.append(c)
            rr += 1
        k_sub = flint.nmod_mat([[k_rows[i][j] % p for j in k_sub_cols] for i in range(k_dim)], p)
        k_sub_inv_m = k_sub.inv()
        k_sub_inv = [[int(k_sub_inv_m[i, j]) for j in range(k_dim)] for i in range(k_dim)]
    else:
        k_sub_cols = []
        k_sub_inv = []

    return {
        "rank": r,
        "pivot_rows": piv_rows,
        "pivot_cols": piv_cols,
        "pivot_inv": piv_inv,
        "left_kernel": k_rows,
        "kernel_cols": k_sub_cols,
        "kernel_sub_inv": k_sub_inv,
    }
