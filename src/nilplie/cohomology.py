"""Torsion-first Chevalley-Eilenberg and Leibniz cohomology over Z (python-flint SNF) and F_p."""

from __future__ import annotations

import itertools
from collections import defaultdict

from nilplie.constructors import GraphLieModel
from nilplie.flint_linalg import (
    snf_invariants,
    sparse_system_rank,
    sparse_to_fmpz_mat,
    torsion_primes_from_snf,
)
from nilplie.structure import (
    disjunctive_vicinal_count,
    independent_triple_count,
    triangle_count,
    vicinal_preorder,
)
from nilplie.tensor import IntegralStructureTensor


def ce_h2_trivial_integral(tensor: IntegralStructureTensor) -> dict[str, object]:
    """Assemble C^1 -> C^2 -> C^3 over Z for trivial coefficients and compute exact integer SNFs.

    Returns exact Betti number dim_Q H^2_CE(g, Q), exact SNF invariant factors of d^1 and d^2,
    integral torsion invariants of H^2_CE(g, Z), and ALL torsion primes where dim_{F_p} H^2_CE jumps.
    """
    if tensor.arity != 2:
        raise ValueError("CE cohomology requires arity=2.")
    d = tensor.dim
    bt = tensor.bracket_table()

    pairs = list(itertools.combinations(range(d), 2))
    pair_idx = {pair: idx for idx, pair in enumerate(pairs)}
    triples = list(itertools.combinations(range(d), 3))

    # d^1: C^1 (d) -> C^2 (C(d,2)): (d^1 f)(e_i, e_j) = -f([e_i, e_j])
    d1_rows: list[dict[int, int]] = []
    for i, j in pairs:
        rdict = {out: -c for out, c in bt.get((i, j), {}).items() if c != 0}
        d1_rows.append(rdict)

    # d^2: C^2 (C(d,2)) -> C^3 (C(d,3)): (d^2 w)(i,j,k) = -w([i,j],k) - w([j,k],i) - w([k,i],j)
    def add_pair(row: dict[int, int], a: int, b: int, coeff: int) -> None:
        if a == b or coeff == 0:
            return
        if a < b:
            col = pair_idx[(a, b)]
            row[col] = row.get(col, 0) + coeff
        else:
            col = pair_idx[(b, a)]
            row[col] = row.get(col, 0) - coeff

    d2_rows: list[dict[int, int]] = []
    for i, j, k in triples:
        row: dict[int, int] = {}
        for a, b, c in ((i, j, k), (j, k, i), (k, i, j)):
            for mid, val in bt.get((a, b), {}).items():
                add_pair(row, mid, c, -val)
        nz = {col: val for col, val in row.items() if val != 0}
        if nz:
            d2_rows.append(nz)

    M1 = sparse_to_fmpz_mat(len(d1_rows), d, d1_rows)
    M2 = sparse_to_fmpz_mat(len(d2_rows), len(pairs), d2_rows)
    snf1 = snf_invariants(M1)
    snf2 = snf_invariants(M2)
    rank_d1 = len(snf1)
    rank_d2 = len(snf2)
    dim_q = len(pairs) - rank_d2 - rank_d1
    t_primes = sorted(set(torsion_primes_from_snf(snf1)) | set(torsion_primes_from_snf(snf2)))
    return {
        "dim_Q": dim_q,
        "rank_d1": rank_d1,
        "rank_d2": rank_d2,
        "snf_d1": snf1,
        "snf_d2": snf2,
        "integral_torsion": [x for x in snf1 if x > 1],
        "torsion_primes": t_primes,
    }


def ce_h2_trivial_dim(tensor: IntegralStructureTensor, p: int | None = None) -> int:
    """Exact dim_k H^2_CE(g, k) over Q (p=None) or F_p."""
    if p is None:
        return int(ce_h2_trivial_integral(tensor)["dim_Q"])
    if tensor.arity != 2:
        raise ValueError("CE cohomology requires arity=2.")
    d = tensor.dim
    bt = tensor.bracket_table()
    pairs = list(itertools.combinations(range(d), 2))
    pair_idx = {pair: idx for idx, pair in enumerate(pairs)}
    d1_rows = [{out: -c for out, c in bt.get((i, j), {}).items() if c != 0} for i, j in pairs]
    d1_rows = [r for r in d1_rows if r]
    d2_rows: list[dict[int, int]] = []
    for i, j, k in itertools.combinations(range(d), 3):
        row: dict[int, int] = {}
        for a, b, c in ((i, j, k), (j, k, i), (k, i, j)):
            for mid, val in bt.get((a, b), {}).items():
                if mid != c:
                    if mid < c:
                        col = pair_idx[(mid, c)]
                        row[col] = row.get(col, 0) - val
                    else:
                        col = pair_idx[(c, mid)]
                        row[col] = row.get(col, 0) + val
        nz = {col: val for col, val in row.items() if val != 0}
        if nz:
            d2_rows.append(nz)
    r1 = sparse_system_rank(len(d1_rows), d, d1_rows, p=p)
    r2 = sparse_system_rank(len(d2_rows), len(pairs), d2_rows, p=p)
    return len(pairs) - r2 - r1


def invariant_symmetric_forms_dim(tensor: IntegralStructureTensor, p: int | None = None) -> int:
    """Exact dim_k (S^2 g^*)^g: symmetric bilinear B with B([x, y], z) + B(y, [x, z]) = 0."""
    if tensor.arity != 2:
        raise ValueError("Invariant symmetric forms require arity=2.")
    d = tensor.dim
    bt = tensor.bracket_table()
    sym_pairs = [(i, j) for i in range(d) for j in range(i, d)]
    sp_idx = {pair: idx for idx, pair in enumerate(sym_pairs)}
    nvars = len(sym_pairs)

    def sym_col(a: int, b: int) -> int:
        return sp_idx[(a, b)] if a <= b else sp_idx[(b, a)]

    rows: list[dict[int, int]] = []
    for x in range(d):
        for y in range(d):
            for z in range(y, d):
                row: dict[int, int] = {}
                for mid, c in bt.get((x, y), {}).items():
                    col = sym_col(mid, z)
                    row[col] = row.get(col, 0) + c
                for mid, c in bt.get((x, z), {}).items():
                    col = sym_col(y, mid)
                    row[col] = row.get(col, 0) + c
                nz = {col: val for col, val in row.items() if val != 0}
                if nz:
                    rows.append(nz)
    return nvars - sparse_system_rank(len(rows), nvars, rows, p=p)


def leibniz_hl2_trivial_dim(tensor: IntegralStructureTensor, p: int | None = None) -> int:
    """Exact dim_k HL^2(g, k) directly from Leibniz 2-cocycles and 2-coboundaries:
    ZL^2: psi([x, y], z) - psi([x, z], y) - psi(x, [y, z]) = 0; BL^2: -f([x, y]).
    """
    if tensor.arity != 2:
        raise ValueError("Leibniz HL^2 requires arity=2.")
    d = tensor.dim
    bt = tensor.bracket_table()
    nvars = d * d

    d1_rows: list[dict[int, int]] = []
    for i in range(d):
        for j in range(d):
            rdict = {out: -c for out, c in bt.get((i, j), {}).items() if c != 0}
            if rdict:
                d1_rows.append(rdict)

    d2_rows: list[dict[int, int]] = []
    for x in range(d):
        for y in range(d):
            for z in range(d):
                row: dict[int, int] = {}
                for mid, c in bt.get((x, y), {}).items():
                    col = mid * d + z
                    row[col] = row.get(col, 0) + c
                for mid, c in bt.get((x, z), {}).items():
                    col = mid * d + y
                    row[col] = row.get(col, 0) - c
                for mid, c in bt.get((y, z), {}).items():
                    col = x * d + mid
                    row[col] = row.get(col, 0) - c
                nz = {col: val for col, val in row.items() if val != 0}
                if nz:
                    d2_rows.append(nz)

    r1 = sparse_system_rank(len(d1_rows), d, d1_rows, p=p)
    r2 = sparse_system_rank(len(d2_rows), nvars, d2_rows, p=p)
    return nvars - r2 - r1


def ce_h2_adjoint_weight_neg2_matrix(
    model: GraphLieModel,
) -> tuple[list[dict[int, int]], int]:
    """Assemble the exact sparse integer coboundary matrix d^2_{-2} for H^2_CE(n_G, n_G)_{-2}.

    Returns `(d2_rows, c2_dim)` where `c2_dim = n^2 m + C(m, 2) m` and `C^1_{-2} = 0`.
    """
    n, m = model.n, model.m
    e_map = {e: idx for idx, e in enumerate(model.edges)}

    def br_vv(a: int, b: int) -> tuple[int, int] | None:
        if a == b:
            return None
        e = (min(a, b), max(a, b))
        if e not in e_map:
            return None
        return (e_map[e], 1 if a < b else -1)

    e_pairs = list(itertools.combinations(range(m), 2))
    ep_idx = {pair: idx for idx, pair in enumerate(e_pairs)}
    n_phi1 = n * m * n
    c2_dim = n_phi1 + len(e_pairs) * m

    def var_phi1(u: int, e: int, w: int) -> int:
        return (u * m + e) * n + w

    def var_phi2(e1: int, e2: int, e3: int) -> tuple[int, int] | None:
        if e1 == e2:
            return None
        if e1 < e2:
            return (n_phi1 + ep_idx[(e1, e2)] * m + e3, 1)
        return (n_phi1 + ep_idx[(e2, e1)] * m + e3, -1)

    d2_rows: list[dict[int, int]] = []
    # (a) (v_a, v_b, v_c) -> V_k: sum_cyc phi1(v_c, [v_a, v_b]) = 0
    for a, b, c in itertools.combinations(range(n), 3):
        active = [(v_i, br) for v_i, br in ((c, br_vv(a, b)), (a, br_vv(b, c)), (b, br_vv(c, a))) if br is not None]
        if not active:
            continue
        for w in range(n):
            row: dict[int, int] = defaultdict(int)
            for v_i, (e_id, sgn) in active:
                row[var_phi1(v_i, e_id, w)] += sgn
            nz = {k: v for k, v in row.items() if v != 0}
            if nz:
                d2_rows.append(nz)
    # (b) (v_a, v_b, e) -> E_k: [v_a, phi1(v_b, e)] - [v_b, phi1(v_a, e)] - phi2([v_a, v_b], e) = 0
    for a, b in itertools.combinations(range(n), 2):
        bab = br_vv(a, b)
        for e in range(m):
            by_out: dict[int, dict[int, int]] = defaultdict(lambda: defaultdict(int))
            for w in range(n):
                baw = br_vv(a, w)
                if baw is not None:
                    by_out[baw[0]][var_phi1(b, e, w)] += baw[1]
                bbw = br_vv(b, w)
                if bbw is not None:
                    by_out[bbw[0]][var_phi1(a, e, w)] -= bbw[1]
            if bab is not None:
                e_ab, sgn_ab = bab
                for e_out in range(m):
                    v2 = var_phi2(e_ab, e, e_out)
                    if v2 is not None:
                        by_out[e_out][v2[0]] -= sgn_ab * v2[1]
            for rdict in by_out.values():
                nz = {k: v for k, v in rdict.items() if v != 0}
                if nz:
                    d2_rows.append(nz)
    return d2_rows, c2_dim


def ce_h2_adjoint_graded(
    model: GraphLieModel,
    weight: int,
    p: int | None = None,
    with_snf: bool = False,
) -> dict[str, object]:
    """Compute exact weight-graded adjoint cohomology H^2_CE(n_G, n_G)_w for w in {0, -1, -2, -3}.

    When `with_snf=True`, computes integer SNFs of d^1_w and d^2_w via python-flint,
    returning exact torsion primes across all primes simultaneously.
    """
    if weight not in (0, -1, -2, -3):
        raise ValueError(f"Weight must be in {{0, -1, -2, -3}}, got {weight}.")
    n, m = model.n, model.m
    e_map = {e: idx for idx, e in enumerate(model.edges)}

    def br_vv(a: int, b: int) -> tuple[int, int] | None:
        if a == b:
            return None
        e = (min(a, b), max(a, b))
        if e not in e_map:
            return None
        return (e_map[e], 1 if a < b else -1)

    if weight == 0:
        # C^1_0: D_V (n^2) + D_E (m^2); C^2_0: Lambda^2 V -> E (C(n,2) * m); d^2_0 = 0
        pairs = list(itertools.combinations(range(n), 2))
        c2_dim = len(pairs) * m
        c1_dim = n * n + m * m
        d1_rows: list[dict[int, int]] = []
        for i, j in pairs:
            by_out: dict[int, dict[int, int]] = defaultdict(lambda: defaultdict(int))
            for w in range(n):
                b1 = br_vv(w, j)
                if b1 is not None:
                    by_out[b1[0]][w * n + i] += b1[1]
                b2 = br_vv(i, w)
                if b2 is not None:
                    by_out[b2[0]][w * n + j] += b2[1]
            bij = br_vv(i, j)
            if bij is not None:
                e_ij, sgn = bij
                for out_e in range(m):
                    by_out[out_e][n * n + out_e * m + e_ij] -= sgn
            for out_e in range(m):
                nz = {k: v for k, v in by_out[out_e].items() if v != 0}
                if nz:
                    d1_rows.append(nz)
        if with_snf:
            snf1 = snf_invariants(sparse_to_fmpz_mat(len(d1_rows), c1_dim, d1_rows))
            return {
                "weight": 0,
                "dim": c2_dim - len(snf1),
                "snf_d1": snf1,
                "snf_d2": [],
                "torsion_primes": torsion_primes_from_snf(snf1),
            }
        r1 = sparse_system_rank(len(d1_rows), c1_dim, d1_rows, p=p)
        return {"weight": 0, "dim": c2_dim - r1}

    if weight == -1:
        # C^1_{-1}: D: E -> V (n * m)
        # C^2_{-1}: alpha: Lambda^2 V -> V (C(n,2)*n) + beta: V x E -> E (n*m*m)
        pairs = list(itertools.combinations(range(n), 2))
        pair_idx = {pair: idx for idx, pair in enumerate(pairs)}
        n_alpha = len(pairs) * n
        c2_dim = n_alpha + n * m * m
        c1_dim = n * m

        def var_alpha(a: int, b: int, w: int) -> tuple[int, int] | None:
            if a == b:
                return None
            if a < b:
                return (pair_idx[(a, b)] * n + w, 1)
            return (pair_idx[(b, a)] * n + w, -1)

        def var_beta(v: int, e_in: int, e_out: int) -> int:
            return n_alpha + (v * m + e_in) * m + e_out

        # d^1_{-1}: C^1_{-1} -> C^2_{-1}
        #   on (v_a, v_b)_w: -D([v_a, v_b])_w
        #   on (v_a, e)_{e_out}: [v_a, D(e)]_{e_out}
        d1_rows = []
        for a, b in pairs:
            bab = br_vv(a, b)
            if bab is not None:
                e_ab, sgn = bab
                for w in range(n):
                    d1_rows.append({w * m + e_ab: -sgn})
        for a in range(n):
            for e_in in range(m):
                by_out = defaultdict(lambda: defaultdict(int))
                for w in range(n):
                    baw = br_vv(a, w)
                    if baw is not None:
                        e_out, sgn = baw
                        by_out[e_out][w * m + e_in] += sgn
                for rdict in by_out.values():
                    nz = {k: v for k, v in rdict.items() if v != 0}
                    if nz:
                        d1_rows.append(nz)

        # d^2_{-1}: (v_a, v_b, v_c) -> E_k
        #   sum_cyc ([v_a, alpha(v_b, v_c)] + beta(v_c, [v_a, v_b])) = 0
        #   (using phi([x,y], z) = -phi(z, [x,y]), so -phi([a,b], c) = +beta(c, [a,b]))
        d2_rows: list[dict[int, int]] = []
        for a, b, c in itertools.combinations(range(n), 3):
            by_out = defaultdict(lambda: defaultdict(int))
            for x, y, z in ((a, b, c), (b, c, a), (c, a, b)):
                # + [v_x, alpha(v_y, v_z)]
                for w in range(n):
                    bxw = br_vv(x, w)
                    if bxw is not None:
                        e_out, sgn_b = bxw
                        va = var_alpha(y, z, w)
                        if va is not None:
                            by_out[e_out][va[0]] += sgn_b * va[1]
                # + beta(v_z, [v_x, v_y])
                bxy = br_vv(x, y)
                if bxy is not None:
                    e_xy, sgn_xy = bxy
                    for e_out in range(m):
                        by_out[e_out][var_beta(z, e_xy, e_out)] += sgn_xy
            for rdict in by_out.values():
                nz = {k: v for k, v in rdict.items() if v != 0}
                if nz:
                    d2_rows.append(nz)

        if with_snf:
            snf1 = snf_invariants(sparse_to_fmpz_mat(len(d1_rows), c1_dim, d1_rows))
            snf2 = snf_invariants(sparse_to_fmpz_mat(len(d2_rows), c2_dim, d2_rows))
            tp = sorted(set(torsion_primes_from_snf(snf1)) | set(torsion_primes_from_snf(snf2)))
            return {
                "weight": -1,
                "dim": c2_dim - len(snf2) - len(snf1),
                "snf_d1": snf1,
                "snf_d2": snf2,
                "torsion_primes": tp,
            }
        r1 = sparse_system_rank(len(d1_rows), c1_dim, d1_rows, p=p)
        r2 = sparse_system_rank(len(d2_rows), c2_dim, d2_rows, p=p)
        return {"weight": -1, "dim": c2_dim - r2 - r1}

    if weight == -2:
        d2_rows, c2_dim = ce_h2_adjoint_weight_neg2_matrix(model)
        if with_snf:
            snf2 = snf_invariants(sparse_to_fmpz_mat(len(d2_rows), c2_dim, d2_rows))
            return {
                "weight": -2,
                "dim": c2_dim - len(snf2),
                "snf_d1": [],
                "snf_d2": snf2,
                "torsion_primes": torsion_primes_from_snf(snf2),
            }
        r2 = sparse_system_rank(len(d2_rows), c2_dim, d2_rows, p=p)
        return {"weight": -2, "dim": c2_dim - r2}

    # weight == -3: C^1_{-3} = 0; C^2_{-3}: Lambda^2 E -> V (C(m,2)*n)
    e_pairs = list(itertools.combinations(range(m), 2))
    ep_idx = {pair: idx for idx, pair in enumerate(e_pairs)}
    c2_dim = len(e_pairs) * n
    d2_rows = []
    # (v_a, v_b, e) -> V_k: -phi([v_a, v_b], e) = 0
    for a, b in itertools.combinations(range(n), 2):
        bab = br_vv(a, b)
        if bab is None:
            continue
        e_ab, sgn_ab = bab
        for e in range(m):
            if e == e_ab:
                continue
            key = (e_ab, e) if e_ab < e else (e, e_ab)
            s = sgn_ab if e_ab < e else -sgn_ab
            for w in range(n):
                d2_rows.append({ep_idx[key] * n + w: -s})
    if with_snf:
        snf2 = snf_invariants(sparse_to_fmpz_mat(len(d2_rows), c2_dim, d2_rows))
        return {
            "weight": -3,
            "dim": c2_dim - len(snf2),
            "snf_d1": [],
            "snf_d2": snf2,
            "torsion_primes": torsion_primes_from_snf(snf2),
        }
    r2 = sparse_system_rank(len(d2_rows), c2_dim, d2_rows, p=p)
    return {"weight": -3, "dim": c2_dim - r2}


def paper2_3_closed_forms(model: GraphLieModel) -> dict[str, int]:
    """Exact Paper 2 & Paper 3 closed-form cohomology formulas for n_G."""
    n, m = model.n, model.m
    mbar = n * (n - 1) // 2 - m
    pre_sz = len(vicinal_preorder(model))
    t_g = triangle_count(model)
    i3_g = independent_triple_count(model)
    disj_sz = disjunctive_vicinal_count(model)
    adj = model.adjacency_sets()
    deg_c2 = sum(len(adj[v]) * (len(adj[v]) - 1) // 2 for v in range(n))
    return {
        "inv_sym_forms": n * (n + 1) // 2 + t_g,
        "HL2_trivial_char_ne_2": n * n + m + deg_c2,
        "H2_CE_w0": m * mbar - n * n + pre_sz,
        "H2_CE_w_neg1": m * (n * m - n * (n - 1) * (n - 2) // 6 + i3_g) + disj_sz,
        "H2_CE_w_neg3": 0,
    }
