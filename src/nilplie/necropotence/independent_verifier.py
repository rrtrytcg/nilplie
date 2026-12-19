"""Necropotence v0.1.5 SECOND INDEPENDENT Witness Verifier (Article III.2).

CRITICAL INDEPENDENCE GUARANTEE:
- Imports ZERO modules from `nilplie`, `flint`, or `networkx`.
- Uses ONLY the Python standard library (pure integer bitmasks + standalone exact modular RREF).
- Decodes graph6, checks all 8 pinned v0.1.5 graph predicates (including n=0,1,2 conventions),
  and directly evaluates Dani-Mainkar defining identities over F_p from scratch.
"""

from __future__ import annotations

import argparse
import itertools
import json
import math
import re
import sys
from collections import defaultdict, deque

VERIFIER_NAME = "pure_py_exact_verifier"
VERIFIER_LIB = "stdlib_exact_python"


# ---------------------------------------------------------------------------
# Standalone graph6 decoder & bitmask predicate evaluator (zero NetworkX)
# ---------------------------------------------------------------------------
def decode_graph6_adj(g6: str) -> tuple[int, list[int]]:
    raw = g6.strip().encode("ascii")
    if not raw:
        raise ValueError("Empty graph6 string.")
    if raw[0] == 126:
        n = ((raw[1] - 63) << 12) | ((raw[2] - 63) << 6) | (raw[3] - 63)
        pos = 4
    else:
        n = raw[0] - 63
        pos = 1
    bits: list[int] = []
    for byte in raw[pos:]:
        val = byte - 63
        for shift in range(5, -1, -1):
            bits.append((val >> shift) & 1)
    adj = [0] * n
    b_idx = 0
    for j in range(1, n):
        for i in range(j):
            if b_idx < len(bits) and bits[b_idx]:
                adj[i] |= 1 << j
                adj[j] |= 1 << i
            b_idx += 1
    return n, adj


def eval_predicates_standalone(g6: str) -> set[str]:
    n, adj = decode_graph6_adj(g6)
    preds: set[str] = set()

    # connected (K_0 False, K_1 True)
    connected = False
    if n >= 1:
        vis = 1
        q = deque([0])
        while q:
            u = q.popleft()
            m = adj[u] & ~vis
            while m:
                lb = m & -m
                v = lb.bit_length() - 1
                vis |= lb
                q.append(v)
                m ^= lb
        connected = vis == (1 << n) - 1
    if connected:
        preds.add("connected")

    # twins
    closed = [adj[u] | (1 << u) for u in range(n)]
    no_true_twins = len(set(closed)) == n
    no_false_twins = len(set(adj)) == n
    if no_true_twins:
        preds.add("no_true_twins")
    if no_false_twins:
        preds.add("no_false_twins")
    if no_true_twins and no_false_twins:
        preds.add("no_twins")

    # no_isolated (K_0 True, K_1 False)
    if all(adj[u] != 0 for u in range(n)):
        preds.add("no_isolated")

    # triangle_free
    tri_free = True
    for u in range(n):
        nu = adj[u]
        m = nu
        while m:
            lb = m & -m
            v = lb.bit_length() - 1
            if v > u and (nu & adj[v]):
                tri_free = False
                break
            m ^= lb
        if not tri_free:
            break
    if tri_free:
        preds.add("triangle_free")

    # bipartite
    color = [-1] * n
    bip = True
    for start in range(n):
        if color[start] != -1:
            continue
        color[start] = 0
        q = deque([start])
        while q and bip:
            u = q.popleft()
            m = adj[u]
            while m:
                lb = m & -m
                v = lb.bit_length() - 1
                if color[v] == -1:
                    color[v] = 1 - color[u]
                    q.append(v)
                elif color[v] == color[u]:
                    bip = False
                    break
                m ^= lb
    if bip:
        preds.add("bipartite")

    # tree
    edge_cnt = sum(x.bit_count() for x in adj) // 2
    if connected and edge_cnt == n - 1:
        preds.add("tree")

    return preds


# ---------------------------------------------------------------------------
# Standalone exact modular Gaussian elimination over F_p (zero FLINT)
# ---------------------------------------------------------------------------
def exact_rank_mod_p(rows: list[dict[int, int]], p: int) -> int:
    pivots: dict[int, dict[int, int]] = {}
    for raw in rows:
        r = {c: v % p for c, v in raw.items() if v % p != 0}
        while r:
            c = min(r)
            if c in pivots:
                piv = pivots[c]
                fac = r[c]
                for k, pv in piv.items():
                    nv = (r.get(k, 0) - fac * pv) % p
                    if nv:
                        r[k] = nv
                    elif k in r:
                        del r[k]
            else:
                inv = pow(r[c], p - 2, p)
                pivots[c] = {k: (v * inv) % p for k, v in r.items()}
                break
    return len(pivots)


def parse_prime(field_name: str) -> int:
    if not re.fullmatch(r"F[0-9]+", field_name):
        raise ValueError(f"Bad field {field_name}")
    p = int(field_name[1:])
    if p < 2 or any(p % d == 0 for d in range(2, math.isqrt(p) + 1)):
        raise ValueError(f"Not a prime field: {field_name}")
    return p


def build_edges_from_adj(n: int, adj: list[int]) -> list[tuple[int, int]]:
    edges: list[tuple[int, int]] = []
    for u in range(n):
        for v in range(u + 1, n):
            if (adj[u] >> v) & 1:
                edges.append((u, v))
    return edges


def independent_oracle_holds(oracle: str, g6: str, field_name: str) -> bool:
    """Re-evaluate the theorem directly from raw definitions over F_p (zero shared code with nilplie)."""
    p = parse_prime(field_name)
    n, adj = decode_graph6_adj(g6)
    edges = build_edges_from_adj(n, adj)
    m = len(edges)
    d = n + m
    e_idx = {e: n + i for i, e in enumerate(edges)}

    def br(a: int, b: int) -> tuple[int, int] | None:
        if a < n and b < n and a != b:
            key = (a, b) if a < b else (b, a)
            if key in e_idx:
                return (e_idx[key], 1 if a < b else -1)
        return None

    if oracle == "qcent_eq_comm":
        # QCent: [phi(b_i), b_j] - [b_i, phi(b_j)] = 0
        q_rows: list[dict[int, int]] = []
        for i in range(d):
            for j in range(i, d):
                eqs: dict[int, dict[int, int]] = defaultdict(lambda: defaultdict(int))
                for r in range(d):
                    b1 = br(r, j)
                    if b1 is not None:
                        eqs[b1[0]][r * d + i] += b1[1]
                    b2 = br(i, r)
                    if b2 is not None:
                        eqs[b2[0]][r * d + j] -= b2[1]
                for rd in eqs.values():
                    nz = {k: v % p for k, v in rd.items() if v % p != 0}
                    if nz:
                        q_rows.append(nz)
        # Comm adds [phi(b_i), b_i] = 0
        c_rows = list(q_rows)
        for i in range(d):
            eqs = defaultdict(lambda: defaultdict(int))
            for r in range(d):
                b1 = br(r, i)
                if b1 is not None:
                    eqs[b1[0]][r * d + i] += b1[1]
            for rd in eqs.values():
                nz = {k: v % p for k, v in rd.items() if v % p != 0}
                if nz:
                    c_rows.append(nz)
        dim_q = d * d - exact_rank_mod_p(q_rows, p)
        dim_c = d * d - exact_rank_mod_p(c_rows, p)
        return dim_q == dim_c

    if oracle in ("cent_connected_criterion", "cent_no_isolated_nonempty"):
        rows: list[dict[int, int]] = []
        for i in range(d):
            for j in range(d):
                eqs = defaultdict(lambda: defaultdict(int))
                bij = br(i, j)
                if bij is not None:
                    mid, c = bij
                    for out in range(d):
                        eqs[out][out * d + mid] += c
                for r in range(d):
                    b1 = br(r, j)
                    if b1 is not None:
                        eqs[b1[0]][r * d + i] -= b1[1]
                for rd in eqs.values():
                    nz = {k: v % p for k, v in rd.items() if v % p != 0}
                    if nz:
                        rows.append(nz)
        dim_cent = d * d - exact_rank_mod_p(rows, p)
        if oracle == "cent_connected_criterion":
            is_conn = "connected" in eval_predicates_standalone(g6)
            return is_conn == (dim_cent == 1 + n * m)
        # Count connected components directly from bitmasks
        seen = 0
        comps = 0
        for start in range(n):
            if (seen >> start) & 1:
                continue
            comps += 1
            seen |= 1 << start
            q = deque([start])
            while q:
                u = q.popleft()
                nb = adj[u] & ~seen
                while nb:
                    lsb = nb & -nb
                    v = lsb.bit_length() - 1
                    seen |= lsb
                    q.append(v)
                    nb ^= lsb
        return dim_cent >= 1 and dim_cent == comps + n * m

    if oracle == "h2_ce_wneg2_kn_generic":
        if m != n * (n - 1) // 2 or n < 2:
            return True
        e_pairs = list(itertools.combinations(range(m), 2))
        ep = {pair: idx for idx, pair in enumerate(e_pairs)}
        n_phi1 = n * m * n
        nvars = n_phi1 + len(e_pairs) * m

        def br_e(a: int, b: int) -> tuple[int, int] | None:
            res = br(a, b)
            return None if res is None else (res[0] - n, res[1])

        rows = []
        for a, b, c in itertools.combinations(range(n), 3):
            act = [(v, br_e(x, y)) for v, x, y in ((c, a, b), (a, b, c), (b, c, a))]
            for w in range(n):
                rd: dict[int, int] = defaultdict(int)
                for v, bxy in act:
                    if bxy is not None:
                        rd[(v * m + bxy[0]) * n + w] += bxy[1]
                nz = {k: val % p for k, val in rd.items() if val % p != 0}
                if nz:
                    rows.append(nz)
        for a, b in itertools.combinations(range(n), 2):
            bab = br_e(a, b)
            for e in range(m):
                by_o: dict[int, dict[int, int]] = defaultdict(lambda: defaultdict(int))
                for w in range(n):
                    baw = br_e(a, w)
                    if baw is not None:
                        by_o[baw[0]][(b * m + e) * n + w] += baw[1]
                    bbw = br_e(b, w)
                    if bbw is not None:
                        by_o[bbw[0]][(a * m + e) * n + w] -= bbw[1]
                if bab is not None and bab[0] != e:
                    e1, e2 = (bab[0], e) if bab[0] < e else (e, bab[0])
                    sgn = bab[1] if bab[0] < e else -bab[1]
                    for eo in range(m):
                        by_o[eo][n_phi1 + ep[(e1, e2)] * m + eo] -= sgn
                for rd in by_o.values():
                    nz = {k: val % p for k, val in rd.items() if val % p != 0}
                    if nz:
                        rows.append(nz)
        dim_h2 = nvars - exact_rank_mod_p(rows, p)
        return dim_h2 == n * (n + 1) // 2

    if oracle == "skew_bider_rigidity":
        # Check vicinal antichain directly from bitmasks
        antichain = True
        for w in range(n):
            for u in range(n):
                if w != u and (adj[w] & ~(adj[u] | (1 << u))) == 0:
                    antichain = False
                    break
            if not antichain:
                break
        # Direct skew-symmetric biderivation equations
        nvars = d * d * d
        def vi(o: int, a: int, b: int) -> int:
            return (o * d + a) * d + b
        rows = []
        for k in range(d):
            for i in range(d):
                for j in range(i + 1, d):
                    for mode in (0, 1):
                        eqs = defaultdict(lambda: defaultdict(int))
                        bij = br(i, j)
                        if bij is not None:
                            mid, c = bij
                            for o in range(d):
                                col = vi(o, mid, k) if mode == 0 else vi(o, k, mid)
                                eqs[o][col] += c
                        for r in range(d):
                            b1 = br(r, j)
                            if b1 is not None:
                                col = vi(r, i, k) if mode == 0 else vi(r, k, i)
                                eqs[b1[0]][col] -= b1[1]
                            b2 = br(i, r)
                            if b2 is not None:
                                col = vi(r, j, k) if mode == 0 else vi(r, k, j)
                                eqs[b2[0]][col] -= b2[1]
                        for rd in eqs.values():
                            nz = {col: val % p for col, val in rd.items() if val % p != 0}
                            if nz:
                                rows.append(nz)
        for o in range(d):
            for a in range(d):
                if 2 % p != 0:
                    rows.append({vi(o, a, a): 2 % p})
                for b in range(a + 1, d):
                    rows.append({vi(o, a, b): 1, vi(o, b, a): 1})
        dim_skew = nvars - exact_rank_mod_p(rows, p)
        return antichain == (dim_skew == (n * (n - 1) // 2) * m)

    raise ValueError(f"Independent verifier does not implement oracle: {oracle}")


def exact_nullspace_mod_p(rows: list[list[int]], ncols: int, p: int) -> list[list[int]]:
    """Standalone pure-Python F_p RREF nullspace basis (zero FLINT, zero nilplie)."""
    mat = [[v % p for v in r] for r in rows]
    nrows = len(mat)
    piv_cols: list[int] = []
    r = 0
    for c in range(ncols):
        piv = -1
        for i in range(r, nrows):
            if mat[i][c] % p != 0:
                piv = i
                break
        if piv == -1:
            continue
        mat[r], mat[piv] = mat[piv], mat[r]
        inv = pow(mat[r][c], p - 2, p)
        mat[r] = [(x * inv) % p for x in mat[r]]
        for i in range(nrows):
            if i != r and mat[i][c] != 0:
                fac = mat[i][c]
                mat[i] = [(mat[i][j] - fac * mat[r][j]) % p for j in range(ncols)]
        piv_cols.append(c)
        r += 1
    piv_set = set(piv_cols)
    basis: list[list[int]] = []
    for free_c in range(ncols):
        if free_c in piv_set:
            continue
        vec = [0] * ncols
        vec[free_c] = 1
        for row_i, pc in enumerate(piv_cols):
            vec[pc] = (-mat[row_i][free_c]) % p
        basis.append(vec)
    return basis


def verify_family_witness_standalone(witness: dict) -> dict:
    """Independently verify a Track 2.2 parametric family refutation witness using ONLY Python stdlib.

    Re-checks the variety defining identity (Filippov k-Lie, right Leibniz, omega-Lie, or Z_2-graded
    Lie superalgebra) AND the claimed linear-algebraic refutation directly from raw structure constants.
    """
    claim = str(witness["claim"])
    variety = str(witness["variety"])
    n = int(witness["n"])
    k = int(witness["k"])
    p = int(witness["prime"])
    raw_entries: list[list[int]] = witness["entries"]

    entries: dict[tuple[int, ...], int] = {}
    for row in raw_entries:
        key = tuple(int(x) for x in row[:-1])
        val = int(row[-1]) % p
        if val != 0:
            entries[key] = (entries.get(key, 0) + val) % p
            if entries[key] == 0:
                del entries[key]

    def _br2(a: int, b: int) -> dict[int, int]:
        out: dict[int, int] = {}
        for c in range(n):
            v = entries.get((a, b, c), 0)
            if v:
                out[c] = v
        return out

    # 1. Independently verify the variety defining axiom over F_p
    axiom_ok = True
    if variety == "k_lie":
        # Check alternating + Filippov identity over F_p
        for tup, v in entries.items():
            if len(set(tup[:-1])) < k and v % p != 0:
                axiom_ok = False
                break
        if axiom_ok:
            for xs in itertools.combinations(range(n), k):
                mu_x = {c: entries.get(xs + (c,), 0) for c in range(n) if entries.get(xs + (c,), 0)}
                for ys in itertools.combinations(range(n), k - 1):
                    lhs: dict[int, int] = defaultdict(int)
                    for c, val in mu_x.items():
                        for o in range(n):
                            v2 = entries.get((c,) + ys + (o,), 0)
                            if v2:
                                lhs[o] = (lhs[o] + val * v2) % p
                    rhs: dict[int, int] = defaultdict(int)
                    for r_pos in range(k):
                        for c in range(n):
                            v1 = entries.get((xs[r_pos],) + ys + (c,), 0)
                            if not v1:
                                continue
                            nxs = xs[:r_pos] + (c,) + xs[r_pos + 1 :]
                            for o in range(n):
                                v2 = entries.get(nxs + (o,), 0)
                                if v2:
                                    rhs[o] = (rhs[o] + v1 * v2) % p
                    for o in range(n):
                        if (lhs.get(o, 0) - rhs.get(o, 0)) % p != 0:
                            axiom_ok = False
                            break
                    if not axiom_ok:
                        break
                if not axiom_ok:
                    break
    elif variety == "right_leibniz":
        for x in range(n):
            for y in range(n):
                bxy = _br2(x, y)
                for z in range(n):
                    lhs = defaultdict(int)
                    for m_i, v1 in bxy.items():
                        for o, v2 in _br2(m_i, z).items():
                            lhs[o] = (lhs[o] + v1 * v2) % p
                    rhs = defaultdict(int)
                    for m_i, v1 in _br2(x, z).items():
                        for o, v2 in _br2(m_i, y).items():
                            rhs[o] = (rhs[o] + v1 * v2) % p
                    for m_i, v1 in _br2(y, z).items():
                        for o, v2 in _br2(x, m_i).items():
                            rhs[o] = (rhs[o] + v1 * v2) % p
                    for o in range(n):
                        if (lhs.get(o, 0) - rhs.get(o, 0)) % p != 0:
                            axiom_ok = False
                            break
                    if not axiom_ok:
                        break
                if not axiom_ok:
                    break
            if not axiom_ok:
                break
    elif variety == "omega_lie":
        omega = [int(x) % p for x in witness["omega"]]
        for a in range(n):
            for c in range(n):
                if entries.get((a, a, c), 0) % p != 0:
                    axiom_ok = False
            for b in range(a + 1, n):
                for c in range(n):
                    if (entries.get((a, b, c), 0) + entries.get((b, a, c), 0)) % p != 0:
                        axiom_ok = False
        if axiom_ok:
            for x, y, z in itertools.combinations(range(n), 3):
                diff: dict[int, int] = defaultdict(int)
                for a, b, c in ((x, y, z), (y, z, x), (z, x, y)):
                    for m_i, v1 in _br2(a, b).items():
                        for o, v2 in _br2(m_i, c).items():
                            diff[o] = (diff[o] + v1 * v2) % p
                    if omega[a]:
                        for o, v2 in _br2(b, c).items():
                            diff[o] = (diff[o] - omega[a] * v2) % p
                if any(v % p != 0 for v in diff.values()):
                    axiom_ok = False
                    break
    elif variety == "lie_superalgebra":
        par = [int(x) & 1 for x in witness["parities"]]
        for i in range(n):
            for j in range(n):
                sgn = 1 if (par[i] == 1 and par[j] == 1) else -1
                for o in range(n):
                    if (entries.get((i, j, o), 0) - sgn * entries.get((j, i, o), 0)) % p != 0:
                        axiom_ok = False
        if axiom_ok:
            for x in range(n):
                for y in range(n):
                    for z in range(n):
                        s1 = -1 if (par[x] & par[z]) else 1
                        s2 = -1 if (par[y] & par[x]) else 1
                        s3 = -1 if (par[z] & par[y]) else 1
                        acc: dict[int, int] = defaultdict(int)
                        for s_cyc, a, b, c in ((s1, x, y, z), (s2, y, z, x), (s3, z, x, y)):
                            for m_i, v1 in _br2(b, c).items():
                                for o, v2 in _br2(a, m_i).items():
                                    acc[o] = (acc[o] + s_cyc * v1 * v2) % p
                        if any(v % p != 0 for v in acc.values()):
                            axiom_ok = False
                            break
                    if not axiom_ok:
                        break
                if not axiom_ok:
                    break

    # 2. Independently evaluate the claim over F_p
    refuted = False
    metrics: dict[str, int | bool] = {}

    if claim == "qder_eq_pure":
        n2 = n * n
        basis_k = list(itertools.combinations(range(n), k))
        bar_mu = [[entries.get(tup + (o,), 0) % p for tup in basis_k] for o in range(n)]
        ker_basis = exact_nullspace_mod_p(bar_mu, len(basis_k), p)
        pure_idxs = [i for i, tup in enumerate(basis_k) if all(entries.get(tup + (o,), 0) % p == 0 for o in range(n))]

        def _delta_row(kvec: list[tuple[int, int]], out_c: int) -> dict[int, int]:
            acc: dict[int, int] = defaultdict(int)
            for idx_k, ck in kvec:
                tup = basis_k[idx_k]
                for r_pos in range(k):
                    col_j = tup[r_pos]
                    for a in range(n):
                        sub = tup[:r_pos] + (a,) + tup[r_pos + 1 :]
                        val = entries.get(sub + (out_c,), 0)
                        if val:
                            acc[a * n + col_j] = (acc[a * n + col_j] + ck * val) % p
            return {c: v for c, v in acc.items() if v % p != 0}

        pure_rows = [rd for idx_k in pure_idxs for o in range(n) if (rd := _delta_row([(idx_k, 1)], o))]
        qder_rows = [
            rd
            for w in ker_basis
            for o in range(n)
            if (rd := _delta_row([(i, v) for i, v in enumerate(w) if v], o))
        ]
        dim_pure = n2 - exact_rank_mod_p(pure_rows, p)
        dim_qder = n2 - exact_rank_mod_p(qder_rows, p)
        refuted = dim_pure != dim_qder
        metrics = {"dim_pure": dim_pure, "dim_qder": dim_qder, "gap": dim_pure - dim_qder}

    elif claim in ("qcent_eq_cent", "qcent_eq_comm"):
        n2 = n * n
        q_rows: list[dict[int, int]] = []
        for i in range(n):
            for j in range(n):
                eqs: dict[int, dict[int, int]] = defaultdict(lambda: defaultdict(int))
                for m_i in range(n):
                    for o, c in _br2(m_i, j).items():
                        eqs[o][m_i * n + i] = (eqs[o][m_i * n + i] + c) % p
                    for o, c in _br2(i, m_i).items():
                        eqs[o][m_i * n + j] = (eqs[o][m_i * n + j] - c) % p
                for rd in eqs.values():
                    nz = {col: val % p for col, val in rd.items() if val % p != 0}
                    if nz:
                        q_rows.append(nz)
        dim_q = n2 - exact_rank_mod_p(q_rows, p)
        if claim == "qcent_eq_cent":
            c_rows: list[dict[int, int]] = []
            for i in range(n):
                for j in range(n):
                    e1: dict[int, dict[int, int]] = defaultdict(lambda: defaultdict(int))
                    e2: dict[int, dict[int, int]] = defaultdict(lambda: defaultdict(int))
                    for mid, c in _br2(i, j).items():
                        for o in range(n):
                            e1[o][o * n + mid] = (e1[o][o * n + mid] + c) % p
                            e2[o][o * n + mid] = (e2[o][o * n + mid] + c) % p
                    for m_i in range(n):
                        for o, c in _br2(m_i, j).items():
                            e1[o][m_i * n + i] = (e1[o][m_i * n + i] - c) % p
                        for o, c in _br2(i, m_i).items():
                            e2[o][m_i * n + j] = (e2[o][m_i * n + j] - c) % p
                    for eq_map in (e1, e2):
                        for rd in eq_map.values():
                            nz = {col: val % p for col, val in rd.items() if val % p != 0}
                            if nz:
                                c_rows.append(nz)
            dim_2 = n2 - exact_rank_mod_p(c_rows, p)
            refuted = dim_q != dim_2
            metrics = {"dim_QCent": dim_q, "dim_Cent": dim_2}
        else:
            m_rows = list(q_rows)
            for i in range(n):
                eqs = defaultdict(lambda: defaultdict(int))
                for m_i in range(n):
                    for o, c in _br2(m_i, i).items():
                        eqs[o][m_i * n + i] = (eqs[o][m_i * n + i] + c) % p
                for rd in eqs.values():
                    nz = {col: val % p for col, val in rd.items() if val % p != 0}
                    if nz:
                        m_rows.append(nz)
            dim_2 = n2 - exact_rank_mod_p(m_rows, p)
            refuted = dim_q != dim_2
            metrics = {"dim_QCent": dim_q, "dim_Comm": dim_2}

    elif claim == "omega_is_lie":
        jac_ok = True
        for x, y, z in itertools.combinations(range(n), 3):
            acc = defaultdict(int)
            for a, b, c in ((x, y, z), (y, z, x), (z, x, y)):
                for m_i, v1 in _br2(a, b).items():
                    for o, v2 in _br2(m_i, c).items():
                        acc[o] = (acc[o] + v1 * v2) % p
            if any(v % p != 0 for v in acc.values()):
                jac_ok = False
                break
        refuted = not jac_ok
        metrics = {"ordinary_jacobi_ok": jac_ok}

    elif claim == "super_center_char_independent":
        z_rows: list[dict[int, int]] = []
        for y in range(n):
            for o in range(n):
                rd = {x: v for x in range(n) if (v := entries.get((x, y, o), 0) % p) != 0}
                if rd:
                    z_rows.append(rd)
        dim_z = n - exact_rank_mod_p(z_rows, p)
        target = int(witness.get("target_dim", 1))
        refuted = dim_z != target
        metrics = {"dim_center_mod_p": dim_z, "target_dim": target}
    else:
        raise ValueError(f"Unsupported family claim in independent verifier: {claim}")

    return {
        "verifier": VERIFIER_NAME,
        "library": VERIFIER_LIB,
        "claim": claim,
        "variety": variety,
        "n": n,
        "k": k,
        "prime": p,
        "variety_axiom_ok": axiom_ok,
        "claim_refuted": refuted,
        "metrics": metrics,
        "verified": axiom_ok and refuted,
    }


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="Necropotence independent pure-Python witness verifier.")
    sub = parser.add_subparsers(dest="cmd", required=True)
    rp = sub.add_parser("replay")
    rp.add_argument("--target", required=True, choices=["verify", "verify_family"])
    rp.add_argument("--payload", required=True)

    args = parser.parse_args(argv)
    inp = json.loads(args.payload)
    if args.target == "verify_family":
        out = verify_family_witness_standalone(inp)
        sys.stdout.write(json.dumps(out, sort_keys=True, separators=(",", ":"), ensure_ascii=True))
        return 0

    g6 = inp["graph6"]
    field_name = inp["field"]
    oracle = inp["oracle"]
    req_preds = set(inp.get("required_predicates", []))

    satisfied = eval_predicates_standalone(g6)
    preds_ok = req_preds.issubset(satisfied)
    oracle_holds = independent_oracle_holds(oracle, g6, field_name)
    # A counterexample witness is VERIFIED iff it satisfies all required predicates AND refutes the oracle
    verified = preds_ok and (not oracle_holds)

    out = {
        "verifier": VERIFIER_NAME,
        "library": VERIFIER_LIB,
        "graph6": g6,
        "field": field_name,
        "oracle": oracle,
        "predicates_ok": preds_ok,
        "oracle_refuted": not oracle_holds,
        "verified": verified,
    }
    sys.stdout.write(json.dumps(out, sort_keys=True, separators=(",", ":"), ensure_ascii=True))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
