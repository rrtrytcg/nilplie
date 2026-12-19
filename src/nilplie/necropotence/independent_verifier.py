#!/usr/bin/env python3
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


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="Necropotence independent pure-Python witness verifier.")
    sub = parser.add_subparsers(dest="cmd", required=True)
    rp = sub.add_parser("replay")
    rp.add_argument("--target", required=True, choices=["verify"])
    rp.add_argument("--payload", required=True)

    args = parser.parse_args(argv)
    inp = json.loads(args.payload)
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
