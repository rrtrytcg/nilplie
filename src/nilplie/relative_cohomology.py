"""Exact Pirashvili relative cohomology & delta_1 : H^1_rel(g, k) -> H^4_CE(g, k)
for 2-step nilpotent Lie algebras (and general finite-dimensional Lie algebras)
over Q (exact) and F_p (via python-flint / sparse exact elimination).

Uses the right-Leibniz cochain complex CL^*(g, k) with trivial coefficients k,
matching paper2 (graph_leibniz_cohomology.tex, eqs. (1)-(2)):
    (d^n phi)(x_1, ..., x_{n+1}) = sum_{1 <= i < j <= n+1} (-1)^{j+1}
        phi(x_1, ..., x_{i-1}, [x_i, x_j], x_{i+1}, ..., hat{x_j}, ..., x_{n+1})

Short exact sequence:
    0 -> C^*_CE(g, k) -> CL^*(g, k) -> CR^{*-2}(g, k) -> 0
By exactness of the Pirashvili long exact sequence at H^4_CE(g, k):
    im(delta_1) = ker(H^4_CE -> HL^4) = (im(d^3_L) cap C^4_CE) / im(d^3_CE),
so:
    rank(delta_1) = rank(d^3_L) - rank(pi o d^3_L) - rank(d^3_CE).

For 2-step nilpotent Lie algebras g = V + Z (with [V, V] subset Z, [g, Z] = 0),
assigning deg(v) = 1 (v in V) and deg(z) = 2 (z in Z) makes d^3_L and d^3_CE
strictly weight-homogeneous, decomposing delta_1 into exact weight blocks
w in {4, 5, 6}!
"""

from __future__ import annotations

import itertools
from collections import defaultdict
from typing import Any

from nilplie.flint_linalg import sparse_system_rank
from nilplie.tensor import IntegralStructureTensor


def _leibniz_diff_terms(
    bt: dict[tuple[int, int], dict[int, int]],
    inp: tuple[int, ...],
) -> dict[tuple[int, ...], int]:
    """Compute the row of d^{n}_L(phi)(inp) as a sparse dict {out_tuple: coeff}."""
    m = len(inp)  # m = n + 1
    row: dict[tuple[int, ...], int] = {}
    for i in range(m):
        xi = inp[i]
        for j in range(i + 1, m):
            xj = inp[j]
            br = bt.get((xi, xj))
            if not br:
                continue
            # 1-indexed j is (j + 1); sign = (-1)^{(j+1)+1} = (-1)^j
            sign = 1 if (j % 2 == 0) else -1
            for mid, val in br.items():
                if val == 0:
                    continue
                out = inp[:i] + (mid,) + inp[i + 1 : j] + inp[j + 1 :]
                row[out] = row.get(out, 0) + sign * val
    return {k: v for k, v in row.items() if v != 0}


def _ce_diff_terms(
    bt: dict[tuple[int, int], dict[int, int]],
    inp: tuple[int, ...],
) -> dict[tuple[int, ...], int]:
    """Compute the row of d^n_CE(omega)(inp) for strictly increasing tuple inp."""
    m = len(inp)
    row: dict[tuple[int, ...], int] = {}
    for i in range(m):
        for j in range(i + 1, m):
            br = bt.get((inp[i], inp[j]))
            if not br:
                continue
            # (-1)^{i+j} for 0-indexed i < j matches (-1)^{(i+1)+(j+1)}
            # With standard paper2 sign convention (d^1 f)(x,y) = -f([x,y]):
            # (-1)^{i+j+1} gives d^1 = -f([x,y]), d^2 = -w([x,y],z) + w([x,z],y) - w([y,z],x)
            base_sign = -1 if ((i + j) % 2 == 0) else 1
            rem = inp[:i] + inp[i + 1 : j] + inp[j + 1 :]
            for mid, val in br.items():
                if val == 0 or mid in rem:
                    continue
                # Insert mid into sorted rem and track parity
                pos = 0
                while pos < len(rem) and rem[pos] < mid:
                    pos += 1
                perm_sign = 1 if (pos % 2 == 0) else -1
                out = rem[:pos] + (mid,) + rem[pos:]
                row[out] = row.get(out, 0) + base_sign * perm_sign * val
    return {k: v for k, v in row.items() if v != 0}


def verify_leibniz_d_squared_zero(
    tensor: IntegralStructureTensor,
    max_deg: int = 3,
    p: int | None = None,
) -> dict[str, Any]:
    """Verify d^{n+1}_L o d^n_L = 0 for n = 1..max_deg over Z (or mod p)."""
    bt = tensor.bracket_table()
    d = tensor.dim
    checks: dict[str, bool] = {}
    for n in range(1, max_deg + 1):
        # Evaluate (d^{n+1} (d^n phi)) on every (n+2)-tuple
        ok = True
        for tup in itertools.product(range(d), repeat=n + 2):
            acc: dict[tuple[int, ...], int] = {}
            outer = _leibniz_diff_terms(bt, tup)
            for mid_tup, c1 in outer.items():
                inner = _leibniz_diff_terms(bt, mid_tup)
                for bot_tup, c2 in inner.items():
                    acc[bot_tup] = acc.get(bot_tup, 0) + c1 * c2
            for v in acc.values():
                val = v % p if p is not None else v
                if val != 0:
                    ok = False
                    break
            if not ok:
                break
        checks[f"d{n+1}_o_d{n}_zero"] = ok
    return checks


def _rank_mod_or_q(
    nrows: int,
    ncols: int,
    rows: list[dict[int, int]],
    p: int | None,
) -> int:
    """Exact rank over F_p (p prime) or Q (p=None, via exact FLINT fmpz_mat or large-prime fallback)."""
    rows = [r for r in rows if r]
    if not rows or ncols == 0:
        return 0
    if p is not None:
        return sparse_system_rank(len(rows), ncols, rows, p=p)
    # Over Q: compute exact rank using python-flint fmpz_mat for small matrices,
    # or exact rational Gaussian elimination on sparse dicts.
    return _sparse_exact_rank_q(rows)


def _sparse_exact_rank_q(rows: list[dict[int, int]]) -> int:
    """Exact rank over Q using sparse Fraction-free / modular-free row reduction."""
    from fractions import Fraction

    pivots: dict[int, dict[int, Fraction]] = {}
    for r in rows:
        cur: dict[int, Fraction] = {c: Fraction(v) for c, v in r.items() if v != 0}
        while cur:
            col = min(cur.keys())
            val = cur[col]
            if col not in pivots:
                pivots[col] = {k: v / val for k, v in cur.items()}
                break
            piv = pivots[col]
            for k, pv in piv.items():
                nv = cur.get(k, Fraction(0)) - val * pv
                if nv == 0:
                    cur.pop(k, None)
                else:
                    cur[k] = nv
    return len(pivots)


def _partition_2step(tensor: IntegralStructureTensor) -> tuple[list[int], list[int]]:
    """Return (V_indices, Z_indices) for a 2-step nilpotent Lie algebra.

    Z is the derived subalgebra spanned by bracket outputs (plus any isolated basis
    elements if needed); we verify every bracket output lies in Z and [g, Z] = 0.
    """
    d = tensor.dim
    bt = tensor.bracket_table()
    derived: set[int] = set()
    for (i, j), out in bt.items():
        for k, v in out.items():
            if v != 0:
                derived.add(k)
    # Check 2-step condition: no element of derived brackets non-trivially
    for (i, j), out in bt.items():
        if any(v != 0 for v in out.values()) and (i in derived or j in derived):
            raise ValueError("Tensor is not 2-step nilpotent in the given basis.")
    v_idx = [i for i in range(d) if i not in derived]
    z_idx = sorted(derived)
    return v_idx, z_idx


def _is_strictly_alternating_tuple(t: tuple[int, ...]) -> bool:
    return len(set(t)) == len(t)


def _canonical_alt(t: tuple[int, ...]) -> tuple[tuple[int, ...], int] | None:
    """Return (sorted_tuple, sign) if all entries distinct, else None."""
    if len(set(t)) < len(t):
        return None
    lst = list(t)
    inversions = 0
    for i in range(len(lst)):
        for j in range(i + 1, len(lst)):
            if lst[i] > lst[j]:
                inversions += 1
    return (tuple(sorted(lst)), 1 if inversions % 2 == 0 else -1)


def delta1_ranks_2step(
    tensor: IntegralStructureTensor,
    p: int | None = None,
) -> dict[str, Any]:
    """Compute exact rank(delta_1 : H^1_rel(g, k) -> H^4_CE(g, k)) by weight block w in {4, 5, 6}.

    Uses the exact Pirashvili snake-lemma identity:
        rank(delta_1)_w = rank(d^3_L)_w - rank(pi o d^3_L)_w - rank(d^3_CE)_w

    To represent pi : CL^4 -> CL^4 / C^4_CE cleanly without building a huge quotient basis,
    notice that for any omega in CL^4, omega in C^4_CE iff:
      1. omega(t) = 0 for every tuple t with a repeated entry, AND
      2. omega(t) = sign(t) * omega(sorted(t)) for every tuple t with 4 distinct entries.
    So we simply form the quotient map Q = pi directly on coordinates:
      - keep all repeated-entry coordinates as-is, and
      - for each 4-subset S with sorted representative s_0, keep omega(t) - sign(t)*omega(s_0)
        for all 23 non-sorted permutations t of S.
    Clearly ker(Q) = C^4_CE EXACTLY!
    """
    if tensor.arity != 2:
        raise ValueError("delta1_ranks_2step requires arity=2.")
    v_idx, z_idx = _partition_2step(tensor)
    deg = {i: 1 for i in v_idx}
    for i in z_idx:
        deg[i] = 2
    bt = tensor.bracket_table()
    d = tensor.dim

    # Enumerate 3-tuples (domain of d^3_L) and 4-tuples (codomain of d^3_L) by weight
    by_w3: dict[int, list[tuple[int, ...]]] = defaultdict(list)
    for t in itertools.product(range(d), repeat=3):
        by_w3[deg[t[0]] + deg[t[1]] + deg[t[2]]].append(t)

    by_w4: dict[int, list[tuple[int, ...]]] = defaultdict(list)
    for t in itertools.product(range(d), repeat=4):
        by_w4[deg[t[0]] + deg[t[1]] + deg[t[2]] + deg[t[3]]].append(t)

    weight_results: dict[int, dict[str, int]] = {}
    total_rank = 0
    total_d3L = 0
    total_d1rel = 0
    total_d3CE = 0

    for w in (4, 5, 6):
        dom3 = by_w3.get(w, [])
        cod4 = by_w4.get(w, [])
        if not dom3 or not cod4:
            weight_results[w] = {
                "rank_d3_L": 0,
                "rank_d1_rel": 0,
                "rank_d3_CE": 0,
                "rank_delta1": 0,
            }
            continue

        col3_idx = {t: idx for idx, t in enumerate(dom3)}

        # Build rows of d^3_L (indexed by cod4 tuples)
        rows_L: list[dict[int, int]] = []
        rows_Q: list[dict[int, int]] = []
        # Map sorted 4-subset tuple -> its d^3_L row dict (for subtracting sign*row(s0))
        canon_row_map: dict[tuple[int, ...], dict[int, int]] = {}

        # First pass: compute d^3_L row for every tuple in cod4
        all_rows_by_tup: dict[tuple[int, ...], dict[int, int]] = {}
        for tup in cod4:
            raw = _leibniz_diff_terms(bt, tup)
            rdict: dict[int, int] = {}
            for out_tup, coeff in raw.items():
                val = coeff % p if p is not None else coeff
                if val != 0:
                    cidx = col3_idx.get(out_tup)
                    if cidx is not None:
                        rdict[cidx] = val
            all_rows_by_tup[tup] = rdict
            if rdict:
                rows_L.append(rdict)
            if _is_strictly_alternating_tuple(tup) and tup == tuple(sorted(tup)):
                canon_row_map[tup] = rdict

        # Second pass: build rows of Q o d^3_L
        for tup in cod4:
            rdict = all_rows_by_tup[tup]
            ca = _canonical_alt(tup)
            if ca is None:
                # Repeated entry -> must be 0 in C^4_CE
                if rdict:
                    rows_Q.append(rdict)
            else:
                sorted_t, sign = ca
                if tup != sorted_t:
                    base = canon_row_map.get(sorted_t, {})
                    diff: dict[int, int] = dict(rdict)
                    for col, bv in base.items():
                        nv = diff.get(col, 0) - sign * bv
                        if p is not None:
                            nv %= p
                        if nv == 0:
                            diff.pop(col, None)
                        else:
                            diff[col] = nv
                    if diff:
                        rows_Q.append(diff)

        # Build rows of d^3_CE (strictly increasing 3-tuples -> strictly increasing 4-tuples)
        ce_dom3 = [t for t in dom3 if _is_strictly_alternating_tuple(t) and t == tuple(sorted(t))]
        ce_cod4 = [t for t in cod4 if _is_strictly_alternating_tuple(t) and t == tuple(sorted(t))]
        ce_col3 = {t: idx for idx, t in enumerate(ce_dom3)}
        rows_CE: list[dict[int, int]] = []
        for tup in ce_cod4:
            raw = _ce_diff_terms(bt, tup)
            rdict = {}
            for out_tup, coeff in raw.items():
                val = coeff % p if p is not None else coeff
                if val != 0:
                    cidx = ce_col3.get(out_tup)
                    if cidx is not None:
                        rdict[cidx] = val
            if rdict:
                rows_CE.append(rdict)

        rL = _rank_mod_or_q(len(rows_L), len(dom3), rows_L, p)
        rQ = _rank_mod_or_q(len(rows_Q), len(dom3), rows_Q, p)
        rCE = _rank_mod_or_q(len(rows_CE), len(ce_dom3), rows_CE, p)
        r_d1 = rL - rQ - rCE

        weight_results[w] = {
            "rank_d3_L": rL,
            "rank_d1_rel": rQ,
            "rank_d3_CE": rCE,
            "rank_delta1": r_d1,
        }
        total_d3L += rL
        total_d1rel += rQ
        total_d3CE += rCE
        total_rank += r_d1

    return {
        "field": "Q" if p is None else f"F_{p}",
        "dim": d,
        "dim_V": len(v_idx),
        "dim_Z": len(z_idx),
        "rank_d3_L": total_d3L,
        "rank_d1_rel": total_d1rel,
        "rank_d3_CE": total_d3CE,
        "rank_delta1": total_rank,
        "by_weight": weight_results,
    }


def delta1_cross_check_full_space(
    tensor: IntegralStructureTensor,
    p: int | None = None,
) -> dict[str, Any]:
    """Independent non-weight-split check of rank(delta_1) for tiny algebras (dim <= 7)."""
    bt = tensor.bracket_table()
    d = tensor.dim
    dom3 = list(itertools.product(range(d), repeat=3))
    cod4 = list(itertools.product(range(d), repeat=4))
    col3 = {t: i for i, t in enumerate(dom3)}
    rows_L = []
    rows_Q = []
    canon: dict[tuple[int, ...], dict[int, int]] = {}
    all_r: dict[tuple[int, ...], dict[int, int]] = {}
    for tup in cod4:
        raw = _leibniz_diff_terms(bt, tup)
        rd = {col3[k]: (v % p if p else v) for k, v in raw.items() if (v % p if p else v) != 0}
        all_r[tup] = rd
        if rd:
            rows_L.append(rd)
        if _is_strictly_alternating_tuple(tup) and tup == tuple(sorted(tup)):
            canon[tup] = rd
    for tup in cod4:
        rd = all_r[tup]
        ca = _canonical_alt(tup)
        if ca is None:
            if rd:
                rows_Q.append(rd)
        else:
            st, sign = ca
            if tup != st:
                base = canon.get(st, {})
                diff = dict(rd)
                for col, bv in base.items():
                    nv = diff.get(col, 0) - sign * bv
                    if p is not None:
                        nv %= p
                    if nv == 0:
                        diff.pop(col, None)
                    else:
                        diff[col] = nv
                if diff:
                    rows_Q.append(diff)
    ce_dom3 = list(itertools.combinations(range(d), 3))
    ce_cod4 = list(itertools.combinations(range(d), 4))
    ce_col3 = {t: i for i, t in enumerate(ce_dom3)}
    rows_CE = []
    for tup in ce_cod4:
        raw = _ce_diff_terms(bt, tup)
        rd = {ce_col3[k]: (v % p if p else v) for k, v in raw.items() if (v % p if p else v) != 0}
        if rd:
            rows_CE.append(rd)
    rL = _rank_mod_or_q(len(rows_L), len(dom3), rows_L, p)
    rQ = _rank_mod_or_q(len(rows_Q), len(dom3), rows_Q, p)
    rCE = _rank_mod_or_q(len(rows_CE), len(ce_dom3), rows_CE, p)
    return {
        "field": "Q" if p is None else f"F_{p}",
        "rank_d3_L": rL,
        "rank_d1_rel": rQ,
        "rank_d3_CE": rCE,
        "rank_delta1": rL - rQ - rCE,
    }
