"""Structural invariants for integral Lie / k-Lie algebras and graph / hypergraph preorders."""

from __future__ import annotations

import itertools
from collections import deque

from nilplie.constructors import GraphLieModel, HypergraphLieModel
from nilplie.flint_linalg import sparse_system_rank
from nilplie.tensor import IntegralStructureTensor


def check_jacobi(tensor: IntegralStructureTensor, p: int | None = None) -> bool:
    """Exact verification of the Jacobi identity [[x, y], z] + [[y, z], x] + [[z, x], y] = 0
    for an arity-2 structure tensor over Z (p=None) or F_p.
    """
    if tensor.arity != 2:
        raise ValueError("check_jacobi requires arity=2; use check_filippov for arity >= 3.")
    d = tensor.dim
    bt = tensor.bracket_table()

    def br_vec(u_dict: dict[int, int], k_idx: int) -> dict[int, int]:
        out: dict[int, int] = {}
        for mid, c1 in u_dict.items():
            for res, c2 in bt.get((mid, k_idx), {}).items():
                out[res] = out.get(res, 0) + c1 * c2
        return out

    for i in range(d):
        for j in range(i + 1, d):
            for k in range(j + 1, d):
                acc: dict[int, int] = {}
                for a, b, c in ((i, j, k), (j, k, i), (k, i, j)):
                    ab = bt.get((a, b))
                    if not ab:
                        continue
                    for res, val in br_vec(ab, c).items():
                        acc[res] = acc.get(res, 0) + val
                for val in acc.values():
                    if (val % p if p is not None else val) != 0:
                        return False
    return True


def check_filippov(tensor: IntegralStructureTensor, p: int | None = None) -> bool:
    """Exact verification of the Filippov (Fundamental) identity for an arity-k algebra:
    [x_1, ..., x_{k-1}, [y_1, ..., y_k]] = sum_{r=1}^k [y_1, ..., [x_1, ..., x_{k-1}, y_r], ..., y_k].
    """
    k = tensor.arity
    if k == 2:
        return check_jacobi(tensor, p=p)
    d = tensor.dim
    bt = tensor.bracket_table()
    # Quick exact check: for any 2-step nilpotent algebra where all outputs are central,
    # check if any output index ever appears as an input index in bt; if not, both sides are 0!
    active_inputs: set[int] = set()
    active_outputs: set[int] = set()
    for inp, out_map in bt.items():
        active_inputs.update(inp)
        active_outputs.update(out_map.keys())
    if active_inputs.isdisjoint(active_outputs):
        return True

    for xs in itertools.product(range(d), repeat=k - 1):
        for ys in itertools.combinations(range(d), k):
            acc: dict[int, int] = {}
            # LHS: [xs..., [ys...]]
            by = bt.get(ys, {})
            for mid, c1 in by.items():
                for res, c2 in bt.get(xs + (mid,), {}).items():
                    acc[res] = acc.get(res, 0) + c1 * c2
            # RHS: - sum_r [y_0, ..., [xs..., y_r], ..., y_{k-1}]
            for r in range(k):
                bx = bt.get(xs + (ys[r],), {})
                for mid, c1 in bx.items():
                    tup = ys[:r] + (mid,) + ys[r + 1 :]
                    for res, c2 in bt.get(tup, {}).items():
                        acc[res] = acc.get(res, 0) - c1 * c2
            for val in acc.values():
                if (val % p if p is not None else val) != 0:
                    return False
    return True


def center_dim(tensor: IntegralStructureTensor, p: int | None = None) -> int:
    """Exact dimension of the center z(g) = {x : [x, y_2, ..., y_k] = 0 for all y_i}."""
    d = tensor.dim
    if d == 0:
        return 0
    rows: list[dict[int, int]] = []
    # Group entries by (i_2, ..., i_k, out)
    grouped: dict[tuple[int, ...], dict[int, int]] = {}
    for key, val in tensor.entries.items():
        col = key[0]
        row_key = key[1:]
        grouped.setdefault(row_key, {})[col] = grouped.get(row_key, {}).get(col, 0) + val
    for rdict in grouped.values():
        nz = {c: v for c, v in rdict.items() if (v % p if p is not None else v) != 0}
        if nz:
            rows.append(nz)
    return d - sparse_system_rank(len(rows), d, rows, p=p)


def _subspace_bracket_basis(
    tensor: IntegralStructureTensor,
    basis_a: list[dict[int, int]],
    basis_b: list[dict[int, int]],
    p: int | None = None,
) -> list[dict[int, int]]:
    """Compute an exact row-echelon basis of [span(basis_a), span(basis_b)] for arity-2 tensor."""
    if tensor.arity != 2:
        raise ValueError("Derived/lower-central series helper currently expects arity=2.")
    bt = tensor.bracket_table()
    # Collect spanning vectors
    vecs: list[dict[int, int]] = []
    for va in basis_a:
        for vb in basis_b:
            out: dict[int, int] = {}
            for i, ca in va.items():
                for j, cb in vb.items():
                    for m, cm in bt.get((i, j), {}).items():
                        out[m] = out.get(m, 0) + ca * cb * cm
            nz = {k: (v % p if p is not None else v) for k, v in out.items()}
            nz = {k: v for k, v in nz.items() if v != 0}
            if nz:
                vecs.append(nz)
    if not vecs:
        return []
    # Exact row reduction over Q (fractions) or F_p to extract independent basis vectors
    if p is not None:
        pivots: dict[int, dict[int, int]] = {}
        for row in vecs:
            r = dict(row)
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
        return [pivots[c] for c in sorted(pivots)]
    # Over Q: clear denominators with Fraction -> integer vectors
    from fractions import Fraction

    pivots_q: dict[int, dict[int, Fraction]] = {}
    for row in vecs:
        r_q = {k: Fraction(v) for k, v in row.items()}
        while r_q:
            c = min(r_q)
            if c in pivots_q:
                piv = pivots_q[c]
                fac = r_q[c]
                for k, pv in piv.items():
                    nv = r_q.get(k, Fraction(0)) - fac * pv
                    if nv != 0:
                        r_q[k] = nv
                    elif k in r_q:
                        del r_q[k]
            else:
                pv = r_q[c]
                pivots_q[c] = {k: v / pv for k, v in r_q.items()}
                break
    import math

    out_basis: list[dict[int, int]] = []
    for c in sorted(pivots_q):
        lcm = 1
        for val in pivots_q[c].values():
            lcm = math.lcm(lcm, val.denominator)
        out_basis.append({k: int(val * lcm) for k, val in pivots_q[c].items()})
    return out_basis


def lower_central_series_dims(tensor: IntegralStructureTensor, p: int | None = None) -> list[int]:
    """Return dimensions [dim g^1, dim g^2, ...] of the lower central series g^{i+1} = [g, g^i]."""
    d = tensor.dim
    full = [{i: 1} for i in range(d)]
    cur = full
    dims = [len(cur)]
    while cur:
        nxt = _subspace_bracket_basis(tensor, full, cur, p=p)
        if len(nxt) == len(cur):
            break
        dims.append(len(nxt))
        cur = nxt
    return dims


def derived_series_dims(tensor: IntegralStructureTensor, p: int | None = None) -> list[int]:
    """Return dimensions [dim g^(0), dim g^(1), ...] of the derived series g^{(i+1)} = [g^{(i)}, g^{(i)}]."""
    d = tensor.dim
    cur = [{i: 1} for i in range(d)]
    dims = [len(cur)]
    while cur:
        nxt = _subspace_bracket_basis(tensor, cur, cur, p=p)
        if len(nxt) == len(cur):
            break
        dims.append(len(nxt))
        cur = nxt
    return dims


def nilpotency_class(tensor: IntegralStructureTensor, p: int | None = None) -> int | None:
    """Return nilpotency class c (smallest c with g^{c+1} = 0), or None if not nilpotent."""
    lcs = lower_central_series_dims(tensor, p=p)
    if lcs[-1] != 0:
        return None
    return len(lcs) - 1


def vicinal_preorder(model: GraphLieModel) -> set[tuple[int, int]]:
    """Return the set of pairs (w, u) with N_G(w) <= N_G[u]."""
    adj = model.adjacency_sets()
    return {(w, u) for w in range(model.n) for u in range(model.n) if adj[w] <= (adj[u] | {u})}


def is_vicinal_antichain(model: GraphLieModel) -> bool:
    return len(vicinal_preorder(model)) == model.n


def is_threshold_graph(model: GraphLieModel) -> bool:
    """G is threshold iff the vicinal preorder is total (equivalently free of induced 2K_2, P_4, C_4)."""
    pre = vicinal_preorder(model)
    return all((u, v) in pre or (v, u) in pre for u, v in itertools.combinations(range(model.n), 2))


def triangle_count(model: GraphLieModel) -> int:
    adj = model.adjacency_sets()
    cnt = 0
    for u, v in model.edges:
        for w in adj[u] & adj[v]:
            if w > v:
                cnt += 1
    return cnt


def independent_triple_count(model: GraphLieModel) -> int:
    adj = model.adjacency_sets()
    cnt = 0
    for a, b, c in itertools.combinations(range(model.n), 3):
        if b not in adj[a] and c not in adj[a] and c not in adj[b]:
            cnt += 1
    return cnt


def disjunctive_vicinal_count(model: GraphLieModel) -> int:
    """Count pairs (w, {b, c}) in V x E_bar such that N_G(w) <= N_G[b] U N_G[c]."""
    adj = model.adjacency_sets()
    eset = set(model.edges)
    cnt = 0
    for b, c in itertools.combinations(range(model.n), 2):
        if (b, c) in eset:
            continue
        union_nb = adj[b] | {b} | adj[c] | {c}
        for w in range(model.n):
            if adj[w] <= union_nb:
                cnt += 1
    return cnt


def connected_components(model: GraphLieModel) -> list[list[int]]:
    adj = model.adjacency_sets()
    seen = [False] * model.n
    comps: list[list[int]] = []
    for start in range(model.n):
        if seen[start]:
            continue
        comp: list[int] = []
        q = deque([start])
        seen[start] = True
        while q:
            u = q.popleft()
            comp.append(u)
            for v in adj[u]:
                if not seen[v]:
                    seen[v] = True
                    q.append(v)
        comps.append(sorted(comp))
    return comps


def nontrivial_component_count(model: GraphLieModel) -> int:
    return sum(1 for c in connected_components(model) if len(c) >= 2)


def hypergraph_link_preorder(hmodel: HypergraphLieModel) -> set[tuple[int, int]]:
    """Return the exact hypergraph link-vicinal preorder:
    (w, u) iff for every S in Link_H(w) with u not in S, S in Link_H(u).
    """
    links: list[set[tuple[int, ...]]] = [set() for _ in range(hmodel.n)]
    for he in hmodel.hyperedges:
        for idx, v in enumerate(he):
            links[v].add(he[:idx] + he[idx + 1 :])
    pre: set[tuple[int, int]] = set()
    for w in range(hmodel.n):
        for u in range(hmodel.n):
            if all((u in S) or (S in links[u]) for S in links[w]):
                pre.add((w, u))
    return pre
