"""Exact operator spaces over Z and F_p:
Der, Der_0 (binary & k-Lie), QDer, GDer (unreduced existential!), Cent, QCent, Comm,
and Bider / Bider^+ / Bider^- / Bider^alt.
"""

from __future__ import annotations

import itertools
from collections import defaultdict

from nilplie.constructors import GraphLieModel, HypergraphLieModel
from nilplie.flint_linalg import (
    snf_invariants,
    sparse_system_rank,
    sparse_to_fmpz_mat,
    torsion_primes_from_snf,
)
from nilplie.structure import nontrivial_component_count, vicinal_preorder
from nilplie.tensor import IntegralStructureTensor


def _der_equations(tensor: IntegralStructureTensor) -> tuple[int, list[dict[int, int]]]:
    """Exact integer linear system for Der(g): D([e_i, e_j]) - [D(e_i), e_j] - [e_i, D(e_j)] = 0.
    Variable index for D(e_j)_m is m * d + j (column j, row m).
    """
    if tensor.arity != 2:
        raise ValueError("Full Der equations require arity=2; use der0_dim for arity >= 3.")
    d = tensor.dim
    bt = tensor.bracket_table()
    rows: list[dict[int, int]] = []
    for i in range(d):
        for j in range(i, d):
            by_out: dict[int, dict[int, int]] = defaultdict(lambda: defaultdict(int))
            # + D([e_i, e_j])
            for mid, c in bt.get((i, j), {}).items():
                for out in range(d):
                    by_out[out][out * d + mid] += c
            # - [D(e_i), e_j] = - sum_m D_{m, i} [e_m, e_j]
            for m in range(d):
                for out, c in bt.get((m, j), {}).items():
                    by_out[out][m * d + i] -= c
            # - [e_i, D(e_j)] = - sum_m D_{m, j} [e_i, e_m]
            for m in range(d):
                for out, c in bt.get((i, m), {}).items():
                    by_out[out][m * d + j] -= c
            for rdict in by_out.values():
                nz = {k: v for k, v in rdict.items() if v != 0}
                if nz:
                    rows.append(nz)
    return d * d, rows


def der_dim(tensor: IntegralStructureTensor, p: int | None = None) -> int:
    """Exact dim Der(g) over Q (p=None) or F_p."""
    nvars, rows = _der_equations(tensor)
    return nvars - sparse_system_rank(len(rows), nvars, rows, p=p)


def der_snf(tensor: IntegralStructureTensor) -> tuple[list[int], list[int]]:
    """Return (SNF invariants, torsion primes) of the Der(g) defining matrix over Z."""
    nvars, rows = _der_equations(tensor)
    invs = snf_invariants(sparse_to_fmpz_mat(len(rows), nvars, rows))
    return invs, torsion_primes_from_snf(invs)


def der0_dim(obj: IntegralStructureTensor | GraphLieModel | HypergraphLieModel, p: int | None = None) -> int:
    """Exact dim Der_0(g) over Q (p=None) or F_p for arbitrary graded binary or k-Lie algebras."""
    if isinstance(obj, (GraphLieModel, HypergraphLieModel)):
        tensor = obj.tensor
    else:
        tensor = obj
    if tensor.grading is None:
        raise ValueError("der0_dim requires a graded IntegralStructureTensor.")
    d = tensor.dim
    k = tensor.arity
    # Degree-0 endomorphism variables: (m, j) with grading[m] == grading[j]
    var_map: dict[tuple[int, int], int] = {}
    by_deg: dict[int, list[int]] = defaultdict(list)
    for idx, g in enumerate(tensor.grading):
        by_deg[g].append(idx)
    for g, idxs in sorted(by_deg.items()):
        for m in idxs:
            for j in idxs:
                var_map[(m, j)] = len(var_map)
    nvars = len(var_map)
    bt = tensor.bracket_table()

    # For a 2-step nilpotent k-Lie hypergraph algebra (degrees 1 and k), the E->E block is uniquely
    # forced by the V->V block on hyperedges, so checking all ascending k-tuples of V-basis elements suffices
    # when checking full degree-0 equations; here we check ALL ascending k-tuples of basis elements directly!
    rows: list[dict[int, int]] = []
    # Restrict to tuples where at least one input has degree 1 (or all tuples if small)
    for tup in itertools.combinations(range(d), k):
        # Skip tuples that cannot yield any nonzero bracket under degree-0 maps:
        # for 2-step nilpotent graded algebras with degrees {1, k}, any input of degree k makes bracket 0!
        if any(tensor.grading[x] > 1 for x in tup) and all(
            tensor.grading[x] == 1 for key in bt for x in key
        ):
            continue
        by_out: dict[int, dict[int, int]] = defaultdict(lambda: defaultdict(int))
        # + D([e_{i_1}, ..., e_{i_k}])
        for mid, c in bt.get(tup, {}).items():
            for out in by_deg[tensor.grading[mid]]:
                by_out[out][var_map[(out, mid)]] += c
        # - sum_r [e_{i_1}, ..., D(e_{i_r}), ..., e_{i_k}]
        for r in range(k):
            g_r = tensor.grading[tup[r]]
            for m in by_deg[g_r]:
                new_tup = tup[:r] + (m,) + tup[r + 1 :]
                for out, c in bt.get(new_tup, {}).items():
                    by_out[out][var_map[(m, tup[r])]] -= c
        for rdict in by_out.values():
            nz = {col: val for col, val in rdict.items() if val != 0}
            if nz:
                rows.append(nz)
    return nvars - sparse_system_rank(len(rows), nvars, rows, p=p)


def _cent_equations(tensor: IntegralStructureTensor) -> tuple[int, list[dict[int, int]]]:
    """Cent(g): phi([x, y]) = [phi(x), y] = [x, phi(y)]."""
    if tensor.arity != 2:
        raise ValueError("Cent requires arity=2.")
    d = tensor.dim
    bt = tensor.bracket_table()
    rows: list[dict[int, int]] = []
    for i in range(d):
        for j in range(d):
            # eq1: phi([e_i, e_j]) - [phi(e_i), e_j] = 0
            by_out: dict[int, dict[int, int]] = defaultdict(lambda: defaultdict(int))
            for mid, c in bt.get((i, j), {}).items():
                for out in range(d):
                    by_out[out][out * d + mid] += c
            for m in range(d):
                for out, c in bt.get((m, j), {}).items():
                    by_out[out][m * d + i] -= c
            for rdict in by_out.values():
                nz = {k: v for k, v in rdict.items() if v != 0}
                if nz:
                    rows.append(nz)
    return d * d, rows


def _qcent_equations(tensor: IntegralStructureTensor) -> tuple[int, list[dict[int, int]]]:
    """QCent(g): [phi(x), y] - [x, phi(y)] = 0."""
    if tensor.arity != 2:
        raise ValueError("QCent requires arity=2.")
    d = tensor.dim
    bt = tensor.bracket_table()
    rows: list[dict[int, int]] = []
    for i in range(d):
        for j in range(i, d):
            by_out: dict[int, dict[int, int]] = defaultdict(lambda: defaultdict(int))
            for m in range(d):
                for out, c in bt.get((m, j), {}).items():
                    by_out[out][m * d + i] += c
                for out, c in bt.get((i, m), {}).items():
                    by_out[out][m * d + j] -= c
            for rdict in by_out.values():
                nz = {k: v for k, v in rdict.items() if v != 0}
                if nz:
                    rows.append(nz)
    return d * d, rows


def _comm_equations(tensor: IntegralStructureTensor) -> tuple[int, list[dict[int, int]]]:
    """Comm(g): [phi(x), x] = 0 for all x <=> [phi(e_i), e_i] = 0 and [phi(e_i), e_j] + [phi(e_j), e_i] = 0."""
    if tensor.arity != 2:
        raise ValueError("Comm requires arity=2.")
    d = tensor.dim
    bt = tensor.bracket_table()
    rows: list[dict[int, int]] = []
    # Diagonal: [phi(e_i), e_i] = 0
    for i in range(d):
        by_out: dict[int, dict[int, int]] = defaultdict(lambda: defaultdict(int))
        for m in range(d):
            for out, c in bt.get((m, i), {}).items():
                by_out[out][m * d + i] += c
        for rdict in by_out.values():
            nz = {k: v for k, v in rdict.items() if v != 0}
            if nz:
                rows.append(nz)
    # Polarized: [phi(e_i), e_j] + [phi(e_j), e_i] = 0 for i < j
    for i in range(d):
        for j in range(i + 1, d):
            by_out = defaultdict(lambda: defaultdict(int))
            for m in range(d):
                for out, c in bt.get((m, j), {}).items():
                    by_out[out][m * d + i] += c
                for out, c in bt.get((m, i), {}).items():
                    by_out[out][m * d + j] += c
            for rdict in by_out.values():
                nz = {k: v for k, v in rdict.items() if v != 0}
                if nz:
                    rows.append(nz)
    return d * d, rows


def cent_dim(tensor: IntegralStructureTensor, p: int | None = None) -> int:
    nvars, rows = _cent_equations(tensor)
    return nvars - sparse_system_rank(len(rows), nvars, rows, p=p)


def qcent_dim(tensor: IntegralStructureTensor, p: int | None = None) -> int:
    nvars, rows = _qcent_equations(tensor)
    return nvars - sparse_system_rank(len(rows), nvars, rows, p=p)


def qcent_snf(tensor: IntegralStructureTensor) -> tuple[list[int], list[int]]:
    """Return (SNF invariants, torsion primes) of the QCent(g) defining matrix over Z."""
    nvars, rows = _qcent_equations(tensor)
    invs = snf_invariants(sparse_to_fmpz_mat(len(rows), nvars, rows))
    return invs, torsion_primes_from_snf(invs)


def comm_dim(tensor: IntegralStructureTensor, p: int | None = None) -> int:
    nvars, rows = _comm_equations(tensor)
    return nvars - sparse_system_rank(len(rows), nvars, rows, p=p)


def qder_dim(tensor: IntegralStructureTensor, p: int | None = None) -> int:
    """Exact UNREDUCED existential dim QDer(g) = {D : exists D', D'([x,y]) = [Dx,y] + [x,Dy]}.
    Uses exact projection formula: dim(pi_D(ker M)) = d^2 - rank(M) + rank(M|_{D=0}).
    """
    if tensor.arity != 2:
        raise ValueError("QDer requires arity=2.")
    d = tensor.dim
    d2 = d * d
    bt = tensor.bracket_table()
    rows_full: list[dict[int, int]] = []
    rows_d0: list[dict[int, int]] = []
    for i in range(d):
        for j in range(i + 1, d):
            by_out: dict[int, dict[int, int]] = defaultdict(lambda: defaultdict(int))
            for mid, c in bt.get((i, j), {}).items():
                for out in range(d):
                    by_out[out][d2 + out * d + mid] += c
            for m in range(d):
                for out, c in bt.get((m, j), {}).items():
                    by_out[out][m * d + i] -= c
                for out, c in bt.get((i, m), {}).items():
                    by_out[out][m * d + j] -= c
            for rdict in by_out.values():
                nz = {k: v for k, v in rdict.items() if v != 0}
                if nz:
                    rows_full.append(nz)
                    nz0 = {k - d2: v for k, v in nz.items() if k >= d2}
                    if nz0:
                        rows_d0.append(nz0)
    r_full = sparse_system_rank(len(rows_full), 2 * d2, rows_full, p=p)
    r_d0 = sparse_system_rank(len(rows_d0), d2, rows_d0, p=p)
    return d2 - r_full + r_d0


def gder_dim(tensor: IntegralStructureTensor, p: int | None = None) -> int:
    """Exact UNREDUCED existential dim GDer(g) = {D : exists D', D'', D''([x,y]) = [Dx,y] + [x,D'y]}.
    Uses exact projection formula: dim(pi_D(ker M)) = d^2 - rank(M) + rank(M|_{D=0}).
    """
    if tensor.arity != 2:
        raise ValueError("GDer requires arity=2.")
    d = tensor.dim
    d2 = d * d
    bt = tensor.bracket_table()
    rows_full: list[dict[int, int]] = []
    rows_d0: list[dict[int, int]] = []
    for i in range(d):
        for j in range(d):
            by_out: dict[int, dict[int, int]] = defaultdict(lambda: defaultdict(int))
            for mid, c in bt.get((i, j), {}).items():
                for out in range(d):
                    by_out[out][2 * d2 + out * d + mid] += c
            for m in range(d):
                for out, c in bt.get((m, j), {}).items():
                    by_out[out][m * d + i] -= c
                for out, c in bt.get((i, m), {}).items():
                    by_out[out][d2 + m * d + j] -= c
            for rdict in by_out.values():
                nz = {k: v for k, v in rdict.items() if v != 0}
                if nz:
                    rows_full.append(nz)
                    nz0 = {k - d2: v for k, v in nz.items() if k >= d2}
                    if nz0:
                        rows_d0.append(nz0)
    r_full = sparse_system_rank(len(rows_full), 3 * d2, rows_full, p=p)
    r_d0 = sparse_system_rank(len(rows_d0), 2 * d2, rows_d0, p=p)
    return d2 - r_full + r_d0


def bider_dims(tensor: IntegralStructureTensor, p: int | None = None) -> dict[str, int]:
    """Compute exact dimensions of Bider(g), Bider^+(g) (symmetric), Bider^-(g) (skew-symmetric),
    and Bider^alt(g) (alternating: delta(x, x) = 0) over Q (p=None) or F_p.
    """
    if tensor.arity != 2:
        raise ValueError("Bider requires arity=2.")
    d = tensor.dim
    nvars = d * d * d
    bt = tensor.bracket_table()

    def v_idx(out: int, a: int, b: int) -> int:
        return (out * d + a) * d + b

    base_rows: list[dict[int, int]] = []
    # Left derivation in arg 1 for fixed y = e_k: delta([e_i, e_j], e_k) - [delta(e_i, e_k), e_j] - [e_i, delta(e_j, e_k)] = 0
    for k in range(d):
        for i in range(d):
            for j in range(i + 1, d):
                by_out: dict[int, dict[int, int]] = defaultdict(lambda: defaultdict(int))
                for mid, c in bt.get((i, j), {}).items():
                    for out in range(d):
                        by_out[out][v_idx(out, mid, k)] += c
                for m in range(d):
                    for out, c in bt.get((m, j), {}).items():
                        by_out[out][v_idx(m, i, k)] -= c
                    for out, c in bt.get((i, m), {}).items():
                        by_out[out][v_idx(m, j, k)] -= c
                for rdict in by_out.values():
                    nz = {col: val for col, val in rdict.items() if val != 0}
                    if nz:
                        base_rows.append(nz)
    # Right derivation in arg 2 for fixed x = e_k: delta(e_k, [e_i, e_j]) - [delta(e_k, e_i), e_j] - [e_i, delta(e_k, e_j)] = 0
    for k in range(d):
        for i in range(d):
            for j in range(i + 1, d):
                by_out = defaultdict(lambda: defaultdict(int))
                for mid, c in bt.get((i, j), {}).items():
                    for out in range(d):
                        by_out[out][v_idx(out, k, mid)] += c
                for m in range(d):
                    for out, c in bt.get((m, j), {}).items():
                        by_out[out][v_idx(m, k, i)] -= c
                    for out, c in bt.get((i, m), {}).items():
                        by_out[out][v_idx(m, k, j)] -= c
                for rdict in by_out.values():
                    nz = {col: val for col, val in rdict.items() if val != 0}
                    if nz:
                        base_rows.append(nz)

    sym_extra: list[dict[int, int]] = []
    skew_extra: list[dict[int, int]] = []
    alt_extra: list[dict[int, int]] = []
    for out in range(d):
        for a in range(d):
            # Skew diagonal: 2 * delta(e_a, e_a) = 0 (vacuous over F_2!)
            skew_extra.append({v_idx(out, a, a): 2})
            # Alternating diagonal: delta(e_a, e_a) = 0 (active even over F_2!)
            alt_extra.append({v_idx(out, a, a): 1})
            for b in range(a + 1, d):
                sym_extra.append({v_idx(out, a, b): 1, v_idx(out, b, a): -1})
                skew_extra.append({v_idx(out, a, b): 1, v_idx(out, b, a): 1})
                alt_extra.append({v_idx(out, a, b): 1, v_idx(out, b, a): 1})

    dim_all = nvars - sparse_system_rank(len(base_rows), nvars, base_rows, p=p)
    dim_sym = nvars - sparse_system_rank(len(base_rows) + len(sym_extra), nvars, base_rows + sym_extra, p=p)
    dim_skew = nvars - sparse_system_rank(len(base_rows) + len(skew_extra), nvars, base_rows + skew_extra, p=p)
    dim_alt = nvars - sparse_system_rank(len(base_rows) + len(alt_extra), nvars, base_rows + alt_extra, p=p)
    return {
        "Bider": dim_all,
        "Bider_sym": dim_sym,
        "Bider_skew": dim_skew,
        "Bider_alt": dim_alt,
    }


def _bider_equations(
    tensor: IntegralStructureTensor,
    kind: str = "Bider",
) -> tuple[int, list[dict[int, int]]]:
    """Return `(nvars, rows)` for Bider, Bider_sym, Bider_skew, or Bider_alt."""
    if tensor.arity != 2:
        raise ValueError("Bider requires arity=2.")
    d = tensor.dim
    nvars = d * d * d
    bt = tensor.bracket_table()

    def v_idx(out: int, a: int, b: int) -> int:
        return (out * d + a) * d + b

    rows: list[dict[int, int]] = []
    for k in range(d):
        for i in range(d):
            for j in range(i + 1, d):
                by_out: dict[int, dict[int, int]] = defaultdict(lambda: defaultdict(int))
                for mid, c in bt.get((i, j), {}).items():
                    for out in range(d):
                        by_out[out][v_idx(out, mid, k)] += c
                for m in range(d):
                    for out, c in bt.get((m, j), {}).items():
                        by_out[out][v_idx(m, i, k)] -= c
                    for out, c in bt.get((i, m), {}).items():
                        by_out[out][v_idx(m, j, k)] -= c
                for rdict in by_out.values():
                    nz = {col: val for col, val in rdict.items() if val != 0}
                    if nz:
                        rows.append(nz)
    for k in range(d):
        for i in range(d):
            for j in range(i + 1, d):
                by_out = defaultdict(lambda: defaultdict(int))
                for mid, c in bt.get((i, j), {}).items():
                    for out in range(d):
                        by_out[out][v_idx(out, k, mid)] += c
                for m in range(d):
                    for out, c in bt.get((m, j), {}).items():
                        by_out[out][v_idx(m, k, i)] -= c
                    for out, c in bt.get((i, m), {}).items():
                        by_out[out][v_idx(m, k, j)] -= c
                for rdict in by_out.values():
                    nz = {col: val for col, val in rdict.items() if val != 0}
                    if nz:
                        rows.append(nz)
    if kind == "Bider":
        return nvars, rows
    for out in range(d):
        for a in range(d):
            if kind == "Bider_skew":
                rows.append({v_idx(out, a, a): 2})
            elif kind == "Bider_alt":
                rows.append({v_idx(out, a, a): 1})
            for b in range(a + 1, d):
                if kind == "Bider_sym":
                    rows.append({v_idx(out, a, b): 1, v_idx(out, b, a): -1})
                elif kind in ("Bider_skew", "Bider_alt"):
                    rows.append({v_idx(out, a, b): 1, v_idx(out, b, a): 1})
    return nvars, rows


def operator_linear_system(
    tensor: IntegralStructureTensor,
    space: str,
) -> tuple[int, list[dict[int, int]]]:
    """Return exact integer defining linear system `(nvars, sparse_rows)` for a named operator space:
    `Der`, `Cent`, `QCent`, `Comm`, `Bider`, `Bider_sym`, `Bider_skew`, `Bider_alt`.
    """
    if space == "Der":
        return _der_equations(tensor)
    if space == "Cent":
        return _cent_equations(tensor)
    if space == "QCent":
        return _qcent_equations(tensor)
    if space == "Comm":
        return _comm_equations(tensor)
    if space in ("Bider", "Bider_sym", "Bider_skew", "Bider_alt"):
        return _bider_equations(tensor, kind=space)
    raise ValueError(
        f"Unknown operator space {space!r}; choose from Der, Cent, QCent, Comm, Bider, Bider_sym, Bider_skew, Bider_alt."
    )


def paper1_closed_forms(model: GraphLieModel, char: int = 0) -> dict[str, int]:
    """Exact Paper 1 (+ char-2 leaf-shift QCent law) dimension closed forms for n_G."""
    n, m = model.n, model.m
    iso = len(model.isolated_vertices)
    c2 = nontrivial_component_count(model)
    pre = vicinal_preorder(model)
    adj = model.adjacency_sets()
    leaves = sum(1 for v in range(n) if len(adj[v]) == 1)

    up_sizes = [sum(1 for u in range(n) if (w, u) in pre) for w in range(n)]
    dim_der = len(pre) + n * m
    dim_qder = len(pre) + (n + m) * m + iso * m
    dim_gder = dim_qder
    dim_cent = c2 + iso * n + n * m
    dim_comm = c2 + iso * (n + m) + (n + m) * m
    dim_qcent = dim_comm + (leaves if char == 2 else 0)
    dim_bider = sum(sz * sz for sz in up_sizes) + n * n * m
    dim_bider_sym = sum(sz * (sz + 1) // 2 for sz in up_sizes) + (n * (n + 1) // 2) * m
    dim_bider_alt = sum(sz * (sz - 1) // 2 for sz in up_sizes) + (n * (n - 1) // 2) * m
    dim_bider_skew = dim_bider_sym if char == 2 else dim_bider_alt
    return {
        "Der": dim_der,
        "Der_0": len(pre),
        "QDer": dim_qder,
        "GDer": dim_gder,
        "Cent": dim_cent,
        "Comm": dim_comm,
        "QCent": dim_qcent,
        "Bider": dim_bider,
        "Bider_sym": dim_bider_sym,
        "Bider_skew": dim_bider_skew,
        "Bider_alt": dim_bider_alt,
    }
