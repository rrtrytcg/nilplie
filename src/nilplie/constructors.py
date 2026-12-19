"""Constructors for Dani-Mainkar graph Lie algebras, k-uniform hypergraph k-Lie algebras,
classical nilpotent Lie algebras (Heisenberg, filiform), and Paper 4 twisted Z-forms.
"""

from __future__ import annotations

import itertools
from collections.abc import Iterable, Sequence
from dataclasses import dataclass

from nilplie.flint_linalg import saturate_row_lattice_z
from nilplie.tensor import IntegralStructureTensor


def _perm_sign(seq: Sequence[int]) -> int:
    """Sign (+1 or -1) of the permutation sorting a sequence of distinct integers ascending."""
    inv = 0
    k = len(seq)
    for i in range(k):
        for j in range(i + 1, k):
            if seq[i] > seq[j]:
                inv += 1
    return -1 if (inv & 1) else 1


def decode_graph6(g6: str) -> tuple[int, list[tuple[int, int]]]:
    """Pure-Python exact graph6 decoder (zero external deps, handles n = 0..258047)."""
    raw = g6.strip().encode("ascii")
    if not raw:
        raise ValueError("Empty graph6 string.")
    if raw[0] == 126:  # '~' header for n >= 63
        if len(raw) >= 4 and raw[1] != 126:
            n = ((raw[1] - 63) << 12) | ((raw[2] - 63) << 6) | (raw[3] - 63)
            pos = 4
        else:
            raise ValueError("Unsupported 6-byte graph6 size header.")
    else:
        n = raw[0] - 63
        pos = 1
    if n < 0:
        raise ValueError(f"Invalid graph6 vertex count {n}.")
    bits: list[int] = []
    for byte in raw[pos:]:
        val = byte - 63
        if val < 0 or val > 63:
            raise ValueError(f"Invalid graph6 byte {byte}.")
        for shift in range(5, -1, -1):
            bits.append((val >> shift) & 1)
    edges: list[tuple[int, int]] = []
    b_idx = 0
    for j in range(1, n):
        for i in range(j):
            if b_idx < len(bits) and bits[b_idx]:
                edges.append((i, j))
            b_idx += 1
    return n, edges


def encode_graph6(n: int, edges: Iterable[tuple[int, int]]) -> str:
    """Pure-Python exact graph6 encoder for n <= 62."""
    if n < 0 or n > 62:
        raise ValueError("encode_graph6 supports 0 <= n <= 62.")
    eset = {(min(u, v), max(u, v)) for u, v in edges if u != v}
    bits: list[int] = []
    for j in range(1, n):
        for i in range(j):
            bits.append(1 if (i, j) in eset else 0)
    while len(bits) % 6 != 0:
        bits.append(0)
    out = [chr(n + 63)]
    for k in range(0, len(bits), 6):
        val = 0
        for b in bits[k : k + 6]:
            val = (val << 1) | b
        out.append(chr(val + 63))
    return "".join(out)


@dataclass(frozen=True)
class GraphLieModel:
    """Dani-Mainkar 2-step nilpotent graph Lie algebra n_G = V + E over Z."""

    n: int
    edges: tuple[tuple[int, int], ...]
    tensor: IntegralStructureTensor
    name: str = ""

    @property
    def m(self) -> int:
        return len(self.edges)

    @property
    def dim(self) -> int:
        return self.n + self.m

    @property
    def v_indices(self) -> list[int]:
        return list(range(self.n))

    @property
    def e_indices(self) -> list[int]:
        return list(range(self.n, self.n + self.m))

    @property
    def non_isolated_vertices(self) -> list[int]:
        deg = [0] * self.n
        for u, v in self.edges:
            deg[u] += 1
            deg[v] += 1
        return [i for i in range(self.n) if deg[i] > 0]

    @property
    def isolated_vertices(self) -> list[int]:
        deg = [0] * self.n
        for u, v in self.edges:
            deg[u] += 1
            deg[v] += 1
        return [i for i in range(self.n) if deg[i] == 0]

    def adjacency_sets(self) -> list[set[int]]:
        adj = [set() for _ in range(self.n)]
        for u, v in self.edges:
            adj[u].add(v)
            adj[v].add(u)
        return adj


@dataclass(frozen=True)
class HypergraphLieModel:
    """2-step nilpotent k-Lie algebra g_H = V + E associated to a k-uniform simple hypergraph."""

    n: int
    k: int
    hyperedges: tuple[tuple[int, ...], ...]
    tensor: IntegralStructureTensor
    name: str = ""

    @property
    def m(self) -> int:
        return len(self.hyperedges)

    @property
    def dim(self) -> int:
        return self.n + self.m

    @property
    def v_indices(self) -> list[int]:
        return list(range(self.n))

    @property
    def e_indices(self) -> list[int]:
        return list(range(self.n, self.n + self.m))

    @property
    def non_isolated_vertices(self) -> list[int]:
        deg = [0] * self.n
        for he in self.hyperedges:
            for u in he:
                deg[u] += 1
        return [i for i in range(self.n) if deg[i] > 0]


def from_graph(
    n: int,
    edges: Iterable[tuple[int, int]],
    name: str = "",
) -> GraphLieModel:
    """Construct the exact integral Dani-Mainkar graph Lie algebra n_G(Z) = V_Z + E_Z."""
    canon = tuple(sorted({(min(int(u), int(v)), max(int(u), int(v))) for u, v in edges if int(u) != int(v)}))
    for u, v in canon:
        if u < 0 or v >= n:
            raise ValueError(f"Edge ({u}, {v}) out of range for n={n}.")
    m = len(canon)
    entries: dict[tuple[int, int, int], int] = {}
    for idx, (u, v) in enumerate(canon):
        e_id = n + idx
        entries[(u, v, e_id)] = 1
        entries[(v, u, e_id)] = -1
    grading = tuple([1] * n + [2] * m)
    basis_names = tuple([f"v{i}" for i in range(n)] + [f"e_{u}_{v}" for u, v in canon])
    tensor = IntegralStructureTensor(
        dim=n + m,
        arity=2,
        entries=entries,
        grading=grading,
        basis_names=basis_names,
        name=name or f"n_G(n={n},m={m})",
    )
    return GraphLieModel(n=n, edges=canon, tensor=tensor, name=name)


def from_graph6(g6: str, name: str = "") -> GraphLieModel:
    """Construct n_G(Z) directly from a graph6 string."""
    n, edges = decode_graph6(g6)
    return from_graph(n, edges, name=name or g6.strip())


def from_hypergraph(
    n: int,
    hyperedges: Iterable[Sequence[int]],
    k: int | None = None,
    name: str = "",
) -> HypergraphLieModel:
    """Construct the exact integral 2-step nilpotent k-Lie algebra g_H(Z) for a k-uniform hypergraph."""
    canon_set: set[tuple[int, ...]] = set()
    inferred_k = k
    for he in hyperedges:
        t = tuple(sorted(int(v) for v in he))
        if len(set(t)) != len(t):
            raise ValueError(f"Hyperedge {he} contains repeated vertices.")
        if inferred_k is None:
            inferred_k = len(t)
        elif len(t) != inferred_k:
            raise ValueError(f"Non-uniform hyperedge {he}: expected size {inferred_k}.")
        if any(v < 0 or v >= n for v in t):
            raise ValueError(f"Hyperedge {t} out of range for n={n}.")
        canon_set.add(t)
    if inferred_k is None:
        inferred_k = 3
    if inferred_k < 2:
        raise ValueError("Hypergraph uniformity k must be >= 2.")
    canon = tuple(sorted(canon_set))
    m = len(canon)
    entries: dict[tuple[int, ...], int] = {}
    for idx, he in enumerate(canon):
        e_id = n + idx
        for perm in itertools.permutations(he):
            entries[perm + (e_id,)] = _perm_sign(perm)
    grading = tuple([1] * n + [inferred_k] * m)
    basis_names = tuple([f"v{i}" for i in range(n)] + [f"e_{'_'.join(map(str, he))}" for he in canon])
    tensor = IntegralStructureTensor(
        dim=n + m,
        arity=inferred_k,
        entries=entries,
        grading=grading,
        basis_names=basis_names,
        name=name or f"g_H(n={n},k={inferred_k},m={m})",
    )
    return HypergraphLieModel(n=n, k=inferred_k, hyperedges=canon, tensor=tensor, name=name)


def heisenberg(m: int) -> IntegralStructureTensor:
    """Construct the (2m+1)-dimensional integral Heisenberg Lie algebra H_{2m+1}."""
    if m < 1:
        raise ValueError("Heisenberg parameter m must be >= 1.")
    dim = 2 * m + 1
    z = 2 * m
    entries: dict[tuple[int, int, int], int] = {}
    for i in range(m):
        entries[(i, m + i, z)] = 1
        entries[(m + i, i, z)] = -1
    grading = tuple([1] * (2 * m) + [2])
    names = tuple([f"x{i}" for i in range(m)] + [f"y{i}" for i in range(m)] + ["z"])
    return IntegralStructureTensor(dim=dim, arity=2, entries=entries, grading=grading, basis_names=names, name=f"H_{dim}")


def filiform(n: int) -> IntegralStructureTensor:
    """Construct the n-dimensional standard filiform Lie algebra L_n: [e_0, e_i] = e_{i+1} (1 <= i <= n-2)."""
    if n < 2:
        raise ValueError("Filiform dimension n must be >= 2.")
    entries: dict[tuple[int, int, int], int] = {}
    for i in range(1, n - 1):
        entries[(0, i, i + 1)] = 1
        entries[(i, 0, i + 1)] = -1
    names = tuple(f"e{i}" for i in range(n))
    return IntegralStructureTensor(dim=n, arity=2, entries=entries, basis_names=names, name=f"L_{n}")


def complete_graph(n: int) -> GraphLieModel:
    return from_graph(n, itertools.combinations(range(n), 2), name=f"K_{n}")


def cycle_graph(n: int) -> GraphLieModel:
    if n < 3:
        raise ValueError("Cycle C_n requires n >= 3.")
    return from_graph(n, [(i, (i + 1) % n) for i in range(n)], name=f"C_{n}")


def path_graph(n: int) -> GraphLieModel:
    return from_graph(n, [(i, i + 1) for i in range(max(n - 1, 0))], name=f"P_{n}")


def star_graph(r: int) -> GraphLieModel:
    """Star S_r = K_{1, r} on r + 1 vertices."""
    return from_graph(r + 1, [(0, i) for i in range(1, r + 1)], name=f"S_{r}")


def petersen_graph() -> GraphLieModel:
    """The 10-vertex, 15-edge Petersen graph (25-dim Dani-Mainkar algebra)."""
    outer = [(i, (i + 1) % 5) for i in range(5)]
    inner = [(5 + i, 5 + ((i + 2) % 5)) for i in range(5)]
    spokes = [(i, 5 + i) for i in range(5)]
    return from_graph(10, outer + inner + spokes, name="Petersen")


def paper4_twisted_zform(
    model: GraphLieModel,
    quad: tuple[int, int, int, int],
    d: int,
) -> IntegralStructureTensor:
    """Construct Paper 4's unified rational Z-form L_G(d) by applying
    (P_d \\oplus I_{n-4})^{-1} on `quad` (det P_d = d^2) and computing the exact
    Z-saturation of the mode-3 slice lattice in Lambda^2 Z^n via FLINT.

    `quad = (v0, v1, v2, v3)` may be given in either Paper 4's ordering
    (edges (v0,v1), (v2,v3), optional (v1,v3) and (v0,v2)) or standard
    path/cycle ordering v0-v1-v2-v3(-v0), which is normalized automatically.
    """
    if d < 1:
        raise ValueError("Twist parameter d must be >= 1.")
    n = model.n
    v0, v1, v2, v3 = quad
    if len({v0, v1, v2, v3}) != 4 or any(v < 0 or v >= n for v in quad):
        raise ValueError(f"Invalid 4-vertex quad {quad} for n={n}.")

    eset = set(model.edges)

    def _has(a: int, b: int) -> bool:
        return (a, b) in eset if a < b else (b, a) in eset

    # Normalize standard path/cycle order v0-v1-v2-v3(-v0) -> Paper 4 order (v0, v1, v3, v2)
    if _has(v0, v1) and _has(v2, v3) and _has(v1, v2) and not _has(v1, v3):
        v2, v3 = v3, v2

    # Build integer matrix G_d = d * (P_d \oplus I_{n-4})^{-1} in M_n(Z):
    #   P_d = [[d, 0, 0, 0], [0, 1, 0, 1], [0, 0, 0, -d], [-1, 0, 1, 0]]
    #   d * P_d^{-1} = [[1, 0, 0, 0], [0, d, 1, 0], [1, 0, 0, d], [0, 0, -1, 0]]
    # Scaling by d multiplies all wedge rows by d^2, leaving the Z-saturation invariant.
    q_idx = (v0, v1, v2, v3)
    m_block = (
        (1, 0, 0, 0),
        (0, d, 1, 0),
        (1, 0, 0, d),
        (0, 0, -1, 0),
    )
    G_d = [[d if i == j else 0 for j in range(n)] for i in range(n)]
    for a in range(4):
        ra = q_idx[a]
        for j in range(n):
            G_d[ra][j] = 0
        for b in range(4):
            G_d[ra][q_idx[b]] = m_block[a][b]

    # Exact transformed skew slices: (G_d^T E_{u,v} G_d)_{a,b} = G_d[u][a]*G_d[v][b] - G_d[v][a]*G_d[u][b]
    pairs = list(itertools.combinations(range(n), 2))
    raw_rows: list[list[int]] = [
        [G_d[u][a] * G_d[v][b] - G_d[v][a] * G_d[u][b] for a, b in pairs]
        for u, v in model.edges
    ]

    sat_rows = saturate_row_lattice_z(raw_rows)
    entries: dict[tuple[int, int, int], int] = {}
    for idx, row in enumerate(sat_rows):
        e_id = n + idx
        for (a, b), val in zip(pairs, row):
            if val != 0:
                entries[(a, b, e_id)] = val
                entries[(b, a, e_id)] = -val
    grading = tuple([1] * n + [2] * len(sat_rows))
    return IntegralStructureTensor(
        dim=n + len(sat_rows),
        arity=2,
        entries=entries,
        grading=grading,
        name=f"L_{model.name}({d})",
    )


def hypergraph_twisted_zform(
    hmodel: HypergraphLieModel,
    g_mat: Sequence[Sequence[int]],
    name: str = "",
) -> IntegralStructureTensor:
    """Construct an exact rational Z-form of a 3-uniform hypergraph 3-Lie algebra g_H(Z)
    by pulling back the mode-4 slices along an integer nonsingular matrix `g_mat` in M_n(Z)
    via Lambda^3(g_mat) and computing the exact Z-saturation in Lambda^3(Z^n) via FLINT.
    """
    if hmodel.k != 3:
        raise ValueError(f"hypergraph_twisted_zform requires k=3 (got k={hmodel.k}).")
    n = hmodel.n
    if len(g_mat) != n or any(len(row) != n for row in g_mat):
        raise ValueError(f"g_mat must be {n}x{n}.")
    triples = list(itertools.combinations(range(n), 3))
    raw_rows: list[list[int]] = []
    for u, v, w in hmodel.hyperedges:
        row: list[int] = []
        gu, gv, gw = g_mat[u], g_mat[v], g_mat[w]
        for a, b, c in triples:
            det3 = (
                gu[a] * (gv[b] * gw[c] - gv[c] * gw[b])
                - gu[b] * (gv[a] * gw[c] - gv[c] * gw[a])
                + gu[c] * (gv[a] * gw[b] - gv[b] * gw[a])
            )
            row.append(det3)
        raw_rows.append(row)

    sat_rows = saturate_row_lattice_z(raw_rows)
    entries: dict[tuple[int, ...], int] = {}
    for idx, row in enumerate(sat_rows):
        e_id = n + idx
        for (a, b, c), val in zip(triples, row):
            if val != 0:
                for perm in itertools.permutations((a, b, c)):
                    entries[perm + (e_id,)] = val * _perm_sign(perm)
    grading = tuple([1] * n + [3] * len(sat_rows))
    return IntegralStructureTensor(
        dim=n + len(sat_rows),
        arity=3,
        entries=entries,
        grading=grading,
        name=name or f"L_{hmodel.name}",
    )


def hypergraph_link_quad_twist(
    hmodel: HypergraphLieModel,
    quad: tuple[int, int, int, int],
    d: int,
) -> IntegralStructureTensor:
    """Embed Paper 4's scaled inverse matrix d*(P_d \\oplus I_{n-4})^{-1} on a 4-vertex quad
    inside a 3-uniform hypergraph (e.g. an induced {2K_2, P_4, C_4} in a vertex link) and Z-saturate.
    """
    if d < 1:
        raise ValueError("Twist parameter d must be >= 1.")
    n = hmodel.n
    if len(set(quad)) != 4 or any(v < 0 or v >= n for v in quad):
        raise ValueError(f"Invalid 4-vertex quad {quad} for n={n}.")
    m_block = (
        (1, 0, 0, 0),
        (0, d, 1, 0),
        (1, 0, 0, d),
        (0, 0, -1, 0),
    )
    g_mat = [[d if i == j else 0 for j in range(n)] for i in range(n)]
    for a in range(4):
        ra = quad[a]
        for j in range(n):
            g_mat[ra][j] = 0
        for b in range(4):
            g_mat[ra][quad[b]] = m_block[a][b]
    return hypergraph_twisted_zform(hmodel, g_mat, name=f"L_{hmodel.name}_quad({d})")


def hypergraph_disjoint_triple_twist(
    hmodel: HypergraphLieModel,
    sextuple: tuple[int, int, int, int, int, int],
    d: int,
) -> IntegralStructureTensor:
    """Embed a 6x6 nonsingular integer twist (det = d^3) on two disjoint triples
    (a0, a1, a2, b0, b1, b2) of a 3-uniform hypergraph and Z-saturate in Lambda^3(Z^n).
    """
    if d < 1:
        raise ValueError("Twist parameter d must be >= 1.")
    n = hmodel.n
    if len(set(sextuple)) != 6 or any(v < 0 or v >= n for v in sextuple):
        raise ValueError(f"Invalid 6-vertex sextuple {sextuple} for n={n}.")
    m6 = (
        (d, 0, 0, 1, 0, 0),
        (0, 1, 0, 0, 0, 0),
        (0, 0, d, 0, 1, 0),
        (0, 0, 0, 1, 0, 0),
        (0, 1, 0, 0, 0, d),
        (0, 0, 0, 0, -1, 0),
    )
    g_mat = [[d if i == j else 0 for j in range(n)] for i in range(n)]
    for a in range(6):
        ra = sextuple[a]
        for j in range(n):
            g_mat[ra][j] = 0
        for b in range(6):
            g_mat[ra][sextuple[b]] = m6[a][b]
    return hypergraph_twisted_zform(hmodel, g_mat, name=f"L_{hmodel.name}_2K3({d})")
