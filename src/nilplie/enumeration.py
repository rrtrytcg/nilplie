"""Streaming graph and k-uniform hypergraph enumeration via nauty (geng / genbg)
with OEIS-verified exact built-in fallbacks (NetworkX graph atlas for |V| <= 7 and
igraph/bliss canonical labeling for |V| = 8 and k-uniform hypergraphs).

All enumeration is exact and deterministic (zero floating-point arithmetic).
"""

from __future__ import annotations

import itertools
import shutil
import subprocess
from collections.abc import Iterator, Sequence
from pathlib import Path

import igraph as ig
import networkx as nx

from nilplie.constructors import decode_graph6, encode_graph6

# Exact OEIS A000088 (all simple graphs) and A001349 (connected simple graphs)
OEIS_ALL_GRAPHS: dict[int, int] = {
    0: 1,
    1: 1,
    2: 2,
    3: 4,
    4: 11,
    5: 34,
    6: 156,
    7: 1044,
    8: 12346,
}

OEIS_CONNECTED_GRAPHS: dict[int, int] = {
    0: 0,
    1: 1,
    2: 1,
    3: 2,
    4: 6,
    5: 21,
    6: 112,
    7: 853,
    8: 11117,
}

# Exact OEIS A000665 (non-isomorphic 3-uniform simple hypergraphs on n vertices)
OEIS_3UNIFORM_HYPERGRAPHS: dict[int, int] = {
    0: 1,
    1: 1,
    2: 1,
    3: 2,
    4: 5,
    5: 34,
    6: 2136,
}


def find_nauty_tool(name: str, explicit_bin: str | Path | None = None) -> str | None:
    """Locate a nauty CLI binary (`geng` or `genbg`) via explicit path or PATH."""
    if explicit_bin is not None:
        p = Path(explicit_bin)
        if not p.exists():
            raise FileNotFoundError(f"Explicit nauty binary not found: {p}")
        return str(p)
    return shutil.which(name) or shutil.which(f"{name}.exe")


def encode_hypergraph_canon(
    n: int,
    hyperedges: Sequence[Sequence[int]],
    k: int = 3,
) -> str:
    """Encode a k-uniform simple hypergraph as an unambiguous canonical ASCII string.

    Format: `H<k>:<n>:<v0-v1-...>;<u0-u1-...>` (empty edge list -> `H<k>:<n>:`).
    """
    canon = sorted({tuple(sorted(int(v) for v in he)) for he in hyperedges})
    body = ";".join("-".join(str(v) for v in he) for he in canon)
    return f"H{k}:{n}:{body}"


def decode_hypergraph_canon(spec: str) -> tuple[int, int, tuple[tuple[int, ...], ...]]:
    """Decode `H<k>:<n>:<edge1>;<edge2>` back into `(k, n, hyperedges)`."""
    parts = spec.strip().split(":", 2)
    if len(parts) != 3 or not parts[0].startswith("H"):
        raise ValueError(f"Invalid hypergraph canonical spec: {spec!r}")
    k = int(parts[0][1:])
    n = int(parts[1])
    body = parts[2]
    if not body:
        return k, n, ()
    edges = tuple(tuple(int(x) for x in item.split("-")) for item in body.split(";"))
    return k, n, edges


def decode_bipartite_graph6_to_hypergraph(
    g6: str,
    n_vertices: int,
    n_edges: int,
    k: int = 3,
) -> tuple[tuple[int, ...], ...] | None:
    """Decode a bipartite incidence graph from `nauty/genbg` (`n1 = n_vertices`, `n2 = n_edges`)
    into a canonical k-uniform simple hypergraph.

    Returns `None` if any hyperedge vertex does not have exact degree `k`, if any edge lies
    within one bipartition class, or if two hyperedge vertices share the exact same vertex
    neighborhood (twin hyperedges / multihyperedges).
    """
    total_n, edges = decode_graph6(g6)
    if total_n != n_vertices + n_edges:
        raise ValueError(
            f"Bipartite graph6 vertex count mismatch: expected {n_vertices + n_edges}, got {total_n}."
        )
    inc: list[list[int]] = [[] for _ in range(n_edges)]
    for u, v in edges:
        if u < n_vertices <= v:
            inc[v - n_vertices].append(u)
        elif v < n_vertices <= u:
            inc[u - n_vertices].append(v)
        else:
            return None  # Non-bipartite edge

    hyperedges: set[tuple[int, ...]] = set()
    for verts in inc:
        if len(verts) != k:
            return None
        he = tuple(sorted(verts))
        if he in hyperedges:
            return None  # Duplicate (twin) hyperedge rejected
        hyperedges.add(he)
    return tuple(sorted(hyperedges))


def _is_connected_edges(n: int, edges: Sequence[tuple[int, int]]) -> bool:
    if n == 0:
        return False
    if n == 1:
        return True
    adj = [0] * n
    for u, v in edges:
        adj[u] |= 1 << v
        adj[v] |= 1 << u
    seen = 1
    stack = [0]
    while stack:
        u = stack.pop()
        nb = adj[u] & ~seen
        while nb:
            lsb = nb & -nb
            v = lsb.bit_length() - 1
            seen |= lsb
            stack.append(v)
            nb ^= lsb
    return seen == (1 << n) - 1


def _is_triangle_free_edges(n: int, edges: Sequence[tuple[int, int]]) -> bool:
    adj = [0] * n
    for u, v in edges:
        adj[u] |= 1 << v
        adj[v] |= 1 << u
    return all((adj[u] & adj[v]) == 0 for u, v in edges)


def _is_bipartite_edges(n: int, edges: Sequence[tuple[int, int]]) -> bool:
    adj: list[list[int]] = [[] for _ in range(n)]
    for u, v in edges:
        adj[u].append(v)
        adj[v].append(u)
    color = [-1] * n
    for start in range(n):
        if color[start] != -1:
            continue
        color[start] = 0
        stack = [start]
        while stack:
            u = stack.pop()
            for v in adj[u]:
                if color[v] == -1:
                    color[v] = 1 - color[u]
                    stack.append(v)
                elif color[v] == color[u]:
                    return False
    return True


def _stream_n8_igraph_fallback() -> Iterator[tuple[str, list[tuple[int, int]]]]:
    """Exact OEIS A000088 (12,346 graphs) n = 8 enumerator extending the 1,044 atlas n = 7
    graphs via C-level igraph/bliss canonical permutations.
    """
    g7_list = [G for G in nx.graph_atlas_g() if G.number_of_nodes() == 7]
    seen: set[tuple[tuple[int, int], ...]] = set()
    for G in g7_list:
        nodes = sorted(G.nodes())
        idx = {v: i for i, v in enumerate(nodes)}
        base_e = [(idx[u], idx[v]) for u, v in G.edges()]
        for mask in range(128):
            e8 = base_e + [(u, 7) for u in range(7) if (mask >> u) & 1]
            ig_g = ig.Graph(8, e8)
            perm = ig_g.canonical_permutation()
            canon_e = tuple(sorted(ig_g.permute_vertices(perm).get_edgelist()))
            if canon_e not in seen:
                seen.add(canon_e)
                yield encode_graph6(8, canon_e), list(canon_e)


def stream_geng(
    n: int,
    *,
    min_edges: int | None = None,
    max_edges: int | None = None,
    connected: bool = False,
    triangle_free: bool = False,
    bipartite: bool = False,
    geng_bin: str | Path | None = None,
    fallback: bool = True,
) -> Iterator[tuple[str, list[tuple[int, int]]]]:
    """Stream non-isomorphic simple graphs on `n` vertices as `(graph6, edges)`.

    Uses `nauty/geng` via streaming subprocess stdout when available (either via `geng_bin`
    or PATH). When `geng` is unavailable and `fallback=True`, uses the exact NetworkX graph
    atlas for `0 <= n <= 7` and exact `igraph/bliss` canonical generation for `n = 8`.
    """
    if n < 0:
        raise ValueError(f"Vertex count n must be >= 0 (got {n}).")
    max_possible = n * (n - 1) // 2
    lo = 0 if min_edges is None else max(0, int(min_edges))
    hi = max_possible if max_edges is None else min(max_possible, int(max_edges))
    if lo > hi:
        return

    tool = find_nauty_tool("geng", geng_bin)
    if tool is not None and n >= 1:
        cmd = [tool, "-q"]
        if connected:
            cmd.append("-c")
        if triangle_free:
            cmd.append("-t")
        if bipartite:
            cmd.append("-b")
        cmd.append(str(n))
        if min_edges is not None or max_edges is not None:
            cmd.append(f"{lo}:{hi}")
        with subprocess.Popen(cmd, stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True) as proc:
            assert proc.stdout is not None
            for raw_line in proc.stdout:
                g6 = raw_line.strip()
                if not g6:
                    continue
                dec_n, edges = decode_graph6(g6)
                if dec_n != n:
                    raise RuntimeError(f"geng returned graph on {dec_n} vertices (expected {n}).")
                yield g6, edges
            stderr_out = proc.stderr.read() if proc.stderr is not None else ""
            rc = proc.wait()
            if rc != 0:
                raise RuntimeError(f"geng exited with code {rc}: {stderr_out.strip()}")
        return

    if not fallback:
        raise RuntimeError("nauty 'geng' binary not found and fallback=False.")
    if n > 8:
        raise RuntimeError(f"Built-in fallback supports n <= 8; install nauty 'geng' for n = {n}.")

    if n <= 7:
        source: Iterator[tuple[str, list[tuple[int, int]]]] = (
            (
                encode_graph6(
                    n,
                    [
                        (idx[u], idx[v])
                        for u, v in G.edges()
                    ],
                ),
                sorted(
                    (min(idx[u], idx[v]), max(idx[u], idx[v]))
                    for u, v in G.edges()
                ),
            )
            for G in nx.graph_atlas_g()
            if G.number_of_nodes() == n
            for idx in ({v: i for i, v in enumerate(sorted(G.nodes()))},)
        )
    else:
        source = _stream_n8_igraph_fallback()

    for g6, edges in source:
        m = len(edges)
        if m < lo or m > hi:
            continue
        if connected and not _is_connected_edges(n, edges):
            continue
        if triangle_free and not _is_triangle_free_edges(n, edges):
            continue
        if bipartite and not _is_bipartite_edges(n, edges):
            continue
        yield g6, edges


def _enum_k_uniform_igraph_fallback(
    n: int,
    max_m: int,
    k: int = 3,
) -> dict[int, list[tuple[tuple[int, ...], ...]]]:
    """Exact non-isomorphic k-uniform simple hypergraphs on `n` vertices for edge counts `0..max_m`
    via level-by-level canonical bipartite incidence graphs (`color=[0]*n + [1]*m`) in igraph/bliss.
    """
    tuples_k = list(itertools.combinations(range(n), k))
    cap = min(max_m, len(tuples_k))
    by_m: dict[int, list[tuple[tuple[int, ...], ...]]] = {0: [()]}
    for m in range(1, cap + 1):
        seen: set[tuple[tuple[int, int], ...]] = set()
        level: list[tuple[tuple[int, ...], ...]] = []
        colors = [0] * n + [1] * m
        for prev in by_m[m - 1]:
            pset = set(prev)
            for t in tuples_k:
                if t in pset:
                    continue
                cand = prev + (t,)
                b_edges = [(v, n + idx) for idx, he in enumerate(cand) for v in he]
                ig_g = ig.Graph(n + m, b_edges)
                perm = ig_g.canonical_permutation(color=colors)
                key = tuple(sorted(ig_g.permute_vertices(perm).get_edgelist()))
                if key not in seen:
                    seen.add(key)
                    level.append(tuple(sorted(cand)))
        by_m[m] = level
    return by_m


def stream_genbg_k_uniform(
    n: int,
    m: int,
    *,
    k: int = 3,
    genbg_bin: str | Path | None = None,
    fallback: bool = True,
) -> Iterator[tuple[str, tuple[tuple[int, ...], ...]]]:
    """Stream all non-isomorphic k-uniform simple hypergraphs on `n` vertices and `m` hyperedges
    as `(canonical_id, hyperedges)`.

    When `nauty/genbg` is available (`genbg_bin` or PATH), streams bipartite incidence graphs via
    `genbg -q -d0:<k> -D<m>:<k> <n> <m>` and filters out duplicate (twin) hyperedge neighborhoods
    through `decode_bipartite_graph6_to_hypergraph`. When `genbg` is unavailable and
    `fallback=True`, uses exact `igraph/bliss` bipartite canonicalization.
    """
    if n < 0 or m < 0 or k < 2:
        raise ValueError(f"Invalid hypergraph parameters: n={n}, m={m}, k={k}.")
    if m == 0:
        yield encode_hypergraph_canon(n, (), k=k), ()
        return
    max_edges = len(list(itertools.combinations(range(n), k))) if n >= k else 0
    if m > max_edges:
        return

    tool = find_nauty_tool("genbg", genbg_bin)
    if tool is not None:
        # Side 1 = n vertices (degree 0..m), Side 2 = m hyperedges (uniform degree k)
        cmd = [tool, "-q", f"-d0:{k}", f"-D{m}:{k}", str(n), str(m)]
        with subprocess.Popen(cmd, stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True) as proc:
            assert proc.stdout is not None
            for raw_line in proc.stdout:
                g6 = raw_line.strip()
                if not g6:
                    continue
                he = decode_bipartite_graph6_to_hypergraph(g6, n, m, k=k)
                if he is None:
                    continue
                yield encode_hypergraph_canon(n, he, k=k), he
            stderr_out = proc.stderr.read() if proc.stderr is not None else ""
            rc = proc.wait()
            if rc != 0:
                raise RuntimeError(f"genbg exited with code {rc}: {stderr_out.strip()}")
        return

    if not fallback:
        raise RuntimeError("nauty 'genbg' binary not found and fallback=False.")

    by_m = _enum_k_uniform_igraph_fallback(n, max_m=m, k=k)
    for he in by_m.get(m, []):
        yield encode_hypergraph_canon(n, he, k=k), he


def stream_k_uniform_range(
    n: int,
    min_edges: int = 0,
    max_edges: int | None = None,
    *,
    k: int = 3,
    genbg_bin: str | Path | None = None,
    fallback: bool = True,
) -> Iterator[tuple[str, tuple[tuple[int, ...], ...]]]:
    """Stream non-isomorphic k-uniform simple hypergraphs on `n` vertices across edge counts
    `min_edges <= m <= max_edges` (computing all levels in one pass when using the built-in fallback).
    """
    max_possible = len(list(itertools.combinations(range(n), k))) if n >= k else 0
    lo = max(0, int(min_edges))
    hi = max_possible if max_edges is None else min(max_possible, int(max_edges))
    if lo > hi:
        return

    tool = find_nauty_tool("genbg", genbg_bin)
    if tool is not None:
        for m in range(lo, hi + 1):
            yield from stream_genbg_k_uniform(n, m, k=k, genbg_bin=tool, fallback=False)
        return

    if not fallback:
        raise RuntimeError("nauty 'genbg' binary not found and fallback=False.")

    by_m = _enum_k_uniform_igraph_fallback(n, max_m=hi, k=k)
    for m in range(lo, hi + 1):
        for he in by_m.get(m, []):
            yield encode_hypergraph_canon(n, he, k=k), he
