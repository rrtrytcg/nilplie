#!/usr/bin/env python3
"""Shared graph predicate registry for Necropotence / Meshugah v0.1.5.

Provides:
1. Pinned definitions for all 8 graph predicates (including n = 0, 1, 2 conventions
   and explicit separation of true twins, false twins, and general twins).
2. Two independent evaluators:
   - Primary: NetworkX-based (used by the enumeration engine).
   - Independent: pure-Python bitmask/adjacency evaluator directly on graph6 strings
     (zero NetworkX predicate calls; used for cross-checking and independent verification).
3. Hardcoded OEIS counts for base families (A000088, A001349, A000055) for n = 0..7.
"""

from __future__ import annotations

from collections import deque
from collections.abc import Callable, Iterable

import networkx as nx

# ---------------------------------------------------------------------------
# Pinned n = 0, 1, 2 boundary conventions (Article IV.1):
#   K_0 (n=0, empty):      connected=False, tree=False, bipartite=True,
#                          triangle_free=True, no_isolated=True,
#                          no_true_twins=True, no_false_twins=True, no_twins=True
#   K_1 (n=1, 1 vertex):   connected=True, tree=True, bipartite=True,
#                          triangle_free=True, no_isolated=False,
#                          no_true_twins=True, no_false_twins=True, no_twins=True
#   K_2 (n=2, 1 edge):     connected=True, tree=True, bipartite=True,
#                          triangle_free=True, no_isolated=True,
#                          no_true_twins=False, no_false_twins=True, no_twins=False
#   E_2 (n=2, 0 edges):    connected=False, tree=False, bipartite=True,
#                          triangle_free=True, no_isolated=False,
#                          no_true_twins=True, no_false_twins=False, no_twins=False
# ---------------------------------------------------------------------------

KNOWN_PREDICATES: tuple[str, ...] = (
    "connected",
    "no_true_twins",
    "no_false_twins",
    "no_twins",
    "no_isolated",
    "triangle_free",
    "bipartite",
    "tree",
)

# Hardcoded OEIS counts for simple unlabeled graphs on n = 0..7 vertices:
#   A000088 (all graphs), A001349 (connected graphs), A000055 (trees)
OEIS_EXACT_COUNTS: dict[frozenset[str], dict[int, int]] = {
    frozenset(): {0: 1, 1: 1, 2: 2, 3: 4, 4: 11, 5: 34, 6: 156, 7: 1044},
    frozenset({"connected"}): {0: 0, 1: 1, 2: 1, 3: 2, 4: 6, 5: 21, 6: 112, 7: 853},
    frozenset({"tree"}): {0: 0, 1: 1, 2: 1, 3: 1, 4: 2, 5: 3, 6: 6, 7: 11},
}

# Note on nauty's geng flags:
#   -c (connected), -t (triangle-free), -b (bipartite), -d1 (no_isolated).
#   geng has NO native flag for twin-freeness; no_true_twins / no_false_twins / no_twins
#   MUST be cross-checked via the independent pure-Python bitmask evaluator below.
GENG_SUPPORTED_FLAGS: dict[str, str] = {
    "connected": "-c",
    "triangle_free": "-t",
    "bipartite": "-b",
    "no_isolated": "-d1",
}


def expected_oeis_count(
    predicates: Iterable[str], vertex_mode: str, min_vertices: int, max_vertices: int
) -> int | None:
    """Return exact OEIS count for a base family over [min_vertices, max_vertices], or None."""
    key = frozenset(predicates)
    table = OEIS_EXACT_COUNTS.get(key)
    if table is None:
        return None
    if vertex_mode == "exact":
        return table.get(max_vertices)
    if vertex_mode == "cumulative":
        if min_vertices < 0 or max_vertices > 7 or min_vertices > max_vertices:
            return None
        return sum(table[n] for n in range(min_vertices, max_vertices + 1))
    return None


def oeis_superset_upper_bound(
    predicates: Iterable[str], vertex_mode: str, min_vertices: int, max_vertices: int
) -> int | None:
    """Return tightest known OEIS upper bound for an arbitrary predicate set."""
    pset = frozenset(predicates)
    for base in (frozenset({"tree"}), frozenset({"connected"}), frozenset()):
        if base.issubset(pset):
            return expected_oeis_count(base, vertex_mode, min_vertices, max_vertices)
    return None


# ===========================================================================
# Implementation A (Primary): NetworkX-based predicates
# ===========================================================================

def _nx_connected(G: nx.Graph) -> bool:
    return G.number_of_nodes() >= 1 and nx.is_connected(G)


def _nx_no_true_twins(G: nx.Graph) -> bool:
    closed = {u: frozenset(G.neighbors(u)) | {u} for u in G.nodes()}
    return len(set(closed.values())) == G.number_of_nodes()


def _nx_no_false_twins(G: nx.Graph) -> bool:
    opened = {u: frozenset(G.neighbors(u)) for u in G.nodes()}
    return len(set(opened.values())) == G.number_of_nodes()


def _nx_no_twins(G: nx.Graph) -> bool:
    return _nx_no_true_twins(G) and _nx_no_false_twins(G)


def _nx_no_isolated(G: nx.Graph) -> bool:
    return all(d >= 1 for _, d in G.degree())


def _nx_triangle_free(G: nx.Graph) -> bool:
    return all(t == 0 for t in nx.triangles(G).values())


def _nx_bipartite(G: nx.Graph) -> bool:
    return nx.is_bipartite(G)


def _nx_tree(G: nx.Graph) -> bool:
    return G.number_of_nodes() >= 1 and nx.is_tree(G)


NX_PREDICATES: dict[str, Callable[[nx.Graph], bool]] = {
    "connected": _nx_connected,
    "no_true_twins": _nx_no_true_twins,
    "no_false_twins": _nx_no_false_twins,
    "no_twins": _nx_no_twins,
    "no_isolated": _nx_no_isolated,
    "triangle_free": _nx_triangle_free,
    "bipartite": _nx_bipartite,
    "tree": _nx_tree,
}


# ===========================================================================
# Implementation B (Independent): Pure-Python graph6 + bitmask evaluator
# (Zero NetworkX predicate logic)
# ===========================================================================

def decode_graph6_bitmasks(g6: str) -> tuple[int, list[int]]:
    """Decode graph6 string (n <= 62, including '?' for K_0) into (n, adj_bitmasks)."""
    if not g6:
        raise ValueError("Empty graph6 string")
    n = ord(g6[0]) - 63
    if n < 0 or n > 62:
        raise ValueError(f"Unsupported graph6 order n={n}")
    bits: list[int] = []
    for ch in g6[1:]:
        v = ord(ch) - 63
        if v < 0 or v > 63:
            raise ValueError(f"Invalid graph6 character: {ch!r}")
        for shift in range(5, -1, -1):
            bits.append((v >> shift) & 1)
    adj = [0] * n
    idx = 0
    for j in range(1, n):
        for i in range(j):
            if idx < len(bits) and bits[idx]:
                adj[i] |= 1 << j
                adj[j] |= 1 << i
            idx += 1
    return n, adj


def encode_graph6_from_nx(G: nx.Graph) -> str:
    """Canonical graph6 string (handles n=0 as '?')."""
    if G.number_of_nodes() == 0:
        return "?"
    return nx.to_graph6_bytes(G, header=False).decode("ascii").strip()


def _bit_connected(n: int, adj: list[int]) -> bool:
    if n == 0:
        return False
    seen = 1
    q = deque([0])
    while q:
        u = q.popleft()
        nb = adj[u] & ~seen
        while nb:
            lsb = nb & -nb
            v = lsb.bit_length() - 1
            seen |= lsb
            q.append(v)
            nb ^= lsb
    return seen == (1 << n) - 1


def _bit_no_true_twins(n: int, adj: list[int]) -> bool:
    for u in range(n):
        cu = adj[u] | (1 << u)
        for v in range(u + 1, n):
            if cu == (adj[v] | (1 << v)):
                return False
    return True


def _bit_no_false_twins(n: int, adj: list[int]) -> bool:
    for u in range(n):
        au = adj[u]
        for v in range(u + 1, n):
            if au == adj[v]:
                return False
    return True


def _bit_no_twins(n: int, adj: list[int]) -> bool:
    return _bit_no_true_twins(n, adj) and _bit_no_false_twins(n, adj)


def _bit_no_isolated(n: int, adj: list[int]) -> bool:
    return all(adj[u] != 0 for u in range(n))


def _bit_triangle_free(n: int, adj: list[int]) -> bool:
    for u in range(n):
        nb = adj[u]
        while nb:
            lsb = nb & -nb
            v = lsb.bit_length() - 1
            if v > u and (adj[u] & adj[v]):
                return False
            nb ^= lsb
    return True


def _bit_bipartite(n: int, adj: list[int]) -> bool:
    color = [-1] * n
    for start in range(n):
        if color[start] != -1:
            continue
        color[start] = 0
        q = deque([start])
        while q:
            u = q.popleft()
            nb = adj[u]
            while nb:
                lsb = nb & -nb
                v = lsb.bit_length() - 1
                if color[v] == -1:
                    color[v] = 1 - color[u]
                    q.append(v)
                elif color[v] == color[u]:
                    return False
                nb ^= lsb
    return True


def _bit_tree(n: int, adj: list[int]) -> bool:
    if n == 0:
        return False
    edges = sum(m.bit_count() for m in adj) // 2
    return edges == n - 1 and _bit_connected(n, adj)


BITMASK_PREDICATES: dict[str, Callable[[int, list[int]], bool]] = {
    "connected": _bit_connected,
    "no_true_twins": _bit_no_true_twins,
    "no_false_twins": _bit_no_false_twins,
    "no_twins": _bit_no_twins,
    "no_isolated": _bit_no_isolated,
    "triangle_free": _bit_triangle_free,
    "bipartite": _bit_bipartite,
    "tree": _bit_tree,
}


def eval_all_predicates_bitmask(g6: str) -> list[str]:
    """Return sorted list of all predicates satisfied by graph6 string g6 (independent impl)."""
    n, adj = decode_graph6_bitmasks(g6)
    return sorted(name for name, fn in BITMASK_PREDICATES.items() if fn(n, adj))


def iter_atlas_graphs(
    predicates: Iterable[str],
    vertex_mode: str = "cumulative",
    min_vertices: int = 1,
    max_vertices: int = 7,
) -> Iterable[tuple[str, nx.Graph]]:
    """Yield (graph6, nx.Graph) from networkx.graph_atlas_g() matching bounds & predicates."""
    if max_vertices > 7 or min_vertices < 0 or min_vertices > max_vertices:
        raise ValueError(f"Atlas supports 0 <= min_vertices <= max_vertices <= 7 (got {min_vertices}..{max_vertices})")
    pred_list = list(predicates)
    for p in pred_list:
        if p not in NX_PREDICATES:
            raise ValueError(f"Unknown predicate: {p}")

    for G in nx.graph_atlas_g():
        n = G.number_of_nodes()
        if vertex_mode == "exact":
            if n != max_vertices:
                continue
        elif vertex_mode == "cumulative":
            if n < min_vertices or n > max_vertices:
                continue
        else:
            raise ValueError(f"Invalid vertex_mode: {vertex_mode}")

        if all(NX_PREDICATES[p](G) for p in pred_list):
            yield encode_graph6_from_nx(G), G


def self_test() -> dict[str, dict[int, int]]:
    """Verify:
    1. Pinned n = 0, 1, 2 boundary conventions.
    2. 100% agreement between NetworkX and pure-Python bitmask evaluators on all 1,253 atlas graphs.
    3. Exact OEIS counts for A000088, A001349, A000055 on n = 0..7.
    """
    atlas = nx.graph_atlas_g()
    assert len(atlas) == 1253, f"Unexpected atlas size: {len(atlas)}"

    # 1. Explicit boundary checks (K_0, K_1, K_2, E_2)
    boundary_expected = {
        "?": {"connected": False, "tree": False, "bipartite": True, "triangle_free": True,
              "no_isolated": True, "no_true_twins": True, "no_false_twins": True, "no_twins": True},
        "@": {"connected": True, "tree": True, "bipartite": True, "triangle_free": True,
              "no_isolated": False, "no_true_twins": True, "no_false_twins": True, "no_twins": True},
        "A_": {"connected": True, "tree": True, "bipartite": True, "triangle_free": True,
               "no_isolated": True, "no_true_twins": False, "no_false_twins": True, "no_twins": False},
        "A?": {"connected": False, "tree": False, "bipartite": True, "triangle_free": True,
               "no_isolated": False, "no_true_twins": True, "no_false_twins": False, "no_twins": False},
    }
    for g6, exp in boundary_expected.items():
        n, adj = decode_graph6_bitmasks(g6)
        for pname, expected_val in exp.items():
            got = BITMASK_PREDICATES[pname](n, adj)
            assert got == expected_val, f"Boundary mismatch on {g6} for {pname}: got {got}, expected {expected_val}"

    # 2. Cross-check all 1,253 atlas graphs across all 8 predicates
    counts: dict[str, dict[int, int]] = {
        k: {n: 0 for n in range(8)}
        for k in ["all", "connected", "tree", "no_twins", "no_true_twins", "no_false_twins",
                  "connected+no_twins", "connected+no_true_twins", "connected+no_false_twins"]
    }
    for G in atlas:
        n = G.number_of_nodes()
        g6 = encode_graph6_from_nx(G)
        bn, adj = decode_graph6_bitmasks(g6)
        assert bn == n
        res_nx = {p: NX_PREDICATES[p](G) for p in KNOWN_PREDICATES}
        res_bit = {p: BITMASK_PREDICATES[p](bn, adj) for p in KNOWN_PREDICATES}
        assert res_nx == res_bit, f"Evaluator disagreement on {g6}: nx={res_nx} vs bit={res_bit}"

        counts["all"][n] += 1
        for p in ("connected", "tree", "no_twins", "no_true_twins", "no_false_twins"):
            if res_nx[p]:
                counts[p][n] += 1
        if res_nx["connected"] and res_nx["no_twins"]:
            counts["connected+no_twins"][n] += 1
        if res_nx["connected"] and res_nx["no_true_twins"]:
            counts["connected+no_true_twins"][n] += 1
        if res_nx["connected"] and res_nx["no_false_twins"]:
            counts["connected+no_false_twins"][n] += 1

    # 3. OEIS checks
    assert counts["all"] == OEIS_EXACT_COUNTS[frozenset()], counts["all"]
    assert counts["connected"] == OEIS_EXACT_COUNTS[frozenset({"connected"})], counts["connected"]
    assert counts["tree"] == OEIS_EXACT_COUNTS[frozenset({"tree"})], counts["tree"]
    return counts


if __name__ == "__main__":
    table = self_test()
    print("predicates.py self-test PASSED (1,253 atlas graphs cross-checked, OEIS A000088/A001349/A000055 exact).")
    for name, row in table.items():
        vals = ", ".join(f"{n}:{row[n]}" for n in range(8))
        print(f"  {name:<24} -> {vals}")
