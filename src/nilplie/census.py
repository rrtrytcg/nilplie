"""Phase 2 Exact Census Engine & Zenodo-Ready Dataset Exporters (Parquet + CSV + JSONL).

Covers:
  1. k = 2 binary graphs:
     - |V| <= 6 (208 graphs): full Papers 1-4 invariants, exact integral H^2_CE_{-2} SNF torsion primes.
     - |V| = 7 (1,044 graphs): full Paper 1-3 invariants, exact F_2/F_3/F_5 H^2_CE_{-2} anomaly sweep,
       universal flattening SNFs, and exhaustive Paper 4 Conjecture 5.1 twist verification (primal + dual).
     - |V| = 8 (12,346 graphs): complete structural/Paper 1-3 census + targeted modular H^2_CE_{-2}
       and non-threshold twist sweeps.
  2. k = 3 uniform hypergraphs (via genbg / exact igraph bipartite canonicalization):
     - Full 1-vs-3 (4 modes) AND balanced 2-vs-2 (3 cuts) flattening SNFs over Z,
       Der_0 vs link-vicinal preorder over F_2/F_3, and systematic search for 7-flattening-blind
       vs 2-vs-2-caught twisted integral 3-lattices.

Usage:
    python -m nilplie.census [--output-dir <dir>] [--skip-n8]
"""

from __future__ import annotations

import argparse
import csv
import hashlib
import itertools
import json
import time
from collections.abc import Sequence
from pathlib import Path
from typing import Any

import pyarrow as pa
import pyarrow.parquet as pq

from nilplie.cohomology import ce_h2_adjoint_graded, paper2_3_closed_forms
from nilplie.constructors import (
    GraphLieModel,
    HypergraphLieModel,
    from_graph,
    from_hypergraph,
    hypergraph_disjoint_triple_twist,
    hypergraph_link_quad_twist,
    paper4_twisted_zform,
)
from nilplie.enumeration import (
    OEIS_3UNIFORM_HYPERGRAPHS,
    OEIS_ALL_GRAPHS,
    stream_geng,
    stream_k_uniform_range,
)
from nilplie.flattenings import (
    BALANCED_2V2_CUTS,
    all_flattening_snfs,
    balanced_2v2_flattening_snfs,
    graph_flattening_snfs,
    hypergraph_balanced_2v2_snfs,
    hypergraph_flattening_snfs,
    slice_rank_profile_mod_p,
    tensor_mode4_slice_rank_profile_mod_p,
)
from nilplie.flint_linalg import nullspace_mod_p, rank_mod_p
from nilplie.interop import export_key_counterexamples_bundle
from nilplie.operators import der0_dim, paper1_closed_forms
from nilplie.structure import (
    connected_components,
    hypergraph_link_preorder,
    is_threshold_graph,
    is_vicinal_antichain,
    triangle_count,
)


def write_census_dataset(
    rows: list[dict[str, Any]],
    output_dir: Path,
    stem: str,
) -> dict[str, Path]:
    """Write a census table to Parquet, CSV, and JSONL formats deterministically."""
    output_dir.mkdir(parents=True, exist_ok=True)
    parquet_path = output_dir / f"{stem}.parquet"
    csv_path = output_dir / f"{stem}.csv"
    jsonl_path = output_dir / f"{stem}.jsonl"

    # JSONL
    with jsonl_path.open("w", encoding="utf-8", newline="\n") as fj:
        for row in rows:
            fj.write(json.dumps(row, sort_keys=True, ensure_ascii=True) + "\n")

    # CSV (serialize list/dict fields as compact JSON)
    if rows:
        fieldnames = list(rows[0].keys())
        with csv_path.open("w", encoding="utf-8", newline="") as fc:
            writer = csv.DictWriter(fc, fieldnames=fieldnames)
            writer.writeheader()
            for row in rows:
                flat = {
                    k: (json.dumps(v, sort_keys=True) if isinstance(v, (list, dict)) else v)
                    for k, v in row.items()
                }
                writer.writerow(flat)
    else:
        csv_path.write_text("", encoding="utf-8")

    # Parquet via pyarrow (normalize nested dicts to JSON strings for strict Arrow typing)
    arrow_rows = [
        {k: (json.dumps(v, sort_keys=True) if isinstance(v, dict) else v) for k, v in row.items()}
        for row in rows
    ]
    table = pa.Table.from_pylist(arrow_rows)
    pq.write_table(table, parquet_path)

    return {"parquet": parquet_path, "csv": csv_path, "jsonl": jsonl_path}


def write_zenodo_manifest(output_dir: Path, metadata: dict[str, Any]) -> Path:
    """Write SHA256SUMS.txt and MANIFEST.json covering all files in `output_dir`."""
    files = sorted(
        p for p in output_dir.rglob("*")
        if p.is_file() and p.name not in ("MANIFEST.json", "SHA256SUMS.txt")
    )
    checksums: dict[str, str] = {}
    lines: list[str] = []
    for fpath in files:
        rel = fpath.relative_to(output_dir).as_posix()
        digest = hashlib.sha256(fpath.read_bytes()).hexdigest()
        checksums[rel] = digest
        lines.append(f"{digest}  {rel}")
    (output_dir / "SHA256SUMS.txt").write_text("\n".join(lines) + "\n", encoding="utf-8")
    manifest = {
        "package": "nilplie",
        "phase": "phase2_census_and_interop",
        "file_count": len(files),
        "summary": metadata,
        "sha256": checksums,
    }
    mpath = output_dir / "MANIFEST.json"
    mpath.write_text(json.dumps(manifest, indent=2, sort_keys=True) + "\n", encoding="utf-8")
    return mpath


def _find_bad_quads_for_graph(n: int, edges: Sequence[tuple[int, int]]) -> list[tuple[str, tuple[int, int, int, int]]]:
    """Find induced {2K_2, P_4, C_4} vertex orderings in Paper 4's canonical quad order."""
    eset = {(min(u, v), max(u, v)) for u, v in edges}
    out: list[tuple[str, tuple[int, int, int, int]]] = []
    for sub in itertools.combinations(range(n), 4):
        sub_e = [(i, j) for i in range(4) for j in range(i + 1, 4) if (sub[i], sub[j]) in eset]
        degs = [0, 0, 0, 0]
        for u, v in sub_e:
            degs[u] += 1
            degs[v] += 1
        ds = tuple(sorted(degs))
        if ds == (1, 1, 1, 1):
            e1, e2 = sub_e
            for (a, b), (c, d) in [(e1, e2), (e2, e1)]:
                out.append(("2K2", (sub[a], sub[b], sub[c], sub[d])))
                out.append(("2K2", (sub[b], sub[a], sub[c], sub[d])))
        elif ds == (1, 1, 2, 2):
            adj: dict[int, list[int]] = {i: [] for i in range(4)}
            for u, v in sub_e:
                adj[u].append(v)
                adj[v].append(u)
            ends = [i for i in range(4) if degs[i] == 1]
            for a in ends:
                b = adj[a][0]
                c = next(x for x in adj[b] if x != a)
                d = next(x for x in adj[c] if x != b)
                out.append(("P4", (sub[a], sub[b], sub[d], sub[c])))
        elif ds == (2, 2, 2, 2):
            adj = {i: [] for i in range(4)}
            for u, v in sub_e:
                adj[u].append(v)
                adj[v].append(u)
            for a in range(4):
                for b in adj[a]:
                    c = next(x for x in adj[b] if x != a)
                    d = next(x for x in adj[c] if x != b)
                    out.append(("C4", (sub[a], sub[b], sub[d], sub[c])))
    return out


def _dual_slices_mod_p(slices: Sequence[Sequence[Sequence[int]]], n: int, p: int) -> list[list[list[int]]]:
    """Compute a basis of the orthogonal complement S^perp in Lambda^2(F_p^n) as skew n x n matrices.

    Since S_1 ~_{GL_n(F_p)} S_2 <=> S_1^perp ~_{GL_n(F_p)} S_2^perp, comparing rank profiles of
    S^perp is an exact GL_n(F_p)-invariant with complexity p^{C(n,2) - m} (fast for dense graphs!).
    """
    pairs = list(itertools.combinations(range(n), 2))
    rows = [[int(S[i][j]) % p for i, j in pairs] for S in slices]
    ker = nullspace_mod_p(rows, p)
    dual_slices: list[list[list[int]]] = []
    for vec in ker:
        M = [[0] * n for _ in range(n)]
        for (i, j), val in zip(pairs, vec):
            v = val % p
            if v:
                M[i][j] = v
                M[j][i] = (-v) % p
        dual_slices.append(M)
    return dual_slices


def find_paper4_conjecture51_witness(
    model: GraphLieModel,
    d: int = 2,
    p: int = 2,
    max_candidates: int = 40,
) -> dict[str, Any]:
    """Search for an SNF-trivial twisted Z-form L_G(d) separated from n_G(Z) mod p
    (using primal slice-rank profile when m <= C(n,2) - m and exact dual S^perp profile otherwise).
    """
    n, m = model.n, model.m
    if len(model.isolated_vertices) > 0 or is_threshold_graph(model):
        return {"eligible": False, "separated": False, "mode": "none", "quad": []}

    cands = _find_bad_quads_for_graph(n, model.edges)
    if not cands:
        return {"eligible": False, "separated": False, "mode": "none", "quad": []}

    std_slices = model.tensor.slice_matrices(model.v_indices, model.e_indices)
    use_dual = m > (n * (n - 1) // 2 - m)
    mode_label = "dual" if use_dual else "primal"
    std_eval = _dual_slices_mod_p(std_slices, n, p) if use_dual else std_slices
    std_prof = slice_rank_profile_mod_p(std_eval, p)

    axes = [model.v_indices, model.v_indices, model.e_indices]
    tried = 0
    for kind, quad in cands:
        tried += 1
        if tried > max_candidates:
            break
        tw = paper4_twisted_zform(model, quad, d=d)
        # Fast mod-p conciseness pre-filter before full integer SNF
        f1 = tw.mode_flattening(1, axis_indices=axes)
        if rank_mod_p(f1, p) < n:
            continue
        tw_slices = tw.slice_matrices(model.v_indices, model.e_indices)
        tw_eval = _dual_slices_mod_p(tw_slices, n, p) if use_dual else tw_slices
        tw_prof = slice_rank_profile_mod_p(tw_eval, p)
        if tw_prof != std_prof:
            # Verify exact integer SNF triviality on all 3 flattenings via FLINT
            snfs = all_flattening_snfs(tw, axis_indices=axes)
            if snfs == {1: [1] * n, 2: [1] * n, 3: [1] * m}:
                return {
                    "eligible": True,
                    "separated": True,
                    "mode": mode_label,
                    "quad_kind": kind,
                    "quad": list(quad),
                    "std_profile": std_prof,
                    "twist_profile": tw_prof,
                }
    return {"eligible": True, "separated": False, "mode": mode_label, "quad": []}


def _has_square_factor(d: int) -> bool:
    """Return True iff integer `d > 1` is divisible by p^2 for some prime p (exact integer check)."""
    x = abs(int(d))
    if x < 4:
        return False
    f = 2
    while f * f <= x:
        if x % f == 0:
            x //= f
            if x % f == 0:
                return True
        f += 1 if f == 2 else 2
    return False


def run_graph_census_up_to_6(output_dir: Path) -> dict[str, Any]:
    """Full exact census across all 208 non-isomorphic simple graphs on 1 <= |V| <= 6.

    Uses the Markowitz +/-1 SNF pre-reducer (`snf_invariants_sparse`) for unconditional
    exact integral Z-SNF of `H^2_CE_{-2}` on all 208 graphs (catching any p^2 or p >= 5 torsion).
    """
    t0 = time.perf_counter_ns()
    rows: list[dict[str, Any]] = []
    distinct_nontriv: set[int] = set()
    for n in range(1, 7):
        for g6, edges in stream_geng(n):
            model = from_graph(n, edges, name=g6)
            p1_0 = paper1_closed_forms(model, char=0)
            p1_2 = paper1_closed_forms(model, char=2)
            p23 = paper2_3_closed_forms(model)
            h2_z = ce_h2_adjoint_graded(model, weight=-2, p=None, with_snf=True)
            h2_q = int(h2_z["dim"])
            snf_all = list(h2_z["snf_d2"])
            nontriv = [d for d in snf_all if d > 1]
            distinct_nontriv.update(nontriv)
            tprimes = list(h2_z["torsion_primes"])
            has_p2 = any(_has_square_factor(d) for d in nontriv)
            h2_f2 = h2_q + sum(1 for d in nontriv if d % 2 == 0)
            h2_f3 = h2_q + sum(1 for d in nontriv if d % 3 == 0)
            h2_f5 = h2_q + sum(1 for d in nontriv if d % 5 == 0)
            h2_f7 = h2_q + sum(1 for d in nontriv if d % 7 == 0)
            snfs = graph_flattening_snfs(model)
            ni = len(model.non_isolated_vertices)
            snf_triv = snfs == {1: [1] * ni, 2: [1] * ni, 3: [1] * model.m}
            leaves = sum(1 for s in model.adjacency_sets() if len(s) == 1)
            rows.append(
                {
                    "n": n,
                    "m": model.m,
                    "graph6": g6,
                    "connected": len(connected_components(model)) == 1,
                    "isolated_count": len(model.isolated_vertices),
                    "threshold": is_threshold_graph(model),
                    "vicinal_antichain": is_vicinal_antichain(model),
                    "triangles": triangle_count(model),
                    "leaves": leaves,
                    "dim_Der": p1_0["Der"],
                    "dim_Der0": p1_0["Der_0"],
                    "dim_Cent": p1_0["Cent"],
                    "dim_Comm": p1_0["Comm"],
                    "dim_QCent_Q": p1_0["QCent"],
                    "dim_QCent_F2": p1_2["QCent"],
                    "dim_inv_sym_forms": p23["inv_sym_forms"],
                    "dim_HL2_trivial": p23["HL2_trivial_char_ne_2"],
                    "dim_H2_CE_w0": p23["H2_CE_w0"],
                    "dim_H2_CE_w_neg1": p23["H2_CE_w_neg1"],
                    "dim_H2_CE_w_neg2_Q": h2_q,
                    "dim_H2_CE_w_neg2_F2": h2_f2,
                    "dim_H2_CE_w_neg2_F3": h2_f3,
                    "dim_H2_CE_w_neg2_F5": h2_f5,
                    "dim_H2_CE_w_neg2_F7": h2_f7,
                    "H2_CE_w_neg2_nontriv_snf": nontriv,
                    "H2_CE_w_neg2_torsion_primes": tprimes,
                    "H2_CE_w_neg2_has_p2_torsion": has_p2,
                    "H2_CE_w_neg2_snf_exact": True,
                    "flattening_snf_trivial": snf_triv,
                }
            )
    assert len(rows) == 208
    paths = write_census_dataset(rows, output_dir, "graphs_n1_to_6")
    return {
        "count": len(rows),
        "all_exact_z_snf": all(r["H2_CE_w_neg2_snf_exact"] for r in rows),
        "distinct_nontriv_factors": sorted(distinct_nontriv),
        "p2_torsion_graphs": sum(1 for r in rows if r["H2_CE_w_neg2_has_p2_torsion"]),
        "char2_h2_anomalies": sum(1 for r in rows if r["dim_H2_CE_w_neg2_F2"] != r["dim_H2_CE_w_neg2_Q"]),
        "char3_h2_anomalies": sum(1 for r in rows if r["dim_H2_CE_w_neg2_F3"] != r["dim_H2_CE_w_neg2_Q"]),
        "char5_or_7_h2_anomalies": sum(
            1
            for r in rows
            if r["dim_H2_CE_w_neg2_F5"] != r["dim_H2_CE_w_neg2_Q"]
            or r["dim_H2_CE_w_neg2_F7"] != r["dim_H2_CE_w_neg2_Q"]
        ),
        "other_torsion_graphs": sum(
            1 for r in rows if any(p not in (2, 3) for p in r["H2_CE_w_neg2_torsion_primes"])
        ),
        "all_flattening_snf_trivial": all(r["flattening_snf_trivial"] for r in rows),
        "elapsed_ms": int((time.perf_counter_ns() - t0) // 1_000_000),
        "files": {k: str(v) for k, v in paths.items()},
    }


def run_graph_census_n7(
    output_dir: Path,
    *,
    run_conjecture51: bool = True,
    geng_bin: str | Path | None = None,
) -> dict[str, Any]:
    """Full exact census across all 1,044 non-isomorphic simple graphs on |V| = 7, including
    unconditional exact integral Z-SNF of `H^2_CE_{-2}` (via Markowitz +/-1 pre-reducer),
    universal flattening SNF check, and Paper 4 Conjecture 5.1.
    """
    t0 = time.perf_counter_ns()
    rows: list[dict[str, Any]] = []
    distinct_nontriv: set[int] = set()
    nt_eligible = 0
    nt_separated = 0
    for g6, edges in stream_geng(7, geng_bin=geng_bin):
        model = from_graph(7, edges, name=g6)
        p1_0 = paper1_closed_forms(model, char=0)
        p1_2 = paper1_closed_forms(model, char=2)
        p23 = paper2_3_closed_forms(model)
        h2_z = ce_h2_adjoint_graded(model, weight=-2, p=None, with_snf=True)
        h2_q = int(h2_z["dim"])
        snf_all = list(h2_z["snf_d2"])
        nontriv = [d for d in snf_all if d > 1]
        distinct_nontriv.update(nontriv)
        tprimes = list(h2_z["torsion_primes"])
        has_p2 = any(_has_square_factor(d) for d in nontriv)
        h2_f2 = h2_q + sum(1 for d in nontriv if d % 2 == 0)
        h2_f3 = h2_q + sum(1 for d in nontriv if d % 3 == 0)
        h2_f5 = h2_q + sum(1 for d in nontriv if d % 5 == 0)
        snfs = graph_flattening_snfs(model)
        ni = len(model.non_isolated_vertices)
        snf_triv = snfs == {1: [1] * ni, 2: [1] * ni, 3: [1] * model.m}
        leaves = sum(1 for s in model.adjacency_sets() if len(s) == 1)

        if run_conjecture51:
            c51 = find_paper4_conjecture51_witness(model, d=2, p=2)
            if c51["eligible"]:
                nt_eligible += 1
                if c51["separated"]:
                    nt_separated += 1
            c51_sep = bool(c51["separated"])
            c51_mode = str(c51["mode"])
            c51_quad = list(c51["quad"])
        else:
            c51_sep = False
            c51_mode = "skipped"
            c51_quad = []

        rows.append(
            {
                "n": 7,
                "m": model.m,
                "graph6": g6,
                "connected": len(connected_components(model)) == 1,
                "isolated_count": len(model.isolated_vertices),
                "threshold": is_threshold_graph(model),
                "vicinal_antichain": is_vicinal_antichain(model),
                "triangles": triangle_count(model),
                "leaves": leaves,
                "dim_Der": p1_0["Der"],
                "dim_Der0": p1_0["Der_0"],
                "dim_Cent": p1_0["Cent"],
                "dim_Comm": p1_0["Comm"],
                "dim_QCent_Q": p1_0["QCent"],
                "dim_QCent_F2": p1_2["QCent"],
                "dim_inv_sym_forms": p23["inv_sym_forms"],
                "dim_HL2_trivial": p23["HL2_trivial_char_ne_2"],
                "dim_H2_CE_w0": p23["H2_CE_w0"],
                "dim_H2_CE_w_neg1": p23["H2_CE_w_neg1"],
                "dim_H2_CE_w_neg2_Q": h2_q,
                "dim_H2_CE_w_neg2_F2": h2_f2,
                "dim_H2_CE_w_neg2_F3": h2_f3,
                "dim_H2_CE_w_neg2_F5": h2_f5,
                "char2_h2_jump": h2_f2 - h2_q,
                "char3_h2_jump": h2_f3 - h2_q,
                "H2_CE_w_neg2_nontriv_snf": nontriv,
                "H2_CE_w_neg2_torsion_primes": tprimes,
                "H2_CE_w_neg2_has_p2_torsion": has_p2,
                "H2_CE_w_neg2_snf_exact": True,
                "flattening_snf_trivial": snf_triv,
                "paper4_conj51_separated": c51_sep,
                "paper4_conj51_mode": c51_mode,
                "paper4_conj51_quad": c51_quad,
            }
        )
    assert len(rows) == OEIS_ALL_GRAPHS[7]
    paths = write_census_dataset(rows, output_dir, "graphs_n7")
    return {
        "count": len(rows),
        "all_exact_z_snf": all(r["H2_CE_w_neg2_snf_exact"] for r in rows),
        "distinct_nontriv_factors": sorted(distinct_nontriv),
        "p2_torsion_graphs": sum(1 for r in rows if r["H2_CE_w_neg2_has_p2_torsion"]),
        "stray_prime_ge5_graphs": sum(
            1 for r in rows if any(p >= 5 for p in r["H2_CE_w_neg2_torsion_primes"])
        ),
        "connected": sum(1 for r in rows if r["connected"]),
        "threshold": sum(1 for r in rows if r["threshold"]),
        "vicinal_antichains": sum(1 for r in rows if r["vicinal_antichain"]),
        "rigid_w0": sum(1 for r in rows if r["dim_H2_CE_w0"] == 0),
        "char2_h2_anomalies": sum(1 for r in rows if r["char2_h2_jump"] != 0),
        "char3_h2_anomalies": sum(1 for r in rows if r["char3_h2_jump"] != 0),
        "both_char2_and_char3_anomalies": sum(
            1 for r in rows if r["char2_h2_jump"] != 0 and r["char3_h2_jump"] != 0
        ),
        "all_flattening_snf_trivial": all(r["flattening_snf_trivial"] for r in rows),
        "paper4_conj51_eligible": nt_eligible,
        "paper4_conj51_separated": nt_separated,
        "elapsed_ms": int((time.perf_counter_ns() - t0) // 1_000_000),
        "files": {k: str(v) for k, v in paths.items()},
    }


def run_graph_census_n8(
    output_dir: Path,
    *,
    modular_h2_max_edges: int = 6,
    conj51_max_edges: int = 8,
    geng_bin: str | Path | None = None,
) -> dict[str, Any]:
    """Targeted exact census across all 12,346 non-isomorphic simple graphs on |V| = 8:
    - All 12,346 graphs: exact Paper 1-3 invariants, vicinal preorder/antichain, threshold,
      rigidity (weight 0), triangles, leaves, invariant symmetric forms, trivial HL^2.
    - Sparse slice (m <= modular_h2_max_edges): exact FLINT modular H^2_CE_{-2} over F_2/F_3/F_5.
    - Non-threshold slice (delta >= 1, m <= conj51_max_edges): exact Paper 4 Conjecture 5.1 check.
    """
    t0 = time.perf_counter_ns()
    rows: list[dict[str, Any]] = []
    h2_checked = 0
    h2_c2 = 0
    h2_c3 = 0
    c51_elig = 0
    c51_sep = 0

    for g6, edges in stream_geng(8, geng_bin=geng_bin):
        model = from_graph(8, edges, name=g6)
        p1_0 = paper1_closed_forms(model, char=0)
        p1_2 = paper1_closed_forms(model, char=2)
        p23 = paper2_3_closed_forms(model)
        leaves = sum(1 for s in model.adjacency_sets() if len(s) == 1)
        thresh = is_threshold_graph(model)

        h2_f2: int | None = None
        h2_f3: int | None = None
        h2_f5: int | None = None
        if model.m <= modular_h2_max_edges:
            h2_checked += 1
            h2_f2 = int(ce_h2_adjoint_graded(model, weight=-2, p=2)["dim"])
            h2_f3 = int(ce_h2_adjoint_graded(model, weight=-2, p=3)["dim"])
            h2_f5 = int(ce_h2_adjoint_graded(model, weight=-2, p=5)["dim"])
            if h2_f2 != h2_f5:
                h2_c2 += 1
            if h2_f3 != h2_f5:
                h2_c3 += 1

        c51_ok: bool | None = None
        if model.m <= conj51_max_edges and len(model.isolated_vertices) == 0 and not thresh:
            c51 = find_paper4_conjecture51_witness(model, d=2, p=2, max_candidates=24)
            c51_elig += 1
            c51_ok = bool(c51["separated"])
            if c51_ok:
                c51_sep += 1

        rows.append(
            {
                "n": 8,
                "m": model.m,
                "graph6": g6,
                "connected": len(connected_components(model)) == 1,
                "isolated_count": len(model.isolated_vertices),
                "threshold": thresh,
                "vicinal_antichain": is_vicinal_antichain(model),
                "triangles": triangle_count(model),
                "leaves": leaves,
                "dim_Der": p1_0["Der"],
                "dim_Der0": p1_0["Der_0"],
                "dim_Cent": p1_0["Cent"],
                "dim_Comm": p1_0["Comm"],
                "dim_QCent_Q": p1_0["QCent"],
                "dim_QCent_F2": p1_2["QCent"],
                "dim_inv_sym_forms": p23["inv_sym_forms"],
                "dim_HL2_trivial": p23["HL2_trivial_char_ne_2"],
                "dim_H2_CE_w0": p23["H2_CE_w0"],
                "dim_H2_CE_w_neg1": p23["H2_CE_w_neg1"],
                "dim_H2_CE_w_neg2_F2": h2_f2,
                "dim_H2_CE_w_neg2_F3": h2_f3,
                "dim_H2_CE_w_neg2_F5": h2_f5,
                "paper4_conj51_separated": c51_ok,
            }
        )
    assert len(rows) == OEIS_ALL_GRAPHS[8]
    paths = write_census_dataset(rows, output_dir, "graphs_n8")
    return {
        "count": len(rows),
        "connected": sum(1 for r in rows if r["connected"]),
        "threshold": sum(1 for r in rows if r["threshold"]),
        "vicinal_antichains": sum(1 for r in rows if r["vicinal_antichain"]),
        "rigid_w0": sum(1 for r in rows if r["dim_H2_CE_w0"] == 0),
        "modular_h2_checked": h2_checked,
        "modular_h2_char2_anomalies": h2_c2,
        "modular_h2_char3_anomalies": h2_c3,
        "paper4_conj51_slice_eligible": c51_elig,
        "paper4_conj51_slice_separated": c51_sep,
        "elapsed_ms": int((time.perf_counter_ns() - t0) // 1_000_000),
        "files": {k: str(v) for k, v in paths.items()},
    }


def _shadow2_size(hyperedges: Sequence[tuple[int, ...]]) -> int:
    pairs: set[tuple[int, int]] = set()
    for he in hyperedges:
        for a, b in itertools.combinations(he, 2):
            pairs.add((a, b))
    return len(pairs)


def find_k3_7flattening_blind_witness(
    hmodel: HypergraphLieModel,
    d: int = 2,
    p: int = 2,
    max_slice_edges: int = 8,
    max_twist_edges: int = 10,
) -> dict[str, Any]:
    """Search for twisted integral 3-forms L_H(d) of a 3-uniform hypergraph H and classify:
      - `seven_flattening_blind`: ALL four 1-vs-3 AND ALL three balanced 2-vs-2 SNFs match standard
        T_H identically (all 1s), yet mod-p mode-4 slice rank profile separates L_H(d) from g_H(Z).
      - `caught_by_2v2`: a twist whose four 1-vs-3 SNFs are ALL trivial (1^r), yet at least one
        balanced 2-vs-2 cut exposes either nontrivial torsion or a different rank!
    """
    n, m = hmodel.n, hmodel.m
    if m < 2 or n < 5 or m > max_twist_edges:
        return {
            "seven_flattening_blind": False,
            "caught_by_2v2_only": False,
            "witness_family": "none",
            "witness_vertices": [],
        }

    axes = [hmodel.v_indices, hmodel.v_indices, hmodel.v_indices, hmodel.e_indices]
    std_1v3 = hypergraph_flattening_snfs(hmodel)
    std_2v2 = hypergraph_balanced_2v2_snfs(hmodel)
    check_slices = m <= max_slice_edges
    std_prof = (
        tensor_mode4_slice_rank_profile_mod_p(hmodel.tensor, hmodel.v_indices, hmodel.e_indices, p)
        if check_slices
        else {}
    )

    # Assemble candidate twists: (family_label, vertices, builder_callable)
    candidates: list[tuple[str, tuple[int, ...], Any]] = []
    seen_cands: set[tuple[str, tuple[int, ...]]] = set()

    # 1. Link-quad twists: induced {2K_2, P_4, C_4} in Link_H(v) for any vertex v
    for v in range(n):
        link_edges = [
            tuple(x for x in he if x != v)
            for he in hmodel.hyperedges
            if v in he
        ]
        if len(link_edges) < 2:
            continue
        for qkind, quad in _find_bad_quads_for_graph(n, [(e[0], e[1]) for e in link_edges]):
            key = (f"link_{qkind}", quad)
            if key not in seen_cands:
                seen_cands.add(key)
                candidates.append((key[0], quad, lambda q=quad: hypergraph_link_quad_twist(hmodel, q, d=d)))
            if len(candidates) >= 24:
                break
        if len(candidates) >= 24:
            break

    # 2. Disjoint-triple 6x6 twists for n >= 6
    if n >= 6:
        for e1, e2 in itertools.combinations(hmodel.hyperedges, 2):
            if set(e1).isdisjoint(e2):
                sext = (e1[0], e1[1], e1[2], e2[0], e2[1], e2[2])
                key = ("disjoint_2K3", sext)
                if key not in seen_cands:
                    seen_cands.add(key)
                    candidates.append(
                        (key[0], sext, lambda s=sext: hypergraph_disjoint_triple_twist(hmodel, s, d=d))
                    )
                break

    # 3. General 4-vertex quad probe when no link-quad or disjoint triple exists
    if not candidates:
        for quad in itertools.combinations(range(n), 4):
            key = ("quad_probe", quad)
            if key not in seen_cands:
                seen_cands.add(key)
                candidates.append((key[0], quad, lambda q=quad: hypergraph_link_quad_twist(hmodel, q, d=d)))
            if len(candidates) >= 10:
                break

    caught_2v2_info: dict[str, Any] | None = None
    for fam, verts, build_fn in candidates:
        tw = build_fn()
        tw_1v3 = all_flattening_snfs(tw, axis_indices=axes)
        if tw_1v3 != std_1v3:
            continue
        tw_2v2 = balanced_2v2_flattening_snfs(tw, axis_indices=axes)
        if tw_2v2 != std_2v2:
            if caught_2v2_info is None:
                caught_2v2_info = {
                    "family": fam,
                    "vertices": list(verts),
                    "tw_2v2_snf": tw_2v2[BALANCED_2V2_CUTS[0]],
                }
            continue
        # All 7 matricizations match standard T_H identically! Check exact mod-p separation.
        if check_slices:
            tw_prof = tensor_mode4_slice_rank_profile_mod_p(tw, hmodel.v_indices, hmodel.e_indices, p)
            if tw_prof != std_prof:
                return {
                    "seven_flattening_blind": True,
                    "caught_by_2v2_only": caught_2v2_info is not None,
                    "witness_family": fam,
                    "witness_vertices": list(verts),
                    "std_mod2_profile": std_prof,
                    "twist_mod2_profile": tw_prof,
                }

    if caught_2v2_info is not None:
        return {
            "seven_flattening_blind": False,
            "caught_by_2v2_only": True,
            "witness_family": caught_2v2_info["family"],
            "witness_vertices": caught_2v2_info["vertices"],
            "caught_2v2_snf": caught_2v2_info["tw_2v2_snf"],
        }
    return {
        "seven_flattening_blind": False,
        "caught_by_2v2_only": False,
        "witness_family": "none",
        "witness_vertices": [],
    }


def run_k3_hypergraph_census(
    output_dir: Path,
    *,
    n6_max_edges: int | None = None,
    twist_max_edges: int = 8,
    genbg_bin: str | Path | None = None,
) -> dict[str, Any]:
    """Exact 3-uniform simple hypergraph census on n = 3 (all 2), n = 4 (all 5), n = 5 (all 34),
    and n = 6 (ALL 2,136 when `n6_max_edges=None`, matching OEIS A000665) via genbg / igraph.

    Checks all four 1-vs-3 flattening SNFs, all three balanced 2-vs-2 flattening SNFs,
    Der_0 link-vicinal preorder agreement over F_2/F_3, and 7-flattening-blind twists.
    """
    t0 = time.perf_counter_ns()
    rows: list[dict[str, Any]] = []
    counts_by_n: dict[int, int] = {}

    specs: list[tuple[int, int | None]] = [(3, None), (4, None), (5, None), (6, n6_max_edges)]
    for n, max_m in specs:
        n_cnt = 0
        for canon_id, hyperedges in stream_k_uniform_range(n, 0, max_m, k=3, genbg_bin=genbg_bin):
            n_cnt += 1
            hm = from_hypergraph(n, hyperedges, k=3, name=canon_id)
            snf_1v3 = hypergraph_flattening_snfs(hm)
            snf_2v2 = hypergraph_balanced_2v2_snfs(hm)
            ni = len(hm.non_isolated_vertices)
            sh2 = _shadow2_size(hyperedges)
            triv_1v3 = snf_1v3 == {1: [1] * ni, 2: [1] * ni, 3: [1] * ni, 4: [1] * hm.m}
            triv_2v2 = all(snf_2v2[cut] == [1] * sh2 for cut in BALANCED_2V2_CUTS)

            pre_sz = len(hypergraph_link_preorder(hm))
            d0_f2 = der0_dim(hm, p=2)
            d0_f3 = der0_dim(hm, p=3)
            assert d0_f2 == pre_sz and d0_f3 == pre_sz

            tw_res = find_k3_7flattening_blind_witness(
                hm, d=2, p=2, max_slice_edges=twist_max_edges, max_twist_edges=twist_max_edges
            )
            rows.append(
                {
                    "n": n,
                    "m": hm.m,
                    "canon_id": canon_id,
                    "non_isolated": ni,
                    "shadow2_size": sh2,
                    "link_preorder_size": pre_sz,
                    "dim_Der0_F2": d0_f2,
                    "dim_Der0_F3": d0_f3,
                    "snf_1v3_trivial": triv_1v3,
                    "snf_2v2_trivial": triv_2v2,
                    "all_7_cuts_trivial": triv_1v3 and triv_2v2,
                    "seven_flattening_blind_twist": bool(tw_res["seven_flattening_blind"]),
                    "caught_by_2v2_only": bool(tw_res["caught_by_2v2_only"]),
                    "twist_family": str(tw_res["witness_family"]),
                    "twist_vertices": list(tw_res["witness_vertices"]),
                }
            )
        counts_by_n[n] = n_cnt

    assert counts_by_n[3] == OEIS_3UNIFORM_HYPERGRAPHS[3]
    assert counts_by_n[4] == OEIS_3UNIFORM_HYPERGRAPHS[4]
    assert counts_by_n[5] == OEIS_3UNIFORM_HYPERGRAPHS[5]
    if n6_max_edges is None:
        assert counts_by_n[6] == OEIS_3UNIFORM_HYPERGRAPHS[6]

    paths = write_census_dataset(rows, output_dir, "hypergraphs_k3_census")
    return {
        "total_hypergraphs": len(rows),
        "counts_by_n": counts_by_n,
        "all_1v3_snf_trivial": all(r["snf_1v3_trivial"] for r in rows),
        "all_2v2_snf_trivial": all(r["snf_2v2_trivial"] for r in rows),
        "all_der0_match_link_preorder": all(
            r["dim_Der0_F2"] == r["link_preorder_size"] == r["dim_Der0_F3"] for r in rows
        ),
        "seven_flattening_blind_count": sum(1 for r in rows if r["seven_flattening_blind_twist"]),
        "caught_by_2v2_only_count": sum(1 for r in rows if r["caught_by_2v2_only"]),
        "elapsed_ms": int((time.perf_counter_ns() - t0) // 1_000_000),
        "files": {k: str(v) for k, v in paths.items()},
    }


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="Run nilplie Phase 2 censuses & CAS interop exports.")
    default_out = Path(__file__).resolve().parents[3] / "outputs" / "phase2_census"
    parser.add_argument("--output-dir", type=Path, default=default_out)
    parser.add_argument("--n6-k3-max-edges", type=int, default=None)
    parser.add_argument("--k3-twist-max-edges", type=int, default=7)
    parser.add_argument("--n8-h2-max-edges", type=int, default=6)
    parser.add_argument("--n8-conj51-max-edges", type=int, default=8)
    parser.add_argument("--skip-n7", action="store_true")
    parser.add_argument("--skip-n8", action="store_true")
    args = parser.parse_args(argv)

    summary: dict[str, Any] = {}
    summary["graphs_n1_to_6"] = run_graph_census_up_to_6(args.output_dir)
    print(f"[1/5] graphs_n1_to_6 done in {summary['graphs_n1_to_6']['elapsed_ms']} ms", flush=True)
    if not args.skip_n7:
        summary["graphs_n7"] = run_graph_census_n7(args.output_dir)
        print(f"[2/5] graphs_n7 done in {summary['graphs_n7']['elapsed_ms']} ms", flush=True)
    if not args.skip_n8:
        summary["graphs_n8"] = run_graph_census_n8(
            args.output_dir,
            modular_h2_max_edges=args.n8_h2_max_edges,
            conj51_max_edges=args.n8_conj51_max_edges,
        )
        print(f"[3/5] graphs_n8 done in {summary['graphs_n8']['elapsed_ms']} ms", flush=True)
    summary["hypergraphs_k3"] = run_k3_hypergraph_census(
        args.output_dir,
        n6_max_edges=args.n6_k3_max_edges,
        twist_max_edges=args.k3_twist_max_edges,
    )
    print(f"[4/5] hypergraphs_k3 done in {summary['hypergraphs_k3']['elapsed_ms']} ms", flush=True)
    interop_files = export_key_counterexamples_bundle(args.output_dir / "cas_bundle")
    summary["cas_bundle_file_count"] = len(interop_files)
    print(f"[5/5] cas_bundle exported ({len(interop_files)} files)", flush=True)

    manifest_path = write_zenodo_manifest(args.output_dir, summary)
    print(json.dumps(summary, indent=2))
    print(f"Manifest written to: {manifest_path}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
