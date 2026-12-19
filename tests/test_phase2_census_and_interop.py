"""Phase 2 tests: balanced 2-vs-2 flattening cuts, k=3 7-flattening-blind twists,
geng/genbg subprocess streaming + OEIS-exact fallbacks, GAP/Magma/Sage exporters,
and Parquet/CSV/JSONL census + Paper 4 Conjecture 5.1 dual-slice separation.
"""

from __future__ import annotations

import ast
import csv
import itertools
import json
import sys
from pathlib import Path

import pyarrow.parquet as pq
import pytest

from nilplie import (
    BALANCED_2V2_CUTS,
    OEIS_3UNIFORM_HYPERGRAPHS,
    OEIS_ALL_GRAPHS,
    OEIS_CONNECTED_GRAPHS,
    all_bipartition_flattening_snfs,
    balanced_2v2_flattening_snfs,
    complete_graph,
    decode_bipartite_graph6_to_hypergraph,
    decode_hypergraph_canon,
    encode_graph6,
    encode_hypergraph_canon,
    export_key_counterexamples_bundle,
    find_k3_7flattening_blind_witness,
    find_paper4_conjecture51_witness,
    from_graph,
    from_hypergraph,
    hypergraph_balanced_2v2_snfs,
    hypergraph_disjoint_triple_twist,
    hypergraph_link_quad_twist,
    path_graph,
    petersen_graph,
    run_k3_hypergraph_census,
    stream_genbg_k_uniform,
    stream_geng,
    stream_k_uniform_range,
    tensor_mode4_slice_rank_profile_mod_p,
    to_gap,
    to_gap_tensor,
    to_magma,
    to_magma_tensor,
    to_sage,
    to_sage_tensor,
    write_census_dataset,
    write_zenodo_manifest,
)


def test_balanced_2v2_cuts_and_k3_seven_flattening_blind_twists() -> None:
    # 1. Sunflower_5 = ({0..4}, {(0,1,2), (0,3,4)}): cone over 2K_2
    sf = from_hypergraph(5, [(0, 1, 2), (0, 3, 4)], k=3, name="Sunflower_5")
    axes5 = [sf.v_indices, sf.v_indices, sf.v_indices, sf.e_indices]
    all7_std = all_bipartition_flattening_snfs(sf.tensor, axis_indices=axes5)
    assert len(all7_std) == 7  # four 1-vs-3 + three 2-vs-2
    assert hypergraph_balanced_2v2_snfs(sf) == {cut: [1] * 6 for cut in BALANCED_2V2_CUTS}

    sf_tw = hypergraph_link_quad_twist(sf, (1, 2, 3, 4), d=2)
    all7_tw = all_bipartition_flattening_snfs(sf_tw, axis_indices=axes5)
    assert all7_tw == all7_std  # ALL 7 matricizations identically SNF-trivial!
    prof_std = tensor_mode4_slice_rank_profile_mod_p(sf.tensor, sf.v_indices, sf.e_indices, 2)
    prof_tw = tensor_mode4_slice_rank_profile_mod_p(sf_tw, sf.v_indices, sf.e_indices, 2)
    assert prof_std == {0: 1, 3: 2, 5: 1}
    assert prof_tw == {0: 1, 3: 1, 5: 2}
    # Also separated over F_3 when d = 3
    sf_tw3 = hypergraph_link_quad_twist(sf, (1, 2, 3, 4), d=3)
    assert all_bipartition_flattening_snfs(sf_tw3, axis_indices=axes5) == all7_std
    assert tensor_mode4_slice_rank_profile_mod_p(
        sf.tensor, sf.v_indices, sf.e_indices, 3
    ) != tensor_mode4_slice_rank_profile_mod_p(sf_tw3, sf.v_indices, sf.e_indices, 3)

    # 2. Non-cone disjoint 2K_3^(3) = ({0..5}, {(0,1,2), (3,4,5)})
    h2k3 = from_hypergraph(6, [(0, 1, 2), (3, 4, 5)], k=3, name="2K3_3")
    axes6 = [h2k3.v_indices, h2k3.v_indices, h2k3.v_indices, h2k3.e_indices]
    all7_2k3_std = all_bipartition_flattening_snfs(h2k3.tensor, axis_indices=axes6)
    assert balanced_2v2_flattening_snfs(h2k3.tensor, axis_indices=axes6) == {
        cut: [1] * 6 for cut in BALANCED_2V2_CUTS
    }
    h2k3_tw = hypergraph_disjoint_triple_twist(h2k3, (0, 1, 2, 3, 4, 5), d=2)
    assert all_bipartition_flattening_snfs(h2k3_tw, axis_indices=axes6) == all7_2k3_std
    assert tensor_mode4_slice_rank_profile_mod_p(h2k3.tensor, h2k3.v_indices, h2k3.e_indices, 2) == {
        0: 1,
        3: 2,
        6: 1,
    }
    assert tensor_mode4_slice_rank_profile_mod_p(h2k3_tw, h2k3.v_indices, h2k3.e_indices, 2) == {
        0: 1,
        3: 1,
        6: 2,
    }
    assert find_k3_7flattening_blind_witness(sf, d=2, p=2)["seven_flattening_blind"] is True
    assert find_k3_7flattening_blind_witness(h2k3, d=2, p=2)["seven_flattening_blind"] is True


def test_geng_and_genbg_oeis_counts_and_subprocess_pipes(tmp_path: Path) -> None:
    # 1. Exact OEIS counts via fallback enumerators
    for n in range(7):
        all_g = list(stream_geng(n))
        conn_g = list(stream_geng(n, connected=True))
        assert len(all_g) == OEIS_ALL_GRAPHS[n]
        assert len(conn_g) == OEIS_CONNECTED_GRAPHS[n]

    for n in (3, 4, 5):
        hyps = list(stream_k_uniform_range(n, k=3))
        assert len(hyps) == OEIS_3UNIFORM_HYPERGRAPHS[n]
        for cid, he in hyps:
            assert decode_hypergraph_canon(cid) == (3, n, he)
            assert encode_hypergraph_canon(n, he, k=3) == cid

    # 2. Direct bipartite graph6 decoder & twin-hyperedge rejection
    # Valid sunflower {0,1,2}, {0,3,4} -> bipartite edges (0,5),(1,5),(2,5),(0,6),(3,6),(4,6)
    g6_valid = encode_graph6(7, [(0, 5), (1, 5), (2, 5), (0, 6), (3, 6), (4, 6)])
    assert decode_bipartite_graph6_to_hypergraph(g6_valid, 5, 2, k=3) == ((0, 1, 2), (0, 3, 4))
    # Twin hyperedges {0,1,2} and {0,1,2} -> MUST be rejected (None)
    g6_twin = encode_graph6(7, [(0, 5), (1, 5), (2, 5), (0, 6), (1, 6), (2, 6)])
    assert decode_bipartite_graph6_to_hypergraph(g6_twin, 5, 2, k=3) is None
    # Wrong degree on right side -> MUST be rejected (None)
    g6_baddeg = encode_graph6(7, [(0, 5), (1, 5), (0, 6), (3, 6), (4, 6)])
    assert decode_bipartite_graph6_to_hypergraph(g6_baddeg, 5, 2, k=3) is None

    # 3. Exercise real subprocess stdout pipe path of stream_geng and stream_genbg_k_uniform
    mock_py = tmp_path / "mock_nauty.py"
    mock_py.write_text(
        f"import sys\n"
        f"mode = sys.argv[1]\n"
        f"if mode == 'geng':\n"
        f"    print('A_')\n"
        f"    print('A?')\n"
        f"elif mode == 'genbg':\n"
        f"    print({g6_twin!r})\n"
        f"    print({g6_valid!r})\n",
        encoding="utf-8",
    )
    if sys.platform.startswith("win"):
        geng_wrap = tmp_path / "mock_geng.bat"
        genbg_wrap = tmp_path / "mock_genbg.bat"
        geng_wrap.write_text(f'@echo off\n"{sys.executable}" "{mock_py}" geng %*\n', encoding="utf-8")
        genbg_wrap.write_text(f'@echo off\n"{sys.executable}" "{mock_py}" genbg %*\n', encoding="utf-8")
    else:
        geng_wrap = tmp_path / "mock_geng.sh"
        genbg_wrap = tmp_path / "mock_genbg.sh"
        geng_wrap.write_text(f'#!/bin/sh\n"{sys.executable}" "{mock_py}" geng "$@"\n', encoding="utf-8")
        genbg_wrap.write_text(f'#!/bin/sh\n"{sys.executable}" "{mock_py}" genbg "$@"\n', encoding="utf-8")
        geng_wrap.chmod(0o755)
        genbg_wrap.chmod(0o755)

    piped_g = list(stream_geng(2, geng_bin=geng_wrap, fallback=False))
    assert piped_g == [("A_", [(0, 1)]), ("A?", [])]

    piped_h = list(stream_genbg_k_uniform(5, 2, k=3, genbg_bin=genbg_wrap, fallback=False))
    assert piped_h == [("H3:5:0-1-2;0-3-4", ((0, 1, 2), (0, 3, 4)))]


def test_cas_exporters_gap_magma_sage_and_bundle(tmp_path: Path) -> None:
    p4 = path_graph(4)
    k4 = complete_graph(4)
    e3 = from_graph(3, [], name="E_3")
    pet = petersen_graph()
    sf = from_hypergraph(5, [(0, 1, 2), (0, 3, 4)], k=3, name="Sunflower_5")

    # Binary exporters
    gap_p4 = to_gap(p4.tensor, field="Rationals")
    assert 'EmptySCTable(7, 0, "antisymmetric")' in gap_p4
    assert "SetEntrySCTable(T, 1, 2, [1, 5]);" in gap_p4
    assert "LieAlgebraByStructureConstants(F, T);" in gap_p4

    gap_k4_f3 = to_gap(k4.tensor, field=3)
    assert "F := GF(3);" in gap_k4_f3
    assert "Zero(GF(3))" in gap_k4_f3

    mag_p4 = to_magma(p4.tensor, ring="Integers()")
    assert "R := Integers();" in mag_p4
    assert "<1, 2, 5, R!(1)>" in mag_p4
    assert 'Rep := "Sparse", Check := true' in mag_p4

    mag_e3 = to_magma(e3.tensor, ring="Integers()")
    assert "car<Integers(), Integers(), Integers(), R> | ];" in mag_e3

    sage_pet = to_sage(pet.tensor, ring="ZZ")
    ast.parse(sage_pet)  # Must be 100% valid Python/Sage syntax
    assert "LieAlgebra(R, sc, names=names)" in sage_pet

    # Higher-arity rejection on binary exporters + tensor exporters
    with pytest.raises(ValueError, match="to_gap_tensor"):
        to_gap(sf.tensor)
    with pytest.raises(ValueError, match="to_magma_tensor"):
        to_magma(sf.tensor)
    with pytest.raises(ValueError, match="to_sage_tensor"):
        to_sage(sf.tensor)

    assert "arity := 3" in to_gap_tensor(sf.tensor)
    assert "arity_T_kLie := 3;" in to_magma_tensor(sf.tensor)
    sage_sf = to_sage_tensor(sf.tensor)
    ast.parse(sage_sf)

    # Full key counterexample bundle (10 binary + 4 k=3) * 3 CAS = 42 files
    bundle_files = export_key_counterexamples_bundle(tmp_path / "bundle")
    assert len(bundle_files) == 42
    assert all(p.exists() and p.stat().st_size > 0 for p in bundle_files)


def test_paper4_dual_separation_and_census_dataset_io(tmp_path: Path) -> None:
    # Dense n = 7 non-threshold graph: K_7 minus 2K_2 (m = 19 edges -> dual dim = 21 - 19 = 2!)
    k7_edges = list(itertools.combinations(range(7), 2))
    dense_edges = [e for e in k7_edges if e not in {(0, 1), (2, 3)}]
    dense_g = from_graph(7, dense_edges, name="K7_minus_2K2")
    wit = find_paper4_conjecture51_witness(dense_g, d=2, p=2)
    assert wit["eligible"] is True
    assert wit["separated"] is True
    assert wit["mode"] == "dual"

    # End-to-end k=3 hypergraph census + Parquet/CSV/JSONL + Zenodo manifest
    k3_summary = run_k3_hypergraph_census(tmp_path / "k3_out", n6_max_edges=3)
    assert k3_summary["counts_by_n"] == {3: 2, 4: 5, 5: 34, 6: 12}
    assert k3_summary["all_1v3_snf_trivial"] is True
    assert k3_summary["all_2v2_snf_trivial"] is True
    assert k3_summary["all_der0_match_link_preorder"] is True
    assert k3_summary["seven_flattening_blind_count"] >= 2

    # Round-trip Parquet, CSV, JSONL, and MANIFEST.json
    rows = [
        {"n": 4, "graph6": "C~", "torsion_primes": [3], "meta": {"a": 1}},
        {"n": 5, "graph6": "Dhc", "torsion_primes": [], "meta": {"a": 2}},
    ]
    paths = write_census_dataset(rows, tmp_path / "io_out", "sample")
    tbl = pq.read_table(paths["parquet"])
    assert tbl.num_rows == 2
    with paths["csv"].open("r", encoding="utf-8") as fc:
        csv_rows = list(csv.DictReader(fc))
    assert len(csv_rows) == 2
    jsonl_rows = [json.loads(line) for line in paths["jsonl"].read_text(encoding="utf-8").splitlines()]
    assert jsonl_rows == rows

    mpath = write_zenodo_manifest(tmp_path / "io_out", {"rows": 2})
    manifest = json.loads(mpath.read_text(encoding="utf-8"))
    assert manifest["file_count"] == 3
    assert "sample.parquet" in manifest["sha256"]
