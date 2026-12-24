"""Parity & zero-TCB integration tests for `nilplie-blood` v0.2.0 and `blood_bridge.py`.

Auto-skips gracefully on CI environments where the experimental `nilplie-blood` binary
is not installed.
"""

from __future__ import annotations

import ast
import csv
import unittest
from pathlib import Path

from nilplie.blood_bridge import discover_blood_bin, screen_with_blood
from nilplie.cohomology import ce_h2_adjoint_graded
from nilplie.constructors import complete_graph, from_graph
from nilplie.operators import bider_dims, comm_dim, qcent_dim
from nilplie.sniper import snipe_conjecture

CENSUS_N1_6 = Path(__file__).resolve().parents[1] / "census" / "graphs_n1_to_6.csv"


class TestBloodBridgeZeroFloat(unittest.TestCase):
    def test_blood_bridge_zero_float_stdlib_only(self) -> None:
        src_path = Path(__file__).resolve().parents[1] / "src" / "nilplie" / "blood_bridge.py"
        tree = ast.parse(src_path.read_text(encoding="utf-8"), filename="blood_bridge.py")
        for node in ast.walk(tree):
            if isinstance(node, ast.Constant) and isinstance(node.value, float):
                self.fail(f"Float literal in blood_bridge.py:{node.lineno}")
            if isinstance(node, ast.Call) and isinstance(node.func, ast.Name) and node.func.id == "float":
                self.fail(f"float() call in blood_bridge.py:{node.lineno}")
            if isinstance(node, ast.Import):
                for alias in node.names:
                    self.assertNotIn(alias.name.split(".")[0], {"numpy", "scipy", "flint"})


class TestBloodParityAndSnipe(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        cls.blood_cmd = discover_blood_bin()

    def test_100_graph_n6_qcent_f2_exact_parity(self) -> None:
        if self.blood_cmd is None:
            self.skipTest("nilplie-blood binary not installed")
        self.assertTrue(CENSUS_N1_6.is_file(), f"Missing census CSV: {CENSUS_N1_6}")
        g6_rows: list[str] = []
        with CENSUS_N1_6.open("r", encoding="utf-8", newline="") as fh:
            for row in csv.DictReader(fh):
                if int(row["n"]) == 6:
                    g6_rows.append(row["graph6"])
                    if len(g6_rows) >= 100:
                        break
        self.assertEqual(len(g6_rows), 100)

        scr = screen_with_blood("qcent_eq_comm", g6_rows, [2], cmd_prefix=self.blood_cmd)
        self.assertEqual(scr.screened_count, 100)
        self.assertEqual(scr.errors, [])
        blood_hit_ids = {r["id"] for r in scr.hits}

        flint_hit_ids: set[str] = set()
        for g6 in g6_rows:
            from nilplie.constructors import decode_graph6

            n, edges = decode_graph6(g6)
            m = from_graph(n, edges, name=g6)
            if qcent_dim(m.tensor, p=2) != comm_dim(m.tensor, p=2):
                flint_hit_ids.add(g6)

        self.assertEqual(blood_hit_ids, flint_hit_ids)

    def test_bider_and_h2_neg2_torsion_parity_k3_to_k4(self) -> None:
        if self.blood_cmd is None:
            self.skipTest("nilplie-blood binary not installed")
        # K2 = "A_", K3 = "Bw", K4 = "C~"
        graphs = ["A_", "Bw", "C~"]
        scr_bd = screen_with_blood("bider_skew_eq_alt", graphs, [2, 5], cmd_prefix=self.blood_cmd)
        self.assertEqual(scr_bd.errors, [])
        blood_bd_hits = {r["id"] for r in scr_bd.hits}
        flint_bd_hits: set[str] = set()
        for g6 in graphs:
            from nilplie.constructors import decode_graph6

            n, edges = decode_graph6(g6)
            m = from_graph(n, edges, name=g6)
            for p in (2, 5):
                bd = bider_dims(m.tensor, p=p)
                if bd["Bider_skew"] != bd["Bider_alt"]:
                    flint_bd_hits.add(g6)
        self.assertEqual(blood_bd_hits, flint_bd_hits)

        scr_h2 = screen_with_blood("h2_ce_wneg2_torsion_free", graphs, [2, 3, 5], cmd_prefix=self.blood_cmd)
        self.assertEqual(scr_h2.errors, [])
        self.assertEqual(scr_h2.overflows, [])
        blood_h2_hits = {r["id"] for r in scr_h2.hits}
        k4 = complete_graph(4)
        k4_tp = ce_h2_adjoint_graded(k4, weight=-2, p=None, with_snf=True)["torsion_primes"]
        self.assertIn(3, k4_tp)
        self.assertIn("C~", blood_h2_hits)

    def test_hypergraph_k3_1v3_implies_2v2_trivial_parity(self) -> None:
        if self.blood_cmd is None:
            self.skipTest("nilplie-blood binary not installed")
        # H3:6 dense 10-edge hypergraph from benchmark suite (all 7 cuts are trivial [1,...,1])
        hspec = "H3:6:0-1-2;0-1-3;0-2-4;0-3-5;0-4-5;1-2-5;1-3-4;1-4-5;2-3-4;2-3-5"
        scr = screen_with_blood("k3_1v3_implies_2v2_trivial", [hspec], [2], cmd_prefix=self.blood_cmd)
        self.assertEqual(scr.screened_count, 1)
        self.assertEqual(scr.errors, [])
        self.assertEqual(scr.overflows, [])
        self.assertEqual(scr.hits, [])

    def test_snipe_conjecture_blood_backend_reverified_by_flint(self) -> None:
        if self.blood_cmd is None:
            self.skipTest("nilplie-blood binary not installed")
        res = snipe_conjecture(
            "qcent_eq_comm",
            domain="graphs",
            min_n=2,
            max_n=3,
            primes=[2],
            backend="blood",
            verify_lean=False,
        )
        self.assertTrue(res["refuted"])
        self.assertEqual(res["backend"], "blood")
        self.assertGreaterEqual(res["blood_screened"], 1)
        self.assertGreaterEqual(res["blood_hits"], 1)
        self.assertEqual(res["blood_errors"], 0)
        self.assertEqual(res["counterexample"]["prime"], 2)

    def test_backslash_graph6_and_full_n6_156_parity(self) -> None:
        if self.blood_cmd is None:
            self.skipTest("nilplie-blood binary not installed")
        self.assertTrue(CENSUS_N1_6.is_file(), f"Missing census CSV: {CENSUS_N1_6}")
        g6_all_n6: list[str] = []
        with CENSUS_N1_6.open("r", encoding="utf-8", newline="") as fh:
            for row in csv.DictReader(fh):
                if int(row["n"]) == 6:
                    g6_all_n6.append(row["graph6"])
        self.assertEqual(len(g6_all_n6), 156)
        # Append valid graph6 strings containing ASCII 92 '\' (e.g. D\w on n=5)
        batch = [*g6_all_n6, "D\\w"]
        self.assertTrue(any("\\" in g for g in batch))

        scr = screen_with_blood("qcent_eq_comm", batch, [2], cmd_prefix=self.blood_cmd)
        self.assertEqual(scr.screened_count, len(batch))
        self.assertEqual(scr.errors, [])
        blood_hit_ids = {r["id"] for r in scr.hits}

        flint_hit_ids: set[str] = set()
        for g6 in batch:
            from nilplie.constructors import decode_graph6

            n, edges = decode_graph6(g6)
            m = from_graph(n, edges, name=g6)
            if qcent_dim(m.tensor, p=2) != comm_dim(m.tensor, p=2):
                flint_hit_ids.add(g6)
        self.assertEqual(blood_hit_ids, flint_hit_ids)

    def test_h2_neg2_torsion_free_prime_zero_hits_any_torsion(self) -> None:
        if self.blood_cmd is None:
            self.skipTest("nilplie-blood binary not installed")
        scr = screen_with_blood("h2_ce_wneg2_torsion_free", ["Bw", "C~"], [0], cmd_prefix=self.blood_cmd)
        self.assertEqual(scr.screened_count, 2)
        self.assertEqual(scr.errors, [])
        self.assertEqual(scr.overflows, [])
        hit_ids = {r["id"] for r in scr.hits}
        self.assertIn("C~", hit_ids)
        self.assertTrue(all(r["prime"] == 0 for r in scr.hits))


if __name__ == "__main__":
    unittest.main()
