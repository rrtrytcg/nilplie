"""Unit, negative-control, trimming benchmark, and live 5-kernel seal tests
for Feature #1 (`SatUNSATCert`): pure-kernel, zero-dep, choice-free RUP Lean 4.36.0 certs.
"""

from __future__ import annotations

import json
import unittest
from pathlib import Path

from nilplie.certificates import verify_lean_cert_code
from nilplie.env_tools import discover_all_tools
from nilplie.partition_rank import discover_cadical_binary
from nilplie.sat_cert import (
    certify_crossing_prank_slice_lean,
    certify_order3_slice_rank_lb_lean,
    int_to_lean_pos,
    parse_lrat_ascii,
    trim_and_renumber_rup_lrat,
    verify_rup_lrat_independent,
)

_REQUIRED_PARANOID_TOOLS = (
    "lean",
    "leanchecker",
    "leanchecker-paranoid",
    "nanoda_bin",
    "con-leche",
    "con-ron",
    "leanexport",
    "cadical",
)


def _missing_5kernel_tools() -> list[str]:
    tools = discover_all_tools().to_dict()["tools"]
    return [name for name in _REQUIRED_PARANOID_TOOLS if not tools.get(name)]

S4_LRAT = Path(__file__).resolve().parents[2] / "outputs" / "sat_proofs" / "S4_f2_r1_s5.lrat"


def _php_3_2_cnf() -> list[tuple[int, ...]]:
    """Pigeonhole principle PHP(3, 2): 3 pigeons, 2 holes (6 vars, 9 clauses, UNSAT)."""
    # Var (p, h) = p * 2 + h + 1 for p in 0..2, h in 0..1
    def v(p: int, h: int) -> int:
        return p * 2 + h + 1

    clauses: list[tuple[int, ...]] = []
    for p in range(3):
        clauses.append((v(p, 0), v(p, 1)))
    for h in range(2):
        for p1 in range(3):
            for p2 in range(p1 + 1, 3):
                clauses.append((-v(p1, h), -v(p2, h)))
    return clauses


class TestSatRUPCore(unittest.TestCase):
    def test_int_to_lean_pos_encoding(self) -> None:
        self.assertEqual(int_to_lean_pos(1), ".xH")
        self.assertEqual(int_to_lean_pos(2), "(.xO .xH)")
        self.assertEqual(int_to_lean_pos(3), "(.xI .xH)")
        self.assertEqual(int_to_lean_pos(4), "(.xO (.xO .xH))")
        self.assertEqual(int_to_lean_pos(5), "(.xI (.xO .xH))")
        with self.assertRaises(ValueError):
            int_to_lean_pos(0)

    def test_php32_negative_controls(self) -> None:
        clauses = _php_3_2_cnf()
        # Negative control 1: corrupted hint ID
        bad_hint = parse_lrat_ascii("10 -1 0 99 2 7 1 0\n11 0 1 10 0\n", allow_rat=False)
        r_bad = verify_rup_lrat_independent(clauses, bad_hint)
        self.assertFalse(r_bad["valid"])
        self.assertIn("missing_hint_id", r_bad["reason"])

        # Negative control 2: missing empty clause
        no_empty = parse_lrat_ascii("10 -1 -3 0 4 0\n", allow_rat=False)
        r_no_empty = verify_rup_lrat_independent(clauses, no_empty)
        self.assertFalse(r_no_empty["valid"])
        self.assertEqual(r_no_empty["reason"], "missing_empty_clause")

        # Negative control 3: RAT step (negative hint ID) rejected in RUP-only mode
        with self.assertRaises(ValueError):
            parse_lrat_ascii("10 -1 0 4 -2 7 1 0\n", allow_rat=False)

    def test_php32_valid_rup_roundtrip(self) -> None:
        if discover_cadical_binary() is None:
            self.skipTest("cadical not installed")
        import tempfile

        from nilplie.partition_rank import solve_dimacs_cnf

        clauses = _php_3_2_cnf()
        with tempfile.TemporaryDirectory() as td:
            lrat_path = Path(td) / "php32.lrat"
            status, _ = solve_dimacs_cnf(
                6, clauses, proof_path=lrat_path, proof_format="lrat", rup_only=True
            )
            self.assertEqual(status, "UNSAT")
            steps = parse_lrat_ascii(lrat_path.read_text(encoding="utf-8"), allow_rat=False)
        res = verify_rup_lrat_independent(clauses, steps)
        self.assertTrue(res["valid"], msg=f"PHP(3,2) should verify: {res}")

        # Trim & renumber round-trip
        trimmed = trim_and_renumber_rup_lrat(clauses, steps)
        self.assertTrue(verify_rup_lrat_independent(trimmed.clauses, trimmed.actions)["valid"])

    def test_s4_lrat_artifact_readable_and_stats(self) -> None:
        if not S4_LRAT.is_file():
            self.skipTest(f"Missing {S4_LRAT}")
        raw_text = S4_LRAT.read_text(encoding="utf-8")
        # Parse allowing RAT only to inspect whether the existing artifact contains RAT hints
        steps_any = parse_lrat_ascii(raw_text, allow_rat=True)
        add_steps = [s for s in steps_any if s.kind == "add"]
        rat_steps = [s for s in add_steps if any(h < 0 for h in s.hints)]
        self.assertGreater(len(add_steps), 0)
        print(
            json.dumps(
                {
                    "artifact": S4_LRAT.name,
                    "bytes": S4_LRAT.stat().st_size,
                    "add_steps": len(add_steps),
                    "rat_steps": len(rat_steps),
                }
            )
        )


class TestLive5KernelSatSeals(unittest.TestCase):
    def setUp(self) -> None:
        missing = _missing_5kernel_tools()
        if missing:
            self.skipTest(f"Missing external 5-kernel/SAT tools: {', '.join(missing)}")

    def test_live_5kernel_seal_i3_order3_slice_rank_r2(self) -> None:
        i3 = [[[1 if (i == j == k) else 0 for k in range(3)] for j in range(3)] for i in range(3)]
        cert = certify_order3_slice_rank_lb_lean(
            i3, 2, module_name="SealSat_I3_r2", standalone=True
        )
        self.assertEqual(len(cert["theorems"]), 6)
        v = verify_lean_cert_code(
            cert["lean_code"],
            cert["theorems"],
            module_name=cert["module_name"],
            paranoid=True,
        )
        self.assertTrue(v["ok"], msg=f"I_3^(3) seal failed: {v}")
        self.assertTrue(v["leanchecker_fresh_ok"])
        self.assertNotIn("Classical.choice", v["axioms_used"])
        self.assertNotIn("Quot.sound", v["axioms_used"])
        self.assertEqual(
            set(v["paranoid_kernels_accepted"]),
            {"leanchecker-paranoid", "nanoda_bin", "con-leche", "con-ron"},
        )
        print("SEAL_I3_R2:", json.dumps({k: v[k] for k in ("axioms_used", "leanchecker_ms", "paranoid_kernels_accepted", "paranoid_timings_ms", "export_bytes", "elapsed_ms")}))

    def test_live_5kernel_seal_crossing_s3_r1_s2_lex(self) -> None:
        cert = certify_crossing_prank_slice_lean(
            3, 1, 2, symmetry_breaking="lex", module_name="SealSat_S3_r1_s2_lex", standalone=True
        )
        v = verify_lean_cert_code(
            cert["lean_code"],
            cert["theorems"],
            module_name=cert["module_name"],
            paranoid=True,
        )
        self.assertTrue(v["ok"], msg=f"S_3 (1,2) seal failed: {v}")
        self.assertTrue(v["leanchecker_fresh_ok"])
        self.assertNotIn("Classical.choice", v["axioms_used"])
        self.assertNotIn("Quot.sound", v["axioms_used"])
        self.assertEqual(
            set(v["paranoid_kernels_accepted"]),
            {"leanchecker-paranoid", "nanoda_bin", "con-leche", "con-ron"},
        )
        print("SEAL_S3_1_2_LEX:", json.dumps({k: v[k] for k in ("axioms_used", "leanchecker_ms", "paranoid_kernels_accepted", "paranoid_timings_ms", "export_bytes", "elapsed_ms")}))


if __name__ == "__main__":
    unittest.main()
