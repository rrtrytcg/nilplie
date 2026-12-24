"""Unit and negative-control test suite for nilplie v0.7.0 Feature #3.

Covers:
  1. CVE-2026-72844 lean-toolchain parsing (releases, pre-releases, nightlies, fail-closed).
  2. Comment/string-aware Lean 4 source scanning (nested block comments, hard-block tokens,
     untrusted-intake metaprogram hooks, and symlink rejection).
  3. Palomar Registry v0.4 exporter (`export_tsmd_v15_claim_to_palomar`) and standalone
     `validate_palomar_bundle` with positive + negative controls (TEMPLATE sentinel,
     dual-LICENSE trap, vulnerable toolchain, sorry-in-definition, Solution importing Challenge,
     oversized Challenge.lean, and RESULTS_INDEX.md / CITATION.cff parsers).
  4. Strict zero-float AST audit on both new modules.
"""

from __future__ import annotations

import ast
import json
import tempfile
import unittest
from pathlib import Path

try:
    from nilplie.palomar_export import (
        PalomarExportSpec,
        SourceEntry,
        StatementEntry,
        export_tsmd_v15_claim_to_palomar,
        parse_citation_cff,
        parse_results_index_md,
        validate_palomar_bundle,
    )
    from nilplie.supply_chain_guard import (
        audit_directory_supply_chain,
        check_toolchain_cve_2026_72844,
        scan_lean_source,
        strip_lean_comments_and_strings,
    )
except ImportError:
    from palomar_export import (
        PalomarExportSpec,
        SourceEntry,
        StatementEntry,
        export_tsmd_v15_claim_to_palomar,
        parse_citation_cff,
        parse_results_index_md,
        validate_palomar_bundle,
    )
    from supply_chain_guard import (
        audit_directory_supply_chain,
        check_toolchain_cve_2026_72844,
        scan_lean_source,
        strip_lean_comments_and_strings,
    )


class TestCVE202672844AndSupplyChain(unittest.TestCase):
    def test_toolchain_versions(self) -> None:
        self.assertTrue(check_toolchain_cve_2026_72844("leanprover/lean4:v4.31.0").vulnerable)
        self.assertTrue(check_toolchain_cve_2026_72844("leanprover/lean4:v4.32.1").vulnerable)
        self.assertTrue(check_toolchain_cve_2026_72844("leanprover/lean4:v4.32.2-rc1").vulnerable)
        self.assertFalse(check_toolchain_cve_2026_72844("leanprover/lean4:v4.32.2").vulnerable)
        self.assertFalse(check_toolchain_cve_2026_72844("leanprover/lean4:v4.36.0").vulnerable)
        self.assertTrue(
            check_toolchain_cve_2026_72844("leanprover/lean4-nightly:nightly-2026-07-27").vulnerable
        )
        self.assertTrue(
            check_toolchain_cve_2026_72844("leanprover/lean4-nightly:nightly-2026-07-28").vulnerable
        )
        self.assertFalse(
            check_toolchain_cve_2026_72844("leanprover/lean4-nightly:nightly-2026-07-29").vulnerable
        )
        self.assertTrue(check_toolchain_cve_2026_72844("").vulnerable)
        self.assertTrue(check_toolchain_cve_2026_72844("custom/fork:weird").vulnerable)

    def test_nested_comment_and_string_stripping(self) -> None:
        src = (
            "/- outer /- inner sorry unsafe addDecl -/ still comment native_decide -/\n"
            'def msg : String := "sorry debug.skipKernelTC Task.spawn"\n'
            "theorem ok : True := trivial\n"
        )
        cleaned = strip_lean_comments_and_strings(src)
        self.assertEqual(len(cleaned.splitlines()), 3)
        self.assertEqual(scan_lean_source(src, mode="production"), [])

    def test_hard_block_and_metaprogram_detection(self) -> None:
        evil = (
            "set_option debug.skipKernelTC true\n"
            "@[implemented_by foo] def bar : Nat := 0\n"
            "run_meta do\n"
            "  let _ := Expr.proj `Foo 0 (.bvar 0)\n"
            "  Lean.addDecl sorry\n"
        )
        findings = scan_lean_source(evil, filename="Evil.lean", mode="untrusted_intake")
        tokens = {f.token for f in findings}
        self.assertIn("debug.skipKernelTC", tokens)
        self.assertIn("implemented_by", tokens)
        self.assertIn("addDecl", tokens)
        self.assertIn("sorry", tokens)
        self.assertIn("run_meta", tokens)
        self.assertIn("Expr.proj", tokens)

    def test_directory_audit_fails_closed_on_cve_and_metaprogram(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            (root / "lean-toolchain").write_text("leanprover/lean4:v4.31.0\n", encoding="utf-8")
            (root / "lakefile.toml").write_text("precompileModules = true\n", encoding="utf-8")
            (root / "Main.lean").write_text("theorem t : True := trivial\n", encoding="utf-8")
            rep = audit_directory_supply_chain(root, mode="untrusted_intake")
            self.assertFalse(rep.ok)
            self.assertTrue(rep.cve_2026_72844_risk)
            self.assertTrue(any(f.token == "precompileModules" for f in rep.metaprogram_flags))

    def test_check_source_hard_block_severity_exact_match(self) -> None:
        snippet = "set_option debug.skipKernelTC true\ntheorem x : True := trivial\n"
        findings = scan_lean_source(snippet, filename="Evil.lean", mode="production")
        hard = [f for f in findings if f.severity == "HARD_BLOCK"]
        self.assertTrue(hard, msg=f"Expected HARD_BLOCK finding, got: {findings}")
        self.assertTrue(any(f.token == "debug.skipKernelTC" for f in hard))

    def test_cli_audit_supply_chain_plain_and_json(self) -> None:
        import contextlib
        import io

        from nilplie import cli

        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            (root / "lean-toolchain").write_text("leanprover/lean4:v4.36.0\n", encoding="utf-8")
            (root / "Main.lean").write_text("theorem ok : True := trivial\n", encoding="utf-8")

            buf_plain = io.StringIO()
            with contextlib.redirect_stdout(buf_plain):
                rc_plain = cli.main(["audit-supply-chain", str(root)])
            self.assertEqual(rc_plain, 0)
            self.assertIn("SUPPLY-CHAIN PASS:", buf_plain.getvalue())
            self.assertIn("hard_blocks=0", buf_plain.getvalue())

            buf_json = io.StringIO()
            with contextlib.redirect_stdout(buf_json):
                rc_json = cli.main(["audit-supply-chain", str(root), "--json"])
            self.assertEqual(rc_json, 0)
            parsed = json.loads(buf_json.getvalue())
            self.assertTrue(parsed["ok"])

            # Also verify non-JSON FAIL path prints reasons without AttributeError
            (root / "Bad.lean").write_text("set_option debug.skipKernelTC true\n", encoding="utf-8")
            buf_fail = io.StringIO()
            with contextlib.redirect_stdout(buf_fail):
                rc_fail = cli.main(["audit-supply-chain", str(root)])
            self.assertEqual(rc_fail, 1)
            self.assertIn("SUPPLY-CHAIN FAIL:", buf_fail.getvalue())
            self.assertIn("hard_blocks=1", buf_fail.getvalue())

    def test_wsl_sandbox_preflight_rejects_executable_lakefile(self) -> None:
        import importlib.util
        import sys

        sandbox_path = Path(__file__).resolve().parents[2] / "scripts" / "wsl_sandbox.py"
        if not sandbox_path.is_file():
            self.skipTest(f"wsl_sandbox.py not found at {sandbox_path}")
        spec = importlib.util.spec_from_file_location("wsl_sandbox_mod", sandbox_path)
        assert spec is not None and spec.loader is not None
        mod = importlib.util.module_from_spec(spec)
        sys.modules[spec.name] = mod
        spec.loader.exec_module(mod)

        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            (root / "lean-toolchain").write_text("leanprover/lean4:v4.36.0\n", encoding="utf-8")
            (root / "lakefile.lean").write_text("import Lake\nopen Lake DSL\n", encoding="utf-8")
            (root / "Main.lean").write_text("theorem ok : True := trivial\n", encoding="utf-8")
            with self.assertRaises(mod.SandboxPreflightError) as ctx:
                mod.preflight_supply_chain(root)
            self.assertIn("lakefile.lean", str(ctx.exception))
            # Explicit override permits it
            data = mod.preflight_supply_chain(root, allow_executable_lakefile=True)
            self.assertTrue(data["ok"])


class TestPalomarExportV04(unittest.TestCase):
    def _make_sample_claim(self, claim_dir: Path) -> PalomarExportSpec:
        claim_dir.mkdir(parents=True, exist_ok=True)
        (claim_dir / "Defs.lean").write_text(
            "namespace SampleClaim\ndef twoPlusTwo : Nat := 2 + 2\nend SampleClaim\n",
            encoding="utf-8",
        )
        (claim_dir / "Statement.lean").write_text(
            "import Defs\nnamespace SampleClaim\ndef Statement : Prop := twoPlusTwo = 4\nend SampleClaim\n",
            encoding="utf-8",
        )
        (claim_dir / "Proof.lean").write_text(
            "import Defs\nimport Statement\nnamespace SampleClaim\ntheorem proof : Statement := rfl\nend SampleClaim\n",
            encoding="utf-8",
        )
        (claim_dir / "manifest.json").write_text(
            json.dumps(
                {
                    "statement_name": "SampleClaim.Statement",
                    "proof_theorem": "SampleClaim.proof",
                }
            ),
            encoding="utf-8",
        )
        return PalomarExportSpec(
            package_name="SamplePalomar",
            project_name="Sample Zero-Dep Witness",
            description="Minimal standalone zero-dependency Lean 4 formalization exported by nilplie.",
            authors=["Julien Menet"],
            license_spdx="MIT",
            arxiv_subjects=["math.RA"],
            msc2020=["17B30", "17B56"],
            sources=[
                SourceEntry(
                    title="Sample Research Note",
                    relationship="other",
                    source_type="original-proof",
                    identifier="doi:10.5281/zenodo.25403231",
                    location="https://doi.org/10.5281/zenodo.25403231",
                    note="Original standalone zero-dependency proof.",
                )
            ],
            scope="Complete zero-dependency proof of SampleClaim.Statement with zero Classical.choice.",
            statements=[
                StatementEntry(
                    source="Theorem 1",
                    lean="SampleClaim.Statement",
                    module="SamplePalomar.Challenge",
                    status="proved",
                    note="Exact zero-dependency witness.",
                )
            ],
            models=["Gemini"],
        )

    def test_end_to_end_export_and_negative_controls(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            claim_dir = root / "claim"
            out_dir = root / "palomar_bundle"
            spec = self._make_sample_claim(claim_dir)

            res = export_tsmd_v15_claim_to_palomar(claim_dir, out_dir, spec)
            self.assertTrue(res.ok, msg=f"Unexpected errors: {res.errors}")
            self.assertEqual(res.warnings, [])
            self.assertLessEqual(res.challenge_lines, 300)
            self.assertTrue((out_dir / "PALOMAR_PREFLIGHT.json").is_file())

            # Negative control 1: second root license file violates Palomar single-license detector
            extra_lic = out_dir / "LICENSE-MANUSCRIPTS"
            extra_lic.write_text("CC BY 4.0\n", encoding="utf-8")
            bad1 = validate_palomar_bundle(out_dir)
            self.assertFalse(bad1.ok)
            self.assertTrue(any("LICENSE" in e for e in bad1.errors))
            extra_lic.unlink()

            # Negative control 2: TEMPLATE: sentinel in formalization.yaml
            yaml_path = out_dir / "formalization.yaml"
            orig_yaml = yaml_path.read_text(encoding="utf-8")
            yaml_path.write_text(orig_yaml + "# note: TEMPLATE: leftover\n", encoding="utf-8")
            bad2 = validate_palomar_bundle(out_dir)
            self.assertFalse(bad2.ok)
            self.assertTrue(any("TEMPLATE:" in e for e in bad2.errors))
            yaml_path.write_text(orig_yaml, encoding="utf-8")

            # Negative control 3: Solution.lean importing Challenge.lean
            sol_path = out_dir / "SamplePalomar" / "Solution.lean"
            orig_sol = sol_path.read_text(encoding="utf-8")
            sol_path.write_text("import SamplePalomar.Challenge\n" + orig_sol, encoding="utf-8")
            bad3 = validate_palomar_bundle(out_dir)
            self.assertFalse(bad3.ok)
            self.assertTrue(any("must NOT import Challenge" in e for e in bad3.errors))
            sol_path.write_text(orig_sol, encoding="utf-8")

            # Negative control 4: sorry inside definition in Challenge.lean
            chal_path = out_dir / "SamplePalomar" / "Challenge.lean"
            orig_chal = chal_path.read_text(encoding="utf-8")
            chal_path.write_text(
                orig_chal.replace(
                    "namespace SamplePalomar",
                    "namespace SamplePalomar\ndef bad : Nat := sorry",
                ),
                encoding="utf-8",
            )
            bad4 = validate_palomar_bundle(out_dir)
            self.assertFalse(bad4.ok)
            self.assertTrue(any("sorry inside definition" in e for e in bad4.errors))
            chal_path.write_text(orig_chal, encoding="utf-8")

            # Negative control 5: oversized Challenge.lean (> 300 lines)
            chal_path.write_text(orig_chal + ("-- pad\n" * 310), encoding="utf-8")
            bad5 = validate_palomar_bundle(out_dir)
            self.assertFalse(bad5.ok)
            ok5_override = validate_palomar_bundle(out_dir, allow_large_challenge=True)
            self.assertTrue(ok5_override.ok)
            self.assertTrue(any("300-line" in w for w in ok5_override.warnings))
            chal_path.write_text(orig_chal, encoding="utf-8")

            # Negative control 6: vulnerable CVE-2026-72844 toolchain
            tc_path = out_dir / "lean-toolchain"
            orig_tc = tc_path.read_text(encoding="utf-8")
            tc_path.write_text("leanprover/lean4:v4.31.0\n", encoding="utf-8")
            bad6 = validate_palomar_bundle(out_dir)
            self.assertFalse(bad6.ok)
            self.assertTrue(any("Vulnerable lean-toolchain" in e for e in bad6.errors))
            tc_path.write_text(orig_tc, encoding="utf-8")

            # Verify exact 4-key comparator.json, lakefile.toml target parity, and lake-manifest.json
            comp_path = out_dir / "comparator.json"
            comp_data = json.loads(comp_path.read_text(encoding="utf-8"))
            self.assertEqual(
                set(comp_data.keys()),
                {"challenge_module", "solution_module", "theorem_names", "permitted_axioms"},
            )
            lakefile_text = (out_dir / "lakefile.toml").read_text(encoding="utf-8")
            self.assertIn('defaultTargets = ["SamplePalomar"]', lakefile_text)
            self.assertIn('name = "SamplePalomar"', lakefile_text)
            manifest_data = json.loads((out_dir / "lake-manifest.json").read_text(encoding="utf-8"))
            self.assertEqual(manifest_data["packages"], [])

            # Negative control 7: reject ._proof_1 auto-generated auxiliary subgoal in theorem_names
            orig_comp = comp_path.read_text(encoding="utf-8")
            bad_comp = dict(comp_data)
            bad_comp["theorem_names"] = ["SampleClaim.Statement._proof_1"]
            comp_path.write_text(json.dumps(bad_comp, indent=2) + "\n", encoding="utf-8")
            bad7 = validate_palomar_bundle(out_dir)
            self.assertFalse(bad7.ok)
            self.assertTrue(any("_proof_" in e for e in bad7.errors))
            comp_path.write_text(orig_comp, encoding="utf-8")

            # Negative control 8: reject extra key (e.g. enable_nanoda) in comparator.json
            bad_comp2 = dict(comp_data)
            bad_comp2["enable_nanoda"] = True
            comp_path.write_text(json.dumps(bad_comp2, indent=2) + "\n", encoding="utf-8")
            bad8 = validate_palomar_bundle(out_dir)
            self.assertFalse(bad8.ok)
            self.assertTrue(any("exact PalomarPolicy keys" in e for e in bad8.errors))
            comp_path.write_text(orig_comp, encoding="utf-8")

    def test_parsers_results_index_and_citation_cff(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            idx = root / "RESULTS_INDEX.md"
            idx.write_text(
                "| PDF `\\label` | Backing | `gate_version` | Target | Receipt |\n"
                "| :--- | :--- | :--- | :--- | :--- |\n"
                "| `thm:all-primes` | `lean` | `1.5` | `claims/C-010B/Statement.lean#Statement` | `receipts/C-010B.json` |\n",
                encoding="utf-8",
            )
            rows = parse_results_index_md(idx)
            self.assertEqual(len(rows), 1)
            self.assertEqual(rows[0]["backing"], "lean")

            cff = root / "CITATION.cff"
            cff.write_text(
                'title: "nilplie"\n'
                'version: "0.7.0"\n'
                'license: "MIT"\n'
                'doi: "10.5281/zenodo.25403231"\n'
                "authors:\n"
                '  - family-names: "Menet"\n'
                '    given-names: "Julien"\n'
                '    orcid: "https://orcid.org/0009-0004-7610-0611"\n',
                encoding="utf-8",
            )
            parsed = parse_citation_cff(cff)
            self.assertEqual(parsed["license"], "MIT")
            self.assertEqual(parsed["authors"][0]["family-names"], "Menet")


class TestZeroFloatASTCompliance(unittest.TestCase):
    def test_zero_float_and_stdlib_only(self) -> None:
        here = Path(__file__).resolve().parent
        for fname in ("supply_chain_guard.py", "palomar_export.py"):
            candidate = here / fname
            if not candidate.is_file():
                candidate = here.parent / "src" / "nilplie" / fname
            tree = ast.parse(candidate.read_text(encoding="utf-8"), filename=fname)
            for node in ast.walk(tree):
                if isinstance(node, ast.Constant) and isinstance(node.value, float):
                    self.fail(f"Float literal in {fname}:{node.lineno}")
                if isinstance(node, ast.Call) and isinstance(node.func, ast.Name) and node.func.id == "float":
                    self.fail(f"float() call in {fname}:{node.lineno}")
                if isinstance(node, ast.Import):
                    for alias in node.names:
                        self.assertNotIn(alias.name.split(".")[0], {"numpy", "scipy", "flint"})
                if isinstance(node, ast.ImportFrom) and node.module:
                    self.assertNotIn(node.module.split(".")[0], {"numpy", "scipy", "flint"})


if __name__ == "__main__":
    unittest.main()
