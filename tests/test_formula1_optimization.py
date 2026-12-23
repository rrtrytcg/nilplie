"""Tests for Formula 1 Lean 4.36.0 & 5-Kernel Optimization Brief (v1.2):
- Independent stock-toolchain full-closure hasher (`closure_hash.py`) + Mutant B self-test.
- Phase 1 targeted named-declaration `leanexport` + trimmed standalone imports (`export_bytes` < 2 MB).
- Phase 3 opt-in `slean` front-end guardrail (`_resolve_slean_tool` rejects non-frontend seal kernels).
- `nilplie bench diff` report-only heartbeat handling for alternate front-end engines.
"""

from __future__ import annotations

import json
import shutil
from pathlib import Path

import pytest

from nilplie.certificates import (
    ALLOWED_LEAN_AXIOMS,
    _resolve_slean_tool,
    verify_lean_cert_code,
)
from nilplie.closure_hash import (
    hash_module_theorems_stock,
    verify_closure_hashes_against_baseline,
)
from nilplie.sniper import snipe_conjecture


def test_slean_override_rejects_seal_kernels(tmp_path: Path) -> None:
    """Hard Guardrail #1: slean override must NEVER be allowed for any of the 5 seal kernels."""
    for forbidden in ("leanchecker", "leanchecker-paranoid", "nanoda_bin", "con-leche", "con-ron"):
        with pytest.raises(ValueError, match="Refusing to override non-frontend tool"):
            _resolve_slean_tool(forbidden, tmp_path)


def test_slean_override_missing_dir_fails_closed(tmp_path: Path) -> None:
    missing = tmp_path / "does_not_exist"
    with pytest.raises(FileNotFoundError):
        _resolve_slean_tool("lean", missing)


@pytest.mark.skipif(
    shutil.which("lean") is None or shutil.which("leanchecker") is None,
    reason="Lean 4 / leanchecker not installed on PATH",
)
def test_closure_hasher_parity_and_mutant_b_detection(tmp_path: Path) -> None:
    """Verify stock-toolchain full-closure hasher is deterministic, catches Mutant B
    (spoofing reachable `isValidMat` to `true` while leaving theorem text untouched),
    and Phase 1 targeted `leanexport` emits < 2 MB / < 1,000 constants.
    """
    res = snipe_conjecture(
        domain="graphs",
        claim="qcent_eq_comm",
        min_n=2,
        max_n=2,
        primes=(2,),
        verify_lean=False,
        paranoid=False,
    )
    assert res["refuted"] is True
    code = str(res["lean_code"])
    mod = str(res["module_name"])
    thms = list(res["theorems"])

    # Confirm Phase 1 trimmed `Init.Data.List.Range`
    assert "import Init.Data.List.Range" not in code
    assert "import Init.Data.Option.Basic" in code

    base_dir = tmp_path / "base"
    v = verify_lean_cert_code(code, thms, work_dir=base_dir, module_name=mod, paranoid=True)
    assert v["ok"] is True
    assert v["frontend_engine"] == "stock"
    assert set(v["axioms_used"]).issubset(ALLOWED_LEAN_AXIOMS)  # type: ignore[arg-type]
    assert int(v["export_bytes"]) > 0
    assert int(v["export_bytes"]) < 2_000_000, f"Expected targeted export < 2 MB, got {v['export_bytes']}"
    assert int(v["export_constants"]) < 1_000, f"Expected targeted export < 1000 consts, got {v['export_constants']}"

    base_hashes = hash_module_theorems_stock(mod, thms, olean_dir=base_dir)
    ok_self, diffs_self = verify_closure_hashes_against_baseline(base_hashes, base_hashes)
    assert ok_self and not diffs_self

    # Mutant B: spoof `isValidMat` to `true` while leaving theorem statement 100% untouched
    needle = "def isValidMat (nrows ncols : Nat) (A : SparseMat) : Bool :=\n  isValidMatRange ncols 0 nrows A"
    spoof = "def isValidMat (_nrows _ncols : Nat) (_A : SparseMat) : Bool :=\n  true"
    assert needle in code
    mut_code = code.replace(needle, spoof, 1)

    mut_dir = tmp_path / "mutant_b"
    v_mut = verify_lean_cert_code(mut_code, thms, work_dir=mut_dir, module_name=mod, paranoid=False)
    assert v_mut["ok"] is True  # Proof still compiles!
    mut_hashes = hash_module_theorems_stock(mod, thms, olean_dir=mut_dir)
    ok_mut, diffs_mut = verify_closure_hashes_against_baseline(base_hashes, mut_hashes)
    assert not ok_mut, "Stock closure hasher MUST catch Mutant B (definition spoof)!"
    assert len(diffs_mut) == len(thms)


def test_bench_diff_report_only_hb_for_slean(tmp_path: Path) -> None:
    """Hard Guardrail #4: heartbeats are report-only for alternate toolchains (`slean`),
    but remain gated for stock toolchain runs.
    """
    import importlib.util

    bench_script = Path(__file__).resolve().parents[1] / "scripts" / "run_bench.py"
    spec = importlib.util.spec_from_file_location("run_bench_mod", bench_script)
    assert spec and spec.loader
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)

    base_jsonl = tmp_path / "base.jsonl"
    slean_jsonl = tmp_path / "slean.jsonl"
    base_rec = {
        "case_id": "T2_test",
        "tier": "T2",
        "frontend_engine": "stock",
        "verdict_matches_expected": True,
        "solver_wall_ms": 5000.0,
        "total_wall_ms": 5000.0,
        "lean_heartbeats": 1000,
    }
    slean_rec = {
        "case_id": "T2_test",
        "tier": "T2",
        "frontend_engine": "slean",
        "verdict_matches_expected": True,
        "solver_wall_ms": 3000.0,
        "total_wall_ms": 3000.0,
        "lean_heartbeats": 2000,  # +100% HB, must NOT fail because report-only for slean
    }
    base_jsonl.write_text(json.dumps(base_rec) + "\n", encoding="utf-8")
    slean_jsonl.write_text(json.dumps(slean_rec) + "\n", encoding="utf-8")

    table, ok = mod.diff_runs(base_jsonl, slean_jsonl)
    assert ok is True
    assert "report-only" in table
