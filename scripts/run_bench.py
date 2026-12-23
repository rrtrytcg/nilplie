"""Stratified Velocity Benchmark Suite & Telemetry Runner (`nilplie bench`).

Implements Slices 1 & 2 of the `nilplie bench` spec (v1.0):
- Stratified manifest execution (T0/T1/T2/T3) with 1 warm-up + N measured iterations.
- Warm-worker mode for T0/T1 (measures `import_overhead_ms` once at boot, eliminating
  the ~750 ms Python/FLINT startup floor from solver latency) + `--cold-subprocess` opt-in.
- T2 end-to-end 5-kernel certificate telemetry: Lean compile heartbeats (`-Dtrace.profiler.output`),
  optional `--profile-lean` flamegraph retention, and per-kernel vault critical-path breakdown.
- Correctness lock (`verdict_matches_expected`) + hard timeouts as first-class outcomes.
- `diff <baseline.jsonl> <current.jsonl>` regression table + CI exit gating
  (`> 10%` AND `> 50 ms` solver wall regression, or `> 5%` Lean heartbeat regression).
"""

from __future__ import annotations

import argparse
import contextlib
import io
import json
import os
import platform
import statistics
import subprocess
import sys
import tempfile
import time
from datetime import UTC, datetime
from pathlib import Path
from typing import Any

NILPLIE_ROOT = Path(__file__).resolve().parents[1]
SRC_ROOT = NILPLIE_ROOT / "src"
if str(SRC_ROOT) not in sys.path:
    sys.path.insert(0, str(SRC_ROOT))

from nilplie.telemetry import (
    flush_captured_spans,
    peak_rss_bytes,
    span,
    start_span_capture,
)

DEFAULT_MANIFEST = NILPLIE_ROOT / "benchmarks" / "nilplie_suite" / "manifest.json"
DEFAULT_OUT_DIR = NILPLIE_ROOT.parent / "outputs" / "telemetry"


def _git_sha() -> str:
    try:
        res = subprocess.run(
            ["git", "rev-parse", "--short", "HEAD"],
            cwd=NILPLIE_ROOT,
            capture_output=True,
            text=True,
            timeout=5,
            check=False,
        )
        if res.returncode == 0 and res.stdout.strip():
            return res.stdout.strip()
    except OSError:
        pass
    return "unknown"


def _run_builtin_case(name: str) -> str:
    """Execute a built-in Python benchmark workload and return its verdict token."""
    if name == "graph_small_ops":
        from nilplie import bider_dims, complete_graph, cycle_graph, der_dim, path_graph

        with span("parse_and_gate", workload="K3_P4_C5"):
            models = [complete_graph(3), path_graph(4), cycle_graph(5)]
        with span("algebra_ops", algebras=len(models)):
            for m in models:
                _ = der_dim(m.tensor, p=2)
                _ = der_dim(m.tensor, p=5)
                _ = bider_dims(m.tensor, p=2)
                _ = bider_dims(m.tensor, p=5)
        return "PROVED"

    if name == "petersen_cohomology":
        from nilplie import leibniz_hl2_trivial_dim, petersen_graph, qcent_dim

        with span("parse_and_gate", workload="petersen_dim25"):
            pet = petersen_graph()
        with span("cohomology_and_qcent", dim=pet.tensor.dim):
            qc = qcent_dim(pet.tensor, p=2)
            hl2 = leibniz_hl2_trivial_dim(pet.tensor, p=5)
            if qc != 376 or hl2 <= 0:
                raise AssertionError(f"Unexpected Petersen invariants: qcent={qc}, hl2={hl2}")
        return "PROVED"

    if name == "cadical_order3_slice_rank":
        from nilplie import exact_order3_slice_rank_f2_sat

        with span("cadical_sat", dim=3, order=3, prime=2) as sp:
            t3 = [[[1 if (i == j == k) else 0 for k in range(3)] for j in range(3)] for i in range(3)]
            res = exact_order3_slice_rank_f2_sat(t3)
            sr = res.get("exact_slice_rank")
            sp["slice_rank"] = sr
            if sr != 3:
                raise AssertionError(f"Expected slice rank 3 for I_3^(3), got {res}")
        return "PROVED"

    if name == "fof_sentinels":
        fof_dir = Path.home() / ".gemini" / "config" / "skills" / "fact-or-fiction"
        if not fof_dir.is_dir():
            raise FileNotFoundError(f"FACT-OR-FICTION-1.0 skill directory not found at {fof_dir}")
        if str(fof_dir) not in sys.path:
            sys.path.insert(0, str(fof_dir))
        from planted_fiction_suite import sentinels as sen

        with span("fact_or_fiction_sentinels") as sp:
            cal = sen.run_sentinel_calibration()
            sp["caught"] = cal["caught"]
            sp["total"] = len(cal["sentinels"])
            if not cal["passed"]:
                raise AssertionError(f"Sentinel calibration failed: {cal}")
        return "SPEC_DRIFT"

    if name == "scale_dim36_k8_nilpotent":
        from nilplie import complete_graph, der_dim, qcent_dim

        with span("parse_and_gate", workload="K8_dim36"):
            k8 = complete_graph(8)
        with span("scale_dim36_ops", dim=k8.tensor.dim) as sp:
            d2 = der_dim(k8.tensor, p=2)
            d3 = der_dim(k8.tensor, p=3)
            qc2 = qcent_dim(k8.tensor, p=2)
            sp["der_f2"] = d2
            sp["der_f3"] = d3
            sp["qcent_f2"] = qc2
            if k8.tensor.dim != 36 or d2 <= 0 or d3 <= 0 or qc2 <= 0:
                raise AssertionError(f"Unexpected K_8 dim-36 invariants: dim={k8.tensor.dim}, d2={d2}, d3={d3}")
        return "PROVED"

    if name == "scale_k3_hypergraph_n6_flattenings":
        from nilplie import all_bipartition_flattening_snfs, from_hypergraph

        # Dense 6-vertex 3-uniform hypergraph (10 triples -> dim = 6 + 10 = 16, rich 2|2 flattening cuts)
        edges = [
            (0, 1, 2), (0, 1, 3), (0, 2, 4), (0, 3, 5), (0, 4, 5),
            (1, 2, 5), (1, 3, 4), (1, 4, 5), (2, 3, 4), (2, 3, 5),
        ]
        with span("parse_and_gate", workload="H3_n6_m10"):
            h_model = from_hypergraph(6, edges)
        with span("scale_hypergraph_flattenings", n=6, edges=len(edges), dim=h_model.tensor.dim) as sp:
            snfs = all_bipartition_flattening_snfs(h_model.tensor)
            sp["cuts_computed"] = len(snfs)
            if len(snfs) != 7:
                raise AssertionError(f"Expected 7 bipartition flattening SNFs, got {len(snfs)}")
        return "PROVED"

    raise ValueError(f"Unknown builtin benchmark case: {name!r}")


def _extract_cli_verdict(stdout: str, rc: int) -> str:
    if rc != 0:
        return "ERROR"
    text = stdout.strip()
    if not text:
        return "PROVED"
    try:
        payload = json.loads(text)
    except json.JSONDecodeError:
        return "PROVED"
    if isinstance(payload, dict):
        status = str(payload.get("status", "")).upper()
        if status in ("REFUTED", "COUNTEREXAMPLE", "FOUND"):
            return "REFUTED"
        if payload.get("counterexample") or payload.get("witness") or payload.get("refuted") is True:
            return "REFUTED"
        if status in ("PROVED", "CLEAN", "VERIFIED", "NO_COUNTEREXAMPLE"):
            return "PROVED"
    return "PROVED"


def _aggregate_spans(raw_spans: list[dict[str, Any]]) -> list[dict[str, Any]]:
    """Aggregate repeated child spans of the same stage into clean stage summaries."""
    by_stage: dict[str, dict[str, Any]] = {}
    for sp in raw_spans:
        st = str(sp.get("stage", "unknown"))
        if st not in by_stage:
            by_stage[st] = {
                "stage": st,
                "wall_ms": 0.0,
                "cpu_ms": 0.0,
                "calls": 0,
            }
        agg = by_stage[st]
        agg["wall_ms"] = round(agg["wall_ms"] + float(sp.get("wall_ms", 0.0)), 3)
        agg["cpu_ms"] = round(agg["cpu_ms"] + float(sp.get("cpu_ms", 0.0)), 3)
        agg["calls"] += 1
        for k, v in sp.items():
            if k in ("stage", "wall_ms", "cpu_ms", "pid"):
                continue
            if k == "heartbeats" and isinstance(v, (int, float)):
                agg["heartbeats"] = int(agg.get("heartbeats", 0)) + int(v)
            elif isinstance(v, (int, float)) and k in ("rows", "cols", "nnz", "vars", "clauses", "conflicts"):
                agg[k] = max(agg.get(k, 0), v)
            elif k not in agg:
                agg[k] = v
    return list(by_stage.values())


def _extract_lean_and_vault_metrics(
    spans: list[dict[str, Any]],
) -> tuple[int, dict[str, int], int, int, dict[str, dict[str, float]], str]:
    heartbeats = 0
    per_kernel: dict[str, int] = {}
    export_bytes = 0
    export_constants = 0
    frontend_ms = 0.0
    frontend_engine = "stock"
    for sp in spans:
        if sp.get("stage") == "lean_elaborate":
            heartbeats += int(sp.get("heartbeats", 0))
            frontend_ms += float(sp.get("wall_ms", 0.0))
            if sp.get("frontend_engine"):
                frontend_engine = str(sp["frontend_engine"])
        if sp.get("stage") == "vault_5kernel":
            if isinstance(sp.get("per_kernel_ms"), dict):
                per_kernel = {str(k): int(v) for k, v in sp["per_kernel_ms"].items()}
            export_bytes = int(sp.get("export_bytes", 0))
            export_constants = int(sp.get("export_constants", 0))

    classified: dict[str, dict[str, float]] = {}
    if per_kernel or frontend_ms > 0:
        classified = {
            "frontend_ms": {"lean_elaborate": round(frontend_ms, 3)},
            "olean_replaying_ms": {
                k: float(v) for k, v in per_kernel.items() if k in ("leanchecker", "leanchecker_paranoid")
            },
            "export_consuming_ms": {
                k: float(v)
                for k, v in per_kernel.items()
                if k in ("leanexport", "nanoda_bin", "con_leche", "con_ron")
            },
        }
    return heartbeats, per_kernel, export_bytes, export_constants, classified, frontend_engine


def _warm_worker_loop() -> int:
    """Persistent warm worker process: imports `nilplie` once, then executes cases over stdin/stdout JSONL."""
    t_imp0 = time.perf_counter_ns()
    import nilplie  # noqa: F401
    from nilplie.cli import main as cli_main

    import_ms = round((time.perf_counter_ns() - t_imp0) / 1_000_000, 3)
    print(json.dumps({"ready": True, "import_overhead_ms": import_ms}), flush=True)

    for line in sys.stdin:
        line = line.strip()
        if not line:
            continue
        req = json.loads(line)
        if req.get("cmd") == "quit":
            break
        case = req["case"]
        runner = case.get("runner", "cli")
        start_span_capture()
        t0 = time.perf_counter_ns()
        verdict = "ERROR"
        stderr_tail = ""
        try:
            if runner == "python_builtin":
                verdict = _run_builtin_case(str(case["builtin_case"]))
            elif runner == "cli":
                cmd_raw = list(case["command"])
                cli_argv = cmd_raw[1:] if (cmd_raw and cmd_raw[0] == "nilplie") else cmd_raw
                buf_out = io.StringIO()
                buf_err = io.StringIO()
                with contextlib.redirect_stdout(buf_out), contextlib.redirect_stderr(buf_err):
                    rc = int(cli_main(cli_argv))
                verdict = _extract_cli_verdict(buf_out.getvalue(), rc)
                if rc != 0:
                    stderr_tail = (buf_err.getvalue() or buf_out.getvalue())[-400:]
            else:
                raise ValueError(f"Unsupported runner: {runner!r}")
        except Exception as exc:  # noqa: BLE001
            verdict = "ERROR"
            stderr_tail = f"{type(exc).__name__}: {exc}"[-400:]
        solver_ms = round((time.perf_counter_ns() - t0) / 1_000_000, 3)
        spans = _aggregate_spans(flush_captured_spans())
        rss_mb = round(peak_rss_bytes() / (1024 * 1024), 2)
        resp = {
            "verdict": verdict,
            "timed_out": False,
            "solver_wall_ms": solver_ms,
            "total_wall_ms": solver_ms,
            "peak_rss_mb": rss_mb,
            "spans": spans,
            "stderr_tail": stderr_tail,
        }
        print(json.dumps(resp), flush=True)
    return 0


class _WarmWorkerClient:
    """Client managing a single persistent warm worker subprocess."""

    def __init__(self, *, profile_lean_dir: Path | None = None) -> None:
        env = os.environ.copy()
        env["NILPLIE_TELEMETRY"] = "1"
        env.pop("NILPLIE_TELEMETRY_FILE", None)
        if profile_lean_dir is not None:
            env["NILPLIE_PROFILE_LEAN_DIR"] = str(profile_lean_dir)
        existing_pp = env.get("PYTHONPATH", "")
        env["PYTHONPATH"] = f"{SRC_ROOT}{os.pathsep}{existing_pp}" if existing_pp else str(SRC_ROOT)

        t_boot0 = time.perf_counter_ns()
        self.proc = subprocess.Popen(
            [sys.executable, str(Path(__file__).resolve()), "--_internal-warm-worker"],
            cwd=NILPLIE_ROOT,
            env=env,
            stdin=subprocess.PIPE,
            stdout=subprocess.PIPE,
            stderr=subprocess.PIPE,
            text=True,
        )
        assert self.proc.stdout is not None
        ready_line = self.proc.stdout.readline()
        self.boot_wall_ms = round((time.perf_counter_ns() - t_boot0) / 1_000_000, 3)
        if not ready_line:
            err = self.proc.stderr.read() if self.proc.stderr else ""
            raise RuntimeError(f"Warm worker failed to start: {err}")
        meta = json.loads(ready_line)
        self.import_overhead_ms = float(meta.get("import_overhead_ms", self.boot_wall_ms))

    def run_case(self, case: dict[str, Any]) -> dict[str, Any]:
        assert self.proc.stdin is not None and self.proc.stdout is not None
        self.proc.stdin.write(json.dumps({"cmd": "run", "case": case}) + "\n")
        self.proc.stdin.flush()
        line = self.proc.stdout.readline()
        if not line:
            err = self.proc.stderr.read() if self.proc.stderr else ""
            return {
                "verdict": "ERROR",
                "timed_out": False,
                "solver_wall_ms": 0.0,
                "total_wall_ms": 0.0,
                "peak_rss_mb": 0.0,
                "spans": [],
                "stderr_tail": f"Worker exited unexpectedly: {err[-300:]}",
            }
        res = json.loads(line)
        res["import_overhead_ms"] = self.boot_wall_ms
        return res

    def close(self) -> None:
        if self.proc.poll() is None:
            try:
                assert self.proc.stdin is not None
                self.proc.stdin.write(json.dumps({"cmd": "quit"}) + "\n")
                self.proc.stdin.flush()
                self.proc.wait(timeout=5)
            except (OSError, subprocess.TimeoutExpired):
                self.proc.kill()


def _run_cold_iteration(
    case: dict[str, Any], *, profile_lean_dir: Path | None = None
) -> dict[str, Any]:
    timeout_s = float(case.get("timeout_ms", 15000)) / 1000.0
    runner = case.get("runner", "cli")

    with tempfile.NamedTemporaryFile(
        prefix="nilplie_tel_", suffix=".jsonl", delete=False
    ) as tf:
        tel_path = Path(tf.name)

    env = os.environ.copy()
    env["NILPLIE_TELEMETRY"] = "1"
    env["NILPLIE_TELEMETRY_FILE"] = str(tel_path)
    if profile_lean_dir is not None:
        env["NILPLIE_PROFILE_LEAN_DIR"] = str(profile_lean_dir)
    existing_pp = env.get("PYTHONPATH", "")
    env["PYTHONPATH"] = f"{SRC_ROOT}{os.pathsep}{existing_pp}" if existing_pp else str(SRC_ROOT)

    if runner == "cli":
        cmd_raw = list(case["command"])
        if cmd_raw and cmd_raw[0] == "nilplie":
            cmd = [sys.executable, "-m", "nilplie.cli", *cmd_raw[1:]]
        else:
            cmd = cmd_raw
    elif runner == "python_builtin":
        cmd = [
            sys.executable,
            str(Path(__file__).resolve()),
            "--_internal-builtin",
            str(case["builtin_case"]),
        ]
    else:
        raise ValueError(f"Unsupported runner: {runner!r}")

    t0 = time.perf_counter_ns()
    timed_out = False
    verdict = "ERROR"
    peak_rss_mb = 0.0
    stderr_tail = ""
    try:
        proc = subprocess.run(
            cmd,
            cwd=NILPLIE_ROOT,
            env=env,
            capture_output=True,
            text=True,
            timeout=timeout_s,
            check=False,
        )
        if runner == "python_builtin":
            lines = [ln.strip() for ln in proc.stdout.splitlines() if ln.strip()]
            if proc.returncode == 0 and lines:
                meta = json.loads(lines[-1])
                verdict = str(meta["verdict"])
                peak_rss_mb = float(meta.get("peak_rss_mb", 0.0))
            else:
                verdict = "ERROR"
                stderr_tail = (proc.stderr or proc.stdout)[-400:]
        else:
            verdict = _extract_cli_verdict(proc.stdout, proc.returncode)
            if proc.returncode != 0:
                stderr_tail = (proc.stderr or proc.stdout)[-400:]
    except subprocess.TimeoutExpired:
        timed_out = True
        verdict = "TIMEOUT"

    total_wall_ms = round((time.perf_counter_ns() - t0) / 1_000_000, 3)

    raw_spans: list[dict[str, Any]] = []
    if tel_path.exists():
        for line in tel_path.read_text(encoding="utf-8", errors="replace").splitlines():
            line = line.strip()
            if not line:
                continue
            try:
                raw_spans.append(json.loads(line))
            except json.JSONDecodeError:
                pass
        try:
            tel_path.unlink()
        except OSError:
            pass

    for sp in raw_spans:
        rss_val = sp.get("peak_rss_mb")
        if isinstance(rss_val, (int, float)) and float(rss_val) > peak_rss_mb:
            peak_rss_mb = float(rss_val)

    return {
        "verdict": verdict,
        "timed_out": timed_out,
        "import_overhead_ms": 0.0,
        "solver_wall_ms": total_wall_ms,
        "total_wall_ms": total_wall_ms,
        "peak_rss_mb": round(peak_rss_mb, 2),
        "spans": _aggregate_spans(raw_spans),
        "stderr_tail": stderr_tail,
    }


def run_benchmark_suite(
    *,
    manifest_path: Path,
    tiers: set[str] | None,
    case_filter: str | None,
    warmup: int,
    iters: int,
    warm_worker: bool,
    profile_lean: bool,
    out_path: Path,
) -> tuple[list[dict[str, Any]], bool]:
    manifest = json.loads(manifest_path.read_text(encoding="utf-8"))
    cases = list(manifest.get("cases", []))
    if tiers:
        cases = [c for c in cases if c.get("tier") in tiers]
    if case_filter:
        cases = [c for c in cases if case_filter in c.get("case_id", "")]

    git_sha = _git_sha()
    now_iso = datetime.now(UTC).strftime("%Y-%m-%dT%H:%M:%SZ")
    run_id = f"{now_iso}_{git_sha}"
    machine = f"{platform.system().lower()}-{platform.machine().lower()}"
    profile_lean_dir = (out_path.parent / "lean_profiles") if profile_lean else None

    records: list[dict[str, Any]] = []
    all_ok = True
    worker: _WarmWorkerClient | None = None

    has_warm_cases = warm_worker and any(c.get("tier") in ("T0", "T1") for c in cases)
    if has_warm_cases:
        worker = _WarmWorkerClient(profile_lean_dir=profile_lean_dir)
        print(
            f"[WARM WORKER] boot={worker.boot_wall_ms:.1f} ms "
            f"(nilplie+flint import={worker.import_overhead_ms:.1f} ms)"
        )

    out_path.parent.mkdir(parents=True, exist_ok=True)
    try:
        with out_path.open("w", encoding="utf-8", newline="\n") as fh:
            for case in cases:
                cid = case["case_id"]
                tier = case["tier"]
                expected = case["expected_verdict"]
                use_warm = (worker is not None) and (tier in ("T0", "T1"))
                c_iters = 1 if tier in ("T2", "T3") else iters
                c_warmup = 0 if tier in ("T2", "T3") else warmup

                def _exec_one(c: dict[str, Any] = case, w: bool = use_warm) -> dict[str, Any]:
                    if w and worker is not None:
                        return worker.run_case(c)
                    return _run_cold_iteration(c, profile_lean_dir=profile_lean_dir)

                for _ in range(c_warmup):
                    _exec_one()

                runs = [_exec_one() for _ in range(c_iters)]
                walls = [r["solver_wall_ms"] for r in runs]
                med_idx = walls.index(sorted(walls)[len(walls) // 2])
                rep = runs[med_idx]
                med_solver = round(statistics.median(walls), 3)
                p95_solver = round(sorted(walls)[min(len(walls) - 1, int(0.95 * len(walls)))], 3)
                imp_ms = round(float(rep.get("import_overhead_ms", 0.0)), 3)

                verdict_ok = (rep["verdict"] == expected) or (
                    rep["timed_out"] and expected == "TIMEOUT_EXPECTED"
                )
                if not verdict_ok:
                    all_ok = False

                hb, per_kernel, exp_bytes, exp_consts, kernel_classes, frontend_engine = _extract_lean_and_vault_metrics(
                    rep["spans"]
                )
                slowest_kernel = ""
                if per_kernel:
                    sk = max(per_kernel.items(), key=lambda kv: kv[1])
                    slowest_kernel = f"{sk[0]}={sk[1]}ms"

                rec: dict[str, Any] = {
                    "run_id": run_id,
                    "git_sha": git_sha,
                    "machine": machine,
                    "case_id": cid,
                    "tier": tier,
                    "mode": "warm_worker" if use_warm else "cold_subprocess",
                    "frontend_engine": frontend_engine,
                    "verdict": rep["verdict"],
                    "expected_verdict": expected,
                    "verdict_matches_expected": verdict_ok,
                    "timed_out": rep["timed_out"],
                    "iterations": c_iters,
                    "import_overhead_ms": imp_ms,
                    "solver_wall_ms": med_solver,
                    "total_wall_ms": round(med_solver + (0.0 if use_warm else imp_ms), 3),
                    "p95_wall_ms": p95_solver,
                    "all_wall_ms": walls,
                    "peak_rss_mb": rep["peak_rss_mb"],
                    "lean_heartbeats": hb,
                    "vault_per_kernel_ms": per_kernel,
                    "export_bytes": exp_bytes,
                    "export_constants": exp_consts,
                    "kernel_classification": kernel_classes,
                    "spans": rep["spans"],
                }
                if rep["stderr_tail"]:
                    rec["stderr_tail"] = rep["stderr_tail"]

                fh.write(json.dumps(rec) + "\n")
                records.append(rec)
                status = "PASS" if verdict_ok else "FAIL"
                extra = ""
                if hb > 0:
                    extra += f"  hb={hb:,}"
                if slowest_kernel:
                    extra += f"  slowest={slowest_kernel}"
                print(
                    f"[{status}] {cid:<34s} {tier} {'warm' if use_warm else 'cold':<4s} "
                    f"verdict={rep['verdict']:<10s} solver={med_solver:8.2f} ms  "
                    f"p95={p95_solver:8.2f} ms{extra}"
                )
    finally:
        if worker is not None:
            worker.close()

    return records, all_ok


def diff_runs(baseline_path: Path, current_path: Path) -> tuple[str, bool]:
    """Compare baseline and current JSONL benchmark outputs and enforce CI regression policy."""
    base = {
        r["case_id"]: r
        for r in (
            json.loads(ln)
            for ln in baseline_path.read_text(encoding="utf-8").splitlines()
            if ln.strip()
        )
    }
    curr = {
        r["case_id"]: r
        for r in (
            json.loads(ln)
            for ln in current_path.read_text(encoding="utf-8").splitlines()
            if ln.strip()
        )
    }

    lines = [
        "| Case | Tier | Base (ms) | Curr (ms) | Wall Delta | Heartbeats | HB Delta | Status |",
        "| :--- | :---: | ---: | ---: | ---: | ---: | ---: | :---: |",
    ]
    passed = True
    for cid in sorted(curr.keys()):
        c = curr[cid]
        b = base.get(cid)
        c_ms = float(c.get("solver_wall_ms", c["total_wall_ms"]))
        c_hb = int(c.get("lean_heartbeats", 0))
        hb_str = f"{c_hb:,}" if c_hb > 0 else "-"

        if not c.get("verdict_matches_expected", False):
            passed = False
            lines.append(f"| `{cid}` | {c['tier']} | - | {c_ms:.1f} | VERDICT_MISMATCH | {hb_str} | - | FAIL |")
            continue
        if b is None:
            lines.append(f"| `{cid}` | {c['tier']} | NEW | {c_ms:.1f} | NEW | {hb_str} | - | PASS |")
            continue

        b_ms = float(b.get("solver_wall_ms", b["total_wall_ms"]))
        diff_ms = c_ms - b_ms
        pct = (diff_ms / b_ms * 100.0) if b_ms > 0 else 0.0
        wall_regressed = (pct > 10.0) and (diff_ms > 50.0)

        b_hb = int(b.get("lean_heartbeats", 0))
        hb_delta_str = "-"
        hb_regressed = False
        is_alt_frontend = str(c.get("frontend_engine", "stock")) != "stock"
        if b_hb > 0 and c_hb > 0:
            hb_pct = (c_hb - b_hb) / b_hb * 100.0
            hb_delta_str = f"{hb_pct:+.1f}% (report-only)" if is_alt_frontend else f"{hb_pct:+.1f}%"
            if (not is_alt_frontend) and hb_pct > 5.0:
                hb_regressed = True
        elif is_alt_frontend and b_hb > 0:
            hb_delta_str = "report-only"

        if wall_regressed or hb_regressed:
            passed = False
            st = "REGRESS_HB" if hb_regressed and not wall_regressed else "REGRESS"
        elif pct < -10.0 and diff_ms < -20.0:
            st = "FASTER"
        else:
            st = "PASS"
        lines.append(
            f"| `{cid}` | {c['tier']} | {b_ms:.1f} | {c_ms:.1f} | "
            f"{pct:+.1f}% ({diff_ms:+.1f} ms) | {hb_str} | {hb_delta_str} | {st} |"
        )

    return "\n".join(lines), passed


def generate_trend_report(
    telemetry_dir: Path,
    *,
    out_md: Path,
    out_html: Path,
) -> dict[str, Any]:
    """Build static Markdown and self-contained HTML velocity trend reports across all JSONL runs."""
    files = sorted(telemetry_dir.glob("*.jsonl"), key=lambda p: p.stat().st_mtime)
    by_case: dict[str, list[dict[str, Any]]] = {}
    run_ids: list[str] = []

    for fp in files:
        for line in fp.read_text(encoding="utf-8", errors="replace").splitlines():
            line = line.strip()
            if not line:
                continue
            try:
                rec = json.loads(line)
            except json.JSONDecodeError:
                continue
            cid = str(rec.get("case_id", ""))
            if not cid:
                continue
            rid = str(rec.get("run_id", fp.stem))
            if rid not in run_ids:
                run_ids.append(rid)
            by_case.setdefault(cid, []).append(
                {
                    "file": fp.name,
                    "run_id": rid,
                    "git_sha": str(rec.get("git_sha", "unknown")),
                    "tier": str(rec.get("tier", "?")),
                    "mode": str(rec.get("mode", "cold")),
                    "solver_wall_ms": float(rec.get("solver_wall_ms", rec.get("total_wall_ms", 0.0))),
                    "peak_rss_mb": float(rec.get("peak_rss_mb", 0.0)),
                    "lean_heartbeats": int(rec.get("lean_heartbeats", 0)),
                    "vault_per_kernel_ms": rec.get("vault_per_kernel_ms") or {},
                    "ok": bool(rec.get("verdict_matches_expected", False)),
                }
            )

    md_lines = [
        "# `nilplie bench` Velocity Trend Report",
        "",
        f"- **Telemetry Directory:** `{telemetry_dir}`",
        f"- **JSONL Runs Scanned:** `{len(files)}`",
        f"- **Tracked Cases:** `{len(by_case)}`",
        "",
        "| Case | Tier | Runs | First (ms) | Latest (ms) | Best (ms) | Delta (First → Latest) | Latest Heartbeats | Peak RSS (MB) |",
        "| :--- | :---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |",
    ]

    def _sparkline_svg(vals: list[float], color: str) -> str:
        w, h, pad = 120, 26, 3
        if len(vals) == 1:
            return (
                f"<svg width='{w}' height='{h}' viewBox='0 0 {w} {h}'>"
                f"<circle cx='{w // 2}' cy='{h // 2}' r='3.5' fill='{color}'/></svg>"
            )
        lo, hi = min(vals), max(vals)
        span_v = max(hi - lo, 1e-6)
        coords: list[str] = []
        dots: list[str] = []
        for idx, v in enumerate(vals):
            x = pad + (w - 2 * pad) * idx / (len(vals) - 1)
            y = pad + (h - 2 * pad) * (1.0 - (v - lo) / span_v)
            coords.append(f"{x:.1f},{y:.1f}")
            dots.append(f"<circle cx='{x:.1f}' cy='{y:.1f}' r='2.4' fill='{color}'><title>{v:.1f} ms</title></circle>")
        return (
            f"<svg width='{w}' height='{h}' viewBox='0 0 {w} {h}'>"
            f"<polyline fill='none' stroke='{color}' stroke-width='2' points='{' '.join(coords)}'/>"
            f"{''.join(dots)}</svg>"
        )

    tier_colors = {
        "T0": "#0ea5e9",
        "T1": "#8b5cf6",
        "T2": "#f59e0b",
        "T3": "#ec4899",
    }

    html_rows: list[str] = []
    t2_cards: list[str] = []
    t2_speedups: list[float] = []
    t2_hb_drops: list[float] = []
    fastest_core = min(
        (pts[-1]["solver_wall_ms"] for pts in by_case.values() if pts[-1]["tier"] in ("T0", "T1")),
        default=0.0,
    )

    for cid in sorted(by_case.keys()):
        pts = by_case[cid]
        first = pts[0]
        latest = pts[-1]
        best_ms = min(p["solver_wall_ms"] for p in pts)
        f_ms = first["solver_wall_ms"]
        l_ms = latest["solver_wall_ms"]
        pct = ((l_ms - f_ms) / f_ms * 100.0) if f_ms > 0 else 0.0
        hb_str = f"{latest['lean_heartbeats']:,}" if latest["lean_heartbeats"] > 0 else "-"
        max_rss = max((p["peak_rss_mb"] for p in pts), default=0.0)
        rss_val = latest["peak_rss_mb"] if latest["peak_rss_mb"] > 0 else max_rss
        rss_str = f"{rss_val:.1f}" if rss_val > 0 else "-"
        md_lines.append(
            f"| `{cid}` | {latest['tier']} | {len(pts)} | {f_ms:.1f} | **{l_ms:.1f}** | "
            f"{best_ms:.1f} | {pct:+.1f}% | {hb_str} | {rss_str} |"
        )

        color = "#22c55e" if pct < -5.0 else ("#ef4444" if pct > 10.0 else "#38bdf8")
        tbadge_bg = tier_colors.get(latest["tier"], "#64748b")
        spark = _sparkline_svg([p["solver_wall_ms"] for p in pts], color)
        speedup_tag = f" ({f_ms / l_ms:.1f}×)" if (f_ms > 0 and l_ms > 0 and f_ms / l_ms >= 1.5) else ""
        hb_delta_tag = ""
        if first["lean_heartbeats"] > 0 and latest["lean_heartbeats"] > 0:
            hb_pct = (latest["lean_heartbeats"] - first["lean_heartbeats"]) / first["lean_heartbeats"] * 100.0
            hb_delta_tag = f" <span style='color:#22c55e;font-size:0.8rem'>({hb_pct:+.1f}%)</span>"
            t2_hb_drops.append(-hb_pct)

        if latest["tier"] == "T2" and f_ms > 0 and l_ms > 0:
            t2_speedups.append(f_ms / l_ms)
            vk = latest.get("vault_per_kernel_ms") or {}
            vk_bars: list[str] = []
            max_k = max(vk.values(), default=1)
            for kname, kms in sorted(vk.items(), key=lambda kv: -kv[1]):
                kpct = min(100.0, kms / max(max_k, 1) * 100.0)
                vk_bars.append(
                    f"<div class='krow'><span class='kname'>{kname}</span>"
                    f"<div class='kbar-bg'><div class='kbar' style='width:{kpct:.1f}%'></div></div>"
                    f"<span class='kms'>{kms:,} ms</span></div>"
                )
            vk_html = "".join(vk_bars) or "<span class='ksub'>Per-kernel timings recorded on paranoid runs</span>"
            t2_cards.append(
                f"<div class='card'><h3><code>{cid}</code></h3>"
                f"<div class='kstat'>{f_ms / 1000:.1f}s &rarr; <b>{l_ms / 1000:.2f}s</b> "
                f"<span class='good'>({f_ms / l_ms:.1f}× faster)</span></div>"
                f"<div class='ksub'>Heartbeats: {first['lean_heartbeats']:,} &rarr; "
                f"<b>{latest['lean_heartbeats']:,}</b>{hb_delta_tag}</div>"
                f"<div class='kbars'>{vk_html}</div></div>"
            )

        html_rows.append(
            f"<tr><td><code>{cid}</code></td>"
            f"<td><span class='badge' style='background:{tbadge_bg}'>{latest['tier']}</span></td>"
            f"<td>{len(pts)}</td>"
            f"<td>{f_ms:,.1f}</td><td><b>{l_ms:,.1f}</b></td><td>{best_ms:,.1f}</td>"
            f"<td style='color:{color};font-weight:600'>{pct:+.1f}%{speedup_tag}</td>"
            f"<td>{spark}</td>"
            f"<td>{hb_str}{hb_delta_tag}</td><td>{rss_str}</td></tr>"
        )

    out_md.parent.mkdir(parents=True, exist_ok=True)
    out_md.write_text("\n".join(md_lines) + "\n", encoding="utf-8", newline="\n")

    gen_utc = datetime.now(UTC).strftime("%Y-%m-%d %H:%M UTC")
    best_t2_x = f"{max(t2_speedups):.1f}×" if t2_speedups else "-"
    best_hb_drop = f"-{max(t2_hb_drops):.1f}%" if t2_hb_drops else "-"
    t2_section = (
        f"<h2>T2 5-Kernel Critical-Path Breakdown</h2><div class='grid'>{''.join(t2_cards)}</div>"
        if t2_cards
        else ""
    )

    html_doc = f"""<!doctype html>
<html lang="en">
<head>
<meta charset="utf-8">
<title>nilplie bench Velocity Trend Report</title>
<style>
  body {{ font-family: system-ui, -apple-system, Segoe UI, sans-serif; background: #0b1120; color: #e2e8f0; margin: 2rem auto; max-width: 1280px; padding: 0 1.5rem; }}
  h1 {{ color: #f8fafc; margin-bottom: 0.25rem; font-size: 1.75rem; }}
  h2 {{ color: #f1f5f9; margin-top: 2.2rem; font-size: 1.2rem; }}
  p.meta {{ color: #94a3b8; margin-top: 0; font-size: 0.9rem; }}
  .kpis {{ display: grid; grid-template-columns: repeat(auto-fit, minmax(190px, 1fr)); gap: 1rem; margin: 1.5rem 0; }}
  .kpi {{ background: #1e293b; border: 1px solid #334155; border-radius: 10px; padding: 1rem 1.15rem; }}
  .kpi .label {{ color: #94a3b8; font-size: 0.78rem; text-transform: uppercase; letter-spacing: 0.05em; }}
  .kpi .val {{ color: #f8fafc; font-size: 1.55rem; font-weight: 700; margin-top: 0.25rem; }}
  .kpi .val.good {{ color: #22c55e; }}
  table {{ border-collapse: collapse; width: 100%; margin-top: 1rem; background: #1e293b; border-radius: 10px; overflow: hidden; border: 1px solid #334155; }}
  th, td {{ padding: 0.65rem 0.85rem; text-align: left; border-bottom: 1px solid #334155; font-size: 0.88rem; vertical-align: middle; }}
  th {{ background: #0f172a; color: #94a3b8; text-transform: uppercase; font-size: 0.74rem; letter-spacing: 0.05em; }}
  tr:hover td {{ background: #263349; }}
  code {{ background: #0f172a; padding: 0.15rem 0.4rem; border-radius: 4px; color: #38bdf8; font-size: 0.84rem; }}
  .badge {{ display: inline-block; padding: 0.15rem 0.5rem; border-radius: 999px; color: #fff; font-weight: 700; font-size: 0.74rem; }}
  .grid {{ display: grid; grid-template-columns: repeat(auto-fit, minmax(380px, 1fr)); gap: 1rem; margin-top: 0.75rem; }}
  .card {{ background: #1e293b; border: 1px solid #334155; border-radius: 10px; padding: 1rem 1.25rem; }}
  .card h3 {{ margin: 0 0 0.5rem 0; font-size: 0.98rem; }}
  .kstat {{ font-size: 1.05rem; margin-bottom: 0.25rem; }}
  .ksub {{ color: #94a3b8; font-size: 0.84rem; margin-bottom: 0.75rem; }}
  .good {{ color: #22c55e; font-weight: 600; }}
  .krow {{ display: grid; grid-template-columns: 155px 1fr 75px; align-items: center; gap: 0.6rem; margin: 0.35rem 0; font-size: 0.82rem; }}
  .kname {{ color: #cbd5e1; font-family: ui-monospace, monospace; }}
  .kbar-bg {{ background: #0f172a; height: 9px; border-radius: 4px; overflow: hidden; }}
  .kbar {{ background: linear-gradient(90deg, #38bdf8, #22c55e); height: 9px; border-radius: 4px; }}
  .kms {{ text-align: right; color: #e2e8f0; font-variant-numeric: tabular-nums; }}
</style>
</head>
<body>
  <h1>nilplie bench &mdash; Velocity Trend Report</h1>
  <p class="meta">Updated {gen_utc} &middot; Runs scanned: {len(files)} &middot; Tracked cases: {len(by_case)}</p>
  <div class="kpis">
    <div class="kpi"><div class="label">Best T2 5-Kernel Speedup</div><div class="val good">{best_t2_x}</div></div>
    <div class="kpi"><div class="label">Max Heartbeat Reduction</div><div class="val good">{best_hb_drop}</div></div>
    <div class="kpi"><div class="label">Fastest Core Snipe (Warm)</div><div class="val">{fastest_core:.1f} ms</div></div>
    <div class="kpi"><div class="label">Telemetry Runs / Cases</div><div class="val">{len(files)} / {len(by_case)}</div></div>
  </div>
  <table>
    <thead>
      <tr><th>Case</th><th>Tier</th><th>Runs</th><th>First (ms)</th><th>Latest (ms)</th><th>Best (ms)</th><th>Delta</th><th>Trend</th><th>Heartbeats</th><th>Peak RSS (MB)</th></tr>
    </thead>
    <tbody>
      {"".join(html_rows)}
    </tbody>
  </table>
  {t2_section}
</body>
</html>
"""
    out_html.write_text(html_doc, encoding="utf-8", newline="\n")
    return {"runs_scanned": len(files), "cases_tracked": len(by_case), "out_md": str(out_md), "out_html": str(out_html)}


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(prog="nilplie bench", description="Stratified velocity benchmark harness.")
    parser.add_argument("--_internal-builtin", dest="internal_builtin", default=None, help=argparse.SUPPRESS)
    parser.add_argument("--_internal-warm-worker", dest="internal_warm_worker", action="store_true", help=argparse.SUPPRESS)
    sub = parser.add_subparsers(dest="subcmd")

    run_p = sub.add_parser("run", help="Run stratified benchmarks and emit telemetry JSONL.")
    run_p.add_argument("--tier", default="T0,T1", help="Comma-separated tiers (e.g. T0,T1,T2 or all).")
    run_p.add_argument("--case", default=None, help="Optional substring filter on case_id.")
    run_p.add_argument("--warmup", type=int, default=1, help="Warm-up iterations for T0/T1 (default: 1).")
    run_p.add_argument("--iters", type=int, default=5, help="Measured iterations for T0/T1 (default: 5).")
    run_p.add_argument(
        "--cold-subprocess",
        action="store_true",
        help="Disable warm-worker mode for T0/T1 and spawn a fresh Python subprocess per iteration.",
    )
    run_p.add_argument(
        "--profile-lean",
        action="store_true",
        help="Retain Lean `-Dtrace.profiler.output` Firefox Profiler flamegraph JSONs in outputs/telemetry/lean_profiles/.",
    )
    run_p.add_argument(
        "--slean-bin",
        type=Path,
        default=None,
        help="Opt-in isolated slean bin directory for `lean` and `leanexport` ONLY (all 5 seal kernels remain pinned to stock Lean).",
    )
    run_p.add_argument("--manifest", type=Path, default=DEFAULT_MANIFEST, help="Path to manifest.json.")
    run_p.add_argument("--out", type=Path, default=None, help="Output JSONL path.")

    diff_p = sub.add_parser("diff", help="Compare baseline and current benchmark JSONL files.")
    diff_p.add_argument("baseline", type=Path, help="Baseline JSONL path.")
    diff_p.add_argument("current", type=Path, help="Current JSONL path.")

    trend_p = sub.add_parser("trend", help="Generate static Markdown/HTML velocity trend reports from telemetry JSONL files.")
    trend_p.add_argument("--dir", dest="telemetry_dir", type=Path, default=DEFAULT_OUT_DIR, help="Telemetry directory.")
    trend_p.add_argument("--out-md", type=Path, default=None, help="Output Markdown report path.")
    trend_p.add_argument("--out-html", type=Path, default=None, help="Output HTML report path.")

    args = parser.parse_args(argv)

    if args.internal_warm_worker:
        return _warm_worker_loop()

    if args.internal_builtin:
        verdict = _run_builtin_case(args.internal_builtin)
        rss_mb = peak_rss_bytes() / (1024 * 1024)
        print(json.dumps({"verdict": verdict, "peak_rss_mb": round(rss_mb, 2)}))
        return 0

    if args.subcmd == "diff":
        report, ok = diff_runs(args.baseline, args.current)
        print(report)
        return 0 if ok else 1

    if args.subcmd == "trend":
        tdir = args.telemetry_dir
        out_md = args.out_md or (tdir / "TREND_REPORT.md")
        out_html = args.out_html or (tdir / "TREND_REPORT.html")
        info = generate_trend_report(tdir, out_md=out_md, out_html=out_html)
        print(json.dumps(info, indent=2))
        return 0

    tier_raw = getattr(args, "tier", "T0,T1")
    tiers = None if tier_raw.strip().lower() == "all" else {t.strip() for t in tier_raw.split(",") if t.strip()}
    out_path = getattr(args, "out", None)
    if out_path is None:
        stamp = datetime.now(UTC).strftime("%Y%m%dT%H%M%SZ")
        out_path = DEFAULT_OUT_DIR / f"bench_{stamp}_{_git_sha()}.jsonl"

    if getattr(args, "slean_bin", None) is not None:
        os.environ["NILPLIE_SLEAN_BIN_DIR"] = str(args.slean_bin.resolve())

    _, ok = run_benchmark_suite(
        manifest_path=getattr(args, "manifest", DEFAULT_MANIFEST),
        tiers=tiers,
        case_filter=getattr(args, "case", None),
        warmup=getattr(args, "warmup", 1),
        iters=getattr(args, "iters", 5),
        warm_worker=not getattr(args, "cold_subprocess", False),
        profile_lean=getattr(args, "profile_lean", False),
        out_path=out_path,
    )
    print(f"Telemetry written to: {out_path}")
    return 0 if ok else 1


if __name__ == "__main__":
    raise SystemExit(main())
