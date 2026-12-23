"""Lightweight span-based telemetry for `nilplie bench` and `nilplie ingest-lean`.

Features:
- Pure Python stdlib (no numpy/scipy/psutil required).
- Zero-overhead disable switch: set `NILPLIE_TELEMETRY=0`.
- Cross-process handoff: when `NILPLIE_TELEMETRY_FILE=<path>` is set, child processes
  append span records as JSONL so a parent benchmark harness can stitch solver/kernel spans.
- Accurate Windows peak RSS via `K32GetProcessMemoryInfo` (captures C/FLINT allocations),
  with POSIX `resource.getrusage` fallback.
"""

from __future__ import annotations

import contextlib
import ctypes
import json
import os
import sys
import threading
import time
from collections.abc import Iterator
from pathlib import Path
from typing import Any

_LOCK = threading.Lock()
_CAPTURED_SPANS: list[dict[str, Any]] = []
_CAPTURE_ACTIVE = False


def telemetry_enabled() -> bool:
    """Return False if `NILPLIE_TELEMETRY=0`, otherwise True."""
    raw = os.environ.get("NILPLIE_TELEMETRY", "1").strip().lower()
    return raw not in ("0", "false", "no", "off")


def peak_rss_bytes() -> int:
    """Return peak resident set size (working set) of the current process in bytes."""
    if sys.platform == "win32":
        try:
            class _ProcessMemoryCounters(ctypes.Structure):
                _fields_ = [
                    ("cb", ctypes.c_ulong),
                    ("PageFaultCount", ctypes.c_ulong),
                    ("PeakWorkingSetSize", ctypes.c_size_t),
                    ("WorkingSetSize", ctypes.c_size_t),
                    ("QuotaPeakPagedPoolUsage", ctypes.c_size_t),
                    ("QuotaPagedPoolUsage", ctypes.c_size_t),
                    ("QuotaPeakNonPagedPoolUsage", ctypes.c_size_t),
                    ("QuotaNonPagedPoolUsage", ctypes.c_size_t),
                    ("PagefileUsage", ctypes.c_size_t),
                    ("PeakPagefileUsage", ctypes.c_size_t),
                ]

            counters = _ProcessMemoryCounters()
            counters.cb = ctypes.sizeof(counters)
            k32 = ctypes.windll.kernel32
            k32.GetCurrentProcess.restype = ctypes.c_void_p
            k32.K32GetProcessMemoryInfo.argtypes = [
                ctypes.c_void_p,
                ctypes.c_void_p,
                ctypes.c_ulong,
            ]
            k32.K32GetProcessMemoryInfo.restype = ctypes.c_int
            handle = k32.GetCurrentProcess()
            if k32.K32GetProcessMemoryInfo(handle, ctypes.byref(counters), counters.cb):
                return int(counters.PeakWorkingSetSize)
        except (OSError, AttributeError):
            return 0
        return 0
    try:
        import resource

        usage = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss
        # macOS reports bytes, Linux reports KiB
        return int(usage) if sys.platform == "darwin" else int(usage) * 1024
    except (OSError, ImportError, AttributeError):
        return 0


def start_span_capture() -> None:
    """Enable in-process span capture and clear any previously captured spans."""
    global _CAPTURE_ACTIVE
    with _LOCK:
        _CAPTURED_SPANS.clear()
        _CAPTURE_ACTIVE = True


def flush_captured_spans() -> list[dict[str, Any]]:
    """Return and clear all in-process captured spans."""
    global _CAPTURE_ACTIVE
    with _LOCK:
        out = list(_CAPTURED_SPANS)
        _CAPTURED_SPANS.clear()
        _CAPTURE_ACTIVE = False
    return out


def _record_span(record: dict[str, Any]) -> None:
    with _LOCK:
        if _CAPTURE_ACTIVE:
            _CAPTURED_SPANS.append(record)

    sink = os.environ.get("NILPLIE_TELEMETRY_FILE", "").strip()
    if sink:
        try:
            path = Path(sink)
            path.parent.mkdir(parents=True, exist_ok=True)
            with path.open("a", encoding="utf-8", newline="\n") as fh:
                fh.write(json.dumps(record, separators=(",", ":")) + "\n")
        except OSError:
            pass


@contextlib.contextmanager
def span(stage: str, **meta: Any) -> Iterator[dict[str, Any]]:
    """Context manager recording wall_ms, cpu_ms, and optional metadata for `stage`.

    Callers may mutate the yielded dict inside the `with` block to attach post-hoc
    counters (e.g., `sp["fill_in_ratio"] = ...`, `sp["conflicts"] = ...`).
    """
    if not telemetry_enabled():
        yield {}
        return

    extra: dict[str, Any] = dict(meta)
    t0_wall = time.perf_counter_ns()
    t0_cpu = time.process_time_ns()
    try:
        yield extra
    finally:
        dt_wall_ns = time.perf_counter_ns() - t0_wall
        dt_cpu_ns = time.process_time_ns() - t0_cpu
        rec: dict[str, Any] = {
            "stage": stage,
            "wall_ms": round(dt_wall_ns / 1_000_000, 3),
            "cpu_ms": round(dt_cpu_ns / 1_000_000, 3),
            "peak_rss_mb": round(peak_rss_bytes() / (1024 * 1024), 2),
            "pid": os.getpid(),
        }
        for k, v in extra.items():
            if k not in ("stage", "wall_ms", "cpu_ms", "peak_rss_mb", "pid"):
                rec[k] = v
        _record_span(rec)
