"""Zero-TCB bridge to the experimental `nilplie-blood` native screener binary.

`nilplie-blood` is strictly an UNTRUSTED high-speed candidate screener (analogous to
`cadical.exe`). Every `HIT` and `OVERFLOW` emitted by Blood MUST be independently
re-verified by Python + FLINT before reporting `REFUTED` or emitting any Lean 4 certificate.

Pure stdlib, zero floating-point arithmetic.
"""

from __future__ import annotations

import json
import os
import shutil
import subprocess
import time
from collections.abc import Sequence
from dataclasses import dataclass, field
from pathlib import Path
from typing import Any

SUPPORTED_BLOOD_GRAPH_CLAIMS: frozenset[str] = frozenset(
    {
        "qcent_eq_comm",
        "bider_skew_eq_alt",
        "h2_ce_wneg2_torsion_free",
        "h2_ce_wneg2_char2_free",
    }
)
SUPPORTED_BLOOD_HYPERGRAPH_CLAIMS: frozenset[str] = frozenset({"k3_1v3_implies_2v2_trivial"})


@dataclass(frozen=True)
class BloodScreenResult:
    """Structured result of streaming candidate lines through `nilplie-blood screen`."""

    screened_count: int
    hits: list[dict[str, Any]] = field(default_factory=list)
    overflows: list[dict[str, Any]] = field(default_factory=list)
    errors: list[dict[str, Any]] = field(default_factory=list)
    elapsed_ms: int = 0
    command_prefix: list[str] = field(default_factory=list)


def discover_blood_bin() -> list[str] | None:
    """Locate the `nilplie-blood` executable prefix (native or cached WSL2 binary).

    Search order:
      1. `NILPLIE_BLOOD_BIN` environment variable (direct path).
      2. Native `nilplie-blood` / `nilplie-blood.exe` on `PATH`.
      3. Cached Linux binary `/tmp/nilplie_blood_bin` inside WSL2 (`wsl.exe -d Ubuntu`).
    """
    env_bin = os.environ.get("NILPLIE_BLOOD_BIN", "").strip()
    if env_bin:
        p = Path(env_bin)
        if p.is_file():
            return [str(p)]

    for name in ("nilplie-blood.exe", "nilplie-blood"):
        found = shutil.which(name)
        if found:
            return [found]

    wsl = shutil.which("wsl.exe") or shutil.which("wsl")
    if wsl:
        probe = subprocess.run(
            [wsl, "-d", "Ubuntu", "--", "test", "-x", "/tmp/nilplie_blood_bin"],
            capture_output=True,
            text=True,
            timeout=5,
            check=False,
        )
        if probe.returncode == 0:
            return [wsl, "-d", "Ubuntu", "--", "/tmp/nilplie_blood_bin"]

    return None


def screen_with_blood(
    claim: str,
    items: Sequence[str],
    primes: Sequence[int],
    *,
    cmd_prefix: list[str] | None = None,
    timeout_s: int = 120,
) -> BloodScreenResult:
    """Stream `items` (graph6 strings or canonical `H3:n:...` specs) to `nilplie-blood screen`.

    Returns parsed `BloodScreenResult` separating `HIT`, `OVERFLOW`, and `ERROR` records.
    """
    prefix = list(cmd_prefix) if cmd_prefix is not None else discover_blood_bin()
    if prefix is None:
        raise RuntimeError(
            "nilplie-blood binary not found. Set NILPLIE_BLOOD_BIN or build /tmp/nilplie_blood_bin in WSL2."
        )
    if not items:
        return BloodScreenResult(screened_count=0, command_prefix=prefix)

    primes_list = [int(p) for p in primes if int(p) == 0 or int(p) >= 2]
    primes_arg = ",".join(str(p) for p in (primes_list if primes_list else [2]))
    payload = "\n".join(s.strip() for s in items if s.strip()) + "\n"

    t0_ns = time.perf_counter_ns()
    proc = subprocess.run(
        [*prefix, "screen", "--claim", claim, "--primes", primes_arg],
        input=payload,
        capture_output=True,
        text=True,
        encoding="utf-8",
        timeout=timeout_s,
        check=False,
    )
    elapsed_ms = int((time.perf_counter_ns() - t0_ns) // 1_000_000)

    if proc.returncode != 0:
        raise RuntimeError(
            f"nilplie-blood screen failed (rc={proc.returncode}): {proc.stderr.strip()}"
        )

    hits: list[dict[str, Any]] = []
    overflows: list[dict[str, Any]] = []
    errors: list[dict[str, Any]] = []
    screened = 0
    for raw in proc.stdout.splitlines():
        line = raw.strip()
        if not line:
            continue
        rec = json.loads(line)
        screened += 1
        status = rec.get("status")
        if status == "HIT":
            hits.append(rec)
        elif status == "OVERFLOW":
            overflows.append(rec)
        elif status == "ERROR":
            errors.append(rec)

    return BloodScreenResult(
        screened_count=screened,
        hits=hits,
        overflows=overflows,
        errors=errors,
        elapsed_ms=elapsed_ms,
        command_prefix=prefix,
    )
