"""Shared external tool discovery for `nilplie` (Lean 4 toolchain, 5-kernel vault, CaDiCaL, WSL2).

Resolves bundled binaries from the active Lean toolchain (`<lean --print-prefix>/bin`),
explicit environment variables, and `PATH`, without hardcoding machine-specific paths.
"""

from __future__ import annotations

import os
import shutil
import subprocess
from dataclasses import asdict, dataclass
from pathlib import Path
from typing import Any

PARANOID_KERNEL_TOOLS: tuple[str, ...] = (
    "leanchecker",
    "leanchecker-paranoid",
    "nanoda_bin",
    "con-leche",
    "con-ron",
    "leanexport",
)


@dataclass(frozen=True)
class ToolDiscoveryReport:
    lean_prefix: str | None
    lean_version: str | None
    tools: dict[str, str | None]
    wsl_available: bool
    wsl_distros: list[str]

    def to_dict(self) -> dict[str, Any]:
        return asdict(self)


def discover_lean_toolchain_bin(cwd: Path | None = None) -> Path | None:
    """Return `<lean --print-prefix>/bin` for the active Lean toolchain, or None."""
    try:
        res = subprocess.run(
            ["lean", "--print-prefix"],
            cwd=cwd,
            capture_output=True,
            text=True,
            check=False,
            timeout=10,
        )
    except (FileNotFoundError, subprocess.TimeoutExpired, OSError):
        return None
    if res.returncode == 0 and res.stdout.strip():
        cand = Path(res.stdout.strip()) / "bin"
        if cand.is_dir():
            return cand
    return None


def discover_lean_version(cwd: Path | None = None) -> str | None:
    """Return the first line of `lean --version`, or None."""
    try:
        res = subprocess.run(
            ["lean", "--version"],
            cwd=cwd,
            capture_output=True,
            text=True,
            check=False,
            timeout=10,
        )
    except (FileNotFoundError, subprocess.TimeoutExpired, OSError):
        return None
    if res.returncode == 0 and res.stdout.strip():
        return res.stdout.strip().splitlines()[0].strip()
    return None


def resolve_tool(
    name: str,
    *,
    env_var: str | None = None,
    toolchain_bin: Path | None = None,
    cwd: Path | None = None,
) -> str | None:
    """Resolve an external binary or script via env var -> Lean toolchain bin -> PATH."""
    if env_var:
        override = os.environ.get(env_var, "").strip()
        if override and Path(override).exists():
            return str(Path(override).resolve())

    tc_bin = toolchain_bin if toolchain_bin is not None else discover_lean_toolchain_bin(cwd)
    if tc_bin is not None:
        for suffix in ("", ".exe"):
            cand = tc_bin / f"{name}{suffix}"
            if cand.is_file():
                return str(cand)

    return shutil.which(name) or shutil.which(f"{name}.exe")


def discover_wsl_distros() -> tuple[bool, list[str]]:
    """Check whether `wsl.exe` is available and return any installed distro names."""
    wsl_bin = shutil.which("wsl") or shutil.which("wsl.exe")
    if not wsl_bin:
        return False, []
    try:
        res = subprocess.run(
            [wsl_bin, "--list", "--quiet"],
            capture_output=True,
            timeout=5,
            check=False,
        )
    except (OSError, subprocess.TimeoutExpired):
        return True, []
    if res.returncode != 0:
        return True, []
    # wsl.exe outputs UTF-16LE on Windows
    raw = res.stdout
    try:
        text = raw.decode("utf-16-le") if b"\x00" in raw else raw.decode("utf-8", errors="replace")
    except UnicodeDecodeError:
        text = raw.decode("utf-8", errors="replace")
    distros = [line.strip().lstrip("\ufeff") for line in text.splitlines() if line.strip()]
    return True, distros


def discover_all_tools(cwd: Path | None = None) -> ToolDiscoveryReport:
    """Discover Lean toolchain binaries, 5-kernel checkers, CaDiCaL, check_paranoid.py, and WSL."""
    tc_bin = discover_lean_toolchain_bin(cwd)
    lean_prefix = str(tc_bin.parent) if tc_bin is not None else None
    lean_version = discover_lean_version(cwd)

    tools: dict[str, str | None] = {
        "lean": resolve_tool("lean", toolchain_bin=tc_bin),
        "lake": resolve_tool("lake", toolchain_bin=tc_bin),
        "cadical": resolve_tool("cadical", env_var="NILPLIE_CADICAL_BIN", toolchain_bin=tc_bin),
        "check_paranoid.py": resolve_tool(
            "check_paranoid.py", env_var="NILPLIE_CHECK_PARANOID", toolchain_bin=tc_bin
        ),
    }
    for kname in PARANOID_KERNEL_TOOLS:
        tools[kname] = resolve_tool(kname, toolchain_bin=tc_bin)

    wsl_avail, wsl_distros = discover_wsl_distros()
    return ToolDiscoveryReport(
        lean_prefix=lean_prefix,
        lean_version=lean_version,
        tools=tools,
        wsl_available=wsl_avail,
        wsl_distros=wsl_distros,
    )
