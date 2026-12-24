"""Read-only Lean 4 / 5-kernel vault CLI shim (`python -m nilplie.vault`).

Resolves the active Lean toolchain and 5-kernel binaries even under sanitized
child environments (such as Ricogate's `buildSafeChildEnv()`), and never writes
artifacts inside the workspace.
"""

from __future__ import annotations

import argparse
import json
import os
import subprocess
import sys
import tempfile
from pathlib import Path

from nilplie.env_tools import discover_lean_toolchain_bin, resolve_tool


def _find_lean_bin_dir() -> Path | None:
    """Find `<lean --print-prefix>/bin`, falling back to `~/.elan/toolchains`."""
    tc_bin = discover_lean_toolchain_bin()
    if tc_bin is not None:
        return tc_bin

    env_override = os.environ.get("NILPLIE_LEAN_BIN", "").strip()
    if env_override and Path(env_override).is_dir():
        return Path(env_override).resolve()

    home_candidates: list[Path] = []
    for var in ("USERPROFILE", "HOME"):
        val = os.environ.get(var, "").strip()
        if val:
            home_candidates.append(Path(val))
    try:
        home_candidates.append(Path.home())
    except RuntimeError:
        pass

    seen: set[Path] = set()
    for home in home_candidates:
        elan_tc = home / ".elan" / "toolchains"
        if elan_tc in seen or not elan_tc.is_dir():
            continue
        seen.add(elan_tc)
        # Prefer v4.36.0 if present, otherwise pick the latest sorted toolchain dir
        dirs = sorted((d for d in elan_tc.iterdir() if (d / "bin" / "lean.exe").is_file() or (d / "bin" / "lean").is_file()), reverse=True)
        for d in dirs:
            if "4.36.0" in d.name:
                return d / "bin"
        if dirs:
            return dirs[0] / "bin"
    return None


def _build_env(tc_bin: Path | None, extra_lean_path: Path | None = None) -> dict[str, str]:
    env = dict(os.environ)
    if tc_bin is not None:
        tc_str = str(tc_bin)
        cur_path = env.get("PATH", "")
        parts = cur_path.split(os.pathsep) if cur_path else []
        if tc_str.lower() not in {p.lower() for p in parts}:
            env["PATH"] = tc_str + (os.pathsep + cur_path if cur_path else "")
    if extra_lean_path is not None and extra_lean_path.is_dir():
        lp_str = str(extra_lean_path)
        cur_lp = env.get("LEAN_PATH", "")
        lp_parts = cur_lp.split(os.pathsep) if cur_lp else []
        if lp_str.lower() not in {p.lower() for p in lp_parts}:
            env["LEAN_PATH"] = lp_str + (os.pathsep + cur_lp if cur_lp else "")
    return env


def _find_check_paranoid(tc_bin: Path | None) -> Path | None:
    found = resolve_tool("check_paranoid.py", env_var="NILPLIE_CHECK_PARANOID", toolchain_bin=tc_bin)
    if found:
        return Path(found)

    home_candidates: list[Path] = []
    for var in ("USERPROFILE", "HOME"):
        val = os.environ.get(var, "").strip()
        if val:
            home_candidates.append(Path(val))
    try:
        home_candidates.append(Path.home())
    except RuntimeError:
        pass

    for home in home_candidates:
        cand = home / ".gemini" / "config" / "skills" / "exact-tensor-lean-cert" / "scripts" / "check_paranoid.py"
        if cand.is_file():
            return cand
    return None


def _find_lake_root(lean_file: Path) -> Path | None:
    """Walk upward from `lean_file` to find a Lake project root (lakefile.toml / lakefile.lean)."""
    for parent in lean_file.resolve().parents:
        if (parent / "lakefile.toml").is_file() or (parent / "lakefile.lean").is_file():
            return parent
    return None


def _detect_extra_lean_path(lean_file: Path) -> Path | None:
    """Return the directory supplying imported `.olean`s (sibling dir or friedlander-milnor depot)."""
    if any(lean_file.parent.glob("*.olean")):
        return lean_file.parent
    try:
        head = lean_file.read_text(encoding="utf-8", errors="replace")[:4096]
    except OSError:
        return None
    if "import Core" in head or "import FriedlanderMilnor" in head:
        for parent in lean_file.resolve().parents:
            cand = parent / "scratch" / "friedlander-milnor"
            if (cand / "Core.olean").is_file():
                return cand
    return None


def _run_fast(lean_file: Path, tc_bin: Path | None, env: dict[str, str]) -> int:
    extra_lp = _detect_extra_lean_path(lean_file)
    lake_root = None if extra_lp is not None else _find_lake_root(lean_file)
    lean_exe = resolve_tool("lean", toolchain_bin=tc_bin)
    lake_exe = resolve_tool("lake", toolchain_bin=tc_bin)
    if not lean_exe:
        print(json.dumps({"ok": False, "error": "lean binary not found (check .elan toolchain or NILPLIE_LEAN_BIN)"}))
        return 2

    run_env = _build_env(tc_bin, extra_lean_path=extra_lp)
    with tempfile.TemporaryDirectory(prefix="nilplie_vault_fast_") as tmp:
        olean = Path(tmp) / f"{lean_file.stem}.olean"
        if lake_root is not None and lake_exe:
            cmd = [lake_exe, "env", lean_exe, "-o", str(olean), str(lean_file)]
            cwd = lake_root
        else:
            cmd = [lean_exe, "-o", str(olean), str(lean_file)]
            cwd = lean_file.parent
        res = subprocess.run(cmd, cwd=cwd, env=run_env, capture_output=True, text=True, check=False)
        if res.stdout:
            print(res.stdout, end="")
        if res.stderr:
            print(res.stderr, end="", file=sys.stderr)
        return res.returncode


def _run_paranoid(lean_file: Path, tc_bin: Path | None, env: dict[str, str], *, standalone: bool, paranoid: bool) -> int:
    cp_script = _find_check_paranoid(tc_bin)
    if cp_script is None:
        print(
            json.dumps(
                {
                    "ok": False,
                    "error": "check_paranoid.py not found (set NILPLIE_CHECK_PARANOID or install exact-tensor-lean-cert skill)",
                }
            )
        )
        return 2

    cmd = [sys.executable, str(cp_script)]
    if standalone:
        cmd.append("--standalone")
    if paranoid:
        cmd.append("--paranoid")
    cmd.extend(["--lean", str(lean_file)])

    res = subprocess.run(cmd, env=env, capture_output=True, text=True, check=False)
    if res.stdout:
        print(res.stdout, end="")
    if res.stderr:
        print(res.stderr, end="", file=sys.stderr)
    return res.returncode


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(
        prog="nilplie.vault",
        description="Read-only Lean 4 fast check or 5-kernel check_paranoid.py wrapper.",
    )
    ap.add_argument("lean_file", type=Path, help="Standalone .lean file to verify.")
    ap.add_argument("--fast", action="store_true", help="Fast single-kernel `lean -o` check into a temp dir.")
    ap.add_argument("--standalone", action="store_true", help="Pass --standalone to check_paranoid.py.")
    ap.add_argument("--paranoid", action="store_true", help="Run full 5-kernel replay via check_paranoid.py --paranoid.")
    args = ap.parse_args(argv)

    lean_file = args.lean_file.resolve()
    if not lean_file.is_file():
        print(json.dumps({"ok": False, "error": f"Lean file not found: {lean_file}"}))
        return 2

    tc_bin = _find_lean_bin_dir()
    env = _build_env(tc_bin)

    if args.fast:
        return _run_fast(lean_file, tc_bin, env)
    return _run_paranoid(lean_file, tc_bin, env, standalone=args.standalone, paranoid=args.paranoid)


if __name__ == "__main__":
    raise SystemExit(main())
