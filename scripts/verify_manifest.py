"""Tamper-evident manifest verifier for nilplie (modeled on Protocol A).

Guarantees:
- Fixed hardcoded command plan (never reads commands from JSON or logs).
- Rejects duplicate JSON keys via object_pairs_hook.
- Rejects symlinks anywhere under tracked paths.
- Uses LF-normalized SHA-256 (CRLF -> LF) for Windows/Linux parity.
- Re-hashes every tracked file after running checks to prove nothing mutated.
"""

from __future__ import annotations

import argparse
import json
import os
import subprocess
import sys
from hashlib import sha256
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
MANIFEST = "scripts/evidence.json"
VERSION = "nilplie-main"
OPTIONS = ["-E", "-B", "-X", "utf8"]
ISOLATED_OPTIONS = ["-I", "-B", "-X", "utf8"]

TRACKED_FILES = [
    "scripts/replay_exact.py",
    "scripts/EXPECTED.txt",
    "scripts/LEDGER.md",
    "scripts/verify_manifest.py",
    "meshugah/meshugah_v0_1_5.schema.json",
    "meshugah/predicates.py",
    "meshugah/validate_certificate.py",
    "meshugah/test_validator_mutants.py",
    "src/nilplie/necropotence/independent_verifier.py",
]

# Fixed command plan: (id, python_flags, args, cwd_rel)
QUICK_CHECKS = [
    ("EXACT_REPLAY", ISOLATED_OPTIONS, ["scripts/replay_exact.py"], "."),
    ("MESHUGAH_MUTANTS", OPTIONS, ["test_validator_mutants.py"], "meshugah"),
]

FULL_CHECKS = [
    *QUICK_CHECKS,
    ("NEGATIVE_CONTROLS", OPTIONS, ["-m", "pytest", "-q", "tests/test_negative_controls.py"], "."),
]


def require(ok: bool, message: str) -> None:
    if not ok:
        raise ValueError(message)


def sha256_lf(data: bytes) -> str:
    return sha256(data.replace(b"\r\n", b"\n")).hexdigest()


def unique_pairs(pairs: list[tuple[str, object]]) -> dict[str, object]:
    result: dict[str, object] = {}
    for key, item in pairs:
        require(key not in result, f"duplicate JSON entry: {key}")
        result[key] = item
    return result


def normalize_output(raw: bytes) -> str:
    text = raw.decode("utf-8").replace("\r\n", "\n")
    # Strip pytest timing line so golden transcripts remain deterministic across machines.
    lines = []
    for line in text.splitlines():
        if line.endswith("s") and (" passed in " in line or " failed in " in line):
            head = line.split(" in ", 1)[0]
            lines.append(head)
        else:
            lines.append(line)
    return "\n".join(lines).rstrip("\n") + "\n"


def check_no_symlinks(path: Path) -> None:
    cur = ROOT
    for part in path.relative_to(ROOT).parts:
        cur = cur / part
        require(not cur.is_symlink(), f"symlink rejected: {cur}")


def inventory() -> dict[str, str]:
    result: dict[str, str] = {}
    for rel in sorted(TRACKED_FILES):
        p = ROOT / rel
        require(p.is_file(), f"missing tracked file: {rel}")
        check_no_symlinks(p)
        result[rel] = sha256_lf(p.read_bytes())
    return result


def compare_inventory(known: dict[str, str], actual: dict[str, str]) -> None:
    diff = set(known) ^ set(actual)
    require(not diff, f"missing or unlisted tracked files: {sorted(diff)}")
    for rel, digest in actual.items():
        require(digest == known[rel], f"changed file (LF sha256 mismatch): {rel}")


def execute(check_id: str, flags: list[str], args: list[str], cwd_rel: str) -> dict[str, object]:
    env = dict(os.environ, NO_COLOR="1", TERM="dumb")
    env.pop("FORCE_COLOR", None)
    argv = [sys.executable, *flags, *args]
    proc = subprocess.run(
        argv,
        check=False,
        cwd=ROOT / cwd_rel,
        stdin=subprocess.DEVNULL,
        stdout=subprocess.PIPE,
        stderr=subprocess.STDOUT,
        env=env,
    )
    out = normalize_output(proc.stdout)
    require(proc.returncode == 0, f"{check_id} failed (exit {proc.returncode})\n{out[-2000:]}")
    return {
        "id": check_id,
        "argv": ["python", *flags, *args],
        "cwd": cwd_rel,
        "exit": 0,
        "output_sha256_lf": sha256_lf(out.encode("utf-8")),
    }


def validate_manifest(data: dict[str, object]) -> None:
    require(data.get("version") == VERSION, f"unexpected manifest version: {data.get('version')!r}")
    files = data.get("files")
    require(isinstance(files, dict) and MANIFEST not in files, "invalid files table")
    checks = data.get("checks")
    require(isinstance(checks, list) and len(checks) == len(FULL_CHECKS), "unexpected check count")
    for (cid, flags, args, cwd_rel), row in zip(FULL_CHECKS, checks):
        require(isinstance(row, dict), f"bad check row for {cid}")
        require(row.get("id") == cid, f"check id mismatch: {row.get('id')!r} != {cid!r}")
        require(row.get("argv") == ["python", *flags, *args], f"argv mismatch for {cid}")
        require(row.get("cwd") == cwd_rel, f"cwd mismatch for {cid}")
        require(row.get("exit") == 0, f"nonzero recorded exit for {cid}")
        require(isinstance(row.get("output_sha256_lf"), str), f"missing output hash for {cid}")


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--hashes", action="store_true", help="verify tracked file hashes and manifest structure only")
    mode.add_argument("--quick", action="store_true", help="run stdlib replay and Meshugah mutants only")
    mode.add_argument("--write-manifest", action="store_true", help="run full plan and write scripts/evidence.json")
    args = parser.parse_args(argv)

    require(__debug__ and sys.version_info >= (3, 11), "run with Python 3.11+ and assertions enabled")
    manifest_path = ROOT / MANIFEST

    if args.write_manifest:
        before = inventory()
        checks = [execute(*spec) for spec in FULL_CHECKS]
        after = inventory()
        compare_inventory(before, after)
        payload = {"version": VERSION, "files": before, "checks": checks}
        manifest_path.write_text(json.dumps(payload, indent=2, sort_keys=True) + "\n", encoding="utf-8", newline="\n")
        print(f"Wrote {MANIFEST} ({len(before)} tracked files, {len(checks)} checks).")
        return 0

    require(manifest_path.is_file() and not manifest_path.is_symlink(), f"missing manifest: {MANIFEST}")
    original_raw = manifest_path.read_bytes()
    data = json.loads(original_raw.decode("utf-8"), object_pairs_hook=unique_pairs)
    validate_manifest(data)
    before = inventory()
    compare_inventory(data["files"], before)
    print(f"{VERSION}: matched {len(before)} tracked file LF digests and {len(data['checks'])} check records.")
    if args.hashes:
        return 0

    plan = QUICK_CHECKS if args.quick else FULL_CHECKS
    for spec, expected in zip(plan, data["checks"]):
        actual = execute(*spec)
        require(actual == expected, f"{spec[0]} output digest changed: {actual} != {expected}")
        print(f"  PASS {spec[0]} ({actual['output_sha256_lf'][:12]})")

    require(manifest_path.read_bytes() == original_raw, "manifest changed during run")
    compare_inventory(before, inventory())
    print(f"PASS  {len(plan)} checks reproduced; tracked files unchanged.")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
