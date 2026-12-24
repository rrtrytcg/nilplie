"""Supply-chain and CVE-2026-72844 hardening guards for nilplie and sandboxed Lean intake.

Provides:
  1. Comment- and string-aware Lean 4 source stripping (handling nested `/- ... -/`).
  2. Fail-closed `lean-toolchain` audit for CVE-2026-72844 (Lean 4 < v4.32.2 or
     nightly <= 2026-07-27 kernel nested-inductive projection bypass).
  3. Static pre-build scanner for kernel/compiler escapes and high-risk metaprograms
     (for `lean_certs/check_source.py`, `scripts/wsl_sandbox.py`, and `ingest_lean_slice2.py`).

Pure Python stdlib, strictly zero-float.
"""

from __future__ import annotations

import json
import re
import sys
from collections.abc import Iterable
from dataclasses import asdict, dataclass, field
from pathlib import Path

CVE_2026_72844_ID = "CVE-2026-72844"
CVE_2026_72844_MIN_RELEASE = (4, 32, 2)
CVE_2026_72844_MIN_NIGHTLY = (2026, 7, 29)

# Hard-blocked tokens in production Lean certificates and untrusted pre-build checks.
HARD_BLOCK_PATTERNS: tuple[tuple[str, re.Pattern[str]], ...] = (
    ("sorry", re.compile(r"\bsorry\b")),
    ("admit", re.compile(r"\badmit\b")),
    ("axiom", re.compile(r"\baxiom\b")),
    ("native_decide", re.compile(r"\bnative_decide\b")),
    ("unsafe", re.compile(r"\bunsafe\b")),
    ("implemented_by", re.compile(r"\bimplemented_by\b")),
    ("extern", re.compile(r"\bextern\b")),
    ("partial", re.compile(r"\bpartial\b")),
    ("trustCompiler", re.compile(r"\btrustCompiler\b")),
    ("Lean.ofReduceBool", re.compile(r"\bLean\.ofReduceBool\b")),
    ("debug.skipKernelTC", re.compile(r"\bdebug\.skipKernelTC\b")),
    ("Task.spawn", re.compile(r"\bTask\.spawn\b")),
    ("addDecl", re.compile(r"\baddDecl\b")),
    ("addAndCompile", re.compile(r"\baddAndCompile\b")),
    ("setEnv", re.compile(r"\bsetEnv\b")),
    ("unsafeCast", re.compile(r"\bunsafeCast\b")),
    ("csimp", re.compile(r"\bcsimp\b")),
)

# High-risk metaprogram and Lake build-hook indicators in untrusted external repos.
METAPROGRAM_RISK_PATTERNS: tuple[tuple[str, re.Pattern[str]], ...] = (
    ("elab", re.compile(r"(?m)^\s*(?:(?:local|scoped|private|protected)\s+)*elab(?:_rules)?\b")),
    ("macro_rules", re.compile(r"(?m)^\s*(?:(?:local|scoped|private|protected)\s+)*macro_rules\b")),
    ("run_meta", re.compile(r"\brun_meta\b")),
    ("run_cmd", re.compile(r"\brun_cmd\b")),
    ("initialize", re.compile(r"(?m)^\s*(?:builtin_)?initialize\b")),
    ("Expr.proj", re.compile(r"\bExpr\.proj\b")),
    ("IO.Process", re.compile(r"\bIO\.Process\b")),
    ("precompileModules", re.compile(r"\bprecompileModules\b")),
    ("extern_lib", re.compile(r"\bextern_lib\b")),
)

_RELEASE_RE = re.compile(
    r"(?:^|[:/])v?(?P<major>\d+)\.(?P<minor>\d+)\.(?P<patch>\d+)(?P<suffix>[-+][A-Za-z0-9._-]+)?$"
)
_NIGHTLY_RE = re.compile(
    r"nightly-(?P<year>\d{4})-(?P<month>\d{2})-(?P<day>\d{2})$"
)


@dataclass(frozen=True)
class ToolchainAudit:
    """Result of auditing a `lean-toolchain` specifier against CVE-2026-72844."""

    raw: str
    kind: str
    parsed_version: tuple[int, int, int] | None
    vulnerable: bool
    cve_id: str | None
    reason: str

    def to_dict(self) -> dict[str, object]:
        data = asdict(self)
        if self.parsed_version is not None:
            data["parsed_version"] = list(self.parsed_version)
        return data


@dataclass(frozen=True)
class SourceFinding:
    """Single static supply-chain finding in a Lean or Lake source file."""

    file: str
    line: int
    token: str
    severity: str
    snippet: str

    def to_dict(self) -> dict[str, object]:
        return asdict(self)


@dataclass(frozen=True)
class SupplyChainReport:
    """Aggregated pre-build supply-chain audit for a directory or repository."""

    root: str
    mode: str
    ok: bool
    cve_2026_72844_risk: bool
    toolchain_audit: ToolchainAudit | None
    files_scanned: int
    hard_blocks: list[SourceFinding] = field(default_factory=list)
    metaprogram_flags: list[SourceFinding] = field(default_factory=list)
    symlink_violations: list[str] = field(default_factory=list)
    reasons: list[str] = field(default_factory=list)

    def to_dict(self) -> dict[str, object]:
        return {
            "root": self.root,
            "mode": self.mode,
            "ok": self.ok,
            "cve_2026_72844_risk": self.cve_2026_72844_risk,
            "toolchain_audit": (
                self.toolchain_audit.to_dict() if self.toolchain_audit is not None else None
            ),
            "files_scanned": self.files_scanned,
            "hard_blocks": [f.to_dict() for f in self.hard_blocks],
            "metaprogram_flags": [f.to_dict() for f in self.metaprogram_flags],
            "symlink_violations": list(self.symlink_violations),
            "reasons": list(self.reasons),
        }


def strip_lean_comments_and_strings(
    text: str,
    *,
    mask_strings: bool = True,
) -> str:
    """Strip Lean 4 `--` comments, nested `/- ... -/` blocks, and optionally string literals.

    Preserves all newline characters so 1-indexed line numbers remain exact.
    """
    out: list[str] = []
    n = len(text)
    i = 0
    block_depth = 0
    in_line_comment = False
    in_string = False

    while i < n:
        ch = text[i]
        nxt = text[i + 1] if i + 1 < n else ""

        if in_line_comment:
            if ch == "\n":
                in_line_comment = False
                out.append("\n")
            else:
                out.append(" ")
            i += 1
            continue

        if block_depth > 0:
            if ch == "/" and nxt == "-":
                block_depth += 1
                out.append("  ")
                i += 2
                continue
            if ch == "-" and nxt == "/":
                block_depth -= 1
                out.append("  ")
                i += 2
                continue
            out.append("\n" if ch == "\n" else " ")
            i += 1
            continue

        if in_string:
            if ch == "\\" and i + 1 < n:
                out.append("  " if nxt != "\n" else " \n")
                i += 2
                continue
            if ch == '"':
                in_string = False
                out.append('"' if not mask_strings else " ")
                i += 1
                continue
            if mask_strings:
                out.append("\n" if ch == "\n" else " ")
            else:
                out.append(ch)
            i += 1
            continue

        if ch == "-" and nxt == "-":
            in_line_comment = True
            out.append("  ")
            i += 2
            continue
        if ch == "/" and nxt == "-":
            block_depth = 1
            out.append("  ")
            i += 2
            continue
        if ch == '"':
            in_string = True
            out.append('"' if not mask_strings else " ")
            i += 1
            continue

        out.append(ch)
        i += 1

    return "".join(out)


def check_toolchain_cve_2026_72844(toolchain_text: str) -> ToolchainAudit:
    """Check a `lean-toolchain` string for CVE-2026-72844 vulnerability (fail-closed)."""
    raw = toolchain_text.strip()
    if not raw:
        return ToolchainAudit(
            raw=raw,
            kind="missing",
            parsed_version=None,
            vulnerable=True,
            cve_id=CVE_2026_72844_ID,
            reason="Empty lean-toolchain; fail-closed against CVE-2026-72844.",
        )

    m_nightly = _NIGHTLY_RE.search(raw)
    if m_nightly:
        ymd = (
            int(m_nightly.group("year")),
            int(m_nightly.group("month")),
            int(m_nightly.group("day")),
        )
        if ymd < CVE_2026_72844_MIN_NIGHTLY:
            return ToolchainAudit(
                raw=raw,
                kind="nightly",
                parsed_version=ymd,
                vulnerable=True,
                cve_id=CVE_2026_72844_ID,
                reason=(
                    f"Nightly {ymd[0]:04d}-{ymd[1]:02d}-{ymd[2]:02d} precedes "
                    "CVE-2026-72844 fix (nightly-2026-07-29)."
                ),
            )
        return ToolchainAudit(
            raw=raw,
            kind="nightly",
            parsed_version=ymd,
            vulnerable=False,
            cve_id=None,
            reason=(
                f"Nightly {ymd[0]:04d}-{ymd[1]:02d}-{ymd[2]:02d} includes "
                "CVE-2026-72844 fix (>= nightly-2026-07-29)."
            ),
        )

    m_rel = _RELEASE_RE.search(raw)
    if m_rel:
        ver = (
            int(m_rel.group("major")),
            int(m_rel.group("minor")),
            int(m_rel.group("patch")),
        )
        suffix = m_rel.group("suffix") or ""
        if ver < CVE_2026_72844_MIN_RELEASE:
            return ToolchainAudit(
                raw=raw,
                kind="release",
                parsed_version=ver,
                vulnerable=True,
                cve_id=CVE_2026_72844_ID,
                reason=(
                    f"Release v{ver[0]}.{ver[1]}.{ver[2]}{suffix} is older than "
                    "CVE-2026-72844 fix (v4.32.2)."
                ),
            )
        if ver == CVE_2026_72844_MIN_RELEASE and suffix:
            return ToolchainAudit(
                raw=raw,
                kind="prerelease",
                parsed_version=ver,
                vulnerable=True,
                cve_id=CVE_2026_72844_ID,
                reason=(
                    f"Pre-release v{ver[0]}.{ver[1]}.{ver[2]}{suffix} failed closed; "
                    "require final v4.32.2 or newer."
                ),
            )
        return ToolchainAudit(
            raw=raw,
            kind="release",
            parsed_version=ver,
            vulnerable=False,
            cve_id=None,
            reason=f"Release v{ver[0]}.{ver[1]}.{ver[2]}{suffix} includes CVE-2026-72844 fix.",
        )

    return ToolchainAudit(
        raw=raw,
        kind="unknown",
        parsed_version=None,
        vulnerable=True,
        cve_id=CVE_2026_72844_ID,
        reason=f"Unrecognized lean-toolchain {raw!r}; fail-closed against CVE-2026-72844.",
    )


def scan_lean_source(
    text: str,
    *,
    filename: str = "<memory>",
    mode: str = "production",
    allow_tokens: Iterable[str] = (),
) -> list[SourceFinding]:
    """Scan Lean source text for hard-block tokens and (in intake mode) metaprogram hooks."""
    if mode not in ("production", "untrusted_intake"):
        raise ValueError(f"Unsupported scan mode: {mode!r}")

    allowed = set(allow_tokens)
    cleaned = strip_lean_comments_and_strings(text, mask_strings=True)
    raw_lines = text.splitlines()
    clean_lines = cleaned.splitlines()
    findings: list[SourceFinding] = []

    for idx, clean_line in enumerate(clean_lines):
        lineno = idx + 1
        snippet = raw_lines[idx].strip()[:140] if idx < len(raw_lines) else ""
        for token_name, pattern in HARD_BLOCK_PATTERNS:
            if token_name in allowed:
                continue
            if pattern.search(clean_line):
                findings.append(
                    SourceFinding(
                        file=filename,
                        line=lineno,
                        token=token_name,
                        severity="HARD_BLOCK",
                        snippet=snippet,
                    )
                )

    if mode == "untrusted_intake":
        for token_name, pattern in METAPROGRAM_RISK_PATTERNS:
            if token_name in allowed:
                continue
            for match in pattern.finditer(cleaned):
                lineno = cleaned.count("\n", 0, match.start()) + 1
                snippet = raw_lines[lineno - 1].strip()[:140] if lineno <= len(raw_lines) else ""
                findings.append(
                    SourceFinding(
                        file=filename,
                        line=lineno,
                        token=token_name,
                        severity="HIGH_RISK_METAPROGRAM",
                        snippet=snippet,
                    )
                )

    findings.sort(key=lambda f: (f.file, f.line, f.severity, f.token))
    return findings


def check_production_lean_file(
    path: Path,
    *,
    allow_tokens: Iterable[str] = (),
) -> list[SourceFinding]:
    """Drop-in single-file scanner for `nilplie/lean_certs/check_source.py`."""
    text = path.read_text(encoding="utf-8")
    return scan_lean_source(
        text,
        filename=path.as_posix(),
        mode="production",
        allow_tokens=allow_tokens,
    )


def _iter_repo_files(root: Path) -> tuple[list[Path], list[str]]:
    """Collect non-symlink `.lean` and `lakefile.*` paths outside `.lake`/`.git`."""
    skip_dirs = {".lake", ".git", "__pycache__", "node_modules"}
    selected: list[Path] = []
    symlinks: list[str] = []

    stack = [root]
    while stack:
        current = stack.pop()
        for entry in sorted(current.iterdir(), key=lambda p: p.name):
            rel = entry.relative_to(root).as_posix()
            if entry.is_symlink():
                symlinks.append(rel)
                continue
            if entry.is_dir():
                if entry.name not in skip_dirs:
                    stack.append(entry)
                continue
            if entry.suffix == ".lean" or entry.name in ("lakefile.lean", "lakefile.toml"):
                selected.append(entry)

    selected.sort(key=lambda p: p.relative_to(root).as_posix())
    return selected, sorted(symlinks)


def audit_directory_supply_chain(
    root: Path,
    *,
    mode: str = "untrusted_intake",
    allow_vulnerable_toolchain: bool = False,
    allow_metaprograms: bool = False,
    allow_tokens: Iterable[str] = (),
) -> SupplyChainReport:
    """Run full pre-build supply-chain audit on a Lean repository or bundle."""
    root = root.resolve()
    toolchain_file = root / "lean-toolchain"
    toolchain_audit: ToolchainAudit | None = None
    cve_risk = False
    reasons: list[str] = []

    if toolchain_file.is_symlink():
        return SupplyChainReport(
            root=root.as_posix(),
            mode=mode,
            ok=False,
            cve_2026_72844_risk=True,
            toolchain_audit=None,
            files_scanned=0,
            symlink_violations=["lean-toolchain"],
            reasons=["Symlinked lean-toolchain is forbidden."],
        )

    if toolchain_file.is_file():
        toolchain_audit = check_toolchain_cve_2026_72844(
            toolchain_file.read_text(encoding="utf-8")
        )
        cve_risk = toolchain_audit.vulnerable
        if cve_risk and not allow_vulnerable_toolchain:
            reasons.append(f"{CVE_2026_72844_ID}: {toolchain_audit.reason}")

    files, symlinks = _iter_repo_files(root)
    if symlinks:
        reasons.append(f"Symlinks detected ({len(symlinks)}): {', '.join(symlinks[:5])}")

    hard_blocks: list[SourceFinding] = []
    metaprogram_flags: list[SourceFinding] = []

    for fpath in files:
        rel = fpath.relative_to(root).as_posix()
        text = fpath.read_text(encoding="utf-8", errors="replace")
        if fpath.name == "lakefile.toml":
            if re.search(r"(?i)\bprecompileModules\s*=\s*true\b", text):
                metaprogram_flags.append(
                    SourceFinding(
                        file=rel,
                        line=1,
                        token="precompileModules",
                        severity="HIGH_RISK_METAPROGRAM",
                        snippet="precompileModules = true",
                    )
                )
            continue

        findings = scan_lean_source(
            text,
            filename=rel,
            mode=mode,
            allow_tokens=allow_tokens,
        )
        for item in findings:
            if item.severity == "HARD_BLOCK":
                hard_blocks.append(item)
            else:
                metaprogram_flags.append(item)

    if hard_blocks:
        reasons.append(f"Hard-blocked Lean tokens detected ({len(hard_blocks)}).")
    if metaprogram_flags and not allow_metaprograms:
        reasons.append(f"High-risk metaprogram/build hooks detected ({len(metaprogram_flags)}).")

    ok = not reasons
    return SupplyChainReport(
        root=root.as_posix(),
        mode=mode,
        ok=ok,
        cve_2026_72844_risk=cve_risk,
        toolchain_audit=toolchain_audit,
        files_scanned=len(files),
        hard_blocks=hard_blocks,
        metaprogram_flags=metaprogram_flags,
        symlink_violations=symlinks,
        reasons=reasons,
    )


def main(argv: list[str] | None = None) -> int:
    """CLI entrypoint for standalone pre-build supply-chain checks."""
    import argparse

    parser = argparse.ArgumentParser(
        prog="nilplie-supply-chain-guard",
        description="Audit Lean repositories for CVE-2026-72844 and metaprogram/kernel escapes.",
    )
    parser.add_argument("target", type=Path, help="Lean repository or bundle directory to audit.")
    parser.add_argument(
        "--mode",
        choices=("production", "untrusted_intake"),
        default="untrusted_intake",
    )
    parser.add_argument(
        "--allow-vulnerable-toolchain",
        action="store_true",
        help="Record CVE-2026-72844 risk without failing exit status.",
    )
    parser.add_argument(
        "--allow-metaprograms",
        action="store_true",
        help="Record metaprogram hooks without failing exit status.",
    )
    args = parser.parse_args(argv)
    report = audit_directory_supply_chain(
        args.target,
        mode=args.mode,
        allow_vulnerable_toolchain=args.allow_vulnerable_toolchain,
        allow_metaprograms=args.allow_metaprograms,
    )
    print(json.dumps(report.to_dict(), indent=2))
    return 0 if report.ok else 1


if __name__ == "__main__":
    raise SystemExit(main(sys.argv[1:]))
