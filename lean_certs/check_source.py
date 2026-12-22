"""Source hygiene, import-layer isolation, CheckStatements zero-wrapper gate,
and zero-float AST audit for `nilplie/lean_certs/` and `src/nilplie/dual_cone.py`.

Adapted from `lean-equipartitions/scripts/check_source.py` (arXiv:2612.30251).
"""

from __future__ import annotations

import ast
import re
import sys
from pathlib import Path

LEAN_ROOT = Path(__file__).resolve().parent
REPO_ROOT = LEAN_ROOT.parent
SRC_ROOT = REPO_ROOT / "src" / "nilplie"

FORBIDDEN_LEAN_TOKENS = (
    "sorry",
    "admit",
    "axiom",
    "native_decide",
    "unsafe",
    "implemented_by",
    "extern",
    "partial",
    "trustCompiler",
)

FORBIDDEN_WRAPPER_KEYWORDS = (
    "def",
    "abbrev",
    "structure",
    "inductive",
    "class",
    "instance",
    "axiom",
    "opaque",
    "theorem",
    "lemma",
)

FORBIDDEN_FLOAT_MODULES = {"numpy", "scipy", "mpmath"}


def _strip_lean_comments(text: str) -> str:
    """Remove Lean block comments `/- ... -/` (nested) and line comments `-- ...`."""
    out: list[str] = []
    i = 0
    n = len(text)
    depth = 0
    while i < n:
        if depth == 0 and text[i : i + 2] == "--":
            j = text.find("\n", i)
            if j == -1:
                break
            out.append("\n")
            i = j + 1
        elif text[i : i + 2] == "/-":
            depth += 1
            i += 2
        elif depth > 0 and text[i : i + 2] == "-/":
            depth -= 1
            i += 2
        elif depth == 0:
            out.append(text[i])
            i += 1
        else:
            if text[i] == "\n":
                out.append("\n")
            i += 1
    return "".join(out)


def _extract_imports(code: str) -> list[str]:
    imports: list[str] = []
    for line in code.splitlines():
        m = re.match(r"^\s*(?:public\s+)?import\s+([A-Za-z0-9_.]+)", line)
        if m:
            imports.append(m.group(1))
    return imports


def check_lean_sources() -> None:
    root_file = LEAN_ROOT / "NilplieCert.lean"
    lib_dir = LEAN_ROOT / "NilplieCert"
    prod_files = [root_file, *sorted(lib_dir.glob("*.lean"))]

    token_re = re.compile(r"\b(" + "|".join(FORBIDDEN_LEAN_TOKENS) + r")\b")
    for p in prod_files:
        raw = p.read_text(encoding="utf-8")
        code = _strip_lean_comments(raw)
        hits = token_re.findall(code)
        if hits:
            raise AssertionError(f"Forbidden Lean token(s) {hits} in {p.relative_to(REPO_ROOT)}")

    # Reachability: every module under NilplieCert/ must be imported by NilplieCert.lean
    root_imports = set(_extract_imports(_strip_lean_comments(root_file.read_text(encoding="utf-8"))))
    expected_mods = {f"NilplieCert.{p.stem}" for p in lib_dir.glob("*.lean")}
    missing = expected_mods - root_imports
    if missing:
        raise AssertionError(f"Unreachable modules not imported by NilplieCert.lean: {sorted(missing)}")

    # Layer isolation gate:
    # 1. NilplieCert.Prelude must have ZERO imports (pure zero-dep root).
    prelude = lib_dir / "Prelude.lean"
    prelude_imports = _extract_imports(_strip_lean_comments(prelude.read_text(encoding="utf-8")))
    if prelude_imports:
        raise AssertionError(f"LAYER VIOLATION: Prelude.lean must have zero imports, got {prelude_imports}")

    # 2. Dedicated top-level bridge module may import Prelude, Homology, and leaf certs.
    #    Every other leaf cert module may import ONLY NilplieCert.Prelude (no cross-cert coupling).
    bridge_allowed = {f"NilplieCert.{p.stem}" for p in lib_dir.glob("*.lean") if p.stem != "HomologyBridge"}
    for p in sorted(lib_dir.glob("*.lean")):
        if p.name == "Prelude.lean":
            continue
        imps = _extract_imports(_strip_lean_comments(p.read_text(encoding="utf-8")))
        if p.name == "HomologyBridge.lean":
            bad = [imp for imp in imps if imp not in bridge_allowed]
            if bad:
                raise AssertionError(
                    f"LAYER VIOLATION: HomologyBridge.lean has unexpected imports: {bad}"
                )
            continue
        bad = [imp for imp in imps if imp != "NilplieCert.Prelude"]
        if bad:
            raise AssertionError(
                f"LAYER VIOLATION: leaf cert {p.name} may import only NilplieCert.Prelude, got {bad}"
            )

    leaf_count = len(expected_mods) - (2 if "NilplieCert.HomologyBridge" in expected_mods else 1)
    print(f"SOURCE PASS: {len(prod_files)} production Lean files, all reachable, zero forbidden tokens")
    print(f"LAYER PASS: Prelude has 0 imports; all {leaf_count} leaf certs depend solely on Prelude")


def check_statements_no_wrappers() -> None:
    cs = LEAN_ROOT / "CheckStatements.lean"
    if not cs.exists():
        raise AssertionError("CheckStatements.lean is missing")
    code = _strip_lean_comments(cs.read_text(encoding="utf-8"))
    kw_re = re.compile(
        r"^\s*(?:private\s+|protected\s+|noncomputable\s+|unsafe\s+|partial\s+)*("
        + "|".join(FORBIDDEN_WRAPPER_KEYWORDS)
        + r")\b"
    )
    for lineno, line in enumerate(code.splitlines(), start=1):
        m = kw_re.match(line)
        if m:
            raise AssertionError(
                f"WRAPPER VIOLATION in CheckStatements.lean:{lineno}: "
                f"forbidden declaration keyword `{m.group(1)}` -> {line.strip()}"
            )
    example_count = len(re.findall(r"^\s*example\b", code, flags=re.MULTILINE))
    if example_count == 0:
        raise AssertionError("CheckStatements.lean contains no `example` contract checks")
    print(f"CONTRACT PASS: CheckStatements.lean has {example_count} raw `example` checks and 0 custom wrappers")


def check_zero_float_ast() -> None:
    py_files = sorted(SRC_ROOT.rglob("*.py"))
    if not (SRC_ROOT / "dual_cone.py").exists():
        raise AssertionError("src/nilplie/dual_cone.py missing")
    for p in py_files:
        text = p.read_text(encoding="utf-8")
        if text.startswith("#!"):
            raise AssertionError(f"Shebang forbidden for Windows-to-Linux parity: {p}")
        tree = ast.parse(text, filename=str(p))
        for node in ast.walk(tree):
            if isinstance(node, ast.Constant) and isinstance(node.value, float):
                raise TypeError(f"Float literal {node.value!r} forbidden in {p}:{node.lineno}")
            if isinstance(node, ast.Name) and node.id == "float":
                raise AssertionError(f"`float` reference forbidden in {p}:{node.lineno}")
            if isinstance(node, ast.Import):
                for alias in node.names:
                    if alias.name.split(".")[0] in FORBIDDEN_FLOAT_MODULES:
                        raise AssertionError(f"Forbidden import {alias.name} in {p}")
            if (
                isinstance(node, ast.ImportFrom)
                and node.module
                and node.module.split(".")[0] in FORBIDDEN_FLOAT_MODULES
            ):
                raise AssertionError(f"Forbidden import from {node.module} in {p}")
    print(f"ZERO-FLOAT AST PASS: {len(py_files)} Python source files (including dual_cone.py)")


def check_dual_cone_emitted_lean_isolation() -> None:
    # Ensure emitted DualCone standalone Lean certs have zero imports and zero forbidden tokens.
    sys.path.insert(0, str(REPO_ROOT / "src"))
    from nilplie.dual_cone import (
        asiryan_counterexample_U,
        emit_dual_cone_refutation_lean,
        q_minors_from_int_matrix,
        s4_holden_system,
    )

    s4 = s4_holden_system()
    U_int, scale_sq = asiryan_counterexample_U()
    q_u = q_minors_from_int_matrix(U_int, scale_sq, s4.pairs)
    ref = s4.check_functional(q_u)
    assert ref is not None
    code = emit_dual_cone_refutation_lean(s4.A, ref, module_name="GateCheckAsiryan")
    stripped = _strip_lean_comments(code)
    imps = _extract_imports(stripped)
    if imps:
        raise AssertionError(f"LAYER VIOLATION: emitted DualCone Lean cert must have 0 imports, got {imps}")
    token_re = re.compile(r"\b(" + "|".join(FORBIDDEN_LEAN_TOKENS) + r")\b")
    hits = token_re.findall(stripped)
    if hits:
        raise AssertionError(f"Forbidden Lean token(s) {hits} in emitted DualCone cert")
    print("EMITTER LAYER PASS: standalone DualCone Lean cert has 0 imports and 0 forbidden tokens")


def main() -> int:
    check_lean_sources()
    check_statements_no_wrappers()
    check_zero_float_ast()
    check_dual_cone_emitted_lean_isolation()
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
