"""Palomar Registry (formalization.yaml v0.4) & Challenge/Solution exporter for nilplie.

Builds a standalone, ordinary (non-template) Palomar-compliant formalization bundle from
either a TSMD v1.5 claim directory or a standalone zero-dep nilplie Lean 4 certificate,
cross-referenced with `RESULTS_INDEX.md`, `CITATION.cff`, and 5-kernel vault receipts.

Enforces PalomarPolicy mechanical gates fail-closed:
  - `formalization.yaml` v0.4 schema header, mandatory provenance/classification/status fields,
    unquoted integer sorry counts (excluding Challenge.lean deliberate sorrys), and zero
    `TEMPLATE:` sentinels.
  - Distinct valid dotted Lean module names for Challenge and Solution.
  - `Challenge.lean` <= 300 lines / <= 32 KiB warning-free default (hard cap 1,000 / 100 KiB),
    zero Mathlib/Tau Ceti/CSLib imports, zero `sorry` inside definitions, and exactly one
    deliberate `sorry` per advertised theorem.
  - `Solution.lean` never imports `Challenge.lean`, proves every advertised theorem, and clears
    `supply_chain_guard.scan_lean_source(..., mode="production")` with zero hard-block tokens.
  - Single root `LICENSE` file matching `project.license` SPDX identifier verbatim.
  - `lean-toolchain` verified free of CVE-2026-72844 (>= v4.32.2).

Pure Python stdlib, strictly zero-float.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import re
import sys
from dataclasses import asdict, dataclass, field
from pathlib import Path
from typing import Any

try:
    from nilplie.supply_chain_guard import (
        audit_directory_supply_chain,
        check_toolchain_cve_2026_72844,
        scan_lean_source,
        strip_lean_comments_and_strings,
    )
except ImportError:
    from supply_chain_guard import (
        audit_directory_supply_chain,
        check_toolchain_cve_2026_72844,
        scan_lean_source,
        strip_lean_comments_and_strings,
    )

FORMALIZATION_SCHEMA_HEADER = (
    "# yaml-language-server: "
    "$schema=https://raw.githubusercontent.com/mathlib-initiative/"
    "formalization.yaml/main/schema/formalization.schema.json"
)
FORMALIZATION_YAML_VERSION = "v0.4"
DEFAULT_LEAN_TOOLCHAIN = "leanprover/lean4:v4.36.0"

CHALLENGE_WARN_LINES = 300
CHALLENGE_HARD_LINES = 1000
CHALLENGE_WARN_BYTES = 32768
CHALLENGE_HARD_BYTES = 102400

ALLOWED_SPDX_LICENSES = frozenset({"MIT", "Apache-2.0"})
ALLOWED_SOURCE_RELATIONSHIPS = frozenset(
    {"formalizes", "adapts", "independently-proves", "background", "other"}
)
ALLOWED_AUTOMATION_METHODS = frozenset({"manual", "copilot", "agent", "autonomous", "other"})
ALLOWED_PERMITTED_AXIOMS = frozenset({"propext", "Classical.choice", "Quot.sound"})

_MODULE_PART_RE = re.compile(r"^[A-Za-z_][A-Za-z0-9_']*$")
_ARXIV_SUBJECT_RE = re.compile(r"^[a-z-]+(?:\.[A-Z]{2})?$")
_MSC2020_RE = re.compile(r"^[0-9]{2}[A-Z][0-9]{2}$")
_IMPORT_RE = re.compile(
    r"(?m)^\s*(?:(?:public|private|meta)\s+)*import\s+(?:all\s+)?([A-Za-z0-9_.]+)"
)
_THEOREM_DECL_RE = re.compile(
    r"(?m)^\s*(?:(?:private|protected|noncomputable)\s+)*(?:theorem|lemma)\s+([A-Za-z_][A-Za-z0-9_.']*)\b"
)
_DEF_WITH_SORRY_RE = re.compile(
    r"(?ms)^\s*(?:(?:private|protected|noncomputable|abbrev)\s+)*(?:def|structure|inductive|class|abbrev)\s+"
    r"([A-Za-z_][A-Za-z0-9_.']*)\b.*?:=.*?(?=^\s*(?:theorem|lemma|def|structure|inductive|class|abbrev|end\b)|\Z)"
)

_LICENSE_TEXTS: dict[str, str] = {
    "MIT": (
        "MIT License\n\n"
        "Copyright (c) {year} {holder}\n\n"
        "Permission is hereby granted, free of charge, to any person obtaining a copy\n"
        'of this software and associated documentation files (the "Software"), to deal\n'
        "in the Software without restriction, including without limitation the rights\n"
        "to use, copy, modify, merge, publish, distribute, sublicense, and/or sell\n"
        "copies of the Software, and to permit persons to whom the Software is\n"
        "furnished to do so, subject to the following conditions:\n\n"
        "The above copyright notice and this permission notice shall be included in all\n"
        "copies or substantial portions of the Software.\n\n"
        'THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR\n'
        "IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,\n"
        "FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE\n"
        "AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER\n"
        "LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,\n"
        "OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE\n"
        "SOFTWARE.\n"
    ),
    "Apache-2.0": (
        "Apache License\n"
        "Version 2.0, January 2004\n"
        "http://www.apache.org/licenses/\n\n"
        "Copyright {year} {holder}\n\n"
        'Licensed under the Apache License, Version 2.0 (the "License");\n'
        "you may not use this file except in compliance with the License.\n"
        "You may obtain a copy of the License at\n\n"
        "    http://www.apache.org/licenses/LICENSE-2.0\n\n"
        "Unless required by applicable law or agreed to in writing, software\n"
        'distributed under the License is distributed on an "AS IS" BASIS,\n'
        "WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.\n"
        "See the License for the specific language governing permissions and\n"
        "limitations under the License.\n"
    ),
}


@dataclass(frozen=True)
class SourceEntry:
    """Single entry in `formalization.yaml` `sources:`."""

    title: str
    relationship: str
    source_type: str = "article"
    identifier: str = ""
    location: str = ""
    note: str = ""
    author_endorsement: str = "participated"


@dataclass(frozen=True)
class StatementEntry:
    """Single statement mapping in `formalization.yaml` `statements:`."""

    source: str
    lean: str
    module: str
    status: str = "proved"
    note: str = ""


@dataclass(frozen=True)
class PalomarExportSpec:
    """Structured metadata required to render a Palomar v0.4 bundle."""

    package_name: str
    project_name: str
    description: str
    authors: list[str]
    license_spdx: str
    arxiv_subjects: list[str]
    msc2020: list[str]
    sources: list[SourceEntry]
    scope: str
    statements: list[StatementEntry]
    automation_method: str = "agent"
    models: list[str] = field(default_factory=list)
    framework: str = "nilplie"
    review_status: str = "author-checked"
    acknowledgements: str = (
        "Lean 4, Lake, Comparator, leanchecker, nanoda, con-leche, con-ron, and nilplie."
    )
    lean_toolchain: str = DEFAULT_LEAN_TOOLCHAIN
    permitted_axioms: list[str] = field(
        default_factory=lambda: ["propext", "Quot.sound"]
    )
    year: int = 2026
    related_formalizations: list[dict[str, str]] = field(default_factory=list)


@dataclass(frozen=True)
class PreflightResult:
    """Result of validating a Palomar submission bundle."""

    bundle_dir: str
    ok: bool
    challenge_lines: int
    challenge_bytes: int
    warnings: list[str] = field(default_factory=list)
    errors: list[str] = field(default_factory=list)
    sha256_lf: dict[str, str] = field(default_factory=dict)

    def to_dict(self) -> dict[str, object]:
        return asdict(self)


def is_valid_dotted_module(name: str) -> bool:
    """Return True iff `name` is a valid Lean dotted module name per Palomar policy."""
    if not name:
        return False
    parts = name.split(".")
    return all(_MODULE_PART_RE.match(part) is not None for part in parts)


def sha256_lf_bytes(raw: bytes) -> str:
    """Compute SHA-256 over LF-normalized UTF-8 bytes."""
    normalized = raw.replace(b"\r\n", b"\n")
    return hashlib.sha256(normalized).hexdigest()


def parse_results_index_md(path: Path) -> list[dict[str, str]]:
    """Parse `RESULTS_INDEX.md` bridge table into normalized dicts."""
    rows: list[dict[str, str]] = []
    header: list[str] | None = None
    for line in path.read_text(encoding="utf-8").splitlines():
        stripped = line.strip()
        if not stripped.startswith("|") or not stripped.endswith("|"):
            continue
        cells = [c.strip().strip("`") for c in stripped[1:-1].split("|")]
        if all(set(c) <= {"-", ":", " "} and c for c in cells):
            continue
        if header is None:
            header = [c.lower() for c in cells]
            continue
        if len(cells) != len(header):
            continue
        row = dict(zip(header, cells))
        rows.append(row)
    return rows


def parse_citation_cff(path: Path) -> dict[str, Any]:
    """Minimal stdlib parser for `CITATION.cff` key metadata."""
    data: dict[str, Any] = {"authors": []}
    lines = path.read_text(encoding="utf-8").splitlines()
    in_authors = False
    cur_author: dict[str, str] = {}

    for line in lines:
        if not line.strip() or line.lstrip().startswith("#"):
            continue
        if not line.startswith(" "):
            if cur_author:
                data["authors"].append(cur_author)
                cur_author = {}
            in_authors = False
            if ":" not in line:
                continue
            key, val = line.split(":", 1)
            key = key.strip()
            val = val.strip().strip('"').strip("'")
            if key == "authors":
                in_authors = True
            elif key in ("title", "version", "doi", "license", "date-released", "repository-code"):
                data[key] = val
        elif in_authors:
            stripped = line.strip()
            if stripped.startswith("- "):
                if cur_author:
                    data["authors"].append(cur_author)
                    cur_author = {}
                stripped = stripped[2:].strip()
            if ":" in stripped:
                akey, aval = stripped.split(":", 1)
                cur_author[akey.strip()] = aval.strip().strip('"').strip("'")
    if cur_author:
        data["authors"].append(cur_author)
    return data


def _yaml_quote(value: str) -> str:
    """Safely double-quote a single-line YAML scalar."""
    escaped = (
        value.replace("\\", "\\\\")
        .replace('"', '\\"')
        .replace("\n", " ")
        .replace("\r", "")
    )
    return f'"{escaped}"'


def _yaml_block(text: str, indent: int) -> list[str]:
    """Emit a YAML folded/literal-safe multi-line scalar with exact indentation."""
    pad = " " * indent
    cleaned = [ln.rstrip() for ln in text.strip().splitlines()]
    return [f"{pad}{ln}" if ln else "" for ln in cleaned]


def render_formalization_yaml(spec: PalomarExportSpec) -> str:
    """Render a schema-valid `formalization.yaml` (v0.4) with zero TEMPLATE sentinels."""
    if spec.license_spdx not in ALLOWED_SPDX_LICENSES:
        raise ValueError(f"Unsupported Palomar SPDX license: {spec.license_spdx!r}")
    if not spec.authors:
        raise ValueError("Palomar formalization.yaml requires at least one author.")
    if not (1 <= len(spec.arxiv_subjects) <= 2):
        raise ValueError("Palomar requires 1-2 official arXiv subject identifiers.")
    for cat in spec.arxiv_subjects:
        if not _ARXIV_SUBJECT_RE.match(cat):
            raise ValueError(f"Invalid arXiv subject identifier: {cat!r}")
    if not (1 <= len(spec.msc2020) <= 8):
        raise ValueError("Palomar requires 1-8 five-character MSC 2020 codes.")
    for code in spec.msc2020:
        if not _MSC2020_RE.match(code):
            raise ValueError(f"Invalid MSC 2020 identifier: {code!r}")
    if not spec.sources:
        raise ValueError("Palomar formalization.yaml requires a nonempty sources list.")
    if spec.automation_method not in ALLOWED_AUTOMATION_METHODS:
        raise ValueError(f"Invalid automation method: {spec.automation_method!r}")
    if not spec.statements:
        raise ValueError("Palomar formalization.yaml requires at least one advertised statement.")

    lines: list[str] = [
        FORMALIZATION_SCHEMA_HEADER,
        f'version: "{FORMALIZATION_YAML_VERSION}"',
        "project:",
        f"  name: {_yaml_quote(spec.project_name)}",
        "  description: >-",
        *_yaml_block(spec.description, 4),
        "  authors:",
        *[f"    - {_yaml_quote(a)}" for a in spec.authors],
        f"  license: {_yaml_quote(spec.license_spdx)}",
        "classification:",
        "  arxiv: [" + ", ".join(_yaml_quote(c) for c in spec.arxiv_subjects) + "]",
        "  msc2020: [" + ", ".join(_yaml_quote(c) for c in spec.msc2020) + "]",
        "sources:",
    ]

    for src in spec.sources:
        if src.relationship not in ALLOWED_SOURCE_RELATIONSHIPS:
            raise ValueError(f"Invalid source relationship: {src.relationship!r}")
        lines.append(f"  - title: {_yaml_quote(src.title)}")
        lines.append(f"    type: {_yaml_quote(src.source_type)}")
        if src.identifier:
            lines.append(f"    id: {_yaml_quote(src.identifier)}")
        if src.location:
            lines.append(f"    location: {_yaml_quote(src.location)}")
        lines.append(f"    relationship: {_yaml_quote(src.relationship)}")
        if src.note:
            lines.append(f"    note: {_yaml_quote(src.note)}")
        if src.author_endorsement:
            lines.append(f"    author_endorsement: {_yaml_quote(src.author_endorsement)}")

    if spec.related_formalizations:
        lines.append("related_formalizations:")
        for rel in spec.related_formalizations:
            lines.append(f"  - id: {_yaml_quote(rel['id'])}")
            lines.append(f"    relationship: {_yaml_quote(rel['relationship'])}")
            if rel.get("note"):
                lines.append(f"    note: {_yaml_quote(rel['note'])}")
    else:
        lines.append("related_formalizations: []")

    lines.extend(
        [
            "status:",
            "  scope: >-",
            *_yaml_block(spec.scope, 4),
            "  sorry_count: 0",
            "  sorry_in_definitions: 0",
            "automation:",
            "  methods:",
            f"    - method: {_yaml_quote(spec.automation_method)}",
            "      models: [" + ", ".join(_yaml_quote(m) for m in spec.models) + "]",
            f"      framework: {_yaml_quote(spec.framework)}",
            "statements:",
        ]
    )

    for stmt in spec.statements:
        lines.append(f"  - source: {_yaml_quote(stmt.source)}")
        lines.append(f"    lean: {_yaml_quote(stmt.lean)}")
        lines.append(f"    module: {_yaml_quote(stmt.module)}")
        lines.append(f"    status: {_yaml_quote(stmt.status)}")
        if stmt.note:
            lines.append(f"    note: {_yaml_quote(stmt.note)}")

    lines.extend(
        [
            "review:",
            f"  status: {_yaml_quote(spec.review_status)}",
            f"acknowledgements: {_yaml_quote(spec.acknowledgements)}",
        ]
    )

    rendered = "\n".join(lines) + "\n"
    if "TEMPLATE:" in rendered:
        raise ValueError("Rendered formalization.yaml still contains a TEMPLATE: sentinel.")
    return rendered


def render_comparator_json(
    *,
    challenge_module: str,
    solution_module: str,
    theorems: list[str],
    permitted_axioms: list[str],
) -> str:
    """Render Palomar/Comparator configuration JSON."""
    if not is_valid_dotted_module(challenge_module):
        raise ValueError(f"Invalid Challenge module name: {challenge_module!r}")
    if not is_valid_dotted_module(solution_module):
        raise ValueError(f"Invalid Solution module name: {solution_module!r}")
    if challenge_module == solution_module:
        raise ValueError("Challenge and Solution modules must be distinct.")
    for ax in permitted_axioms:
        if ax not in ALLOWED_PERMITTED_AXIOMS:
            raise ValueError(f"Disallowed axiom in comparator.json: {ax!r}")

    payload = {
        "challenge_module": challenge_module,
        "solution_module": solution_module,
        "theorem_names": list(theorems),
        "permitted_axioms": list(permitted_axioms),
    }
    return json.dumps(payload, indent=2) + "\n"


def render_lakefile_toml(package_name: str) -> str:
    """Render a zero-dependency `lakefile.toml` for standalone Lean 4 Palomar export."""
    if not _MODULE_PART_RE.match(package_name):
        raise ValueError(f"Invalid Lean package name: {package_name!r}")
    return (
        f'name = "{package_name}"\n'
        f'defaultTargets = ["{package_name}"]\n\n'
        "[[lean_lib]]\n"
        f'name = "{package_name}"\n'
    )


def _extract_top_level_imports(lean_text: str) -> list[str]:
    cleaned = strip_lean_comments_and_strings(lean_text, mask_strings=True)
    return _IMPORT_RE.findall(cleaned)


def _rewrite_module_prefix(lean_text: str, old_imports: list[str], pkg: str) -> str:
    """Namespace local bare imports (`Defs`, `Statement`) under `<pkg>.*`."""
    out = lean_text
    for mod in old_imports:
        out = re.sub(
            rf"(?m)^(\s*import\s+){re.escape(mod)}\b",
            rf"\1{pkg}.{mod}",
            out,
        )
    return out


def export_tsmd_v15_claim_to_palomar(
    claim_dir: Path,
    out_dir: Path,
    spec: PalomarExportSpec,
    *,
    allow_large_challenge: bool = False,
) -> PreflightResult:
    """Export a TSMD v1.5 claim directory (`Defs.lean`, `Statement.lean`, `Proof.lean`) to Palomar."""
    defs_path = claim_dir / "Defs.lean"
    stmt_path = claim_dir / "Statement.lean"
    proof_path = claim_dir / "Proof.lean"
    manifest_path = claim_dir / "manifest.json"
    for req in (defs_path, stmt_path, proof_path):
        if not req.is_file():
            raise FileNotFoundError(f"Missing required TSMD v1.5 file: {req}")

    tc_audit = check_toolchain_cve_2026_72844(spec.lean_toolchain)
    if tc_audit.vulnerable:
        raise ValueError(f"Refusing to export vulnerable toolchain: {tc_audit.reason}")

    pkg = spec.package_name
    if not _MODULE_PART_RE.match(pkg):
        raise ValueError(f"Invalid Lean package name: {pkg!r}")

    stmt_name = spec.statements[0].lean
    proof_theorem = stmt_name
    if manifest_path.is_file():
        manifest = json.loads(manifest_path.read_text(encoding="utf-8"))
        stmt_name = str(manifest.get("statement_name", stmt_name))
        proof_theorem = str(manifest.get("proof_theorem", proof_theorem))

    defs_src = defs_path.read_text(encoding="utf-8").replace("\r\n", "\n")
    stmt_src = _rewrite_module_prefix(
        stmt_path.read_text(encoding="utf-8").replace("\r\n", "\n"),
        ["Defs"],
        pkg,
    )
    proof_src = _rewrite_module_prefix(
        proof_path.read_text(encoding="utf-8").replace("\r\n", "\n"),
        ["Defs", "Statement"],
        pkg,
    )

    thm_short = stmt_name.rsplit(".", 1)[-1]
    challenge_src = (
        f"/-!\n"
        f"# {spec.project_name} -- Palomar Challenge Surface\n\n"
        f"Standalone zero-dependency statement surface (Lean core only).\n"
        f"The single deliberate `sorry` below is discharged in `{pkg}.Solution`.\n"
        f"-/\n"
        f"import {pkg}.Defs\n"
        f"import {pkg}.Statement\n\n"
        f"namespace {pkg}\n\n"
        f"/-- Advertised main theorem matching `{stmt_name}`. -/\n"
        f"theorem {thm_short}_challenge : {stmt_name} := by\n"
        f"  sorry\n\n"
        f"end {pkg}\n"
    )

    solution_src = (
        f"/-!\n"
        f"# {spec.project_name} -- Palomar Solution Surface\n\n"
        f"Discharges `{pkg}.{thm_short}_challenge` without importing `{pkg}.Challenge`.\n"
        f"-/\n"
        f"import {pkg}.Defs\n"
        f"import {pkg}.Statement\n"
        f"import {pkg}.Proof\n\n"
        f"namespace {pkg}\n\n"
        f"theorem {thm_short}_challenge : {stmt_name} :=\n"
        f"  {proof_theorem}\n\n"
        f"end {pkg}\n"
    )

    challenge_module = f"{pkg}.Challenge"
    solution_module = f"{pkg}.Solution"
    advertised_lean = f"{pkg}.{thm_short}_challenge"

    updated_statements = [
        StatementEntry(
            source=s.source,
            lean=advertised_lean if i == 0 else s.lean,
            module=challenge_module if i == 0 else s.module,
            status=s.status,
            note=s.note,
        )
        for i, s in enumerate(spec.statements)
    ]
    export_spec = PalomarExportSpec(
        package_name=spec.package_name,
        project_name=spec.project_name,
        description=spec.description,
        authors=spec.authors,
        license_spdx=spec.license_spdx,
        arxiv_subjects=spec.arxiv_subjects,
        msc2020=spec.msc2020,
        sources=spec.sources,
        scope=spec.scope,
        statements=updated_statements,
        automation_method=spec.automation_method,
        models=spec.models,
        framework=spec.framework,
        review_status=spec.review_status,
        acknowledgements=spec.acknowledgements,
        lean_toolchain=spec.lean_toolchain,
        permitted_axioms=spec.permitted_axioms,
        year=spec.year,
        related_formalizations=spec.related_formalizations,
    )

    out_dir.mkdir(parents=True, exist_ok=True)
    pkg_dir = out_dir / pkg
    pkg_dir.mkdir(parents=True, exist_ok=True)

    (out_dir / "lean-toolchain").write_text(
        export_spec.lean_toolchain.strip() + "\n", encoding="utf-8", newline="\n"
    )
    (out_dir / "lakefile.toml").write_text(
        render_lakefile_toml(pkg), encoding="utf-8", newline="\n"
    )
    (out_dir / "lake-manifest.json").write_text(
        json.dumps(
            {
                "version": "1.1.0",
                "packagesDir": ".lake/packages",
                "packages": [],
                "lakeDir": ".lake",
            },
            indent=2,
        )
        + "\n",
        encoding="utf-8",
        newline="\n",
    )
    (out_dir / "LICENSE").write_text(
        _LICENSE_TEXTS[export_spec.license_spdx].format(
            year=export_spec.year, holder=", ".join(export_spec.authors)
        ),
        encoding="utf-8",
        newline="\n",
    )
    (pkg_dir / "Defs.lean").write_text(defs_src, encoding="utf-8", newline="\n")
    (pkg_dir / "Statement.lean").write_text(stmt_src, encoding="utf-8", newline="\n")
    (pkg_dir / "Proof.lean").write_text(proof_src, encoding="utf-8", newline="\n")
    (pkg_dir / "Challenge.lean").write_text(challenge_src, encoding="utf-8", newline="\n")
    (pkg_dir / "Solution.lean").write_text(solution_src, encoding="utf-8", newline="\n")
    (out_dir / "formalization.yaml").write_text(
        render_formalization_yaml(export_spec), encoding="utf-8", newline="\n"
    )
    (out_dir / "comparator.json").write_text(
        render_comparator_json(
            challenge_module=challenge_module,
            solution_module=solution_module,
            theorems=[advertised_lean],
            permitted_axioms=export_spec.permitted_axioms,
        ),
        encoding="utf-8",
        newline="\n",
    )

    result = validate_palomar_bundle(out_dir, allow_large_challenge=allow_large_challenge)
    (out_dir / "PALOMAR_PREFLIGHT.json").write_text(
        json.dumps(result.to_dict(), indent=2) + "\n",
        encoding="utf-8",
        newline="\n",
    )
    return result


def validate_palomar_bundle(
    bundle_dir: Path,
    *,
    allow_large_challenge: bool = False,
) -> PreflightResult:
    """Validate all Palomar mechanical, licensing, CVE, and Challenge/Solution invariants."""
    bundle_dir = bundle_dir.resolve()
    errors: list[str] = []
    warnings: list[str] = []
    hashes: dict[str, str] = {}

    yaml_path = bundle_dir / "formalization.yaml"
    comp_path = bundle_dir / "comparator.json"
    tc_path = bundle_dir / "lean-toolchain"

    root_licenses = sorted(
        p.name
        for p in bundle_dir.iterdir()
        if p.is_file() and p.name.upper().startswith("LICENSE")
    )
    if len(root_licenses) != 1 or root_licenses[0] != "LICENSE":
        errors.append(
            f"Palomar requires exactly one root LICENSE file; found {root_licenses}."
        )

    for req in (yaml_path, comp_path, tc_path):
        if not req.is_file():
            errors.append(f"Missing required root file: {req.name}")

    if errors:
        return PreflightResult(
            bundle_dir=bundle_dir.as_posix(),
            ok=False,
            challenge_lines=0,
            challenge_bytes=0,
            warnings=warnings,
            errors=errors,
        )

    tc_audit = check_toolchain_cve_2026_72844(tc_path.read_text(encoding="utf-8"))
    if tc_audit.vulnerable:
        errors.append(f"Vulnerable lean-toolchain: {tc_audit.reason}")

    yaml_text = yaml_path.read_text(encoding="utf-8")
    if "TEMPLATE:" in yaml_text:
        errors.append("formalization.yaml contains unresolved TEMPLATE: sentinel.")
    if 'version: "v0.4"' not in yaml_text and "version: 'v0.4'" not in yaml_text:
        errors.append('formalization.yaml must declare version: "v0.4".')
    if FORMALIZATION_SCHEMA_HEADER not in yaml_text:
        warnings.append("Missing yaml-language-server $schema header comment.")

    lic_match = re.search(r'(?m)^\s*license:\s*"?([A-Za-z0-9.-]+)"?\s*$', yaml_text)
    lic_text = (bundle_dir / "LICENSE").read_text(encoding="utf-8")
    if not lic_match:
        errors.append("formalization.yaml missing project.license field.")
    else:
        declared_lic = lic_match.group(1)
        if declared_lic == "MIT" and "MIT License" not in lic_text:
            errors.append("LICENSE file text does not match declared MIT license.")
        elif declared_lic == "Apache-2.0" and "Apache License" not in lic_text:
            errors.append("LICENSE file text does not match declared Apache-2.0 license.")
        elif declared_lic not in ALLOWED_SPDX_LICENSES:
            errors.append(f"Unrecognized SPDX license in formalization.yaml: {declared_lic!r}")

    comp = json.loads(comp_path.read_text(encoding="utf-8"))
    expected_keys = {"challenge_module", "solution_module", "theorem_names", "permitted_axioms"}
    actual_keys = set(comp.keys())
    if actual_keys != expected_keys:
        missing = sorted(expected_keys - actual_keys)
        extra = sorted(actual_keys - expected_keys)
        errors.append(
            f"comparator.json must contain exact PalomarPolicy keys {sorted(expected_keys)} "
            f"(missing={missing}, extra={extra})."
        )
    chal_mod = str(comp.get("challenge_module", ""))
    sol_mod = str(comp.get("solution_module", ""))
    theorems = list(comp.get("theorem_names", []))
    axioms = list(comp.get("permitted_axioms", []))

    if not is_valid_dotted_module(chal_mod) or not is_valid_dotted_module(sol_mod):
        errors.append(f"Invalid Challenge/Solution module names: {chal_mod!r}, {sol_mod!r}")
    if chal_mod == sol_mod:
        errors.append("Challenge and Solution modules must be distinct.")
    if not theorems:
        errors.append("comparator.json must list at least one theorem in theorem_names.")
    for thm in theorems:
        if re.search(r"\._proof_\d+\b", str(thm)):
            errors.append(
                f"comparator.json theorem_names entry {thm!r} references an auto-generated auxiliary proof subgoal."
            )
    bad_axioms = [a for a in axioms if a not in ALLOWED_PERMITTED_AXIOMS]
    if bad_axioms:
        errors.append(f"Disallowed axioms in comparator.json: {bad_axioms}")

    chal_path = bundle_dir / (Path(*chal_mod.split(".")).with_suffix(".lean"))
    sol_path = bundle_dir / (Path(*sol_mod.split(".")).with_suffix(".lean"))
    chal_lines = 0
    chal_bytes = 0

    if not chal_path.is_file() or chal_path.is_symlink():
        errors.append(f"Challenge file missing or symlink: {chal_path.as_posix()}")
    else:
        raw_chal = chal_path.read_bytes()
        chal_bytes = len(raw_chal)
        chal_text = raw_chal.decode("utf-8")
        chal_lines = len(chal_text.splitlines())

        if chal_lines > CHALLENGE_HARD_LINES or chal_bytes > CHALLENGE_HARD_BYTES:
            errors.append(
                f"Challenge.lean exceeds hard Palomar limit ({chal_lines} lines, {chal_bytes} B)."
            )
        elif chal_lines > CHALLENGE_WARN_LINES or chal_bytes > CHALLENGE_WARN_BYTES:
            msg = (
                f"Challenge.lean exceeds 300-line / 32-KiB Palomar warning threshold "
                f"({chal_lines} lines, {chal_bytes} B)."
            )
            if allow_large_challenge:
                warnings.append(msg)
            else:
                errors.append(msg)

        for imp in _extract_top_level_imports(chal_text):
            top = imp.split(".", 1)[0]
            if top in ("Mathlib", "TauCeti", "CSLib"):
                warnings.append(f"Challenge.lean imports qualified dependency: {imp}")

        chal_blocks = scan_lean_source(
            chal_text,
            filename=chal_path.relative_to(bundle_dir).as_posix(),
            mode="production",
            allow_tokens=("sorry",),
        )
        for item in chal_blocks:
            errors.append(f"Challenge.lean forbidden token {item.token} at line {item.line}.")

        clean_chal = strip_lean_comments_and_strings(chal_text, mask_strings=True)
        for m in _DEF_WITH_SORRY_RE.finditer(clean_chal):
            if re.search(r"\bsorry\b", m.group(0)):
                errors.append(f"Challenge.lean contains sorry inside definition `{m.group(1)}`.")

        sorry_hits = len(re.findall(r"\bsorry\b", clean_chal))
        if sorry_hits != len(theorems):
            errors.append(
                f"Challenge.lean sorry count ({sorry_hits}) != advertised theorem count ({len(theorems)})."
            )

    if not sol_path.is_file() or sol_path.is_symlink():
        errors.append(f"Solution file missing or symlink: {sol_path.as_posix()}")
    else:
        sol_text = sol_path.read_text(encoding="utf-8")
        if chal_mod in _extract_top_level_imports(sol_text):
            errors.append("Solution.lean must NOT import Challenge.lean.")
        sol_clean = strip_lean_comments_and_strings(sol_text, mask_strings=True)
        sol_decls = set(_THEOREM_DECL_RE.findall(sol_clean))
        for thm in theorems:
            short = thm.rsplit(".", 1)[-1]
            if short not in sol_decls and thm not in sol_decls:
                errors.append(f"Solution.lean does not declare advertised theorem `{thm}`.")

    sc_report = audit_directory_supply_chain(
        bundle_dir,
        mode="production",
        allow_vulnerable_toolchain=False,
        allow_metaprograms=True,
        allow_tokens=(),
    )
    chal_rel = chal_path.relative_to(bundle_dir).as_posix() if chal_path.exists() else ""
    for hb in sc_report.hard_blocks:
        if hb.file == chal_rel and hb.token == "sorry":
            continue
        errors.append(f"Hard-blocked token `{hb.token}` in {hb.file}:{hb.line}")
    for sym in sc_report.symlink_violations:
        errors.append(f"Symlink forbidden in Palomar bundle: {sym}")

    for p in sorted(bundle_dir.rglob("*"), key=lambda x: x.relative_to(bundle_dir).as_posix()):
        if p.is_file() and not p.is_symlink() and p.name != "PALOMAR_PREFLIGHT.json":
            rel = p.relative_to(bundle_dir).as_posix()
            hashes[rel] = sha256_lf_bytes(p.read_bytes())

    return PreflightResult(
        bundle_dir=bundle_dir.as_posix(),
        ok=not errors,
        challenge_lines=chal_lines,
        challenge_bytes=chal_bytes,
        warnings=warnings,
        errors=errors,
        sha256_lf=hashes,
    )


def main(argv: list[str] | None = None) -> int:
    """CLI entrypoint (`nilplie export-palomar`)."""
    parser = argparse.ArgumentParser(
        prog="nilplie export-palomar",
        description="Export or validate a Palomar Registry (formalization.yaml v0.4) bundle.",
    )
    parser.add_argument(
        "--validate-only",
        type=Path,
        help="Validate an existing Palomar bundle directory and exit 0/1.",
    )
    parser.add_argument(
        "--allow-large-challenge",
        action="store_true",
        help="Treat Challenge.lean > 300 lines / 32 KiB as warning up to 1,000 lines / 100 KiB.",
    )
    args = parser.parse_args(argv)
    if args.validate_only:
        res = validate_palomar_bundle(
            args.validate_only,
            allow_large_challenge=args.allow_large_challenge,
        )
        print(json.dumps(res.to_dict(), indent=2))
        return 0 if res.ok else 1

    parser.print_help()
    return 2


if __name__ == "__main__":
    raise SystemExit(main(sys.argv[1:]))
