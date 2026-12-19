#!/usr/bin/env python3
"""Necropotence / Meshugah v0.1.5 certificate validator, dual-binary replay checker, and rollup."""

from __future__ import annotations

import argparse
import hashlib
import json
import os
import re
import subprocess
import sys
from pathlib import Path
try:
    import yaml
except ImportError:
    yaml = None  # type: ignore
from jsonschema import Draft202012Validator

from predicates import (
    KNOWN_PREDICATES,
    expected_oeis_count,
    oeis_superset_upper_bound,
)

ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
REQUIRED_KERNELS = {"lean4checker", "nanoda"}
REQUIRED_ATTR_CHECKS = {"implemented_by", "extern", "unsafe", "partial"}
PREDICATE_SET = set(KNOWN_PREDICATES)

ESTABLISHMENT_RANK = {
    "none": 0,
    "could_not_verify": 1,
    "cited": 2,
    "prose_audited": 3,
    "lean_certified": 4,
}
RANK_TO_ESTABLISHMENT = {v: k for k, v in ESTABLISHMENT_RANK.items()}
ESTABLISHED_STATES = {"lean_certified", "prose_audited", "cited"}
COVERAGE_GATE = 0.80

EXIT_PASS = 0
EXIT_FAIL = 1        # Confirmed P0 or headline-escalated P1 (with positive decide receipt)
EXIT_INCOMPLETE = 2  # Unestablished headline, coverage < 80%, candidate_refutation, tool_bug, inconclusive, insensitive mutant, N/A headline probe, or replay unverified
EXIT_INVALID = 3     # Schema, contract, malformed YAML/JSON, or replay hash/semantic mismatch
EXIT_USAGE = 4       # Bad CLI arguments or unreadable input file
EXIT_MINOR = 5       # Ordinary (non-headline) P1 only


class StrictArgumentParser(argparse.ArgumentParser):
    def error(self, message: str) -> None:
        self.print_usage(sys.stderr)
        self.exit(EXIT_USAGE, f"{self.prog}: error: {message}\n")


def canonical_json_bytes(obj: object) -> bytes:
    """Pinned canonical JSON serialization (Article III.3 / v0.1.5)."""
    return json.dumps(obj, sort_keys=True, separators=(",", ":"), ensure_ascii=True).encode("utf-8")


def is_prime(n: int) -> bool:
    if n < 2:
        return False
    for d in range(2, int(n**0.5) + 1):
        if n % d == 0:
            return False
    return True


def field_characteristic(field_name: str) -> int | None:
    if not re.fullmatch(r"F[0-9]+", field_name):
        return None
    q = int(field_name[1:])
    if q < 2:
        return None
    for p in range(2, int(q**0.5) + 1):
        if q % p == 0:
            while q % p == 0:
                q //= p
            return p if q == 1 else None
    return q


def file_sha256(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def check_exhaustive_count(
    count: object,
    predicates: set[str],
    vertex_mode: str,
    min_vertices: int,
    max_vertices: int,
    label: str,
    errors: list[str],
    diagnostics: list[str],
) -> None:
    if not isinstance(count, int) or count < 0:
        errors.append(f"[REPLAY] {label}: exhaustive run must report non-negative integer 'enumerated_count'.")
        return
    exact = expected_oeis_count(predicates, vertex_mode, min_vertices, max_vertices)
    if exact is not None:
        if count != exact:
            errors.append(
                f"[REPLAY] {label}: enumerated_count={count} != OEIS exact count {exact} "
                f"for predicates={sorted(predicates)}, mode={vertex_mode}, n={min_vertices}..{max_vertices}."
            )
        return
    upper = oeis_superset_upper_bound(predicates, vertex_mode, min_vertices, max_vertices)
    if upper is not None and count > upper:
        errors.append(
            f"[REPLAY] {label}: enumerated_count={count} exceeds OEIS superset bound {upper}."
        )
    elif upper is not None:
        diagnostics.append(
            f"{label}: enumerated_count={count} within OEIS superset bound {upper} "
            f"(non-base predicate combination {sorted(predicates)})."
        )


def effective_base_establishment(claim: dict) -> str:
    """Apply V.2 citation_verified downgrade before transitive closure."""
    est = claim["establishment"]
    if est == "cited" and not claim.get("citation_verified", False):
        return "could_not_verify"
    return est


def compute_effective_establishments(
    claims_by_id: dict[str, dict], errors: list[str]
) -> dict[str, str]:
    color: dict[str, int] = {cid: 0 for cid in claims_by_id}
    effective: dict[str, int] = {}

    def dfs(cid: str) -> int:
        if color[cid] == 2:
            return effective[cid]
        if color[cid] == 1:
            errors.append(f"[CONTRACT] Dependency cycle detected involving '{cid}'.")
            return ESTABLISHMENT_RANK["none"]
        color[cid] = 1
        claim = claims_by_id[cid]
        min_rank = ESTABLISHMENT_RANK[effective_base_establishment(claim)]
        deps = list(claim["depends_on"])
        if claim.get("bridge_row") and claim["bridge_row"] not in deps:
            deps.append(claim["bridge_row"])
        for dep in deps:
            if dep in claims_by_id:
                min_rank = min(min_rank, dfs(dep))
        color[cid] = 2
        effective[cid] = min_rank
        return min_rank

    for cid in claims_by_id:
        dfs(cid)
    return {cid: RANK_TO_ESTABLISHMENT[r] for cid, r in effective.items()}


def compute_headline_relevant(claims_by_id: dict[str, dict]) -> set[str]:
    relevant: set[str] = set()
    stack = [cid for cid, c in claims_by_id.items() if c["kind"] == "headline"]
    while stack:
        cid = stack.pop()
        if cid in relevant:
            continue
        relevant.add(cid)
        claim = claims_by_id.get(cid)
        if claim:
            deps = list(claim.get("depends_on", []))
            if claim.get("bridge_row"):
                deps.append(claim["bridge_row"])
            for dep in deps:
                if dep not in relevant:
                    stack.append(dep)
    return relevant


def invoke_pinned_binary(
    binary_path: Path | None,
    binary_sha256: str | None,
    rep: dict,
    label: str,
    timeout_sec: int,
    expected_ff_lib: dict | None,
    errors: list[str],
    replay_unverified: list[str],
    extra_args: list[str] | None = None,
) -> dict | None:
    """Invoke a pinned local binary with scrubbed env; verify hash and parse canonical JSON."""
    if binary_sha256 is None:
        errors.append(f"[CONTRACT] {label}: --replay requires pinned sha256 for binary.")
        return None
    if binary_path is None or not binary_path.exists():
        replay_unverified.append(f"{label}: binary missing ({binary_path}); marked could_not_verify.")
        return None

    actual_hash = file_sha256(binary_path)
    if actual_hash != binary_sha256:
        errors.append(
            f"[REPLAY] {label}: binary sha256 mismatch (expected {binary_sha256}, got {actual_hash})."
        )
        return None

    payload_str = canonical_json_bytes(rep["payload"]).decode("utf-8")
    cmd = (
        [sys.executable, str(binary_path), "replay", "--target", rep["target"], "--payload", payload_str]
        if binary_path.suffix == ".py"
        else [str(binary_path), "replay", "--target", rep["target"], "--payload", payload_str]
    )
    if extra_args:
        cmd.extend(extra_args)

    clean_env = {"PATH": os.environ.get("PATH", "/usr/bin:/bin"), "LC_ALL": "C"}
    try:
        proc = subprocess.run(
            cmd, capture_output=True, check=False, timeout=timeout_sec, env=clean_env, shell=False
        )
    except subprocess.TimeoutExpired:
        errors.append(f"[REPLAY] {label}: binary timed out after {timeout_sec}s.")
        return None
    except OSError as exc:
        replay_unverified.append(f"{label}: could not invoke binary ({exc}); marked could_not_verify.")
        return None

    if proc.returncode != 0:
        errors.append(f"[REPLAY] {label}: binary exited with code {proc.returncode}.")
        return None

    try:
        out = json.loads(proc.stdout.decode("utf-8"))
    except (UnicodeDecodeError, json.JSONDecodeError) as exc:
        errors.append(f"[REPLAY] {label}: stdout is not valid UTF-8 JSON ({exc}).")
        return None

    # Check library version drift BEFORE hash comparison so drift -> could_not_verify, not INVALID
    if expected_ff_lib is not None and "finite_field_lib" in out:
        got_lib = out["finite_field_lib"]
        if got_lib != expected_ff_lib:
            replay_unverified.append(
                f"{label}: finite_field_lib version drift "
                f"(cert={expected_ff_lib}, runtime={got_lib}); marked could_not_verify."
            )
            return None

    digest = hashlib.sha256(proc.stdout).hexdigest()
    if digest != rep["output_sha256"]:
        errors.append(
            f"[REPLAY] {label}: stdout sha256 mismatch (expected {rep['output_sha256']}, got {digest})."
        )
        return None

    return out


def check_replay_semantics(
    out: dict,
    label: str,
    expected_semantic: dict,
    errors: list[str],
    diagnostics: list[str],
) -> None:
    for key in ("claim_id", "result"):
        if key in expected_semantic and out.get(key) != expected_semantic[key]:
            errors.append(
                f"[REPLAY] {label}: semantic mismatch on '{key}' "
                f"(cert={expected_semantic[key]!r}, replay={out.get(key)!r})."
            )

    exp_witness = expected_semantic.get("witness")
    if exp_witness is not None:
        got_witness = out.get("witness") or {}
        for wk in ("field", "graph6", "witness_type"):
            if got_witness.get(wk) != exp_witness.get(wk):
                errors.append(
                    f"[REPLAY] {label}: witness mismatch on '{wk}' "
                    f"(cert={exp_witness.get(wk)!r}, replay={got_witness.get(wk)!r})."
                )
        exp_preds = set(expected_semantic.get("graph_predicates", []))
        got_preds = set(out.get("witness_predicates_satisfied", []))
        if not exp_preds.issubset(got_preds):
            errors.append(
                f"[REPLAY] {label}: witness violates active graph_predicates "
                f"(required={sorted(exp_preds)}, satisfied={sorted(got_preds)})."
            )

    if expected_semantic.get("coverage") == "exhaustive":
        check_exhaustive_count(
            out.get("enumerated_count"),
            set(expected_semantic.get("graph_predicates", [])),
            expected_semantic["vertex_mode"],
            expected_semantic["min_vertices"],
            expected_semantic["max_vertices"],
            label,
            errors,
            diagnostics,
        )


def validate_and_rollup(
    cert: dict,
    schema: dict,
    replay: bool = False,
    engine_bin: Path | None = None,
    engine_sha256: str | None = None,
    verifier_bin: Path | None = None,
    verifier_sha256: str | None = None,
    timeout_sec: int = 30,
    manuscript_path: Path | None = None,
    manuscript_text: str | None = None,
) -> dict:
    errors: list[str] = []
    p0s: list[str] = []
    candidate_refutations: list[str] = []
    headline_p1s: list[str] = []
    ordinary_p1s: list[str] = []
    tool_bug_diagnostics: list[str] = []
    verification_findings: list[str] = []
    auditor_judgment_calls: list[str] = []
    headline_caps: list[str] = []
    replay_unverified: list[str] = []
    diagnostics: list[str] = []

    if replay:
        if engine_sha256 is None:
            errors.append("[CONTRACT] --replay requires --engine-sha256.")
        if verifier_sha256 is None:
            errors.append("[CONTRACT] --replay requires --verifier-sha256.")
        if engine_sha256 is not None and verifier_sha256 is not None and engine_sha256 == verifier_sha256:
            errors.append("[CONTRACT] --verifier-sha256 must differ from --engine-sha256 (independence violated).")
        if errors:
            return {"valid": False, "exit_code": EXIT_INVALID, "verdict": "INVALID CERTIFICATE", "errors": errors}

    # 1. JSON Schema check
    validator = Draft202012Validator(schema)
    for err in sorted(validator.iter_errors(cert), key=lambda e: list(e.path)):
        loc = ".".join(str(p) for p in err.path) or "<root>"
        errors.append(f"[SCHEMA] {loc}: {err.message}")
    if errors:
        return {"valid": False, "exit_code": EXIT_INVALID, "verdict": "INVALID CERTIFICATE", "errors": errors}

    # 2. Mechanical engine vs. verifier independence check in environment
    env = cert["environment"]
    if env["engine"]["name"] == env["verifier"]["name"]:
        errors.append("[CONTRACT] environment.verifier.name must differ from environment.engine.name.")
    if env["finite_field_lib"]["name"] == env["verifier"]["library"]:
        errors.append("[CONTRACT] environment.verifier.library must differ from environment.finite_field_lib.name.")
    expected_ff_lib = env["finite_field_lib"]

    # 3. Ledger extraction check (Article II.2)
    le = cert["ledger_extraction"]
    extracted_count = le["extracted_count"]
    if extracted_count is None:
        verification_findings.append("ledger_extraction.extracted_count is null; coverage denominator unverified.")
    elif replay and le["reproducer"] is not None:
        extra = ["--manuscript", str(manuscript_path)] if manuscript_path else None
        out = invoke_pinned_binary(
            engine_bin, engine_sha256, le["reproducer"], "ledger_extraction",
            timeout_sec, None, errors, replay_unverified, extra_args=extra,
        )
        if out is not None and out.get("extracted_count") != extracted_count:
            errors.append(
                f"[REPLAY] ledger_extraction: extracted_count mismatch "
                f"(cert={extracted_count}, replay={out.get('extracted_count')})."
            )

    claims_by_id = {c["claim_id"]: c for c in cert["claims"]}
    if len(claims_by_id) != len(cert["claims"]):
        errors.append("[CONTRACT] Duplicate claim_id detected.")

    # 4. Mutation-testing gate (Article IV.3)
    for m in cert["mutation_testing"]["mutants"]:
        if m["target_kind"] == "claim" and m["target_ref"] not in claims_by_id:
            errors.append(f"[CONTRACT] mutant '{m['mutant_id']}' targets unknown claim '{m['target_ref']}'.")
        if m["outcome"] == "insensitive":
            verification_findings.append(
                f"mutation_testing: mutant '{m['mutant_id']}' ({m['target_ref']}) is insensitive."
            )
        if replay:
            out = invoke_pinned_binary(
                engine_bin, engine_sha256, m["reproducer"], f"mutant:{m['mutant_id']}",
                timeout_sec, expected_ff_lib, errors, replay_unverified,
            )
            if out is not None:
                check_replay_semantics(out, f"mutant:{m['mutant_id']}", {"result": m["outcome"]}, errors, diagnostics)

    for c in cert["claims"]:
        for dep in c["depends_on"]:
            if dep not in claims_by_id:
                errors.append(f"[CONTRACT] {c['claim_id']}: unknown depends_on '{dep}'.")

    effective_est = compute_effective_establishments(claims_by_id, errors)
    headline_relevant = compute_headline_relevant(claims_by_id)

    for c in cert["claims"]:
        cid = c["claim_id"]
        is_hl_rel = cid in headline_relevant
        hyp_map: dict[str, dict] = c["hypothesis_map"]
        hyp_keys = set(hyp_map.keys())
        hyp_preds: set[str] = set()
        hyp_forb_chars: set[int] = set()
        hyp_vertex_bounds: dict[str, int] = {}

        # Attested hypothesis_map completeness (Article IV.2)
        auditor_judgment_calls.append(
            f"{cid}: hypothesis_map_complete={c['hypothesis_map_complete']} "
            f"(rationale: {c['hypothesis_map_rationale']})."
        )
        if not c["hypothesis_map_complete"]:
            headline_caps.append(f"{cid}: hypothesis_map_complete=false.")

        for h_key, h_entry in hyp_map.items():
            kind = h_entry["kind"]
            val = h_entry["value"]
            if kind == "char_ne":
                if not is_prime(val):
                    errors.append(f"[CONTRACT] {cid}: char_ne value {val} for '{h_key}' is not prime.")
                if h_key != f"char_ne_{val}":
                    errors.append(f"[CONTRACT] {cid}: hypothesis key '{h_key}' disagrees with char_ne value {val}.")
                hyp_forb_chars.add(val)
            elif kind == "graph_predicate":
                if val not in PREDICATE_SET:
                    errors.append(f"[CONTRACT] {cid}: unknown graph_predicate '{val}'.")
                if h_key != val:
                    errors.append(f"[CONTRACT] {cid}: hypothesis key '{h_key}' disagrees with predicate '{val}'.")
                hyp_preds.add(val)
            elif kind == "vertex_bound":
                if h_key not in {f"n_ge_{val}", f"min_vertices_{val}"}:
                    errors.append(
                        f"[CONTRACT] {cid}: vertex_bound key '{h_key}' must be 'n_ge_{val}' or 'min_vertices_{val}'."
                    )
                hyp_vertex_bounds[h_key] = val

        main_bounds = c.get("bounds")
        probes = c["deletion_probes"]

        # Contradiction check: refuted + lean_certified
        if c["attack"] in {"refuted", "candidate_refutation"} and c["establishment"] == "lean_certified":
            errors.append(f"[CONTRACT] {cid}: attack={c['attack']} cannot coexist with establishment=lean_certified.")

        # 5. Refuted / candidate_refutation + independent verification plumbing
        if c["attack"] in {"refuted", "candidate_refutation"}:
            ref = c["refutation"]
            w_char = field_characteristic(ref["witness"]["field"])
            if w_char is None:
                errors.append(f"[CONTRACT] {cid}: invalid refutation witness field '{ref['witness']['field']}'.")
            elif w_char in hyp_forb_chars:
                errors.append(f"[CONTRACT] {cid}: refutation witness violates char_ne_{w_char}.")
            if manuscript_text is not None:
                if ref["verbatim_quote"] not in manuscript_text:
                    errors.append(f"[CONTRACT] {cid}: refutation verbatim_quote not found in manuscript.")
            else:
                diagnostics.append(f"{cid}: refutation verbatim_quote not checked (no --manuscript provided).")

            if replay:
                out = invoke_pinned_binary(
                    engine_bin, engine_sha256, ref["reproducer"], f"{cid}:refutation",
                    timeout_sec, expected_ff_lib, errors, replay_unverified,
                )
                if out is not None:
                    check_replay_semantics(
                        out, f"{cid}:refutation",
                        {
                            "claim_id": cid,
                            "result": "refuted",
                            "witness": ref["witness"],
                            "graph_predicates": sorted(hyp_preds),
                        },
                        errors, diagnostics,
                    )

            iv = ref.get("independent_verification")
            if c["attack"] == "candidate_refutation":
                candidate_refutations.append(
                    f"{cid}: candidate refutation preserved ({ref['witness']['graph6']} over {ref['witness']['field']})."
                )
            else:
                # attack == "refuted" requires independent_verification
                if iv["verifier_name"] != env["verifier"]["name"]:
                    errors.append(
                        f"[CONTRACT] {cid}: refutation verifier_name '{iv['verifier_name']}' "
                        f"!= environment.verifier.name '{env['verifier']['name']}'."
                    )
                verifier_passed = iv["passed"]
                if replay:
                    v_out = invoke_pinned_binary(
                        verifier_bin, verifier_sha256, iv["reproducer"], f"{cid}:refutation:verifier",
                        timeout_sec, None, errors, replay_unverified,
                    )
                    if v_out is not None:
                        verifier_passed = bool(v_out.get("verified"))
                        if verifier_passed != iv["passed"]:
                            errors.append(
                                f"[REPLAY] {cid}: refutation independent_verification.passed mismatch "
                                f"(cert={iv['passed']}, replay={verifier_passed})."
                            )
                if not verifier_passed:
                    # Engine and verifier disagree -> tool-bug diagnostic, NOT a P0
                    tool_bug_diagnostics.append(
                        f"{cid}: engine refuted witness {ref['witness']['graph6']} over {ref['witness']['field']}, "
                        f"but independent verifier '{iv['verifier_name']}' disagreed (tool-bug diagnostic, not P0)."
                    )
                else:
                    p0s.append(f"{cid}: independently verified P0 ({ref['witness']['graph6']} over {ref['witness']['field']}).")

        # 6. Main bounds checks & survived_in_bound attack replay
        main_preds: set[str] | None = None
        if main_bounds is not None:
            if main_bounds["min_vertices"] > main_bounds["max_vertices"]:
                errors.append(
                    f"[CONTRACT] {cid}: main bounds min_vertices ({main_bounds['min_vertices']}) "
                    f"> max_vertices ({main_bounds['max_vertices']})."
                )
            for vb_key, min_req in hyp_vertex_bounds.items():
                if main_bounds["min_vertices"] < min_req:
                    errors.append(
                        f"[CONTRACT] {cid}: main bounds min_vertices={main_bounds['min_vertices']} "
                        f"violates vertex_bound {vb_key} (>= {min_req})."
                    )
            main_preds = set(main_bounds["graph_predicates"])
            for f in main_bounds["fields"]:
                p = field_characteristic(f)
                if p is None:
                    errors.append(f"[CONTRACT] {cid}: invalid prime-power field '{f}' in main bounds.")
                elif p in hyp_forb_chars:
                    errors.append(f"[CONTRACT] {cid}: main bounds include {f} (char {p}), violating char_ne_{p}.")
            missing_preds = hyp_preds - main_preds
            if missing_preds:
                errors.append(f"[CONTRACT] {cid}: main graph_predicates missing {sorted(missing_preds)}.")
            actually_narrower = main_preds > hyp_preds
            if main_bounds["filter_narrower_than_hypotheses"] != actually_narrower:
                errors.append(
                    f"[CONTRACT] {cid}: filter_narrower_than_hypotheses disagrees with actual predicate set."
                )
            if c["attack"] == "survived_in_bound":
                if actually_narrower:
                    diagnostics.append(f"{cid}: main bounds narrower than hypotheses; survived_in_bound is subclass-only.")
                if replay:
                    out = invoke_pinned_binary(
                        engine_bin, engine_sha256, c["attack_reproducer"], f"{cid}:attack",
                        timeout_sec, expected_ff_lib, errors, replay_unverified,
                    )
                    if out is not None:
                        check_replay_semantics(
                            out, f"{cid}:attack",
                            {
                                "claim_id": cid,
                                "result": "survived_in_bound",
                                "graph_predicates": sorted(main_preds),
                                "coverage": main_bounds["coverage"],
                                "vertex_mode": main_bounds["vertex_mode"],
                                "min_vertices": main_bounds["min_vertices"],
                                "max_vertices": main_bounds["max_vertices"],
                            },
                            errors, diagnostics,
                        )

        # 7. Non-vacuity check
        nv = c.get("non_vacuity")
        if nv is not None:
            nv_field = nv["positive_witness"]["field"]
            nv_p = field_characteristic(nv_field)
            if nv_p is None:
                errors.append(f"[CONTRACT] {cid}: invalid non_vacuity field '{nv_field}'.")
            elif nv_p in hyp_forb_chars:
                errors.append(f"[CONTRACT] {cid}: non_vacuity witness {nv_field} violates char_ne_{nv_p}.")
            if not (nv["passed"] and nv["satisfies_all_lean_binders"]):
                msg = f"{cid}: non-vacuity check failed or missed Lean binders."
                (headline_p1s if is_hl_rel else ordinary_p1s).append(msg)

        # 8. Probe completeness, exact relaxation, tri-state lean_fidelity
        probe_keys = [p["dropped"] for p in probes]
        if len(probe_keys) != len(set(probe_keys)):
            errors.append(f"[CONTRACT] {cid}: duplicate dropped hypothesis in deletion_probes.")
        if set(probe_keys) != hyp_keys:
            errors.append(
                f"[CONTRACT] {cid}: deletion_probes mismatch hypothesis_map "
                f"(missing={sorted(hyp_keys - set(probe_keys))}, extra={sorted(set(probe_keys) - hyp_keys)})."
            )

        for p in probes:
            dropped = p["dropped"]
            h_entry = hyp_map.get(dropped)
            if h_entry is None:
                continue
            if p["lean_binder"] != h_entry["lean_binder"]:
                errors.append(
                    f"[CONTRACT] {cid}: probe '{dropped}' lean_binder '{p['lean_binder']}' != '{h_entry['lean_binder']}'."
                )

            p_bounds = p["bounds"]
            if p_bounds["min_vertices"] > p_bounds["max_vertices"]:
                errors.append(f"[CONTRACT] {cid}: probe '{dropped}' has min_vertices > max_vertices.")
            p_preds = set(p_bounds["graph_predicates"])
            p_chars: set[int] = set()
            for f in p_bounds["fields"]:
                ch = field_characteristic(f)
                if ch is None:
                    errors.append(f"[CONTRACT] {cid}: probe '{dropped}' has invalid field '{f}'.")
                else:
                    p_chars.add(ch)

            rem_forb = {h["value"] for k, h in hyp_map.items() if k != dropped and h["kind"] == "char_ne"}
            if p_chars & rem_forb:
                errors.append(f"[CONTRACT] {cid}: probe '{dropped}' searches forbidden chars {sorted(p_chars & rem_forb)}.")

            if p["necessity"] == "not_applicable":
                auditor_judgment_calls.append(
                    f"{cid}: probe '{dropped}' marked not_applicable (justification: {p['justification']})."
                )
                if c["kind"] == "headline":
                    headline_caps.append(f"{cid}: not_applicable probe '{dropped}'.")
            elif main_preds is not None:
                h_kind = h_entry["kind"]
                if h_kind == "graph_predicate":
                    expected_preds = main_preds - {h_entry["value"]}
                    if p_preds != expected_preds:
                        errors.append(
                            f"[CONTRACT] {cid}: probe '{dropped}' graph_predicates {sorted(p_preds)} "
                            f"!= exact relaxation {sorted(expected_preds)}."
                        )
                elif h_kind == "char_ne":
                    if h_entry["value"] not in p_chars:
                        errors.append(f"[CONTRACT] {cid}: probe '{dropped}' never searches char {h_entry['value']}.")
                    if p_preds != main_preds:
                        errors.append(f"[CONTRACT] {cid}: char_ne probe '{dropped}' altered graph_predicates.")
                elif h_kind == "vertex_bound":
                    if p_bounds["min_vertices"] >= h_entry["value"]:
                        errors.append(
                            f"[CONTRACT] {cid}: vertex_bound probe '{dropped}' did not lower min_vertices "
                            f"below {h_entry['value']} (got {p_bounds['min_vertices']})."
                        )
                    if p_preds != main_preds:
                        errors.append(f"[CONTRACT] {cid}: vertex_bound probe '{dropped}' altered graph_predicates.")

            if replay and p["reproducer"] is not None:
                out = invoke_pinned_binary(
                    engine_bin, engine_sha256, p["reproducer"], f"{cid}:probe:{dropped}",
                    timeout_sec, expected_ff_lib, errors, replay_unverified,
                )
                if out is not None:
                    check_replay_semantics(
                        out, f"{cid}:probe:{dropped}",
                        {
                            "claim_id": cid,
                            "result": p["necessity"],
                            "witness": p["witness"],
                            "graph_predicates": sorted(p_preds),
                            "coverage": p_bounds["coverage"],
                            "vertex_mode": p_bounds["vertex_mode"],
                            "min_vertices": p_bounds["min_vertices"],
                            "max_vertices": p_bounds["max_vertices"],
                        },
                        errors, diagnostics,
                    )

            if p["necessity"] == "confirmed":
                w_field = p["witness"]["field"]
                w_char = field_characteristic(w_field)
                if w_char is None:
                    errors.append(f"[CONTRACT] {cid}: probe '{dropped}' invalid witness field '{w_field}'.")
                elif w_char not in p_chars:
                    errors.append(f"[CONTRACT] {cid}: probe '{dropped}' witness field {w_field} outside probe bounds.")

                lf = p["lean_fidelity"]
                if lf == "holds":
                    # Positive receipt required + independent verification of the counterexample witness
                    iv = p["independent_verification"]
                    if iv["verifier_name"] != env["verifier"]["name"]:
                        errors.append(f"[CONTRACT] {cid}: probe '{dropped}' verifier_name mismatch.")
                    v_passed = iv["passed"]
                    if replay:
                        v_out = invoke_pinned_binary(
                            verifier_bin, verifier_sha256, iv["reproducer"], f"{cid}:probe:{dropped}:verifier",
                            timeout_sec, None, errors, replay_unverified,
                        )
                        if v_out is not None:
                            v_passed = bool(v_out.get("verified"))
                            if v_passed != iv["passed"]:
                                errors.append(f"[REPLAY] {cid}: probe '{dropped}' verifier passed mismatch.")
                    if not v_passed:
                        tool_bug_diagnostics.append(
                            f"{cid}: probe '{dropped}' engine/verifier disagreed on P1 witness (tool-bug diagnostic)."
                        )
                    else:
                        msg = f"{cid}: probe '{dropped}' confirmed counterexample, and Lean statement HOLDS (decide receipt)."
                        (headline_p1s if is_hl_rel else ordinary_p1s).append(msg)
                elif lf == "inconclusive":
                    diagnostics.append(f"{cid}: probe '{dropped}' Lean fidelity check was inconclusive (not a P1).")
                    if is_hl_rel:
                        headline_caps.append(f"{cid}: inconclusive Lean fidelity on probe '{dropped}'.")
                elif lf is None:
                    if c["establishment"] == "lean_certified":
                        errors.append(f"[CONTRACT] {cid}: lean_certified claim has probe '{dropped}' with lean_fidelity=null.")
                    else:
                        diagnostics.append(f"{cid}: probe '{dropped}' confirmed computationally; Lean check pending.")
            elif p["necessity"] == "survived_in_bound":
                diagnostics.append(f"{cid}: dropping '{dropped}' survived in probe bounds.")

        # 9. Formal gate & transitive establishment check
        bridge_id = c.get("bridge_row")
        if bridge_id is not None:
            bridge = claims_by_id.get(bridge_id)
            if bridge is None:
                errors.append(f"[CONTRACT] {cid}: unknown bridge_row '{bridge_id}'.")
            elif bridge["kind"] != "bridge_lemma":
                errors.append(f"[CONTRACT] {cid}: bridge_row '{bridge_id}' is not kind=bridge_lemma.")
            elif effective_est.get(bridge_id) != "lean_certified" and any(p["lean_fidelity"] == "refuted" for p in probes):
                diagnostics.append(f"{cid}: fidelity receipts CONDITIONAL (bridge '{bridge_id}' not lean_certified).")

        if c["establishment"] == "lean_certified":
            if effective_est.get(cid) != "lean_certified":
                errors.append(
                    f"[CONTRACT] {cid}: marked lean_certified, but transitive effective_establishment "
                    f"is '{effective_est.get(cid)}'."
                )
            fg = c.get("formal_gate")
            if fg is None:
                errors.append(f"[CONTRACT] {cid}: establishment=lean_certified requires formal_gate.")
            else:
                if not REQUIRED_KERNELS.issubset(set(fg["kernels_passed"])):
                    errors.append(
                        f"[CONTRACT] {cid}: formal_gate missing kernels {sorted(REQUIRED_KERNELS - set(fg['kernels_passed']))}."
                    )
                extra_axioms = set(fg["axioms"]) - ALLOWED_AXIOMS
                if extra_axioms:
                    errors.append(f"[CONTRACT] {cid}: forbidden axioms {sorted(extra_axioms)}.")
                scan = fg["forbidden_attrs_scan"]
                if not REQUIRED_ATTR_CHECKS.issubset(set(scan["checked"])):
                    errors.append(f"[CONTRACT] {cid}: incomplete forbidden_attrs_scan.")
                if scan["found"]:
                    errors.append(f"[CONTRACT] {cid}: forbidden attributes found: {scan['found']}.")

    if errors:
        return {"valid": False, "exit_code": EXIT_INVALID, "verdict": "INVALID CERTIFICATE", "errors": errors}

    # 10. Mechanical verdict rollup using extracted_count denominator
    established = sum(1 for cid in claims_by_id if effective_est[cid] in ESTABLISHED_STATES)
    denom = max(len(cert["claims"]), extracted_count) if extracted_count is not None else len(cert["claims"])
    coverage_ratio = round(established / denom, 4)

    headlines = [c["claim_id"] for c in cert["claims"] if c["kind"] == "headline"]
    unestablished_headlines = [cid for cid in headlines if effective_est[cid] not in ESTABLISHED_STATES]

    if p0s or headline_p1s:
        verdict, exit_code = "FAILED (P0 / HEADLINE-ESCALATED P1 FOUND)", EXIT_FAIL
    elif (
        unestablished_headlines
        or coverage_ratio < COVERAGE_GATE
        or candidate_refutations
        or tool_bug_diagnostics
        or verification_findings
        or replay_unverified
        or headline_caps
    ):
        verdict, exit_code = "INCOMPLETE AUDIT (NO P0 FOUND)", EXIT_INCOMPLETE
    elif ordinary_p1s:
        verdict, exit_code = "MINOR REVISION (ORDINARY P1 FOUND)", EXIT_MINOR
    else:
        verdict, exit_code = "NO P0/P1 FOUND (COVERAGE >= 80%, HEADLINES ESTABLISHED)", EXIT_PASS

    return {
        "valid": True,
        "exit_code": exit_code,
        "verdict": verdict,
        "ledger_coverage_ratio": coverage_ratio,
        "ledger_denominator": denom,
        "effective_establishments": effective_est,
        "p0": p0s,
        "candidate_refutations": candidate_refutations,
        "headline_p1": headline_p1s,
        "ordinary_p1": ordinary_p1s,
        "tool_bug_diagnostics": tool_bug_diagnostics,
        "verification_findings": verification_findings,
        "auditor_judgment_calls": auditor_judgment_calls,
        "replay_unverified": replay_unverified,
        "diagnostics": diagnostics,
        "unestablished_headlines": unestablished_headlines,
    }


def main() -> int:
    parser = StrictArgumentParser(description="Validate a Meshugah v0.1.5 audit certificate.")
    parser.add_argument("schema", type=Path)
    parser.add_argument("certificate", type=Path)
    parser.add_argument("--replay", action="store_true")
    parser.add_argument("--engine-bin", type=Path, default=None)
    parser.add_argument("--engine-sha256", type=str, default=None)
    parser.add_argument("--verifier-bin", type=Path, default=None)
    parser.add_argument("--verifier-sha256", type=str, default=None)
    parser.add_argument("--timeout", type=int, default=30)
    parser.add_argument("--manuscript", type=Path, default=None)
    args = parser.parse_args()

    if args.replay and (not args.engine_sha256 or not args.verifier_sha256):
        parser.error("--replay requires both --engine-sha256 and --verifier-sha256.")

    try:
        schema_raw = args.schema.read_text(encoding="utf-8")
        cert_raw = args.certificate.read_text(encoding="utf-8")
        ms_text = args.manuscript.read_text(encoding="utf-8") if args.manuscript else None
    except OSError as exc:
        print(f"error: failed to read input file: {exc}", file=sys.stderr)
        return EXIT_USAGE

    try:
        schema = json.loads(schema_raw)
        cert = yaml.safe_load(cert_raw) if yaml is not None else json.loads(cert_raw)
    except Exception as exc:
        print(f"error: malformed JSON/YAML: {exc}", file=sys.stderr)
        return EXIT_INVALID

    if not isinstance(cert, dict):
        print("error: certificate root must be a YAML mapping.", file=sys.stderr)
        return EXIT_INVALID

    result = validate_and_rollup(
        cert,
        schema,
        replay=args.replay,
        engine_bin=args.engine_bin,
        engine_sha256=args.engine_sha256,
        verifier_bin=args.verifier_bin,
        verifier_sha256=args.verifier_sha256,
        timeout_sec=args.timeout,
        manuscript_path=args.manuscript,
        manuscript_text=ms_text,
    )
    print(yaml.safe_dump(result, sort_keys=False) if yaml is not None else json.dumps(result, indent=2))
    return result["exit_code"]


if __name__ == "__main__":
    raise SystemExit(main())
