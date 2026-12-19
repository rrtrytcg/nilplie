#!/usr/bin/env python3
"""Article IV.3 mutation test suite for validate_certificate.py (v0.1.5)."""

from __future__ import annotations

import copy
import hashlib
import json
import re
import subprocess
import sys
import tempfile
from pathlib import Path

from validate_certificate import (
    EXIT_FAIL,
    EXIT_INCOMPLETE,
    EXIT_INVALID,
    EXIT_MINOR,
    EXIT_PASS,
    EXIT_USAGE,
    canonical_json_bytes,
    file_sha256,
    validate_and_rollup,
)

# Primary computing engine (uses NetworkX via predicates.py; payloads are inputs only)
ENGINE_CODE = r"""#!/usr/bin/env python3
import argparse, json, re, sys
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parent.parent))
from predicates import iter_atlas_graphs, eval_all_predicates_bitmask

FF_LIB = {"name": "galois", "version": "0.4.13"}

def main() -> None:
    p = argparse.ArgumentParser()
    p.add_argument("cmd")
    p.add_argument("--target", required=True)
    p.add_argument("--payload", required=True)
    p.add_argument("--manuscript", default=None)
    args = p.parse_args()
    inp = json.loads(args.payload)
    ff_lib = inp.get("override_ff_lib", FF_LIB)

    if args.target == "extract":
        text = Path(args.manuscript).read_text(encoding="utf-8")
        envs = re.findall(r"\\begin\{(theorem|lemma|proposition|corollary)\}", text)
        out = {"extracted_count": len(envs)}
    elif args.target == "mutant":
        outcomes = {"M1": "killed", "M2": "equivalent", "M3": "killed"}
        out = {"mutant_id": inp["mutant_id"], "result": outcomes[inp["mutant_id"]], "finite_field_lib": ff_lib}
    elif args.target == "attack":
        graphs = list(iter_atlas_graphs(inp["graph_predicates"], inp["vertex_mode"], inp["min_vertices"], inp["max_vertices"]))
        out = {
            "claim_id": inp["claim_id"],
            "result": "survived_in_bound",
            "enumerated_count": len(graphs),
            "finite_field_lib": ff_lib,
        }
    elif args.target == "refutation":
        g6 = inp["candidate_graph6"]
        out = {
            "claim_id": inp["claim_id"],
            "result": "refuted",
            "witness": {"field": inp["field"], "graph6": g6, "witness_type": inp["witness_type"]},
            "witness_predicates_satisfied": eval_all_predicates_bitmask(g6),
            "finite_field_lib": ff_lib,
        }
    elif args.target == "probe":
        cid, dropped = inp["claim_id"], inp["dropped"]
        graphs = list(iter_atlas_graphs(inp["graph_predicates"], inp["vertex_mode"], inp["min_vertices"], inp["max_vertices"]))
        cnt = len(graphs)
        if (cid, dropped) == ("DM3-Orphan-Lem", "connected"):
            g6 = "B?"
            out = {
                "claim_id": cid, "result": "confirmed",
                "witness": {"field": "F3", "graph6": g6, "witness_type": "center_dim"},
                "witness_predicates_satisfied": eval_all_predicates_bitmask(g6),
                "enumerated_count": cnt, "finite_field_lib": ff_lib,
            }
        elif (cid, dropped) == ("DM3-Thm-4.2", "char_ne_2"):
            g6 = inp.get("force_graph6", "Ch")
            out = {
                "claim_id": cid, "result": "confirmed",
                "witness": {"field": "F2", "graph6": g6, "witness_type": "derivation_matrix"},
                "witness_predicates_satisfied": eval_all_predicates_bitmask(g6),
                "enumerated_count": cnt, "finite_field_lib": ff_lib,
            }
        elif (cid, dropped) == ("DM3-Thm-4.2", "no_twins"):
            g6 = "BW"
            out = {
                "claim_id": cid, "result": "confirmed",
                "witness": {"field": "F3", "graph6": g6, "witness_type": "derivation_matrix"},
                "witness_predicates_satisfied": eval_all_predicates_bitmask(g6),
                "enumerated_count": cnt, "finite_field_lib": ff_lib,
            }
        elif (cid, dropped) == ("DM3-Thm-4.2", "n_ge_3"):
            g6 = "@"  # K_1 (n=1 < 3)
            out = {
                "claim_id": cid, "result": "confirmed",
                "witness": {"field": "F3", "graph6": g6, "witness_type": "trivial_algebra"},
                "witness_predicates_satisfied": eval_all_predicates_bitmask(g6),
                "enumerated_count": cnt, "finite_field_lib": ff_lib,
            }
        else:
            out = {"claim_id": cid, "result": "survived_in_bound", "enumerated_count": cnt, "finite_field_lib": ff_lib}
    else:
        sys.exit(2)

    sys.stdout.write(json.dumps(out, sort_keys=True, separators=(",", ":"), ensure_ascii=True))

if __name__ == "__main__":
    main()
"""

# Separate independent verifier binary (different implementation, different library, different sha256)
VERIFIER_CODE = r"""#!/usr/bin/env python3
import argparse, json, sys
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parent.parent))
from predicates import eval_all_predicates_bitmask

def main() -> None:
    p = argparse.ArgumentParser()
    p.add_argument("cmd")
    p.add_argument("--target", required=True)
    p.add_argument("--payload", required=True)
    args = p.parse_args()
    inp = json.loads(args.payload)
    # Independently check witness predicates via pure-Python bitmask evaluator
    preds = set(eval_all_predicates_bitmask(inp["graph6"]))
    req = set(inp.get("required_predicates", []))
    verified = (not inp.get("force_disagree", False)) and req.issubset(preds)
    out = {"verifier": "pure_py_bitmask_verifier", "graph6": inp["graph6"], "verified": verified}
    sys.stdout.write(json.dumps(out, sort_keys=True, separators=(",", ":"), ensure_ascii=True))

if __name__ == "__main__":
    main()
"""

MANUSCRIPT_TEX = r"""
\begin{lemma} Bridge lemma for ZMod p. \end{lemma}
\begin{lemma} Auxiliary lemma. \end{lemma}
\begin{lemma} Orphan lemma on connected graphs. \end{lemma}
\begin{theorem} Theorem 4.2. Every connected twin-free graph Lie algebra on n >= 3 vertices over char != 2 is rigid. \end{theorem}
"""


def run_bin_hash(bin_path: Path, target: str, payload: dict, extra_args: list[str] | None = None) -> dict:
    payload_str = canonical_json_bytes(payload).decode("utf-8")
    cmd = [sys.executable, str(bin_path), "replay", "--target", target, "--payload", payload_str]
    if extra_args:
        cmd.extend(extra_args)
    proc = subprocess.run(cmd, capture_output=True, check=True)
    return {"target": target, "payload": payload, "output_sha256": hashlib.sha256(proc.stdout).hexdigest()}


def mk_bounds(fields, preds, min_v=3, max_v=7, mode="cumulative", coverage="exhaustive", seed=None, sample_count=None, dist=None, narrower=False):
    return {
        "coverage": coverage,
        "seed": seed,
        "sample_count": sample_count,
        "distribution": dist,
        "fields": fields,
        "vertex_mode": mode,
        "min_vertices": min_v,
        "max_vertices": max_v,
        "graph_predicates": preds,
        "filter_narrower_than_hypotheses": narrower,
    }


def build_control_cert(engine_path: Path, verifier_path: Path, ms_path: Path) -> dict:
    fg_clean = {
        "kernels_passed": ["lean4checker", "nanoda"],
        "axioms": ["propext", "Classical.choice", "Quot.sound"],
        "forbidden_attrs_scan": {
            "scope": ["DaniMainkar", "DaniMainkar.Bridge"],
            "checked": ["implemented_by", "extern", "unsafe", "partial"],
            "found": [],
        },
    }
    return {
        "schema_version": "necropotence.meshugah/v0.1.5",
        "environment": {
            "manuscript": {"id": "DM3-draft", "sha256_or_rev": "abc1234"},
            "os": "Linux-6.8",
            "python_version": "3.12.4",
            "finite_field_lib": {"name": "galois", "version": "0.4.13"},
            "engine": {"name": "necropotence", "version": "0.1.5", "rev": "3333333"},
            "verifier": {"name": "pure_py_bitmask_verifier", "library": "stdlib_bitmask", "version": "0.1.5", "rev": "4444444"},
            "lean_toolchain": "leanprover/lean4:v4.29.0",
            "mathlib_rev": "deadbee",
            "checkers": {
                "lean4checker": {"rev": "1111111", "role": "kernel re-check on exported env"},
                "nanoda": {"rev": "2222222", "role": "independent Rust kernel"},
            },
        },
        "ledger_extraction": {
            "method": "regex_tex_theorem_envs",
            "extracted_count": 4,
            "reproducer": run_bin_hash(engine_path, "extract", {"method": "regex_tex_theorem_envs"}, ["--manuscript", str(ms_path)]),
        },
        "mutation_testing": {
            "mutants": [
                {
                    "mutant_id": "M1",
                    "target_kind": "claim",
                    "target_ref": "DM3-Thm-4.2",
                    "description": "drop char_ne_2",
                    "outcome": "killed",
                    "justification": None,
                    "reproducer": run_bin_hash(engine_path, "mutant", {"mutant_id": "M1"}),
                },
                {
                    "mutant_id": "M2",
                    "target_kind": "script",
                    "target_ref": "validate_certificate.py",
                    "description": "reorder symmetric bracket term",
                    "outcome": "equivalent",
                    "justification": "Antisymmetry in char != 2 preserves kernel.",
                    "reproducer": run_bin_hash(engine_path, "mutant", {"mutant_id": "M2"}),
                },
                {
                    "mutant_id": "M3",
                    "target_kind": "engine",
                    "target_ref": "necropotence/structure_constants.py",
                    "description": "corrupt sign of one edge bracket",
                    "outcome": "killed",
                    "justification": None,
                    "reproducer": run_bin_hash(engine_path, "mutant", {"mutant_id": "M3"}),
                },
            ]
        },
        "claims": [
            {
                "claim_id": "DM-Bridge-GraphLie-ZMod",
                "kind": "bridge_lemma",
                "attack": "out_of_scope",
                "establishment": "lean_certified",
                "citation_verified": None,
                "depends_on": [],
                "bounds": None,
                "attack_reproducer": None,
                "refutation": None,
                "non_vacuity": None,
                "hypothesis_map_complete": True,
                "hypothesis_map_rationale": "Bridge lemma has no extra graph hypotheses.",
                "hypothesis_map": {},
                "bridge_row": None,
                "deletion_probes": [],
                "formal_gate": copy.deepcopy(fg_clean),
            },
            {
                "claim_id": "DM3-Lem-Aux",
                "kind": "lemma",
                "attack": "out_of_scope",
                "establishment": "lean_certified",
                "citation_verified": None,
                "depends_on": [],
                "bounds": None,
                "attack_reproducer": None,
                "refutation": None,
                "non_vacuity": None,
                "hypothesis_map_complete": True,
                "hypothesis_map_rationale": "Unconditional identity over all rings.",
                "hypothesis_map": {},
                "bridge_row": None,
                "deletion_probes": [],
                "formal_gate": copy.deepcopy(fg_clean),
            },
            {
                "claim_id": "DM3-Orphan-Lem",
                "kind": "lemma",
                "attack": "survived_in_bound",
                "establishment": "prose_audited",
                "citation_verified": None,
                "depends_on": [],
                "bounds": mk_bounds(["F3"], ["connected"], min_v=1, max_v=5, mode="exact"),
                "attack_reproducer": run_bin_hash(
                    engine_path, "attack",
                    {"claim_id": "DM3-Orphan-Lem", "fields": ["F3"], "vertex_mode": "exact", "min_vertices": 1, "max_vertices": 5, "graph_predicates": ["connected"]},
                ),
                "refutation": None,
                "non_vacuity": {
                    "passed": True,
                    "satisfies_all_lean_binders": True,
                    "positive_witness": {"field": "F3", "graph6": "BW"},
                },
                "hypothesis_map_complete": True,
                "hypothesis_map_rationale": "Only hypothesis is connectedness.",
                "hypothesis_map": {
                    "connected": {"kind": "graph_predicate", "value": "connected", "lean_binder": "h_conn"},
                },
                "bridge_row": "DM-Bridge-GraphLie-ZMod",
                "deletion_probes": [
                    {
                        "dropped": "connected",
                        "lean_binder": "h_conn",
                        "bounds": mk_bounds(["F3"], [], min_v=1, max_v=5, mode="exact"),
                        "necessity": "confirmed",
                        "justification": None,
                        "witness": {"field": "F3", "graph6": "B?", "witness_type": "center_dim"},
                        "lean_fidelity": "refuted",
                        "tactic": "native_decide",
                        "holds_proof_reproducer": None,
                        "reproducer": run_bin_hash(
                            engine_path, "probe",
                            {"claim_id": "DM3-Orphan-Lem", "dropped": "connected", "fields": ["F3"], "vertex_mode": "exact", "min_vertices": 1, "max_vertices": 5, "graph_predicates": []},
                        ),
                        "independent_verification": None,
                    }
                ],
                "formal_gate": None,
            },
            {
                "claim_id": "DM3-Thm-4.2",
                "kind": "headline",
                "attack": "survived_in_bound",
                "establishment": "lean_certified",
                "citation_verified": None,
                "depends_on": ["DM-Bridge-GraphLie-ZMod", "DM3-Lem-Aux"],
                "bounds": mk_bounds(["F3", "F5"], ["connected", "no_twins"], min_v=3, max_v=7, mode="cumulative"),
                "attack_reproducer": run_bin_hash(
                    engine_path, "attack",
                    {"claim_id": "DM3-Thm-4.2", "fields": ["F3", "F5"], "vertex_mode": "cumulative", "min_vertices": 3, "max_vertices": 7, "graph_predicates": ["connected", "no_twins"]},
                ),
                "refutation": None,
                "non_vacuity": {
                    "passed": True,
                    "satisfies_all_lean_binders": True,
                    "positive_witness": {"field": "F3", "graph6": "Ch"},
                },
                "hypothesis_map_complete": True,
                "hypothesis_map_rationale": "All four paper hypotheses (char != 2, connected, no_twins, n >= 3) mapped 1-to-1.",
                "hypothesis_map": {
                    "char_ne_2": {"kind": "char_ne", "value": 2, "lean_binder": "h_char"},
                    "connected": {"kind": "graph_predicate", "value": "connected", "lean_binder": "h_conn"},
                    "no_twins": {"kind": "graph_predicate", "value": "no_twins", "lean_binder": "h_no_twins"},
                    "n_ge_3": {"kind": "vertex_bound", "value": 3, "lean_binder": "h_n_ge_3"},
                },
                "bridge_row": "DM-Bridge-GraphLie-ZMod",
                "deletion_probes": [
                    {
                        "dropped": "char_ne_2",
                        "lean_binder": "h_char",
                        "bounds": mk_bounds(["F2"], ["connected", "no_twins"], min_v=3, max_v=7, mode="cumulative"),
                        "necessity": "confirmed",
                        "justification": None,
                        "witness": {"field": "F2", "graph6": "Ch", "witness_type": "derivation_matrix"},
                        "lean_fidelity": "refuted",
                        "tactic": "native_decide",
                        "holds_proof_reproducer": None,
                        "reproducer": run_bin_hash(
                            engine_path, "probe",
                            {"claim_id": "DM3-Thm-4.2", "dropped": "char_ne_2", "fields": ["F2"], "vertex_mode": "cumulative", "min_vertices": 3, "max_vertices": 7, "graph_predicates": ["connected", "no_twins"]},
                        ),
                        "independent_verification": None,
                    },
                    {
                        "dropped": "connected",
                        "lean_binder": "h_conn",
                        "bounds": mk_bounds(["F3", "F5"], ["no_twins"], min_v=3, max_v=7, mode="cumulative"),
                        "necessity": "survived_in_bound",
                        "justification": None,
                        "witness": None,
                        "lean_fidelity": None,
                        "tactic": None,
                        "holds_proof_reproducer": None,
                        "reproducer": run_bin_hash(
                            engine_path, "probe",
                            {"claim_id": "DM3-Thm-4.2", "dropped": "connected", "fields": ["F3", "F5"], "vertex_mode": "cumulative", "min_vertices": 3, "max_vertices": 7, "graph_predicates": ["no_twins"]},
                        ),
                        "independent_verification": None,
                    },
                    {
                        "dropped": "no_twins",
                        "lean_binder": "h_no_twins",
                        "bounds": mk_bounds(["F3", "F5"], ["connected"], min_v=3, max_v=7, mode="cumulative"),
                        "necessity": "confirmed",
                        "justification": None,
                        "witness": {"field": "F3", "graph6": "BW", "witness_type": "derivation_matrix"},
                        "lean_fidelity": "refuted",
                        "tactic": "native_decide",
                        "holds_proof_reproducer": None,
                        "reproducer": run_bin_hash(
                            engine_path, "probe",
                            {"claim_id": "DM3-Thm-4.2", "dropped": "no_twins", "fields": ["F3", "F5"], "vertex_mode": "cumulative", "min_vertices": 3, "max_vertices": 7, "graph_predicates": ["connected"]},
                        ),
                        "independent_verification": None,
                    },
                    {
                        "dropped": "n_ge_3",
                        "lean_binder": "h_n_ge_3",
                        "bounds": mk_bounds(["F3", "F5"], ["connected", "no_twins"], min_v=1, max_v=7, mode="cumulative"),
                        "necessity": "confirmed",
                        "justification": None,
                        "witness": {"field": "F3", "graph6": "@", "witness_type": "trivial_algebra"},
                        "lean_fidelity": "refuted",
                        "tactic": "native_decide",
                        "holds_proof_reproducer": None,
                        "reproducer": run_bin_hash(
                            engine_path, "probe",
                            {"claim_id": "DM3-Thm-4.2", "dropped": "n_ge_3", "fields": ["F3", "F5"], "vertex_mode": "cumulative", "min_vertices": 1, "max_vertices": 7, "graph_predicates": ["connected", "no_twins"]},
                        ),
                        "independent_verification": None,
                    },
                ],
                "formal_gate": copy.deepcopy(fg_clean),
            },
        ],
    }


def run_mutants(schema_path: Path) -> None:
    schema = json.loads(schema_path.read_text(encoding="utf-8"))

    with tempfile.TemporaryDirectory(dir=Path.cwd()) as tmp:
        tmp_path = Path(tmp)
        engine_path = tmp_path / "necropotence_engine_stub.py"
        verifier_path = tmp_path / "independent_verifier_stub.py"
        ms_path = tmp_path / "manuscript.tex"

        engine_path.write_text(ENGINE_CODE, encoding="utf-8")
        verifier_path.write_text(VERIFIER_CODE, encoding="utf-8")
        ms_path.write_text(MANUSCRIPT_TEX, encoding="utf-8")

        engine_hash = file_sha256(engine_path)
        verifier_hash = file_sha256(verifier_path)

        base = build_control_cert(engine_path, verifier_path, ms_path)

        # Control passes static validation AND full dual-binary computing --replay
        ctrl = validate_and_rollup(
            base, schema,
            replay=True,
            engine_bin=engine_path, engine_sha256=engine_hash,
            verifier_bin=verifier_path, verifier_sha256=verifier_hash,
            manuscript_path=ms_path, manuscript_text=MANUSCRIPT_TEX,
        )
        assert ctrl["exit_code"] == EXIT_PASS, f"Control failed: {ctrl}"
        print(f"CONTROL PASSED                    -> exit={ctrl['exit_code']} ({ctrl['verdict']})")

        def set_refutation(c, attack_kind="refuted", field="F3", quote="Theorem 4.2. Every connected twin-free", iv_passed=True, force_disagree=False, include_iv=True):
            c["claims"][3]["attack"] = attack_kind
            c["claims"][3]["establishment"] = "prose_audited"
            c["claims"][3]["formal_gate"] = None
            iv = None
            if include_iv:
                iv = {
                    "verifier_name": "pure_py_bitmask_verifier",
                    "passed": iv_passed,
                    "reproducer": run_bin_hash(
                        verifier_path, "verify",
                        {"graph6": "Ch", "required_predicates": ["connected", "no_twins"], "force_disagree": force_disagree},
                    ),
                }
            c["claims"][3]["refutation"] = {
                "verbatim_quote": quote,
                "witness": {"field": field, "graph6": "Ch", "witness_type": "derivation_matrix"},
                "reproducer": run_bin_hash(
                    engine_path, "refutation",
                    {"claim_id": "DM3-Thm-4.2", "field": field, "candidate_graph6": "Ch", "witness_type": "derivation_matrix"},
                ),
                "independent_verification": iv,
            }

        def set_probe_holds(c, claim_idx, probe_idx, tactic="decide", include_receipt=True, iv_passed=True):
            p = c["claims"][claim_idx]["deletion_probes"][probe_idx]
            p["lean_fidelity"] = "holds"
            p["tactic"] = tactic
            p["holds_proof_reproducer"] = (
                {"target": "lean_holds", "payload": {"decl": "thm_instance"}, "output_sha256": "a" * 64}
                if include_receipt else None
            )
            g6 = p["witness"]["graph6"]
            p["independent_verification"] = {
                "verifier_name": "pure_py_bitmask_verifier",
                "passed": iv_passed,
                "reproducer": run_bin_hash(
                    verifier_path, "verify",
                    {"graph6": g6, "required_predicates": p["bounds"]["graph_predicates"], "force_disagree": not iv_passed},
                ),
            }

        def lie_bw_has_no_twins(c):
            c["claims"][3]["deletion_probes"][0]["witness"]["graph6"] = "BW"
            c["claims"][3]["deletion_probes"][0]["reproducer"] = run_bin_hash(
                engine_path, "probe",
                {
                    "claim_id": "DM3-Thm-4.2", "dropped": "char_ne_2", "fields": ["F2"],
                    "vertex_mode": "cumulative", "min_vertices": 3, "max_vertices": 7,
                    "graph_predicates": ["connected", "no_twins"], "force_graph6": "BW",
                },
            )

        def simulate_ff_lib_drift(c):
            c["claims"][3]["attack_reproducer"] = run_bin_hash(
                engine_path, "attack",
                {
                    "claim_id": "DM3-Thm-4.2", "fields": ["F3", "F5"],
                    "vertex_mode": "cumulative", "min_vertices": 3, "max_vertices": 7,
                    "graph_predicates": ["connected", "no_twins"],
                    "override_ff_lib": {"name": "galois", "version": "0.5.0"},
                },
            )

        mutants = [
            # --- v0.1.5 New Checks (Items 1-6) ---
            ("verifier_same_name_as_engine", EXIT_INVALID, False, lambda c: c["environment"]["verifier"].update({"name": "necropotence"})),
            ("verifier_same_lib_as_engine", EXIT_INVALID, False, lambda c: c["environment"]["verifier"].update({"library": "galois"})),
            ("refuted_verified_P0_fails", EXIT_FAIL, True, lambda c: set_refutation(c, attack_kind="refuted", iv_passed=True)),
            ("engine_verifier_disagree_toolbug", EXIT_INCOMPLETE, True, lambda c: set_refutation(c, attack_kind="refuted", iv_passed=False, force_disagree=True)),
            ("candidate_refutation_preserves", EXIT_INCOMPLETE, True, lambda c: set_refutation(c, attack_kind="candidate_refutation", include_iv=False)),
            ("lean_holds_with_native_decide", EXIT_INVALID, False, lambda c: set_probe_holds(c, 3, 0, tactic="native_decide")),
            ("lean_holds_missing_receipt", EXIT_INVALID, False, lambda c: set_probe_holds(c, 3, 0, tactic="decide", include_receipt=False)),
            ("lean_holds_headline_P1_fails", EXIT_FAIL, True, lambda c: set_probe_holds(c, 3, 0, tactic="decide")),
            ("lean_holds_orphan_P1_minor", EXIT_MINOR, True, lambda c: set_probe_holds(c, 2, 0, tactic="decide")),
            ("lean_inconclusive_caps_not_P1", EXIT_INCOMPLETE, False, lambda c: c["claims"][3]["deletion_probes"][0].update({"lean_fidelity": "inconclusive"})),
            ("vertex_bound_not_lowered", EXIT_INVALID, False, lambda c: c["claims"][3]["deletion_probes"][3]["bounds"].update({"min_vertices": 3})),
            ("main_bounds_violate_vertex_bound", EXIT_INVALID, False, lambda c: c["claims"][3]["bounds"].update({"min_vertices": 2})),
            ("hypothesis_map_incomplete_caps", EXIT_INCOMPLETE, False, lambda c: c["claims"][3].update({"hypothesis_map_complete": False})),
            ("sampled_missing_distribution", EXIT_INVALID, False, lambda c: c["claims"][3]["bounds"].update({"coverage": "sampled", "seed": 42, "sample_count": 100, "distribution": None})),
            ("ledger_extraction_cherry_picked", EXIT_INCOMPLETE, False, lambda c: c["ledger_extraction"].update({"extracted_count": 10, "reproducer": None})),
            ("ledger_extraction_replay_mismatch", EXIT_INVALID, True, lambda c: c["ledger_extraction"].update({"extracted_count": 5})),
            ("cited_unverified_downgrades", EXIT_INCOMPLETE, False, lambda c: c["claims"][2].update({"establishment": "cited", "citation_verified": False})),
            ("ff_lib_version_drift_degrades", EXIT_INCOMPLETE, True, simulate_ff_lib_drift),
            # --- Core v0.1.3/v0.1.4 Checks ---
            ("add_F2_to_main_bounds", EXIT_INVALID, False, lambda c: c["claims"][3]["bounds"]["fields"].append("F2")),
            ("non_prime_power_F6", EXIT_INVALID, False, lambda c: c["claims"][3]["bounds"]["fields"].append("F6")),
            ("typo_predicate_name", EXIT_INVALID, False, lambda c: c["claims"][3]["bounds"]["graph_predicates"].append("conected")),
            ("non_prime_char_ne_4", EXIT_INVALID, False, lambda c: c["claims"][3]["hypothesis_map"]["char_ne_2"].update({"value": 4})),
            ("missing_attack_reproducer", EXIT_INVALID, False, lambda c: c["claims"][3].update({"attack_reproducer": None})),
            ("missing_survived_probe_repro", EXIT_INVALID, False, lambda c: c["claims"][3]["deletion_probes"][1].update({"reproducer": None})),
            ("stricter_probe_filter", EXIT_INVALID, False, lambda c: c["claims"][3]["deletion_probes"][1]["bounds"]["graph_predicates"].append("triangle_free")),
            ("drop_probe", EXIT_INVALID, False, lambda c: c["claims"][3]["deletion_probes"].pop()),
            ("char_ne_probe_skips_p", EXIT_INVALID, False, lambda c: c["claims"][3]["deletion_probes"][0]["bounds"].update({"fields": ["F3"]})),
            ("na_probe_no_justification", EXIT_INVALID, False, lambda c: c["claims"][3]["deletion_probes"][1].update({"necessity": "not_applicable", "justification": None})),
            ("na_probe_on_headline_caps", EXIT_INCOMPLETE, False, lambda c: c["claims"][3]["deletion_probes"][1].update({"necessity": "not_applicable", "justification": "Infinite family only", "reproducer": None})),
            ("transitive_dep_unestablished", EXIT_INVALID, False, lambda c: c["claims"][1].update({"establishment": "none", "formal_gate": None})),
            ("uncertified_bridge", EXIT_INVALID, False, lambda c: c["claims"][0].update({"establishment": "prose_audited", "formal_gate": None})),
            ("duplicate_claim_id", EXIT_INVALID, False, lambda c: c["claims"][1].update({"claim_id": "DM3-Thm-4.2"})),
            ("unknown_depends_on", EXIT_INVALID, False, lambda c: c["claims"][3]["depends_on"].append("NO-SUCH-LEMMA")),
            ("mutant_unknown_claim_target", EXIT_INVALID, False, lambda c: c["mutation_testing"]["mutants"][0].update({"target_ref": "NO-SUCH-CLAIM"})),
            ("forbidden_axiom_ofReduceBool", EXIT_INVALID, False, lambda c: c["claims"][3]["formal_gate"]["axioms"].append("Lean.ofReduceBool")),
            ("missing_kernel_nanoda", EXIT_INVALID, False, lambda c: c["claims"][3]["formal_gate"]["kernels_passed"].remove("nanoda")),
            ("forbidden_attr_found", EXIT_INVALID, False, lambda c: c["claims"][3]["formal_gate"]["forbidden_attrs_scan"]["found"].append("implemented_by")),
            ("failed_non_vacuity_headline", EXIT_FAIL, False, lambda c: c["claims"][3]["non_vacuity"].update({"passed": False})),
            ("unestablished_headline", EXIT_INCOMPLETE, False, lambda c: c["claims"][3].update({"establishment": "none", "formal_gate": None})),
            ("insensitive_mutant_IV3", EXIT_INCOMPLETE, False, lambda c: c["mutation_testing"]["mutants"][0].update({"outcome": "insensitive"})),
            ("equiv_mutant_no_justification", EXIT_INVALID, False, lambda c: c["mutation_testing"]["mutants"][1].update({"justification": None})),
            ("refuted_and_lean_certified", EXIT_INVALID, False, lambda c: (set_refutation(c), c["claims"][3].update({"establishment": "lean_certified", "formal_gate": c["claims"][0]["formal_gate"]}))),
            ("refutation_in_forbidden_char", EXIT_INVALID, False, lambda c: set_refutation(c, field="F2")),
            ("manuscript_quote_mismatch", EXIT_INVALID, False, lambda c: set_refutation(c, quote="Not actually in the paper")),
            ("replay_hash_mismatch", EXIT_INVALID, True, lambda c: c["claims"][3]["deletion_probes"][0]["reproducer"].update({"output_sha256": "f" * 64})),
            ("replay_BW_violates_no_twins", EXIT_INVALID, True, lie_bw_has_no_twins),
        ]

        for name, expected_exit, use_replay, mutate in mutants:
            cand = copy.deepcopy(base)
            mutate(cand)
            out = validate_and_rollup(
                cand, schema,
                replay=use_replay,
                engine_bin=engine_path, engine_sha256=engine_hash,
                verifier_bin=verifier_path, verifier_sha256=verifier_hash,
                manuscript_path=ms_path, manuscript_text=MANUSCRIPT_TEX,
            )
            assert out["exit_code"] == expected_exit, f"Mutant {name} escaped! Expected {expected_exit}, got {out}"
            print(f"KILLED {name:<34} -> exit={out['exit_code']} ({out['verdict']})")

        # Same engine & verifier sha256 on --replay -> EXIT_INVALID
        same_bin = validate_and_rollup(
            base, schema, replay=True,
            engine_bin=engine_path, engine_sha256=engine_hash,
            verifier_bin=engine_path, verifier_sha256=engine_hash,
        )
        assert same_bin["exit_code"] == EXIT_INVALID, same_bin
        print(f"KILLED same_engine_and_verifier_sha -> exit={same_bin['exit_code']}")

        # Missing engine binary -> could_not_verify (EXIT_INCOMPLETE)
        missing_out = validate_and_rollup(
            base, schema, replay=True,
            engine_bin=tmp_path / "missing.py", engine_sha256=engine_hash,
            verifier_bin=verifier_path, verifier_sha256=verifier_hash,
        )
        assert missing_out["exit_code"] == EXIT_INCOMPLETE and missing_out["replay_unverified"], missing_out
        print(f"VERIFIED missing_engine_degrades  -> exit={missing_out['exit_code']} ({missing_out['verdict']})")

        # CLI exit-code checks: bad args -> 4, missing file -> 4, bad YAML -> 3
        bad_args = subprocess.run([sys.executable, "validate_certificate.py", "--bogus"], capture_output=True)
        assert bad_args.returncode == EXIT_USAGE, bad_args.returncode
        missing_file = subprocess.run(
            [sys.executable, "validate_certificate.py", str(schema_path), str(tmp_path / "nope.yaml")],
            capture_output=True,
        )
        assert missing_file.returncode == EXIT_USAGE, missing_file.returncode
        bad_yaml = tmp_path / "bad.yaml"
        bad_yaml.write_text("::::\n\t[unclosed", encoding="utf-8")
        bad_yaml_run = subprocess.run(
            [sys.executable, "validate_certificate.py", str(schema_path), str(bad_yaml)],
            capture_output=True,
        )
        assert bad_yaml_run.returncode == EXIT_INVALID, bad_yaml_run.returncode
        print("VERIFIED CLI exit codes           -> bad_args=4, missing_file=4, bad_yaml=3")
        print(f"\nALL {len(mutants) + 5} CHECKS PASSED.")


if __name__ == "__main__":
    run_mutants(Path("meshugah_v0_1_5.schema.json"))
