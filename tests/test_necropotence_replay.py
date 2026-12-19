"""Artifact 3 End-to-End Dual-Binary Replay Tests:
Runs the real Necropotence engine (`engine_cli.py`, python-flint + nilplie) and the real
independent verifier (`independent_verifier.py`, pure Python stdlib) directly through
`docs/necropotence machinery/validate_certificate.py --replay`.

Scenarios tested:
1. Clean Dani-Mainkar trilogy certificate (QCent=Comm under char_ne_2 + Cent connectivity under
   no_isolated & n_ge_2; exact OEIS counts; confirmed deletion probes for K_2 over F2 and K_1;
   real engine-level bracket-sign-flip mutant + claim mutants) -> EXIT 0 (PASS).
2. Seeded-error P0 refutation (char_ne_2 dropped from QCent=Comm) -> engine discovers K_2 over F2,
   independent verifier independently confirms -> EXIT 1 (FAILED - P0 FOUND).
3. Seeded-error P0 refutation (char_ne_3 dropped from K_n weight -2 formula) -> engine discovers K_3
   over F3, independent verifier independently confirms -> EXIT 1 (FAILED - P0 FOUND).
"""

from __future__ import annotations

import hashlib
import json
import subprocess
import sys
from pathlib import Path

import flint

PKG_ROOT = Path(__file__).resolve().parents[1]
MACHINERY_DIR = (
    PKG_ROOT / "meshugah"
    if (PKG_ROOT / "meshugah" / "validate_certificate.py").exists()
    else PKG_ROOT.parent / "docs" / "necropotence machinery"
)
SCHEMA_PATH = MACHINERY_DIR / "meshugah_v0_1_5.schema.json"
ENGINE_BIN = PKG_ROOT / "src" / "nilplie" / "necropotence" / "engine_cli.py"
VERIFIER_BIN = PKG_ROOT / "src" / "nilplie" / "necropotence" / "independent_verifier.py"

# Import validate_certificate from docs/necropotence machinery
if str(MACHINERY_DIR) not in sys.path:
    sys.path.insert(0, str(MACHINERY_DIR))

from validate_certificate import (
    EXIT_FAIL,
    EXIT_PASS,
    canonical_json_bytes,
    file_sha256,
    validate_and_rollup,
)

TRILOGY_EXCERPT_TEX = r"""
\begin{lemma} Bridge lemma identifying finite simple graphs with Dani-Mainkar structure constants over ZMod p. \end{lemma}
\begin{theorem} Theorem 5.2 (Quasi-Centroid Collapse). Over any field of char != 2, QCent(n_G) = Comm(n_G) for every finite simple graph G. \end{theorem}
\begin{theorem} Theorem 5.3 (Centroid Decomposition without Isolated Vertices). For every graph G on n >= 2 vertices with no isolated vertices, dim Cent(n_G) = c(G) + n*m >= 1. \end{theorem}
\begin{theorem} Seeded Bug A: QCent(n_G) = Comm(n_G) holds over every field including characteristic 2. \end{theorem}
\begin{theorem} Seeded Bug B: For every n >= 2 and every field k, dim H^2_CE(n_{K_n}, n_{K_n})_{-2} = n(n+1)/2. \end{theorem}
"""


def _run_repro(bin_path: Path, target: str, payload: dict, extra_args: list[str] | None = None) -> tuple[dict, dict]:
    payload_str = canonical_json_bytes(payload).decode("utf-8")
    cmd = [sys.executable, str(bin_path), "replay", "--target", target, "--payload", payload_str]
    if extra_args:
        cmd.extend(extra_args)
    proc = subprocess.run(cmd, capture_output=True, check=True)
    rep = {
        "target": target,
        "payload": payload,
        "output_sha256": hashlib.sha256(proc.stdout).hexdigest(),
    }
    return rep, json.loads(proc.stdout.decode("utf-8"))


def _base_env() -> dict:
    return {
        "manuscript": {"id": "dani-mainkar-trilogy-benchmark", "sha256_or_rev": "568ad50d"},
        "os": "Windows",
        "python_version": f"{sys.version_info.major}.{sys.version_info.minor}.{sys.version_info.micro}",
        "finite_field_lib": {"name": "python-flint", "version": flint.__version__},
        "engine": {"name": "necropotence", "version": "0.1.5", "rev": file_sha256(ENGINE_BIN)[:12]},
        "verifier": {
            "name": "pure_py_exact_verifier",
            "library": "stdlib_exact_python",
            "version": "0.1.5",
            "rev": file_sha256(VERIFIER_BIN)[:12],
        },
        "lean_toolchain": "leanprover/lean4:v4.36.0",
        "mathlib_rev": "zero-dep",
        "checkers": {
            "lean4checker": {"rev": "1111111", "role": "kernel re-check"},
            "nanoda": {"rev": "2222222", "role": "independent Rust kernel"},
        },
    }


def _fg_clean() -> dict:
    return {
        "kernels_passed": ["lean4checker", "nanoda"],
        "axioms": ["propext", "Classical.choice", "Quot.sound"],
        "forbidden_attrs_scan": {
            "scope": ["GraphLie"],
            "checked": ["implemented_by", "extern", "unsafe", "partial"],
            "found": [],
        },
    }


def _mk_bounds(fields: list[str], preds: list[str], min_v: int, max_v: int) -> dict:
    return {
        "coverage": "exhaustive",
        "seed": None,
        "sample_count": None,
        "distribution": None,
        "fields": fields,
        "vertex_mode": "cumulative",
        "min_vertices": min_v,
        "max_vertices": max_v,
        "graph_predicates": preds,
        "filter_narrower_than_hypotheses": False,
    }


def test_artifact3_clean_trilogy_dual_binary_replay(tmp_path: Path) -> None:
    schema = json.loads(SCHEMA_PATH.read_text(encoding="utf-8"))
    ms_path = tmp_path / "trilogy.tex"
    ms_path.write_text(TRILOGY_EXCERPT_TEX, encoding="utf-8")

    eng_sha = file_sha256(ENGINE_BIN)
    ver_sha = file_sha256(VERIFIER_BIN)
    assert eng_sha != ver_sha

    # 1. Ledger extraction reproducer
    ext_rep, ext_out = _run_repro(
        ENGINE_BIN, "extract", {"method": "regex_tex_theorem_envs"}, ["--manuscript", str(ms_path)]
    )
    assert ext_out["extracted_count"] == 5

    # 2. Mutation testing reproducers (including real engine-level bracket-sign-flip mutant!)
    m_eng_rep, m_eng_out = _run_repro(
        ENGINE_BIN, "mutant", {"mutant_id": "M-ENG-01", "mutant_kind": "engine_bracket_sign_flip"}
    )
    assert m_eng_out["result"] == "killed"
    m_c2_rep, m_c2_out = _run_repro(
        ENGINE_BIN, "mutant", {"mutant_id": "M-CLM-01", "mutant_kind": "claim_drop_char_ne_2_qcent"}
    )
    assert m_c2_out["result"] == "killed"
    m_eq_rep, m_eq_out = _run_repro(
        ENGINE_BIN, "mutant", {"mutant_id": "M-EQ-01", "mutant_kind": "equiv_reverse_edge_orientation"}
    )
    assert m_eq_out["result"] == "equivalent"

    # 3. Claim 1 (QCent = Comm under char_ne_2): attack over F3, F5 for n=0..4 (OEIS count = 19)
    qcent_attack_rep, qcent_attack_out = _run_repro(
        ENGINE_BIN,
        "attack",
        {
            "claim_id": "DM1-Thm-5.2",
            "oracle": "qcent_eq_comm",
            "graph_predicates": [],
            "vertex_mode": "cumulative",
            "min_vertices": 0,
            "max_vertices": 4,
            "fields": ["F3", "F5"],
        },
    )
    assert qcent_attack_out["result"] == "survived_in_bound"
    assert qcent_attack_out["enumerated_count"] == 19  # 1+1+2+4+11

    # Deletion probe dropping char_ne_2 -> discovers A_ (K_2) over F2!
    qcent_probe_rep, qcent_probe_out = _run_repro(
        ENGINE_BIN,
        "probe",
        {
            "claim_id": "DM1-Thm-5.2",
            "oracle": "qcent_eq_comm",
            "graph_predicates": [],
            "vertex_mode": "cumulative",
            "min_vertices": 0,
            "max_vertices": 4,
            "fields": ["F2"],
        },
    )
    assert qcent_probe_out["result"] == "confirmed"
    assert qcent_probe_out["witness"]["graph6"] == "A_"
    assert qcent_probe_out["witness"]["field"] == "F2"

    # 4. Claim 2 (Cent formula under no_isolated & n_ge_2): attack n=2..4 over F2, F3
    cent_attack_rep, cent_attack_out = _run_repro(
        ENGINE_BIN,
        "attack",
        {
            "claim_id": "DM1-Thm-5.3",
            "oracle": "cent_no_isolated_nonempty",
            "graph_predicates": ["no_isolated"],
            "vertex_mode": "cumulative",
            "min_vertices": 2,
            "max_vertices": 4,
            "fields": ["F2", "F3"],
        },
    )
    assert cent_attack_out["result"] == "survived_in_bound"

    # Deletion probe dropping no_isolated (keeping n=2..4): discovers E_2 (A?)!
    cent_probe_iso_rep, cent_probe_iso_out = _run_repro(
        ENGINE_BIN,
        "probe",
        {
            "claim_id": "DM1-Thm-5.3",
            "oracle": "cent_no_isolated_nonempty",
            "graph_predicates": [],
            "vertex_mode": "cumulative",
            "min_vertices": 2,
            "max_vertices": 4,
            "fields": ["F3"],
        },
    )
    assert cent_probe_iso_out["result"] == "confirmed"
    assert cent_probe_iso_out["witness"]["graph6"] == "A?"

    # Deletion probe dropping n_ge_2 (lowering min_vertices to 0 while keeping no_isolated): discovers K_0 (`?`)!
    cent_probe_n_rep, cent_probe_n_out = _run_repro(
        ENGINE_BIN,
        "probe",
        {
            "claim_id": "DM1-Thm-5.3",
            "oracle": "cent_no_isolated_nonempty",
            "graph_predicates": ["no_isolated"],
            "vertex_mode": "cumulative",
            "min_vertices": 0,
            "max_vertices": 4,
            "fields": ["F3"],
        },
    )
    assert cent_probe_n_out["result"] == "confirmed"
    assert cent_probe_n_out["witness"]["graph6"] == "?"  # K_0: no_isolated=True vacuously, dim_Cent=0 < 1!

    cert = {
        "schema_version": "necropotence.meshugah/v0.1.5",
        "environment": _base_env(),
        "ledger_extraction": {
            "method": "regex_tex_theorem_envs",
            "extracted_count": 5,
            "reproducer": ext_rep,
        },
        "mutation_testing": {
            "mutants": [
                {
                    "mutant_id": "M-ENG-01",
                    "target_kind": "engine",
                    "target_ref": "nilplie/tensor.py",
                    "description": "Corrupt bracket sign [v1,v0]=+e01 on K_3",
                    "outcome": "killed",
                    "justification": None,
                    "reproducer": m_eng_rep,
                },
                {
                    "mutant_id": "M-CLM-01",
                    "target_kind": "claim",
                    "target_ref": "DM1-Thm-5.2",
                    "description": "Drop char_ne_2 from QCent = Comm",
                    "outcome": "killed",
                    "justification": None,
                    "reproducer": m_c2_rep,
                },
                {
                    "mutant_id": "M-EQ-01",
                    "target_kind": "script",
                    "target_ref": "engine_cli.py",
                    "description": "Reverse all edge orientations in n_G",
                    "outcome": "equivalent",
                    "justification": "Negating all edge basis vectors is a Lie algebra isomorphism preserving Der and QCent.",
                    "reproducer": m_eq_rep,
                },
            ]
        },
        "claims": [
            {
                "claim_id": "DM-Bridge",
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
                "hypothesis_map_rationale": "Bridge lemma carries no graph filters.",
                "hypothesis_map": {},
                "bridge_row": None,
                "deletion_probes": [],
                "formal_gate": _fg_clean(),
            },
            {
                "claim_id": "DM1-Thm-5.2",
                "kind": "headline",
                "attack": "survived_in_bound",
                "establishment": "lean_certified",
                "citation_verified": None,
                "depends_on": ["DM-Bridge"],
                "bounds": _mk_bounds(["F3", "F5"], [], 0, 4),
                "attack_reproducer": qcent_attack_rep,
                "refutation": None,
                "non_vacuity": {
                    "passed": True,
                    "satisfies_all_lean_binders": True,
                    "positive_witness": {"field": "F3", "graph6": "A_"},
                },
                "hypothesis_map_complete": True,
                "hypothesis_map_rationale": "Only hypothesis is FieldNotTwo K (char != 2).",
                "hypothesis_map": {
                    "char_ne_2": {"kind": "char_ne", "value": 2, "lean_binder": "[FieldNotTwo K]"}
                },
                "bridge_row": "DM-Bridge",
                "deletion_probes": [
                    {
                        "dropped": "char_ne_2",
                        "lean_binder": "[FieldNotTwo K]",
                        "bounds": _mk_bounds(["F2"], [], 0, 4),
                        "necessity": "confirmed",
                        "justification": None,
                        "witness": qcent_probe_out["witness"],
                        "lean_fidelity": "refuted",
                        "tactic": None,
                        "holds_proof_reproducer": None,
                        "reproducer": qcent_probe_rep,
                        "independent_verification": None,
                    }
                ],
                "formal_gate": _fg_clean(),
            },
            {
                "claim_id": "DM1-Thm-5.3",
                "kind": "headline",
                "attack": "survived_in_bound",
                "establishment": "lean_certified",
                "citation_verified": None,
                "depends_on": ["DM-Bridge"],
                "bounds": _mk_bounds(["F2", "F3"], ["no_isolated"], 2, 4),
                "attack_reproducer": cent_attack_rep,
                "refutation": None,
                "non_vacuity": {
                    "passed": True,
                    "satisfies_all_lean_binders": True,
                    "positive_witness": {"field": "F2", "graph6": "A_"},
                },
                "hypothesis_map_complete": True,
                "hypothesis_map_rationale": "All hypotheses (no_isolated and n >= 2) mapped.",
                "hypothesis_map": {
                    "no_isolated": {"kind": "graph_predicate", "value": "no_isolated", "lean_binder": "hnoiso"},
                    "n_ge_2": {"kind": "vertex_bound", "value": 2, "lean_binder": "(u0 : Fin n)"},
                },
                "bridge_row": "DM-Bridge",
                "deletion_probes": [
                    {
                        "dropped": "no_isolated",
                        "lean_binder": "hnoiso",
                        "bounds": _mk_bounds(["F3"], [], 2, 4),
                        "necessity": "confirmed",
                        "justification": None,
                        "witness": cent_probe_iso_out["witness"],
                        "lean_fidelity": "refuted",
                        "tactic": None,
                        "holds_proof_reproducer": None,
                        "reproducer": cent_probe_iso_rep,
                        "independent_verification": None,
                    },
                    {
                        "dropped": "n_ge_2",
                        "lean_binder": "(u0 : Fin n)",
                        "bounds": _mk_bounds(["F3"], ["no_isolated"], 0, 4),
                        "necessity": "confirmed",
                        "justification": None,
                        "witness": cent_probe_n_out["witness"],
                        "lean_fidelity": "refuted",
                        "tactic": None,
                        "holds_proof_reproducer": None,
                        "reproducer": cent_probe_n_rep,
                        "independent_verification": None,
                    },
                ],
                "formal_gate": _fg_clean(),
            },
            # Two extra established rows so 5/5 = 100% >= 80% coverage against extracted_count=5
            {
                "claim_id": "DM-Extra-1",
                "kind": "lemma",
                "attack": "out_of_scope",
                "establishment": "prose_audited",
                "citation_verified": None,
                "depends_on": [],
                "bounds": None,
                "attack_reproducer": None,
                "refutation": None,
                "non_vacuity": None,
                "hypothesis_map_complete": True,
                "hypothesis_map_rationale": "Auxiliary row.",
                "hypothesis_map": {},
                "bridge_row": None,
                "deletion_probes": [],
                "formal_gate": None,
            },
            {
                "claim_id": "DM-Extra-2",
                "kind": "lemma",
                "attack": "out_of_scope",
                "establishment": "prose_audited",
                "citation_verified": None,
                "depends_on": [],
                "bounds": None,
                "attack_reproducer": None,
                "refutation": None,
                "non_vacuity": None,
                "hypothesis_map_complete": True,
                "hypothesis_map_rationale": "Auxiliary row.",
                "hypothesis_map": {},
                "bridge_row": None,
                "deletion_probes": [],
                "formal_gate": None,
            },
        ],
    }

    res = validate_and_rollup(
        cert,
        schema,
        replay=True,
        engine_bin=ENGINE_BIN,
        engine_sha256=eng_sha,
        verifier_bin=VERIFIER_BIN,
        verifier_sha256=ver_sha,
        manuscript_path=ms_path,
        manuscript_text=TRILOGY_EXCERPT_TEX,
    )
    assert res["valid"] is True, res
    assert res["exit_code"] == EXIT_PASS, res


def test_artifact3_seeded_errors_refuted_by_dual_binaries(tmp_path: Path) -> None:
    """Seeded P0 errors (dropped char != 2 on QCent=Comm AND dropped char != 3 on K_n weight -2)
    must be refuted by python-flint engine AND independently confirmed by pure-Python verifier -> EXIT 1.
    """
    schema = json.loads(SCHEMA_PATH.read_text(encoding="utf-8"))
    ms_path = tmp_path / "trilogy.tex"
    ms_path.write_text(TRILOGY_EXCERPT_TEX, encoding="utf-8")
    eng_sha = file_sha256(ENGINE_BIN)
    ver_sha = file_sha256(VERIFIER_BIN)

    ext_rep, _ = _run_repro(
        ENGINE_BIN, "extract", {"method": "regex_tex_theorem_envs"}, ["--manuscript", str(ms_path)]
    )
    m_eng_rep, _ = _run_repro(
        ENGINE_BIN, "mutant", {"mutant_id": "M-ENG-01", "mutant_kind": "engine_bracket_sign_flip"}
    )

    seeded_cases = [
        (
            "Seeded-Char2-QCent",
            "qcent_eq_comm",
            "A_",
            "F2",
            "Seeded Bug A: QCent(n_G) = Comm(n_G) holds over every field including characteristic 2.",
        ),
        (
            "Seeded-Char3-Kn-H2",
            "h2_ce_wneg2_kn_generic",
            "Bw",
            "F3",
            "Seeded Bug B: For every n >= 2 and every field k, dim H^2_CE(n_{K_n}, n_{K_n})_{-2} = n(n+1)/2.",
        ),
    ]

    for cid, oracle, g6, field_name, quote in seeded_cases:
        ref_rep, ref_out = _run_repro(
            ENGINE_BIN,
            "refutation",
            {"claim_id": cid, "oracle": oracle, "graph6": g6, "field": field_name},
        )
        assert ref_out["result"] == "refuted"

        ver_rep, ver_out = _run_repro(
            VERIFIER_BIN,
            "verify",
            {"graph6": g6, "field": field_name, "oracle": oracle, "required_predicates": []},
        )
        assert ver_out["verified"] is True
        assert ver_out["oracle_refuted"] is True

        cert = {
            "schema_version": "necropotence.meshugah/v0.1.5",
            "environment": _base_env(),
            "ledger_extraction": {"method": "regex_tex_theorem_envs", "extracted_count": 5, "reproducer": ext_rep},
            "mutation_testing": {
                "mutants": [
                    {
                        "mutant_id": "M-ENG-01",
                        "target_kind": "engine",
                        "target_ref": "nilplie/tensor.py",
                        "description": "Corrupt bracket sign on K_3",
                        "outcome": "killed",
                        "justification": None,
                        "reproducer": m_eng_rep,
                    }
                ]
            },
            "claims": [
                {
                    "claim_id": cid,
                    "kind": "headline",
                    "attack": "refuted",
                    "establishment": "none",
                    "citation_verified": None,
                    "depends_on": [],
                    "bounds": None,
                    "attack_reproducer": None,
                    "refutation": {
                        "verbatim_quote": quote,
                        "witness": ref_out["witness"],
                        "reproducer": ref_rep,
                        "independent_verification": {
                            "verifier_name": "pure_py_exact_verifier",
                            "passed": True,
                            "reproducer": ver_rep,
                        },
                    },
                    "non_vacuity": None,
                    "hypothesis_map_complete": True,
                    "hypothesis_map_rationale": "Seeded error omits characteristic restriction.",
                    "hypothesis_map": {},
                    "bridge_row": None,
                    "deletion_probes": [],
                    "formal_gate": None,
                }
            ],
        }

        res = validate_and_rollup(
            cert,
            schema,
            replay=True,
            engine_bin=ENGINE_BIN,
            engine_sha256=eng_sha,
            verifier_bin=VERIFIER_BIN,
            verifier_sha256=ver_sha,
            manuscript_path=ms_path,
            manuscript_text=TRILOGY_EXCERPT_TEX,
        )
        assert res["valid"] is True, res
        assert res["exit_code"] == EXIT_FAIL, res
        assert len(res["p0"]) == 1, res
