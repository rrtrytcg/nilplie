"""Regression tests for `ingest_lean` definition-sorry and Palomar spec-lock sentinels."""

from __future__ import annotations

import sys
from pathlib import Path

import pytest

SCRIPTS_DIR = Path(__file__).resolve().parents[2] / "scripts"
if not (SCRIPTS_DIR / "ingest_lean_feeds.py").is_file():
    pytest.skip(
        "Workspace scripts/ directory not present in standalone nilplie checkout",
        allow_module_level=True,
    )
if str(SCRIPTS_DIR) not in sys.path:
    sys.path.insert(0, str(SCRIPTS_DIR))

from ingest_lean_feeds import AUX_PROOF_SUBGOAL_RE, prescreen_lean_source
from ingest_lean_slice2 import build_tier_a_dossier

ERDOS_574_CHALLENGE = """
module
public import Mathlib
namespace Erdos574
/-- Stubbed definition in Challenge.lean bypasses comparator spec-lock. -/
def HasCyc {V : Type*} (ℓ : ℕ) (G : SimpleGraph V) : Prop := sorry

noncomputable def ex (n : ℕ) (F : Set ℕ) : ℕ :=
  sorry

theorem erdos574_false : False := by
  sorry
end Erdos574
"""

HALPERIN_CLEAN_CHALLENGE = """
module
namespace Halperin
/-- Negative shift test; prose words sorry and admit in comments must not trigger. -/
def Negative (s : ℕ) : Prop := s > 0

theorem weightCriterion : Negative 1 := by
  sorry
end Halperin
"""

FC_VALUE_QUESTION_PATCH = """@@ -0,0 +1,12 @@
+namespace MaximumTangleCrossingNumber
+/-- Open value question placeholder (may mention admit in docstring). -/
+def maximum_crossing_number.answer (n : ℕ) : ℕ := by sorry
+@[category research open, question value, AMS 5 92]
+theorem maximum_crossing_number (n : ℕ) : maximum_crossing_number.answer n ≥ 0 := by
+  sorry
+end MaximumTangleCrossingNumber
"""


def test_erdos574_challenge_flags_def_sorry_and_routes_bucket1() -> None:
    flags = prescreen_lean_source(ERDOS_574_CHALLENGE, is_challenge=True)
    assert "def_sorry_in_challenge" in flags
    assert "sorry" in flags
    dossier = build_tier_a_dossier(
        {
            "intake_id": "pal-PALOMAR-2026-12-23-000156",
            "dedup_key": "https://github.com/rexhaxyz/erdos-574-palomar@f8f719e82faf#Erdos574.erdos574_false",
            "source": "palomar",
            "domain_tier": "B",
            "repo_or_url": "https://github.com/rexhaxyz/erdos-574-palomar",
            "linked_prose_ref": "Disproof of Erdos Problem #574 in Lean 4",
            "prescreen_flags": flags,
        }
    )
    assert dossier["triage_bucket"] == "BUCKET_1_SPEC_DRIFT"


def test_clean_challenge_only_flags_theorem_sorry() -> None:
    flags = prescreen_lean_source(HALPERIN_CLEAN_CHALLENGE, is_challenge=True)
    assert flags == ["sorry"]


def test_fc_answer_placeholder_exempt_outside_challenge_only() -> None:
    assert prescreen_lean_source(FC_VALUE_QUESTION_PATCH, is_challenge=False) == ["sorry"]
    assert "def_sorry_in_challenge" in prescreen_lean_source(
        FC_VALUE_QUESTION_PATCH, is_challenge=True
    )


def test_aux_proof_subgoal_regex() -> None:
    assert AUX_PROOF_SUBGOAL_RE.search("BGW.ContinuumTrees.Coding.circularShift._proof_1")
    assert AUX_PROOF_SUBGOAL_RE.search("ProbabilityTheory.gaussianLimit._proof_2")
    assert not AUX_PROOF_SUBGOAL_RE.search("Erdos1075.counterexamples_of_five_le")
