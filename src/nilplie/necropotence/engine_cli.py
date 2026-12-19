#!/usr/bin/env python3
"""Necropotence v0.1.5 primary falsification engine CLI (powered by nilplie + python-flint).

Implements the pinned Meshugah v0.1.5 sandboxed replay contract:
    python engine_cli.py replay --target <extract|attack|probe|refutation|mutant> --payload '<json>' [--manuscript <path>]

All arithmetic is exact over Z and F_p via python-flint (zero floating-point numbers).
"""

from __future__ import annotations

import argparse
import json
import math
import re
import sys
from pathlib import Path

# Ensure `nilplie` is importable even under validate_certificate.py's scrubbed environment
_SRC_DIR = Path(__file__).resolve().parents[2]
if str(_SRC_DIR) not in sys.path:
    sys.path.insert(0, str(_SRC_DIR))

import flint

from nilplie.cohomology import (
    ce_h2_adjoint_graded,
    invariant_symmetric_forms_dim,
    paper2_3_closed_forms,
)
from nilplie.constructors import (
    GraphLieModel,
    complete_graph,
    from_graph,
    from_graph6,
)
from nilplie.operators import (
    bider_dims,
    cent_dim,
    comm_dim,
    der_dim,
    gder_dim,
    paper1_closed_forms,
    qcent_dim,
    qder_dim,
)
from nilplie.predicates import (
    eval_all_predicates_bitmask,
    iter_atlas_graphs,
)
from nilplie.structure import (
    connected_components,
    is_vicinal_antichain,
)
from nilplie.tensor import IntegralStructureTensor

FF_LIB = {"name": "python-flint", "version": flint.__version__}


def _parse_prime_field(field_name: str) -> int:
    if not re.fullmatch(r"F[0-9]+", field_name):
        raise ValueError(f"Invalid field spec: {field_name}")
    p = int(field_name[1:])
    if p < 2:
        raise ValueError(f"Invalid prime field: {field_name}")
    for d in range(2, math.isqrt(p) + 1):
        if p % d == 0:
            raise ValueError(f"Necropotence v0.1.5 supports prime fields F_p; got {field_name}.")
    return p


def evaluate_oracle(oracle: str, g6: str, field_name: str) -> tuple[bool, str, dict[str, int]]:
    """Evaluate a Dani-Mainkar theorem oracle on (graph6, F_p) using nilplie + python-flint.

    Returns (holds: bool, witness_type: str, metrics: dict[str, int]).
    """
    p = _parse_prime_field(field_name)
    model: GraphLieModel = from_graph6(g6)
    n, m = model.n, model.m

    if oracle == "qcent_eq_comm":
        dq = qcent_dim(model.tensor, p=p)
        dc = comm_dim(model.tensor, p=p)
        return (dq == dc), "qcent_vs_comm_dim", {"dim_QCent": dq, "dim_Comm": dc}

    if oracle == "qcent_char2_leaf_law":
        dq = qcent_dim(model.tensor, p=p)
        dc = comm_dim(model.tensor, p=p)
        leaves = sum(1 for s in model.adjacency_sets() if len(s) == 1)
        expected_diff = leaves if p == 2 else 0
        return (dq - dc == expected_diff), "qcent_leaf_law", {
            "dim_QCent": dq,
            "dim_Comm": dc,
            "leaves": leaves,
        }

    if oracle == "der_formula":
        dd = der_dim(model.tensor, p=p)
        cf = paper1_closed_forms(model, char=p)["Der"]
        return (dd == cf), "derivation_matrix", {"dim_Der": dd, "expected": cf}

    if oracle == "gder_eq_qder":
        dg = gder_dim(model.tensor, p=p)
        dq = qder_dim(model.tensor, p=p)
        return (dg == dq), "gder_vs_qder", {"dim_GDer": dg, "dim_QDer": dq}

    if oracle == "cent_connected_criterion":
        dc = cent_dim(model.tensor, p=p)
        is_conn = n >= 1 and len(connected_components(model)) == 1
        is_small_cent = dc == (1 + n * m)
        return (is_conn == is_small_cent), "centroid_dim", {
            "dim_Cent": dc,
            "small_cent_target": 1 + n * m,
            "connected": int(is_conn),
        }

    if oracle == "cent_no_isolated_nonempty":
        dc = cent_dim(model.tensor, p=p)
        comps = len(connected_components(model))
        holds = dc >= 1 and dc == comps + n * m
        return holds, "centroid_no_isolated_dim", {
            "dim_Cent": dc,
            "expected": comps + n * m,
            "components": comps,
        }

    if oracle == "inv_sym_forms_formula":
        ds = invariant_symmetric_forms_dim(model.tensor, p=p)
        cf = paper2_3_closed_forms(model)["inv_sym_forms"]
        return (ds == cf), "inv_sym_forms_dim", {"dim_InvSym": ds, "expected": cf}

    if oracle == "h2_ce_w0_complement":
        h_g = int(ce_h2_adjoint_graded(model, weight=0, p=p)["dim"])
        eset = set(model.edges)
        comp_edges = [(u, v) for u in range(n) for v in range(u + 1, n) if (u, v) not in eset]
        comp_model = from_graph(n, comp_edges)
        h_comp = int(ce_h2_adjoint_graded(comp_model, weight=0, p=p)["dim"])
        return (h_g == h_comp), "h2_ce_w0_complement", {"dim_G": h_g, "dim_Gbar": h_comp}

    if oracle == "h2_ce_wneg2_kn_generic":
        # Generic symmetric bilinear form bound on complete graphs: dim H^2_CE(n_{K_n}, n_{K_n})_{-2} == C(n+1, 2)
        if m != n * (n - 1) // 2 or n < 2:
            return True, "h2_ce_wneg2_kn", {"skipped_non_complete": 1}
        dh = int(ce_h2_adjoint_graded(model, weight=-2, p=p)["dim"])
        expected = n * (n + 1) // 2
        return (dh == expected), "h2_ce_wneg2_kn_dim", {"dim_H2_neg2": dh, "expected": expected}

    if oracle == "skew_bider_rigidity":
        bd = bider_dims(model.tensor, p=p)
        antichain = is_vicinal_antichain(model)
        central_dim = (n * (n - 1) // 2) * m
        is_rigid = bd["Bider_skew"] == central_dim
        return (antichain == is_rigid), "skew_bider_dim", {
            "dim_Bider_skew": bd["Bider_skew"],
            "central_dim": central_dim,
            "antichain": int(antichain),
        }

    raise ValueError(f"Unknown Dani-Mainkar oracle: {oracle}")


def handle_extract(payload: dict, manuscript: str | None) -> dict:
    if manuscript is None:
        raise ValueError("extract target requires --manuscript <path>.")
    text = Path(manuscript).read_text(encoding="utf-8")
    pattern = payload.get("regex", r"\\begin\{(theorem|lemma|proposition|corollary)\}")
    matches = re.findall(pattern, text)
    return {"extracted_count": len(matches)}


def handle_attack_or_probe(target: str, payload: dict) -> dict:
    claim_id = payload["claim_id"]
    oracle = payload["oracle"]
    preds = list(payload["graph_predicates"])
    vertex_mode = payload["vertex_mode"]
    min_v = int(payload["min_vertices"])
    max_v = int(payload["max_vertices"])
    fields = list(payload["fields"])

    graphs = list(iter_atlas_graphs(preds, vertex_mode, min_v, max_v))
    enumerated_count = len(graphs)

    # Search deterministically in (field, graph6) order for any counterexample
    for field_name in fields:
        for g6, _G in graphs:
            holds, wtype, metrics = evaluate_oracle(oracle, g6, field_name)
            if not holds:
                res_label = "confirmed" if target == "probe" else "refuted"
                return {
                    "claim_id": claim_id,
                    "result": res_label,
                    "witness": {
                        "field": field_name,
                        "graph6": g6,
                        "witness_type": wtype,
                        "metrics": metrics,
                    },
                    "witness_predicates_satisfied": eval_all_predicates_bitmask(g6),
                    "enumerated_count": enumerated_count,
                    "finite_field_lib": FF_LIB,
                }

    return {
        "claim_id": claim_id,
        "result": "survived_in_bound",
        "enumerated_count": enumerated_count,
        "finite_field_lib": FF_LIB,
    }


def handle_refutation(payload: dict) -> dict:
    claim_id = payload["claim_id"]
    oracle = payload["oracle"]
    g6 = payload["graph6"]
    field_name = payload["field"]
    holds, wtype, metrics = evaluate_oracle(oracle, g6, field_name)
    return {
        "claim_id": claim_id,
        "result": "survived" if holds else "refuted",
        "witness": {
            "field": field_name,
            "graph6": g6,
            "witness_type": wtype,
            "metrics": metrics,
        },
        "witness_predicates_satisfied": eval_all_predicates_bitmask(g6),
        "finite_field_lib": FF_LIB,
    }


def handle_mutant(payload: dict) -> dict:
    """Execute genuine Article IV.3 claim-level and engine-level mutations."""
    mutant_id = payload["mutant_id"]
    kind = payload["mutant_kind"]

    if kind == "engine_bracket_sign_flip":
        # Corrupt the bracket sign of one edge in K_3 so [v1, v0] = +e01 instead of -e01
        k3 = complete_graph(3)
        corrupted_entries = dict(k3.tensor.entries)
        corrupted_entries[(1, 0, 3)] = 1  # flipped from -1 to +1
        bad_tensor = IntegralStructureTensor(dim=k3.dim, arity=2, entries=corrupted_entries)
        # Check whether the engine's alternation + Der(n_{K_3}) over F_5 kills this mutant
        alt_ok = bad_tensor.is_alternating()
        d_good = der_dim(k3.tensor, p=5)
        d_bad = der_dim(bad_tensor, p=5)
        killed = (not alt_ok) and (d_bad != d_good)
        return {
            "mutant_id": mutant_id,
            "result": "killed" if killed else "insensitive",
            "details": {"alt_ok": alt_ok, "der_good": d_good, "der_bad": d_bad},
            "finite_field_lib": FF_LIB,
        }

    if kind == "claim_drop_char_ne_2_qcent":
        # Dropping char_ne_2 from QCent = Comm must be killed by K_2 over F2
        holds, _, metrics = evaluate_oracle("qcent_eq_comm", "A_", "F2")
        return {
            "mutant_id": mutant_id,
            "result": "killed" if (not holds) else "insensitive",
            "details": metrics,
            "finite_field_lib": FF_LIB,
        }

    if kind == "claim_drop_char_ne_3_kn_h2":
        # Dropping char_ne_3 from generic K_n weight -2 formula must be killed by K_3 over F3
        holds, _, metrics = evaluate_oracle("h2_ce_wneg2_kn_generic", "Bw", "F3")
        return {
            "mutant_id": mutant_id,
            "result": "killed" if (not holds) else "insensitive",
            "details": metrics,
            "finite_field_lib": FF_LIB,
        }

    if kind == "equiv_reverse_edge_orientation":
        # Reversing every edge orientation is an algebra isomorphism (equivalent mutation)
        p4 = from_graph(4, [(0, 1), (1, 2), (2, 3)])
        rev_entries = {k: -v for k, v in p4.tensor.entries.items()}
        rev_tensor = IntegralStructureTensor(dim=p4.dim, arity=2, entries=rev_entries)
        same_der = der_dim(p4.tensor, p=5) == der_dim(rev_tensor, p=5)
        same_qcent = qcent_dim(p4.tensor, p=2) == qcent_dim(rev_tensor, p=2)
        return {
            "mutant_id": mutant_id,
            "result": "equivalent" if (same_der and same_qcent) else "killed",
            "finite_field_lib": FF_LIB,
        }

    raise ValueError(f"Unknown mutant_kind: {kind}")


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="Necropotence v0.1.5 exact falsification engine (python-flint).")
    sub = parser.add_subparsers(dest="cmd", required=True)
    rp = sub.add_parser("replay", help="Execute a deterministic Meshugah v0.1.5 replay payload.")
    rp.add_argument("--target", required=True, choices=["extract", "attack", "probe", "refutation", "mutant"])
    rp.add_argument("--payload", required=True)
    rp.add_argument("--manuscript", default=None)

    args = parser.parse_args(argv)
    payload = json.loads(args.payload)

    if args.target == "extract":
        out = handle_extract(payload, args.manuscript)
    elif args.target in ("attack", "probe"):
        out = handle_attack_or_probe(args.target, payload)
    elif args.target == "refutation":
        out = handle_refutation(payload)
    elif args.target == "mutant":
        out = handle_mutant(payload)
    else:
        raise ValueError(f"Unsupported target: {args.target}")

    sys.stdout.write(json.dumps(out, sort_keys=True, separators=(",", ":"), ensure_ascii=True))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
