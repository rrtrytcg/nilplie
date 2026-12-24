"""Necropotence v0.2 -> `nilplie certify` Auto-Refutation Pipe (`nilplie snipe`).

Given a named conjecture or safe algebraic predicate expression, sweeps:
  - small Dani-Mainkar graphs (`domain="graphs"` via `stream_geng`) over primes p in {2, 3, 5, 7},
  - 3-uniform hypergraphs (`domain="hypergraphs"` via `stream_k_uniform_range`),
  - general Lie algebras (`domain="algebras"`, built-in non-2-step library or GAP/Magma/JSON files),

and on the FIRST counterexample automatically emits a standalone, zero-dependency Lean 4.36.0
refutation certificate (zero `native_decide`, zero `sorry`) optionally verified live via
`lake build` + `VerifyAxioms.lean` (3-axiom allowlist) + `leanchecker --fresh`.
"""

from __future__ import annotations

import ast
import hashlib
import json
import subprocess
import sys
import time
from collections.abc import Mapping, Sequence
from pathlib import Path
from typing import Any

from nilplie.census import find_k3_7flattening_blind_witness
from nilplie.certificates import (
    emit_gerstenhaber_obstruction_cert,
    emit_graph_cert_standalone,
    emit_graph_h2_neg2_torsion_cert,
    emit_k3_2v2_torsion_cert,
    emit_k3_seven_flattening_blind_cert,
    emit_mod_p_nullity_diff_cert,
    emit_mod_p_nullity_ne_target_cert,
    verify_lean_cert_code,
)
from nilplie.cohomology import ce_h2_adjoint_graded, paper2_3_closed_forms
from nilplie.constructors import (
    complete_graph,
    from_graph,
    from_hypergraph,
    hypergraph_disjoint_triple_twist,
    hypergraph_link_quad_twist,
)
from nilplie.deformations import (
    ce_adjoint_coboundary_matrix,
    ce_adjoint_cohomology,
    find_obstructed_cocycle,
)
from nilplie.enumeration import stream_geng, stream_k_uniform_range
from nilplie.families import (
    FamilyMember,
    evaluate_family_claim,
    iter_parametric_family,
)
from nilplie.ingestion import (
    filiform_model,
    free_nilpotent_2_3,
    from_gap_sc_table,
    from_json_sc_table,
    from_magma_sc_table,
    solvable_aff1,
    vergne_filiform,
)
from nilplie.operators import (
    bider_dims,
    comm_dim,
    operator_linear_system,
    paper1_closed_forms,
    qcent_dim,
)
from nilplie.structure import (
    connected_components,
    is_threshold_graph,
    is_vicinal_antichain,
    triangle_count,
)
from nilplie.tensor import IntegralStructureTensor

# Map custom predicate invariant names -> operator_linear_system space keys
_OPERATOR_VAR_MAP: dict[str, str] = {
    "dim_Der": "Der",
    "dim_Cent": "Cent",
    "dim_QCent": "QCent",
    "dim_Comm": "Comm",
    "dim_Bider": "Bider",
    "dim_Bider_sym": "Bider_sym",
    "dim_Bider_skew": "Bider_skew",
    "dim_Bider_alt": "Bider_alt",
}


# =====================================================================
# Safe Exact-Integer AST Predicate Evaluator (Zero `eval`, Zero Floats)
# =====================================================================


def _eval_ast_node(node: ast.AST, env: Mapping[str, Any]) -> Any:
    if isinstance(node, ast.Expression):
        return _eval_ast_node(node.body, env)
    if isinstance(node, ast.Constant):
        if isinstance(node.value, (bool, int)):
            return node.value
        raise ValueError(f"Only integer/boolean constants are allowed (got {node.value!r}).")
    if isinstance(node, ast.Name):
        if node.id not in env:
            raise ValueError(f"Unknown variable {node.id!r}; available: {sorted(env.keys())}")
        return env[node.id]
    if isinstance(node, ast.UnaryOp):
        val = _eval_ast_node(node.operand, env)
        if isinstance(node.op, ast.Not):
            return not bool(val)
        if isinstance(node.op, ast.USub):
            return -int(val)
        if isinstance(node.op, ast.UAdd):
            return +int(val)
        raise ValueError(f"Unsupported unary operator: {type(node.op).__name__}")
    if isinstance(node, ast.BinOp):
        lhs = int(_eval_ast_node(node.left, env))
        rhs = int(_eval_ast_node(node.right, env))
        if isinstance(node.op, ast.Add):
            return lhs + rhs
        if isinstance(node.op, ast.Sub):
            return lhs - rhs
        if isinstance(node.op, ast.Mult):
            return lhs * rhs
        if isinstance(node.op, ast.FloorDiv):
            return lhs // rhs
        if isinstance(node.op, ast.Mod):
            return lhs % rhs
        if isinstance(node.op, ast.Pow):
            if rhs < 0:
                raise ValueError("Negative exponents disallowed in exact integer predicates.")
            return lhs**rhs
        raise ValueError(f"Unsupported binary operator: {type(node.op).__name__}")
    if isinstance(node, ast.BoolOp):
        if isinstance(node.op, ast.And):
            return all(bool(_eval_ast_node(v, env)) for v in node.values)
        if isinstance(node.op, ast.Or):
            return any(bool(_eval_ast_node(v, env)) for v in node.values)
        raise ValueError(f"Unsupported boolean operator: {type(node.op).__name__}")
    if isinstance(node, ast.Compare):
        left = _eval_ast_node(node.left, env)
        for op, comp in zip(node.ops, node.comparators):
            right = _eval_ast_node(comp, env)
            ok = False
            if isinstance(op, ast.Eq):
                ok = left == right
            elif isinstance(op, ast.NotEq):
                ok = left != right
            elif isinstance(op, ast.Lt):
                ok = left < right
            elif isinstance(op, ast.LtE):
                ok = left <= right
            elif isinstance(op, ast.Gt):
                ok = left > right
            elif isinstance(op, ast.GtE):
                ok = left >= right
            else:
                raise TypeError(f"Unsupported comparison operator: {type(op).__name__}")
            if not ok:
                return False
            left = right
        return True
    if isinstance(node, ast.Call) and isinstance(node.func, ast.Name):
        fn = node.func.id
        args = [int(_eval_ast_node(a, env)) for a in node.args]
        if fn == "abs" and len(args) == 1:
            return abs(args[0])
        if fn == "min" and args:
            return min(args)
        if fn == "max" and args:
            return max(args)
        raise ValueError(f"Unsupported function call {fn!r} in predicate.")
    raise ValueError(f"Disallowed syntax in predicate: {type(node).__name__}")


def eval_safe_predicate(expr: str, env: Mapping[str, Any]) -> bool:
    """Safely evaluate an exact integer/boolean predicate expression without `eval()`."""
    tree = ast.parse(expr, mode="eval")
    return bool(_eval_ast_node(tree, env))


def _detect_operator_equality_expr(expr: str) -> tuple[str | None, str | None, ast.AST | None]:
    """If `expr` is `lhs == rhs`, return `(lhs_op_space, rhs_op_space, rhs_ast)` for auto Lean cert selection."""
    tree = ast.parse(expr, mode="eval")
    body = tree.body
    if isinstance(body, ast.Compare) and len(body.ops) == 1 and isinstance(body.ops[0], ast.Eq):
        left, right = body.left, body.comparators[0]
        l_op = _OPERATOR_VAR_MAP.get(left.id) if isinstance(left, ast.Name) else None
        r_op = _OPERATOR_VAR_MAP.get(right.id) if isinstance(right, ast.Name) else None
        return l_op, r_op, right
    return None, None, None


# =====================================================================
# Algebra Loader for `domain="algebras"`
# =====================================================================


def load_algebra_file(path: Path) -> IntegralStructureTensor:
    """Load an arbitrary Lie / Leibniz algebra from `.g` (GAP/LieAlgDB), `.m` (Magma), or `.json`."""
    text = path.read_text(encoding="utf-8")
    suf = path.suffix.lower()
    if suf in (".g", ".gap"):
        return from_gap_sc_table(text, name=path.stem)
    if suf in (".m", ".magma"):
        return from_magma_sc_table(text, name=path.stem)
    if suf == ".json":
        obj = from_json_sc_table(text)
        if not isinstance(obj, IntegralStructureTensor):
            return obj.to_structure_tensor()
        return obj
    raise ValueError(f"Unsupported algebra file suffix {suf!r}; expected .g, .m, or .json.")


def _default_algebra_library() -> list[IntegralStructureTensor]:
    return [
        solvable_aff1(),
        filiform_model(4),
        free_nilpotent_2_3(),
        filiform_model(5),
        vergne_filiform(6),
        complete_graph(3).tensor,
    ]


# =====================================================================
# Core Auto-Refutation Engine (`snipe_conjecture`)
# =====================================================================


def _finalize_snipe_result(
    *,
    domain: str,
    claim: str,
    counterexample: dict[str, Any],
    lean_code: str,
    theorems: list[str],
    module_name: str,
    out_lean: Path | None,
    verify_lean: bool,
    verify_dir: Path | None,
    checked_count: int,
    t0_ns: int,
) -> dict[str, Any]:
    if out_lean is not None:
        out_lean.parent.mkdir(parents=True, exist_ok=True)
        out_lean.write_text(lean_code, encoding="utf-8", newline="\n")

    lean_verification: dict[str, object] | None = None
    if verify_lean:
        lean_verification = verify_lean_cert_code(
            lean_code,
            theorems,
            work_dir=verify_dir,
            module_name=module_name,
        )

    return {
        "refuted": True,
        "domain": domain,
        "claim": claim,
        "checked_candidates": checked_count,
        "counterexample": counterexample,
        "module_name": module_name,
        "theorems": theorems,
        "out_lean": str(out_lean) if out_lean is not None else None,
        "lean_code": lean_code,
        "lean_verification": lean_verification,
        "elapsed_ms": int((time.perf_counter_ns() - t0_ns) // 1_000_000),
    }


def _snipe_graphs(
    claim: str,
    *,
    expr: str | None,
    min_n: int,
    max_n: int,
    primes: Sequence[int],
    module_name: str | None,
    out_lean: Path | None,
    verify_lean: bool,
    verify_dir: Path | None,
    t0_ns: int,
) -> dict[str, Any]:
    checked = 0
    for n in range(min_n, max_n + 1):
        for g6, edges in stream_geng(n):
            model = from_graph(n, edges, name=g6)
            checked += 1

            # --- Built-in Graph Claims ---
            if claim == "qcent_eq_comm":
                for p in primes:
                    if p < 2:
                        continue
                    q_d = qcent_dim(model.tensor, p=p)
                    c_d = comm_dim(model.tensor, p=p)
                    if q_d != c_d:
                        q_nc, q_rows = operator_linear_system(model.tensor, "QCent")
                        c_nc, c_rows = operator_linear_system(model.tensor, "Comm")
                        mod = module_name or f"RefuteQCentEqComm_n{n}_p{p}"
                        code, thms = emit_mod_p_nullity_diff_cert(
                            q_rows, q_nc, c_rows, c_nc, p,
                            label1="qcent", label2="comm", module_name=mod, standalone=True,
                        )
                        return _finalize_snipe_result(
                            domain="graphs",
                            claim=claim,
                            counterexample={
                                "graph6": g6,
                                "n": n,
                                "m": model.m,
                                "edges": [list(e) for e in edges],
                                "prime": p,
                                "dim_QCent": q_d,
                                "dim_Comm": c_d,
                            },
                            lean_code=code,
                            theorems=thms,
                            module_name=mod,
                            out_lean=out_lean,
                            verify_lean=verify_lean,
                            verify_dir=verify_dir,
                            checked_count=checked,
                            t0_ns=t0_ns,
                        )

            elif claim == "bider_skew_eq_alt":
                for p in primes:
                    if p < 2:
                        continue
                    bd = bider_dims(model.tensor, p=p)
                    if bd["Bider_skew"] != bd["Bider_alt"]:
                        s_nc, s_rows = operator_linear_system(model.tensor, "Bider_skew")
                        a_nc, a_rows = operator_linear_system(model.tensor, "Bider_alt")
                        mod = module_name or f"RefuteBiderSkewEqAlt_n{n}_p{p}"
                        code, thms = emit_mod_p_nullity_diff_cert(
                            s_rows, s_nc, a_rows, a_nc, p,
                            label1="bider_skew", label2="bider_alt", module_name=mod, standalone=True,
                        )
                        return _finalize_snipe_result(
                            domain="graphs",
                            claim=claim,
                            counterexample={
                                "graph6": g6,
                                "n": n,
                                "m": model.m,
                                "edges": [list(e) for e in edges],
                                "prime": p,
                                "dim_Bider_skew": bd["Bider_skew"],
                                "dim_Bider_alt": bd["Bider_alt"],
                            },
                            lean_code=code,
                            theorems=thms,
                            module_name=mod,
                            out_lean=out_lean,
                            verify_lean=verify_lean,
                            verify_dir=verify_dir,
                            checked_count=checked,
                            t0_ns=t0_ns,
                        )

            elif claim in ("h2_ce_wneg2_torsion_free", "h2_ce_wneg2_char2_free"):
                h2_z = ce_h2_adjoint_graded(model, weight=-2, p=None, with_snf=True)
                tprimes = list(h2_z["torsion_primes"])  # type: ignore[arg-type]
                hit_primes = (
                    [p for p in tprimes if p == 2]
                    if claim == "h2_ce_wneg2_char2_free"
                    else [p for p in tprimes if (not primes or p in primes)]
                )
                if hit_primes:
                    p_hit = hit_primes[0]
                    h2_p = int(ce_h2_adjoint_graded(model, weight=-2, p=p_hit)["dim"])  # type: ignore[arg-type]
                    mod = module_name or f"RefuteH2Neg2Torsion_n{n}_p{p_hit}"
                    code, thms = emit_graph_h2_neg2_torsion_cert(
                        model, module_name=mod, prime=p_hit, standalone=True
                    )
                    return _finalize_snipe_result(
                        domain="graphs",
                        claim=claim,
                        counterexample={
                            "graph6": g6,
                            "n": n,
                            "m": model.m,
                            "edges": [list(e) for e in edges],
                            "prime": p_hit,
                            "dim_H2_neg2_Q": int(h2_z["dim"]),  # type: ignore[arg-type]
                            "dim_H2_neg2_Fp": h2_p,
                            "torsion_primes": tprimes,
                        },
                        lean_code=code,
                        theorems=thms,
                        module_name=mod,
                        out_lean=out_lean,
                        verify_lean=verify_lean,
                        verify_dir=verify_dir,
                        checked_count=checked,
                        t0_ns=t0_ns,
                    )

            elif claim == "all_h2_unobstructed":
                test_chars: list[int | None] = [None if p == 0 else p for p in primes]
                for p_opt in test_chars:
                    obs = find_obstructed_cocycle(model.tensor, p=p_opt)
                    if obs["obstructed"]:
                        tag = "Z" if p_opt is None else f"F{p_opt}"
                        mod = module_name or f"RefuteGraphObs_n{n}_{tag}"
                        code, thms = emit_gerstenhaber_obstruction_cert(
                            model.tensor,
                            obs["c_vec"],  # type: ignore[arg-type]
                            p=p_opt,
                            module_name=mod,
                            standalone=True,
                        )
                        return _finalize_snipe_result(
                            domain="graphs",
                            claim=claim,
                            counterexample={
                                "graph6": g6,
                                "n": n,
                                "m": model.m,
                                "edges": [list(e) for e in edges],
                                "char": 0 if p_opt is None else p_opt,
                                "source": obs["source"],
                                "pairing": obs["pairing"],
                            },
                            lean_code=code,
                            theorems=thms,
                            module_name=mod,
                            out_lean=out_lean,
                            verify_lean=verify_lean,
                            verify_dir=verify_dir,
                            checked_count=checked,
                            t0_ns=t0_ns,
                        )

            elif claim == "custom":
                assert expr is not None
                p23 = paper2_3_closed_forms(model)
                h2_z = ce_h2_adjoint_graded(model, weight=-2, p=None, with_snf=True)
                l_op, r_op, rhs_ast = _detect_operator_equality_expr(expr)
                for p in primes:
                    if p < 2:
                        continue
                    p1 = paper1_closed_forms(model, char=p)
                    h2_p = int(ce_h2_adjoint_graded(model, weight=-2, p=p)["dim"])  # type: ignore[arg-type]
                    env: dict[str, Any] = {
                        "n": n,
                        "m": model.m,
                        "p": p,
                        "isolated": len(model.isolated_vertices),
                        "connected": len(connected_components(model)) == 1,
                        "threshold": is_threshold_graph(model),
                        "vicinal_antichain": is_vicinal_antichain(model),
                        "triangles": triangle_count(model),
                        "leaves": sum(1 for s in model.adjacency_sets() if len(s) == 1),
                        "dim_Der": p1["Der"],
                        "dim_Der0": p1["Der_0"],
                        "dim_QDer": p1["QDer"],
                        "dim_GDer": p1["GDer"],
                        "dim_Cent": p1["Cent"],
                        "dim_Comm": p1["Comm"],
                        "dim_QCent": p1["QCent"],
                        "dim_Bider": p1["Bider"],
                        "dim_Bider_sym": p1["Bider_sym"],
                        "dim_Bider_skew": p1["Bider_skew"],
                        "dim_Bider_alt": p1["Bider_alt"],
                        "dim_H2_CE_w0": p23["H2_CE_w0"],
                        "dim_H2_CE_w_neg1": p23["H2_CE_w_neg1"],
                        "dim_H2_CE_w_neg2": h2_p,
                        "dim_H2_CE_w_neg2_Q": int(h2_z["dim"]),  # type: ignore[arg-type]
                    }
                    if not eval_safe_predicate(expr, env):
                        mod = module_name or f"RefuteCustom_n{n}_p{p}"
                        if l_op is not None and r_op is not None:
                            nc1, r1 = operator_linear_system(model.tensor, l_op)
                            nc2, r2 = operator_linear_system(model.tensor, r_op)
                            code, thms = emit_mod_p_nullity_diff_cert(
                                r1, nc1, r2, nc2, p,
                                label1=l_op.lower(), label2=r_op.lower(),
                                module_name=mod, standalone=True,
                            )
                        elif l_op is not None and rhs_ast is not None:
                            target_val = int(_eval_ast_node(rhs_ast, env))
                            nc1, r1 = operator_linear_system(model.tensor, l_op)
                            code, thms = emit_mod_p_nullity_ne_target_cert(
                                r1, nc1, p, target_val,
                                label=l_op.lower(), module_name=mod, standalone=True,
                            )
                        elif "dim_H2_CE_w_neg2" in expr and h2_p != int(h2_z["dim"]):  # type: ignore[arg-type]
                            code, thms = emit_graph_h2_neg2_torsion_cert(
                                model, module_name=mod, prime=p, standalone=True
                            )
                        else:
                            code, thms = emit_graph_cert_standalone(
                                g6, include_h2_neg2=(model.m <= 5), prime=p, module_name=mod
                            )
                        return _finalize_snipe_result(
                            domain="graphs",
                            claim=f"custom:{expr}",
                            counterexample={"graph6": g6, "edges": [list(e) for e in edges], "env": env},
                            lean_code=code,
                            theorems=thms,
                            module_name=mod,
                            out_lean=out_lean,
                            verify_lean=verify_lean,
                            verify_dir=verify_dir,
                            checked_count=checked,
                            t0_ns=t0_ns,
                        )
            else:
                raise ValueError(
                    f"Unknown graph claim {claim!r}. Supported: qcent_eq_comm, bider_skew_eq_alt, "
                    "h2_ce_wneg2_torsion_free, h2_ce_wneg2_char2_free, all_h2_unobstructed, custom."
                )

    return {
        "refuted": False,
        "domain": "graphs",
        "claim": claim if claim != "custom" else f"custom:{expr}",
        "checked_candidates": checked,
        "elapsed_ms": int((time.perf_counter_ns() - t0_ns) // 1_000_000),
    }


def _snipe_hypergraphs(
    claim: str,
    *,
    min_n: int,
    max_n: int,
    max_edges: int | None,
    module_name: str | None,
    out_lean: Path | None,
    verify_lean: bool,
    verify_dir: Path | None,
    t0_ns: int,
) -> dict[str, Any]:
    checked = 0
    for n in range(max(3, min_n), max_n + 1):
        for canon_id, hyperedges in stream_k_uniform_range(n, 2, max_edges, k=3):
            hm = from_hypergraph(n, hyperedges, k=3, name=canon_id)
            checked += 1
            tw_res = find_k3_7flattening_blind_witness(hm, d=2, p=2)

            if claim == "k3_1v3_implies_2v2_trivial" and tw_res["caught_by_2v2_only"]:
                fam = str(tw_res["witness_family"])
                verts = tuple(int(x) for x in tw_res["witness_vertices"])
                if fam == "disjoint_2K3":
                    tw = hypergraph_disjoint_triple_twist(hm, verts, d=2)  # type: ignore[arg-type]
                else:
                    tw = hypergraph_link_quad_twist(hm, verts, d=2)  # type: ignore[arg-type]
                mod = module_name or f"RefuteK3_1v3Implies2v2_n{n}"
                code, thms = emit_k3_2v2_torsion_cert(hm, tw, module_name=mod, standalone=True)
                return _finalize_snipe_result(
                    domain="hypergraphs",
                    claim=claim,
                    counterexample={
                        "canon_id": canon_id,
                        "n": n,
                        "m": hm.m,
                        "hyperedges": [list(e) for e in hyperedges],
                        "twist_family": fam,
                        "twist_vertices": list(verts),
                        "caught_2v2_snf": tw_res.get("caught_2v2_snf"),
                    },
                    lean_code=code,
                    theorems=thms,
                    module_name=mod,
                    out_lean=out_lean,
                    verify_lean=verify_lean,
                    verify_dir=verify_dir,
                    checked_count=checked,
                    t0_ns=t0_ns,
                )

            if claim == "k3_all7_snf_rigid" and tw_res["seven_flattening_blind"] and hm.m == 2:
                fam = str(tw_res["witness_family"])
                verts = tuple(int(x) for x in tw_res["witness_vertices"])
                if fam == "disjoint_2K3":
                    tw = hypergraph_disjoint_triple_twist(hm, verts, d=2)  # type: ignore[arg-type]
                else:
                    tw = hypergraph_link_quad_twist(hm, verts, d=2)  # type: ignore[arg-type]
                std_prof: dict[int, int] = tw_res["std_mod2_profile"]
                tw_prof: dict[int, int] = tw_res["twist_mod2_profile"]
                target_rk = next(
                    rk for rk in sorted(set(std_prof) | set(tw_prof), reverse=True)
                    if std_prof.get(rk, 0) != tw_prof.get(rk, 0)
                )
                mod = module_name or f"RefuteK3_All7SNFRigid_n{n}"
                code, thms = emit_k3_seven_flattening_blind_cert(
                    hm, tw, module_name=mod, target_rank=target_rk, standalone=True
                )
                return _finalize_snipe_result(
                    domain="hypergraphs",
                    claim=claim,
                    counterexample={
                        "canon_id": canon_id,
                        "n": n,
                        "m": hm.m,
                        "hyperedges": [list(e) for e in hyperedges],
                        "twist_family": fam,
                        "twist_vertices": list(verts),
                        "std_mod2_profile": std_prof,
                        "twist_mod2_profile": tw_prof,
                        "target_rank": target_rk,
                    },
                    lean_code=code,
                    theorems=thms,
                    module_name=mod,
                    out_lean=out_lean,
                    verify_lean=verify_lean,
                    verify_dir=verify_dir,
                    checked_count=checked,
                    t0_ns=t0_ns,
                )

    return {
        "refuted": False,
        "domain": "hypergraphs",
        "claim": claim,
        "checked_candidates": checked,
        "elapsed_ms": int((time.perf_counter_ns() - t0_ns) // 1_000_000),
    }


def _snipe_algebras(
    claim: str,
    *,
    algebras: Sequence[IntegralStructureTensor],
    primes: Sequence[int],
    module_name: str | None,
    out_lean: Path | None,
    verify_lean: bool,
    verify_dir: Path | None,
    t0_ns: int,
) -> dict[str, Any]:
    checked = 0
    for tensor in algebras:
        checked += 1
        alg_name = tensor.name or f"alg_dim{tensor.dim}"

        if claim == "all_h2_unobstructed":
            test_chars: list[int | None] = [None if p == 0 else p for p in primes]
            for p_opt in test_chars:
                obs = find_obstructed_cocycle(tensor, p=p_opt)
                if obs["obstructed"]:
                    tag = "Z" if p_opt is None else f"F{p_opt}"
                    mod = module_name or f"RefuteObs_{alg_name}_{tag}"
                    code, thms = emit_gerstenhaber_obstruction_cert(
                        tensor,
                        obs["c_vec"],  # type: ignore[arg-type]
                        p=p_opt,
                        module_name=mod,
                        standalone=True,
                    )
                    return _finalize_snipe_result(
                        domain="algebras",
                        claim=claim,
                        counterexample={
                            "algebra": alg_name,
                            "dim": tensor.dim,
                            "char": 0 if p_opt is None else p_opt,
                            "dim_H2": obs["dim_H2"],
                            "source": obs["source"],
                            "pairing": obs["pairing"],
                        },
                        lean_code=code,
                        theorems=thms,
                        module_name=mod,
                        out_lean=out_lean,
                        verify_lean=verify_lean,
                        verify_dir=verify_dir,
                        checked_count=checked,
                        t0_ns=t0_ns,
                    )

        elif claim == "h2_ce_torsion_free":
            h2_snf = ce_adjoint_cohomology(tensor, 2, with_snf=True)
            tprimes = list(h2_snf["torsion_primes"])  # type: ignore[arg-type]
            hit_primes = [p for p in tprimes if (not primes or p in primes)]
            if hit_primes:
                p_hit = hit_primes[0]
                h2_p = ce_adjoint_cohomology(tensor, 2, p=p_hit)
                # Emit exact ModPNullityNeTargetCert on d^2 (or d^1) proving rank drop at p_hit!
                d2_rows, _, ncols2 = ce_adjoint_coboundary_matrix(tensor, 2)
                snf_d2: list[int] = list(h2_snf["snf_d_cur"])  # type: ignore[arg-type]
                if any(d % p_hit == 0 for d in snf_d2):
                    expected_null_q = ncols2 - len(snf_d2)
                    mod = module_name or f"RefuteH2Torsion_{alg_name}_p{p_hit}"
                    code, thms = emit_mod_p_nullity_ne_target_cert(
                        d2_rows,
                        ncols2,
                        p_hit,
                        expected_null_q,
                        label="d2",
                        module_name=mod,
                        standalone=True,
                    )
                else:
                    d1_rows, _, ncols1 = ce_adjoint_coboundary_matrix(tensor, 1)
                    snf_d1: list[int] = list(h2_snf["snf_d_prev"])  # type: ignore[arg-type]
                    expected_null_q = ncols1 - len(snf_d1)
                    mod = module_name or f"RefuteH2Torsion_{alg_name}_p{p_hit}"
                    code, thms = emit_mod_p_nullity_ne_target_cert(
                        d1_rows,
                        ncols1,
                        p_hit,
                        expected_null_q,
                        label="d1",
                        module_name=mod,
                        standalone=True,
                    )
                return _finalize_snipe_result(
                    domain="algebras",
                    claim=claim,
                    counterexample={
                        "algebra": alg_name,
                        "dim": tensor.dim,
                        "prime": p_hit,
                        "dim_H2_Q": int(h2_snf["dim_Q"]),  # type: ignore[arg-type]
                        "dim_H2_Fp": int(h2_p["dim"]),  # type: ignore[arg-type]
                        "torsion_primes": tprimes,
                    },
                    lean_code=code,
                    theorems=thms,
                    module_name=mod,
                    out_lean=out_lean,
                    verify_lean=verify_lean,
                    verify_dir=verify_dir,
                    checked_count=checked,
                    t0_ns=t0_ns,
                )

        elif claim == "qcent_eq_comm":
            for p in primes:
                if p < 2:
                    continue
                q_d = qcent_dim(tensor, p=p)
                c_d = comm_dim(tensor, p=p)
                if q_d != c_d:
                    q_nc, q_rows = operator_linear_system(tensor, "QCent")
                    c_nc, c_rows = operator_linear_system(tensor, "Comm")
                    mod = module_name or f"RefuteQCentEqComm_{alg_name}_p{p}"
                    code, thms = emit_mod_p_nullity_diff_cert(
                        q_rows, q_nc, c_rows, c_nc, p,
                        label1="qcent", label2="comm", module_name=mod, standalone=True,
                    )
                    return _finalize_snipe_result(
                        domain="algebras",
                        claim=claim,
                        counterexample={
                            "algebra": alg_name,
                            "dim": tensor.dim,
                            "prime": p,
                            "dim_QCent": q_d,
                            "dim_Comm": c_d,
                        },
                        lean_code=code,
                        theorems=thms,
                        module_name=mod,
                        out_lean=out_lean,
                        verify_lean=verify_lean,
                        verify_dir=verify_dir,
                        checked_count=checked,
                        t0_ns=t0_ns,
                    )
        else:
            raise ValueError(
                f"Unknown algebra claim {claim!r}. Supported: all_h2_unobstructed, "
                "h2_ce_torsion_free, qcent_eq_comm."
            )

    return {
        "refuted": False,
        "domain": "algebras",
        "claim": claim,
        "checked_candidates": checked,
        "elapsed_ms": int((time.perf_counter_ns() - t0_ns) // 1_000_000),
    }


def snipe_conjecture(
    claim: str,
    *,
    domain: str = "graphs",
    expr: str | None = None,
    min_n: int = 2,
    max_n: int = 5,
    max_edges: int | None = None,
    primes: Sequence[int] = (2, 3, 5, 7),
    algebras: Sequence[IntegralStructureTensor] | None = None,
    algebra_files: Sequence[Path] = (),
    module_name: str | None = None,
    out_lean: Path | None = None,
    verify_lean: bool = False,
    verify_dir: Path | None = None,
    paranoid: bool = False,
    backend: str = "flint",
) -> dict[str, Any]:
    """Run the Necropotence v0.2 -> `nilplie certify` auto-refutation pipe.

    Sweeps small objects in `domain` (`"graphs"`, `"hypergraphs"`, or `"algebras"`) across
    `primes`, and on the FIRST counterexample emits a standalone zero-dep Lean 4.36.0
    certificate (and optionally builds & audits it with standalone `lean -o` + `LEAN_PATH`
    + `leanchecker --fresh`, plus multi-kernel replay when `paranoid=True`).

    When `backend="blood"` on a supported claim, `nilplie-blood` acts strictly as an
    untrusted screener; every `HIT` and `OVERFLOW` is re-verified in Python + FLINT
    before reporting `REFUTED` or emitting any Lean 4 certificate.
    """
    if backend not in ("flint", "blood"):
        raise ValueError(f"Unknown backend {backend!r}; choose from 'flint', 'blood'.")
    t0_ns = time.perf_counter_ns()
    blood_meta: dict[str, Any] = {}
    if domain == "graphs":
        if backend == "blood" and expr is None:
            from nilplie.blood_bridge import (
                SUPPORTED_BLOOD_GRAPH_CLAIMS,
                screen_with_blood,
            )

            if claim in SUPPORTED_BLOOD_GRAPH_CLAIMS:
                candidates: list[tuple[int, str, list[tuple[int, int]]]] = []
                for n in range(min_n, max_n + 1):
                    for g6, edges in stream_geng(n):
                        candidates.append((n, g6, edges))
                by_g6 = {g6: (n, edges) for n, g6, edges in candidates}
                scr = screen_with_blood(claim, [g6 for _, g6, _ in candidates], primes)
                if scr.screened_count != len(candidates):
                    raise RuntimeError(
                        f"nilplie-blood screener count mismatch: screened={scr.screened_count}, "
                        f"expected={len(candidates)}"
                    )
                blood_meta = {
                    "backend": "blood",
                    "blood_screened": scr.screened_count,
                    "blood_hits": len(scr.hits),
                    "blood_overflows": len(scr.overflows),
                    "blood_errors": len(scr.errors),
                    "blood_elapsed_ms": scr.elapsed_ms,
                }
                # Zero-TCB re-verification queue: every HIT, OVERFLOW, and ERROR goes through exact FLINT
                recheck_ids = (
                    [str(r["id"]) for r in scr.hits]
                    + [str(r["id"]) for r in scr.overflows]
                    + [str(r["id"]) for r in scr.errors]
                )
                seen_ids: set[str] = set()
                for gid in recheck_ids:
                    if gid in seen_ids or gid not in by_g6:
                        continue
                    seen_ids.add(gid)
                    n, edges = by_g6[gid]
                    model = from_graph(n, edges, name=gid)
                    if claim == "qcent_eq_comm":
                        for p in primes:
                            if p < 2:
                                continue
                            q_d = qcent_dim(model.tensor, p=p)
                            c_d = comm_dim(model.tensor, p=p)
                            if q_d != c_d:
                                q_nc, q_rows = operator_linear_system(model.tensor, "QCent")
                                c_nc, c_rows = operator_linear_system(model.tensor, "Comm")
                                mod = module_name or f"RefuteQCentEqComm_n{n}_p{p}"
                                code, thms = emit_mod_p_nullity_diff_cert(
                                    q_rows, q_nc, c_rows, c_nc, p,
                                    label1="qcent", label2="comm", module_name=mod, standalone=True,
                                )
                                res = _finalize_snipe_result(
                                    domain="graphs",
                                    claim=claim,
                                    counterexample={
                                        "graph6": gid,
                                        "n": n,
                                        "m": model.m,
                                        "edges": [list(e) for e in edges],
                                        "prime": p,
                                        "dim_QCent": q_d,
                                        "dim_Comm": c_d,
                                    },
                                    lean_code=code,
                                    theorems=thms,
                                    module_name=mod,
                                    out_lean=out_lean,
                                    verify_lean=False,
                                    verify_dir=verify_dir,
                                    checked_count=scr.screened_count,
                                    t0_ns=t0_ns,
                                )
                                res.update(blood_meta)
                                if verify_lean and res.get("refuted"):
                                    res["lean_verification"] = verify_lean_cert_code(
                                        str(res["lean_code"]),
                                        list(res["theorems"]),
                                        work_dir=verify_dir,
                                        module_name=str(res["module_name"]),
                                        paranoid=paranoid,
                                    )
                                    res["elapsed_ms"] = int((time.perf_counter_ns() - t0_ns) // 1_000_000)
                                return res
                    elif claim == "bider_skew_eq_alt":
                        for p in primes:
                            if p < 2:
                                continue
                            bd = bider_dims(model.tensor, p=p)
                            if bd["Bider_skew"] != bd["Bider_alt"]:
                                s_nc, s_rows = operator_linear_system(model.tensor, "Bider_skew")
                                a_nc, a_rows = operator_linear_system(model.tensor, "Bider_alt")
                                mod = module_name or f"RefuteBiderSkewEqAlt_n{n}_p{p}"
                                code, thms = emit_mod_p_nullity_diff_cert(
                                    s_rows, s_nc, a_rows, a_nc, p,
                                    label1="bider_skew", label2="bider_alt", module_name=mod, standalone=True,
                                )
                                res = _finalize_snipe_result(
                                    domain="graphs",
                                    claim=claim,
                                    counterexample={
                                        "graph6": gid,
                                        "n": n,
                                        "m": model.m,
                                        "edges": [list(e) for e in edges],
                                        "prime": p,
                                        "dim_Bider_skew": bd["Bider_skew"],
                                        "dim_Bider_alt": bd["Bider_alt"],
                                    },
                                    lean_code=code,
                                    theorems=thms,
                                    module_name=mod,
                                    out_lean=out_lean,
                                    verify_lean=False,
                                    verify_dir=verify_dir,
                                    checked_count=scr.screened_count,
                                    t0_ns=t0_ns,
                                )
                                res.update(blood_meta)
                                if verify_lean and res.get("refuted"):
                                    res["lean_verification"] = verify_lean_cert_code(
                                        str(res["lean_code"]),
                                        list(res["theorems"]),
                                        work_dir=verify_dir,
                                        module_name=str(res["module_name"]),
                                        paranoid=paranoid,
                                    )
                                    res["elapsed_ms"] = int((time.perf_counter_ns() - t0_ns) // 1_000_000)
                                return res
                    elif claim in ("h2_ce_wneg2_torsion_free", "h2_ce_wneg2_char2_free"):
                        h2_z = ce_h2_adjoint_graded(model, weight=-2, p=None, with_snf=True)
                        tprimes = list(h2_z["torsion_primes"])  # type: ignore[arg-type]
                        hit_primes = (
                            [p for p in tprimes if p == 2]
                            if claim == "h2_ce_wneg2_char2_free"
                            else [p for p in tprimes if (not primes or p in primes)]
                        )
                        if hit_primes:
                            p_hit = hit_primes[0]
                            h2_p = int(ce_h2_adjoint_graded(model, weight=-2, p=p_hit)["dim"])  # type: ignore[arg-type]
                            mod = module_name or f"RefuteH2Neg2Torsion_n{n}_p{p_hit}"
                            code, thms = emit_graph_h2_neg2_torsion_cert(
                                model, module_name=mod, prime=p_hit, standalone=True
                            )
                            res = _finalize_snipe_result(
                                domain="graphs",
                                claim=claim,
                                counterexample={
                                    "graph6": gid,
                                    "n": n,
                                    "m": model.m,
                                    "edges": [list(e) for e in edges],
                                    "prime": p_hit,
                                    "dim_H2_neg2_Q": int(h2_z["dim"]),  # type: ignore[arg-type]
                                    "dim_H2_neg2_Fp": h2_p,
                                    "torsion_primes": tprimes,
                                },
                                lean_code=code,
                                theorems=thms,
                                module_name=mod,
                                out_lean=out_lean,
                                verify_lean=False,
                                verify_dir=verify_dir,
                                checked_count=scr.screened_count,
                                t0_ns=t0_ns,
                            )
                            res.update(blood_meta)
                            if verify_lean and res.get("refuted"):
                                res["lean_verification"] = verify_lean_cert_code(
                                    str(res["lean_code"]),
                                    list(res["theorems"]),
                                    work_dir=verify_dir,
                                    module_name=str(res["module_name"]),
                                    paranoid=paranoid,
                                )
                                res["elapsed_ms"] = int((time.perf_counter_ns() - t0_ns) // 1_000_000)
                            return res
                return {
                    "refuted": False,
                    "domain": "graphs",
                    "claim": claim,
                    "checked_candidates": scr.screened_count,
                    "elapsed_ms": int((time.perf_counter_ns() - t0_ns) // 1_000_000),
                    **blood_meta,
                }
        res = _snipe_graphs(
            claim,
            expr=expr,
            min_n=min_n,
            max_n=max_n,
            primes=primes,
            module_name=module_name,
            out_lean=out_lean,
            verify_lean=False,
            verify_dir=verify_dir,
            t0_ns=t0_ns,
        )
    elif domain == "hypergraphs":
        res = _snipe_hypergraphs(
            claim,
            min_n=min_n,
            max_n=max_n,
            max_edges=max_edges,
            module_name=module_name,
            out_lean=out_lean,
            verify_lean=False,
            verify_dir=verify_dir,
            t0_ns=t0_ns,
        )
    elif domain == "algebras":
        alg_list: list[IntegralStructureTensor] = []
        if algebras is not None:
            alg_list.extend(algebras)
        for fpath in algebra_files:
            alg_list.append(load_algebra_file(Path(fpath)))
        if not alg_list:
            alg_list = _default_algebra_library()
        res = _snipe_algebras(
            claim,
            algebras=alg_list,
            primes=primes,
            module_name=module_name,
            out_lean=out_lean,
            verify_lean=False,
            verify_dir=verify_dir,
            t0_ns=t0_ns,
        )
    else:
        raise ValueError(f"Unknown domain {domain!r}; choose from 'graphs', 'hypergraphs', 'algebras'.")

    if verify_lean and res.get("refuted"):
        res["lean_verification"] = verify_lean_cert_code(
            str(res["lean_code"]),
            list(res["theorems"]),
            work_dir=verify_dir,
            module_name=str(res["module_name"]),
            paranoid=paranoid,
        )
        res["elapsed_ms"] = int((time.perf_counter_ns() - t0_ns) // 1_000_000)
    res.setdefault("backend", "flint")
    return res


# =====================================================================
# Track 2.2: Parametric Family Sweeper & REFUTATION_BUNDLE/ Emitter
# =====================================================================


def _serialize_family_witness(member: FamilyMember, claim: str, eval_res: dict[str, Any]) -> dict[str, Any]:
    entries = [[*key, int(val)] for key, val in sorted(member.tensor.entries.items()) if int(val) != 0]
    payload: dict[str, Any] = {
        "family": member.family,
        "variety": member.variety,
        "name": member.name,
        "claim": claim,
        "n": member.n,
        "k": member.k,
        "prime": member.p,
        "entries": entries,
        "details": eval_res.get("details", {}),
    }
    if member.omega is not None:
        payload["omega"] = list(member.omega)
    if member.super_tensor is not None:
        payload["parities"] = list(member.super_tensor.parities)
    if "target" in eval_res:
        payload["target_dim"] = int(eval_res["target"])
    return payload


def _run_independent_family_verifier(witness_payload: dict[str, Any]) -> dict[str, Any]:
    """Cross-check a family counterexample in a subprocess running ONLY Python stdlib
    (`independent_verifier.py` directly by script path, zero `nilplie`/`flint` imports).
    """
    verifier_path = Path(__file__).resolve().parent / "necropotence" / "independent_verifier.py"
    res = subprocess.run(
        [
            sys.executable,
            str(verifier_path),
            "replay",
            "--target",
            "verify_family",
            "--payload",
            json.dumps(witness_payload, sort_keys=True, separators=(",", ":")),
        ],
        capture_output=True,
        text=True,
        timeout=60,
        check=False,
    )
    if res.returncode != 0:
        raise RuntimeError(f"independent_verifier.py failed (rc={res.returncode}): {res.stderr.strip()}")
    return json.loads(res.stdout)


def _render_standalone_reproduce_script(witness_payload: dict[str, Any]) -> str:
    """Emit a self-contained 100% Python stdlib `reproduce_standalone.py` script embedding
    the exact witness and standalone verifier logic (zero `nilplie` or `flint` dependency).
    """
    verifier_src = (Path(__file__).resolve().parent / "necropotence" / "independent_verifier.py").read_text(
        encoding="utf-8"
    )
    # Strip the CLI `def main` tail so we can append a direct witness.json runner cleanly
    marker = "\ndef main("
    core_src = verifier_src.split(marker)[0] if marker in verifier_src else verifier_src
    header = (
        '"""Standalone zero-dependency Python stdlib refutation reproducer (generated by nilplie v0.4.0).\n\n'
        "Runs with bare Python 3.10+ (zero nilplie, zero flint, zero numpy) and exits 0 iff the\n"
        "counterexample witness in `witness.json` passes every defining axiom and refutation check.\n"
        '"""\n\n'
    )
    runner = """

def _run_bundle_replay() -> int:
    from pathlib import Path

    wpath = Path(__file__).resolve().parent / "witness.json"
    data = json.loads(wpath.read_text(encoding="utf-8"))
    witnesses = data.get("witnesses", [data])
    all_ok = True
    reports = []
    for w in witnesses:
        rep = verify_family_witness_standalone(w)
        reports.append(rep)
        if not rep.get("verified", False):
            all_ok = False
    print(json.dumps({"all_verified": all_ok, "reports": reports}, indent=2, sort_keys=True))
    return 0 if all_ok else 1


if __name__ == "__main__":
    raise SystemExit(_run_bundle_replay())
"""
    # Avoid duplicating module docstring from independent_verifier.py
    body = core_src
    if body.startswith('"""'):
        end_doc = body.find('"""', 3)
        if end_doc != -1:
            body = body[end_doc + 3 :].lstrip("\n")
    _ = witness_payload  # referenced via sibling witness.json
    return header + body + runner


def _emit_family_lean_cert(
    member: FamilyMember,
    claim: str,
    eval_res: dict[str, Any],
    module_name: str,
) -> tuple[str, list[str]]:
    if eval_res["cert_kind"] == "nullity_diff":
        return emit_mod_p_nullity_diff_cert(
            eval_res["rows1"],
            int(eval_res["ncols1"]),
            eval_res["rows2"],
            int(eval_res["ncols2"]),
            member.p,
            label1=str(eval_res["label1"]).lower(),
            label2=str(eval_res["label2"]).lower(),
            module_name=module_name,
            standalone=True,
        )
    if eval_res["cert_kind"] == "nullity_ne_target":
        return emit_mod_p_nullity_ne_target_cert(
            eval_res["rows1"],
            int(eval_res["ncols1"]),
            member.p,
            int(eval_res["target"]),
            label=str(eval_res["label1"]).lower(),
            module_name=module_name,
            standalone=True,
        )
    raise ValueError(f"Unsupported cert_kind {eval_res.get('cert_kind')!r} for claim {claim!r}.")


def _sanitize_ident(raw: str) -> str:
    return "".join(ch if ch.isalnum() else "_" for ch in raw).strip("_")


def snipe_family(
    family: str,
    claim: str,
    *,
    min_n: int = 4,
    max_n: int = 10,
    arities: Sequence[int] = (2, 3, 4),
    primes: Sequence[int] = (2, 3, 5, 7),
    all_arities: bool = False,
    module_name: str | None = None,
    out_lean: Path | None = None,
    bundle_dir: Path | None = None,
    verify_lean: bool = False,
    verify_dir: Path | None = None,
    paranoid: bool = False,
) -> dict[str, Any]:
    """Track 2.2 Symbolic Dimension-Family Sweeper (`nilplie snipe --family`).

    1. Sweeps `iter_parametric_family(family, ...)` in strict lexicographic `(n, k, p)` order.
    2. Cross-checks every counterexample via the zero-FLINT stdlib `independent_verifier.py`.
    3. Auto-emits a pure-kernel zero-dep Lean 4.36.0 refutation certificate (optionally live-verified
       with `lake build` + 3-axiom check + `leanchecker --fresh`).
    4. When `bundle_dir` is set, writes a self-contained `REFUTATION_BUNDLE/` containing:
       `witness.json`, `reproduce_standalone.py`, `<Module>.lean`, and `VERIFY.log`.
    """
    t0_ns = time.perf_counter_ns()
    checked = 0
    found_witnesses: list[dict[str, Any]] = []
    found_arities: set[int] = set()
    primary_code = ""
    primary_theorems: list[str] = []
    primary_mod = ""
    extra_lean_files: list[tuple[str, str, list[str]]] = []

    for member in iter_parametric_family(family, min_n=min_n, max_n=max_n, arities=arities, primes=primes):
        if all_arities and member.k in found_arities:
            continue
        checked += 1
        ev = evaluate_family_claim(member, claim)
        if not ev["variety_axiom_ok"]:
            raise RuntimeError(f"Family member {member.name} failed its own variety axiom over F_{member.p}!")
        if ev["holds"]:
            continue

        w_payload = _serialize_family_witness(member, claim, ev)
        ind_rep = _run_independent_family_verifier(w_payload)
        if not ind_rep.get("verified", False):
            raise RuntimeError(f"Independent stdlib verifier disagreed on {member.name} (p={member.p}): {ind_rep}")
        w_payload["independent_verifier"] = ind_rep

        mod = (
            module_name
            if (module_name is not None and not found_witnesses)
            else f"Refute_{_sanitize_ident(claim)}_{_sanitize_ident(member.name)}_p{member.p}"
        )
        code, thms = _emit_family_lean_cert(member, claim, ev, mod)
        w_payload["lean_module"] = mod
        w_payload["lean_theorems"] = thms

        if not found_witnesses:
            primary_code = code
            primary_theorems = thms
            primary_mod = mod
        extra_lean_files.append((mod, code, thms))
        found_witnesses.append(w_payload)
        found_arities.add(member.k)

        if not all_arities:
            break

    if not found_witnesses:
        return {
            "refuted": False,
            "domain": f"family:{family}",
            "family": family,
            "claim": claim,
            "checked_candidates": checked,
            "elapsed_ms": int((time.perf_counter_ns() - t0_ns) // 1_000_000),
        }

    if out_lean is not None:
        out_lean.parent.mkdir(parents=True, exist_ok=True)
        out_lean.write_text(primary_code, encoding="utf-8", newline="\n")

    lean_verification: dict[str, object] | None = None
    if verify_lean:
        lean_verification = verify_lean_cert_code(
            primary_code,
            primary_theorems,
            work_dir=verify_dir,
            module_name=primary_mod,
            paranoid=paranoid,
        )

    bundle_manifest: dict[str, Any] | None = None
    if bundle_dir is not None:
        bdir = Path(bundle_dir)
        bdir.mkdir(parents=True, exist_ok=True)

        # Write Lean certificate file(s)
        lean_paths: list[str] = []
        for mod_i, code_i, _ in extra_lean_files:
            lp = bdir / f"{mod_i}.lean"
            lp.write_text(code_i, encoding="utf-8", newline="\n")
            lean_paths.append(lp.name)

        # Write standalone stdlib reproducer
        repro_path = bdir / "reproduce_standalone.py"
        repro_path.write_text(_render_standalone_reproduce_script(found_witnesses[0]), encoding="utf-8", newline="\n")

        # Write witness.json with exact SHA-256 of emitted Lean files
        lean_hashes = {
            name: hashlib.sha256((bdir / name).read_bytes()).hexdigest()
            for name in lean_paths
        }
        witness_doc = {
            "schema": "nilplie_refutation_bundle_v040",
            "family": family,
            "claim": claim,
            "witness_count": len(found_witnesses),
            "witnesses": found_witnesses,
            "lean_certificates": lean_hashes,
        }
        w_path = bdir / "witness.json"
        w_path.write_text(json.dumps(witness_doc, indent=2, sort_keys=True) + "\n", encoding="utf-8", newline="\n")

        # Execute reproduce_standalone.py and record full VERIFY.log
        repro_run = subprocess.run(
            [sys.executable, str(repro_path)],
            capture_output=True,
            text=True,
            timeout=60,
            check=False,
        )
        if repro_run.returncode != 0:
            raise RuntimeError(f"Standalone bundle reproducer failed: {repro_run.stderr.strip()}")

        log_lines = [
            "=== nilplie v0.4.0 REFUTATION_BUNDLE VERIFICATION LOG ===",
            f"family: {family}",
            f"claim: {claim}",
            f"witness_count: {len(found_witnesses)}",
            f"standalone_reproducer_rc: {repro_run.returncode}",
            "--- reproduce_standalone.py stdout ---",
            repro_run.stdout.strip(),
            "--- Lean 4 certificate verification ---",
            json.dumps(lean_verification, indent=2, sort_keys=True) if lean_verification else "skipped (--verify-lean not set)",
        ]
        log_path = bdir / "VERIFY.log"
        log_path.write_text("\n".join(log_lines) + "\n", encoding="utf-8", newline="\n")

        bundle_manifest = {
            "bundle_dir": str(bdir),
            "witness_json": str(w_path),
            "reproduce_standalone": str(repro_path),
            "lean_files": [str(bdir / nm) for nm in lean_paths],
            "verify_log": str(log_path),
            "standalone_replay_ok": repro_run.returncode == 0,
        }

    return {
        "refuted": True,
        "domain": f"family:{family}",
        "family": family,
        "claim": claim,
        "checked_candidates": checked,
        "counterexample": found_witnesses[0],
        "all_witnesses": found_witnesses,
        "module_name": primary_mod,
        "theorems": primary_theorems,
        "out_lean": str(out_lean) if out_lean is not None else None,
        "lean_code": primary_code,
        "lean_verification": lean_verification,
        "refutation_bundle": bundle_manifest,
        "elapsed_ms": int((time.perf_counter_ns() - t0_ns) // 1_000_000),
    }
