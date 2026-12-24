"""Unified `nilplie` CLI (`nilplie certify` + `nilplie snipe` auto-refutation pipe).

Examples:
    nilplie certify --graph "C~" --h2-neg2 --out K4Cert.lean
    nilplie certify --hypergraph "H3:5:0-1-2;0-3-4" --twist-quad 1,2,3,4 --out Sunflower5Cert.lean
    nilplie certify --showcase "C:\\Games\\LIE math\\outputs\\phase3_lean_certs"
    nilplie snipe --domain graphs --claim qcent_eq_comm --out RefuteQCent.lean --verify-lean
    nilplie snipe --domain graphs --expr "dim_QCent == dim_Comm" --primes 2,3 --verify-lean
    nilplie snipe --domain hypergraphs --claim k3_1v3_implies_2v2_trivial --min-n 5 --max-n 5 --verify-lean
    nilplie snipe --domain algebras --claim all_h2_unobstructed --primes 0,2,3 --verify-lean
"""

from __future__ import annotations

import argparse
import contextlib
import json
import sys
from pathlib import Path

from nilplie.certificates import (
    emit_graph_cert_standalone,
    emit_hypergraph_cert_standalone,
    generate_phase3_showcase_project,
)
from nilplie.env_tools import discover_all_tools
from nilplie.families import SUPPORTED_FAMILIES
from nilplie.sniper import snipe_conjecture, snipe_family


def _parse_int_tuple(raw: str, expected_len: int) -> tuple[int, ...]:
    parts = [int(x.strip()) for x in raw.split(",") if x.strip()]
    if len(parts) != expected_len:
        raise ValueError(f"Expected {expected_len} comma-separated integers, got {raw!r}.")
    return tuple(parts)


def _parse_int_list(raw: str) -> list[int]:
    return [int(x.strip()) for x in raw.split(",") if x.strip()]


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(prog="nilplie", description="nilplie exact integral tensor & Lean 4 CLI.")
    sub = parser.add_subparsers(dest="cmd", required=True)

    # --- Subcommand 1: certify ---
    cert_p = sub.add_parser("certify", help="Emit pure-kernel zero-dep Lean 4 certificates (zero native_decide).")
    src = cert_p.add_mutually_exclusive_group(required=True)
    src.add_argument("--graph", type=str, help="graph6 string for a binary Dani-Mainkar graph Lie algebra.")
    src.add_argument("--hypergraph", type=str, help="Canonical k=3 hypergraph spec (e.g. 'H3:5:0-1-2;0-3-4').")
    src.add_argument("--showcase", type=Path, help="Output directory for the full Phase 3 Lean 4 Lake showcase project.")

    cert_p.add_argument("--out", type=Path, default=None, help="Output .lean file path (for --graph / --hypergraph).")
    cert_p.add_argument("--module-name", type=str, default=None, help="Lean namespace suffix.")
    cert_p.add_argument("--twist-quad", type=str, default=None, help="4 comma-separated vertices for P_d twist.")
    cert_p.add_argument("--twist-sextuple", type=str, default=None, help="6 comma-separated vertices for 2K3^(3) twist.")
    cert_p.add_argument("--twist-d", type=int, default=2, help="Integer twist parameter d >= 1 (default: 2).")
    cert_p.add_argument("--h2-neg2", action="store_true", help="Also emit Track 2 ExtendedSNF cert for H^2_CE_{-2}.")
    cert_p.add_argument("--prime", type=int, default=3, help="Prime p for H^2_CE_{-2} torsion summary (default: 3).")

    # --- Subcommand 2: snipe (Necropotence v0.2 -> nilplie certify auto-refutation pipe) ---
    snipe_p = sub.add_parser(
        "snipe",
        help="Auto-refutation pipe: sweep graphs/hypergraphs/algebras and emit a verified Lean 4 counterexample.",
    )
    snipe_p.add_argument(
        "--domain",
        choices=("graphs", "hypergraphs", "algebras"),
        default="graphs",
        help="Search domain (default: graphs; ignored when --family is set).",
    )
    snipe_p.add_argument(
        "--family",
        choices=SUPPORTED_FAMILIES,
        default=None,
        help="Parametric symbolic dimension family to sweep lexicographically in (n, k, p).",
    )
    snipe_p.add_argument(
        "--arities",
        type=str,
        default="2,3,4",
        help="Comma-separated arities k to sweep for --family (default: 2,3,4).",
    )
    snipe_p.add_argument(
        "--all-arities",
        action="store_true",
        help="With --family, collect the minimal counterexample for every arity in --arities.",
    )
    snipe_p.add_argument(
        "--bundle-dir",
        type=Path,
        default=None,
        help="With --family, emit a standalone REFUTATION_BUNDLE/ (witness.json, reproduce_standalone.py, .lean, VERIFY.log).",
    )
    claim_grp = snipe_p.add_mutually_exclusive_group(required=False)
    claim_grp.add_argument(
        "--claim",
        type=str,
        help=(
            "Built-in conjecture name. Graphs: qcent_eq_comm, bider_skew_eq_alt, "
            "h2_ce_wneg2_torsion_free, h2_ce_wneg2_char2_free, all_h2_unobstructed. "
            "Hypergraphs: k3_1v3_implies_2v2_trivial, k3_all7_snf_rigid. "
            "Algebras: all_h2_unobstructed, h2_ce_torsion_free, qcent_eq_comm."
        ),
    )
    claim_grp.add_argument(
        "--expr",
        type=str,
        help='Safe integer/boolean graph predicate expression (e.g. "dim_QCent == dim_Comm").',
    )
    snipe_p.add_argument(
        "--batch",
        type=str,
        default=None,
        help="Warm-worker batch mode: read JSONL conjecture requests from FILE or `-` (stdin) and stream JSONL results.",
    )
    snipe_p.add_argument("--min-n", type=int, default=2, help="Minimum vertex count (default: 2).")
    snipe_p.add_argument("--max-n", type=int, default=5, help="Maximum vertex count (default: 5).")
    snipe_p.add_argument("--max-edges", type=int, default=None, help="Optional edge cap for hypergraph sweeps.")
    snipe_p.add_argument(
        "--primes",
        type=str,
        default="2,3,5,7",
        help="Comma-separated characteristics to sweep; include 0 for Z/Q (default: 2,3,5,7).",
    )
    snipe_p.add_argument(
        "--algebra-file",
        type=Path,
        action="append",
        default=[],
        help="Optional GAP (.g), Magma (.m), or JSON (.json) algebra file (repeatable).",
    )
    snipe_p.add_argument("--out", type=Path, default=None, help="Output standalone .lean certificate path.")
    snipe_p.add_argument("--module-name", type=str, default=None, help="Lean module / namespace name.")
    snipe_p.add_argument(
        "--verify-lean",
        action="store_true",
        help="Run standalone `lean -o` + 3-axiom audit + `leanchecker --fresh` on the emitted refutation cert.",
    )
    snipe_p.add_argument(
        "--paranoid",
        action="store_true",
        help="With --verify-lean, also run external multi-kernel replay (leanchecker-paranoid, nanoda_bin, con-leche, con-ron).",
    )
    snipe_p.add_argument(
        "--verify-dir",
        type=Path,
        default=None,
        help="Optional persistent Lake project directory for --verify-lean.",
    )
    snipe_p.add_argument(
        "--slean-bin",
        type=Path,
        default=None,
        help="Opt-in isolated slean bin directory for `lean` and `leanexport` ONLY (all 5 seal kernels remain pinned to stock Lean).",
    )
    snipe_p.add_argument(
        "--backend",
        choices=("flint", "blood"),
        default="flint",
        help="Screener backend for `nilplie snipe` (default: flint; `blood` uses zero-TCB screening + FLINT re-verification).",
    )

    # --- Subcommand 3: doctor (external tool & sandbox discovery) ---
    sub.add_parser("doctor", help="Inspect Lean toolchain, 5-kernel binaries, CaDiCaL, and WSL2 sandbox status.")

    # --- Subcommand 4: bench (stratified velocity benchmark suite) ---
    bench_p = sub.add_parser("bench", help="Run stratified T0/T1 velocity benchmarks or diff JSONL baselines.")
    bench_p.add_argument("bench_args", nargs=argparse.REMAINDER, help="Arguments forwarded to scripts/run_bench.py.")

    # --- Subcommand 5: audit-supply-chain (CVE-2026-72844 & static Lean escape scanner) ---
    sc_p = sub.add_parser(
        "audit-supply-chain",
        help="Audit a Lean repo/directory for CVE-2026-72844 toolchain floor and escape/metaprogram tokens.",
    )
    sc_p.add_argument("repo_dir", type=Path, help="Repository or directory to scan.")
    sc_p.add_argument("--mode", choices=("production", "untrusted_intake"), default="untrusted_intake")
    sc_p.add_argument("--json", dest="as_json", action="store_true", help="Print JSON report.")

    # --- Subcommand 6: export-palomar (formalization.yaml v0.4 & Challenge/Solution bundle) ---
    pal_p = sub.add_parser(
        "export-palomar",
        help="Export a TSMD v1.5 claim or standalone cert into a Palomar v0.4 bundle.",
    )
    pal_p.add_argument("palomar_args", nargs=argparse.REMAINDER, help="Arguments forwarded to nilplie.palomar_export.")

    # --- Subcommand 7: certify-sat (zero-dep, choice-free RUP Lean 4 UNSAT certs) ---
    sat_p = sub.add_parser(
        "certify-sat",
        help="Emit zero-dep, choice-free RUP-only Lean 4.36.0 UNSAT certificates.",
    )
    sat_src = sat_p.add_mutually_exclusive_group(required=True)
    sat_src.add_argument("--order3-i3", action="store_true", help="Certify I_3^(3) order-3 slice rank >= 3.")
    sat_src.add_argument("--crossing", nargs=3, type=int, metavar=("N", "R", "S"), help="Certify S_n (r, s) UNSAT.")
    sat_src.add_argument("--cnf", type=Path, help="Path to DIMACS CNF file (pair with --lrat).")
    sat_p.add_argument("--lrat", type=Path, default=None, help="Path to ASCII RUP-only LRAT proof file.")
    sat_p.add_argument(
        "--symmetry",
        choices=("lex", "none", "rref", "full"),
        default="lex",
        help="Symmetry-breaking mode for --crossing (default: lex).",
    )
    sat_p.add_argument("--out", type=Path, default=None, help="Output standalone .lean file path.")
    sat_p.add_argument("--module-name", type=str, default=None, help="Lean namespace / module name.")
    sat_p.add_argument("--verify-lean", action="store_true", help="Compile & check with standalone lean -o.")
    sat_p.add_argument("--paranoid", action="store_true", help="Run 5-kernel parallel replay when verifying.")

    # --- Subcommand 8: certify-poly (zero-axiom Hilbert Nullstellensatz & ideal membership certs) ---
    poly_p = sub.add_parser(
        "certify-poly",
        help="Emit zero-axiom, 5/5-paranoid-kernel Lean 4.36.0 Hilbert Nullstellensatz / ideal membership certs.",
    )
    poly_src = poly_p.add_mutually_exclusive_group(required=True)
    poly_src.add_argument("--system", type=Path, help="Path to JSON system file with vars, polys, optional target/prime.")
    poly_src.add_argument(
        "--preset",
        choices=("circle_line_disjoint", "mod2_only_inconsistent", "mod3_only_inconsistent", "deformation_sq_obstruction"),
        help="Built-in preset polynomial system.",
    )
    poly_p.add_argument("--target", type=str, default=None, help="Target polynomial expression (switches to ideal membership).")
    poly_p.add_argument("--prime", type=int, default=None, help="Characteristic 0 (ZZ) or prime p >= 2.")
    poly_p.add_argument("--max-deg", type=int, default=6, help="Maximum Macaulay total degree (default: 6).")
    poly_p.add_argument("--out", type=Path, default=None, help="Output standalone .lean file path.")
    poly_p.add_argument("--module-name", type=str, default=None, help="Lean namespace / module name.")
    poly_p.add_argument("--verify-lean", action="store_true", help="Compile & check with standalone lean -o.")
    poly_p.add_argument("--paranoid", action="store_true", help="Run 5-kernel parallel replay when verifying.")

    args = parser.parse_args(argv)

    if args.cmd == "certify":
        if args.showcase is not None:
            info = generate_phase3_showcase_project(args.showcase)
            print(json.dumps(info, indent=2))
            return 0

        if args.out is None:
            parser.error("--out <Cert.lean> is required with --graph or --hypergraph.")

        t_quad = _parse_int_tuple(args.twist_quad, 4) if args.twist_quad else None
        t_sext = _parse_int_tuple(args.twist_sextuple, 6) if args.twist_sextuple else None
        mod_name = args.module_name or args.out.stem

        if args.graph is not None:
            code, thms = emit_graph_cert_standalone(
                args.graph,
                twist_quad=t_quad,  # type: ignore[arg-type]
                twist_d=args.twist_d,
                include_h2_neg2=args.h2_neg2,
                prime=args.prime,
                module_name=mod_name,
            )
        else:
            code, thms = emit_hypergraph_cert_standalone(
                args.hypergraph,
                twist_quad=t_quad,  # type: ignore[arg-type]
                twist_sextuple=t_sext,  # type: ignore[arg-type]
                twist_d=args.twist_d,
                module_name=mod_name,
            )

        args.out.parent.mkdir(parents=True, exist_ok=True)
        args.out.write_text(code, encoding="utf-8", newline="\n")
        print(json.dumps({"out": str(args.out), "theorems": thms}, indent=2))
        return 0

    if args.cmd == "snipe":
        if getattr(args, "slean_bin", None) is not None:
            import os

            os.environ["NILPLIE_SLEAN_BIN_DIR"] = str(args.slean_bin.resolve())
        if args.batch is not None:
            with contextlib.ExitStack() as stack:
                stream = (
                    sys.stdin
                    if args.batch == "-"
                    else stack.enter_context(Path(args.batch).open("r", encoding="utf-8"))
                )
                for raw_line in stream:
                    line = raw_line.strip()
                    if not line:
                        continue
                    req = json.loads(line)
                    if req.get("family") is not None:
                        res = snipe_family(
                            str(req["family"]),
                            str(req["claim"]),
                            min_n=int(req.get("min_n", args.min_n)),
                            max_n=int(req.get("max_n", args.max_n)),
                            arities=list(req.get("arities", _parse_int_list(args.arities))),
                            primes=list(req.get("primes", _parse_int_list(args.primes))),
                            all_arities=bool(req.get("all_arities", args.all_arities)),
                            module_name=req.get("module_name"),
                            out_lean=Path(req["out"]) if req.get("out") else None,
                            bundle_dir=Path(req["bundle_dir"]) if req.get("bundle_dir") else None,
                            verify_lean=bool(req.get("verify_lean", args.verify_lean)),
                            verify_dir=Path(req["verify_dir"]) if req.get("verify_dir") else None,
                            paranoid=bool(req.get("paranoid", args.paranoid)),
                        )
                    else:
                        req_expr = req.get("expr")
                        req_claim = "custom" if req_expr is not None else str(req["claim"])
                        res = snipe_conjecture(
                            req_claim,
                            domain=str(req.get("domain", args.domain)),
                            expr=req_expr,
                            min_n=int(req.get("min_n", args.min_n)),
                            max_n=int(req.get("max_n", args.max_n)),
                            max_edges=req.get("max_edges", args.max_edges),
                            primes=list(req.get("primes", _parse_int_list(args.primes))),
                            algebra_files=[Path(p) for p in req.get("algebra_files", [])],
                            module_name=req.get("module_name"),
                            out_lean=Path(req["out"]) if req.get("out") else None,
                            verify_lean=bool(req.get("verify_lean", args.verify_lean)),
                            verify_dir=Path(req["verify_dir"]) if req.get("verify_dir") else None,
                            paranoid=bool(req.get("paranoid", args.paranoid)),
                            backend=str(req.get("backend", args.backend)),
                        )
                    summary = {k: v for k, v in res.items() if k != "lean_code"}
                    if "lean_code" in res:
                        summary["lean_code_bytes"] = len(res["lean_code"].encode("utf-8"))
                    if "id" in req:
                        summary["id"] = req["id"]
                    print(json.dumps(summary), flush=True)
            return 0

        if args.claim is None and args.expr is None:
            parser.error("one of --claim, --expr, or --batch is required for `nilplie snipe`.")

        if args.family is not None:
            if args.expr is not None:
                parser.error("--expr cannot be combined with --family; pass --claim instead.")
            res = snipe_family(
                args.family,
                args.claim,
                min_n=args.min_n,
                max_n=args.max_n,
                arities=_parse_int_list(args.arities),
                primes=_parse_int_list(args.primes),
                all_arities=args.all_arities,
                module_name=args.module_name,
                out_lean=args.out,
                bundle_dir=args.bundle_dir,
                verify_lean=args.verify_lean,
                verify_dir=args.verify_dir,
                paranoid=args.paranoid,
            )
        else:
            claim = "custom" if args.expr is not None else args.claim
            res = snipe_conjecture(
                claim,
                domain=args.domain,
                expr=args.expr,
                min_n=args.min_n,
                max_n=args.max_n,
                max_edges=args.max_edges,
                primes=_parse_int_list(args.primes),
                algebra_files=args.algebra_file,
                module_name=args.module_name,
                out_lean=args.out,
                verify_lean=args.verify_lean,
                verify_dir=args.verify_dir,
                paranoid=args.paranoid,
                backend=args.backend,
            )
        # Strip raw lean_code from JSON stdout so terminal output stays readable
        summary = {k: v for k, v in res.items() if k != "lean_code"}
        if "lean_code" in res:
            summary["lean_code_bytes"] = len(res["lean_code"].encode("utf-8"))
        print(json.dumps(summary, indent=2))
        return 0

    if args.cmd == "doctor":
        print(json.dumps(discover_all_tools().to_dict(), indent=2))
        return 0

    if args.cmd == "bench":
        import importlib.util

        bench_script = Path(__file__).resolve().parents[2] / "scripts" / "run_bench.py"
        spec = importlib.util.spec_from_file_location("nilplie_run_bench", bench_script)
        if spec is None or spec.loader is None:
            raise RuntimeError(f"Unable to load benchmark harness at {bench_script}")
        mod = importlib.util.module_from_spec(spec)
        spec.loader.exec_module(mod)
        return int(mod.main(args.bench_args))

    if args.cmd == "audit-supply-chain":
        from nilplie.supply_chain_guard import audit_directory_supply_chain

        report = audit_directory_supply_chain(args.repo_dir, mode=args.mode)
        if args.as_json:
            print(json.dumps(report.to_dict(), indent=2))
        else:
            status = "PASS" if report.ok else "FAIL"
            total = len(report.hard_blocks) + len(report.metaprogram_flags) + len(report.symlink_violations)
            print(
                f"SUPPLY-CHAIN {status}: {args.repo_dir} "
                f"({total} finding(s): hard_blocks={len(report.hard_blocks)}, "
                f"metaprograms={len(report.metaprogram_flags)}, symlinks={len(report.symlink_violations)})"
            )
            for reason in report.reasons:
                print(f"  - {reason}")
        return 0 if report.ok else 1

    if args.cmd == "export-palomar":
        from nilplie.palomar_export import main as palomar_main

        return int(palomar_main(args.palomar_args))

    if args.cmd == "certify-sat":
        from nilplie.certificates import verify_lean_cert_code
        from nilplie.sat_cert import (
            certify_crossing_prank_slice_lean,
            certify_order3_slice_rank_lb_lean,
            emit_sat_unsat_lean_cert,
            parse_dimacs_cnf,
            parse_lrat_ascii,
            trim_and_renumber_rup_lrat,
            verify_rup_lrat_independent,
        )

        if args.order3_i3:
            i3 = [[[1 if (i == j == k) else 0 for k in range(3)] for j in range(3)] for i in range(3)]
            res = certify_order3_slice_rank_lb_lean(
                i3, 2, module_name=args.module_name or "SatUNSAT_I3_r2", standalone=True
            )
        elif args.crossing is not None:
            n_v, r_v, s_v = args.crossing
            res = certify_crossing_prank_slice_lean(
                n_v, r_v, s_v, symmetry_breaking=args.symmetry, module_name=args.module_name, standalone=True
            )
        else:
            if args.lrat is None:
                parser.error("--lrat is required when using --cnf.")
            _, clauses = parse_dimacs_cnf(args.cnf.read_text(encoding="utf-8"))
            steps = parse_lrat_ascii(args.lrat.read_text(encoding="utf-8"), allow_rat=False)
            trimmed = trim_and_renumber_rup_lrat(clauses, steps)
            indep = verify_rup_lrat_independent(trimmed.clauses, trimmed.actions)
            if not indep["valid"]:
                raise RuntimeError(f"Independent RUP check failed: {indep}")
            mod_name = args.module_name or (args.out.stem if args.out else "SatUNSATCert")
            code, thms = emit_sat_unsat_lean_cert(trimmed, module_name=mod_name, standalone=True)
            res = {
                "module_name": mod_name,
                "theorems": thms,
                "lean_code": code,
                "stats": trimmed.stats,
                "independent_check": indep,
            }

        if args.out is not None:
            args.out.parent.mkdir(parents=True, exist_ok=True)
            args.out.write_text(str(res["lean_code"]), encoding="utf-8", newline="\n")
        lean_ver = None
        if args.verify_lean:
            lean_ver = verify_lean_cert_code(
                str(res["lean_code"]),
                list(res["theorems"]),
                module_name=str(res["module_name"]),
                paranoid=args.paranoid,
            )
        summary = {k: v for k, v in res.items() if k != "lean_code"}
        summary["lean_code_bytes"] = len(str(res["lean_code"]).encode("utf-8"))
        summary["out"] = str(args.out) if args.out is not None else None
        summary["lean_verification"] = lean_ver
        print(json.dumps(summary, indent=2))
        return 0

    if args.cmd == "certify-poly":
        from nilplie.certificates import verify_lean_cert_code
        from nilplie.nullstellensatz import (
            emit_ideal_membership_lean_cert,
            emit_nullstellensatz_lean_cert,
            find_ideal_membership_cert,
            find_nullstellensatz_cert,
            get_preset_system,
            parse_poly_expr,
            verify_nullstellensatz_independent,
        )

        if args.preset is not None:
            spec = get_preset_system(args.preset)
            default_mod = f"Nullstellensatz_{args.preset}"
        else:
            spec = json.loads(args.system.read_text(encoding="utf-8"))
            default_mod = args.system.stem

        var_map: dict[str, int] = {str(k): int(v) for k, v in spec["vars"].items()}
        num_vars = max(var_map.values())
        poly_strs: list[str] = [str(s) for s in spec["polys"]]
        polys = [parse_poly_expr(s, var_map) for s in poly_strs]
        prime = int(args.prime if args.prime is not None else spec.get("prime", 0))
        target_str = args.target if args.target is not None else spec.get("target")
        mod_name = args.module_name or (args.out.stem if args.out else default_mod)

        if target_str is not None:
            target_poly = parse_poly_expr(str(target_str), var_map)
            cert_im = find_ideal_membership_cert(
                target_poly, polys, num_vars=num_vars, max_deg=args.max_deg, p=prime
            )
            if cert_im is None:
                raise RuntimeError(f"No ideal membership certificate found up to degree {args.max_deg}.")
            indep = verify_nullstellensatz_independent(cert_im)
            code, thms = emit_ideal_membership_lean_cert(cert_im, module_name=mod_name, standalone=True)
            cert_meta = {"mode": "ideal_membership", "degree": cert_im.degree, "prime": prime, "scale_c": cert_im.scale_c}
        else:
            cert_ns = find_nullstellensatz_cert(
                polys, num_vars=num_vars, max_deg=args.max_deg, p=prime
            )
            if cert_ns is None:
                raise RuntimeError(f"No Nullstellensatz certificate found up to degree {args.max_deg}.")
            indep = verify_nullstellensatz_independent(cert_ns)
            code, thms = emit_nullstellensatz_lean_cert(cert_ns, module_name=mod_name, standalone=True)
            cert_meta = {"mode": "nullstellensatz", "degree": cert_ns.degree, "prime": prime, "scale_c": cert_ns.scale_c}

        if args.out is not None:
            args.out.parent.mkdir(parents=True, exist_ok=True)
            args.out.write_text(code, encoding="utf-8", newline="\n")
        lean_ver = None
        if args.verify_lean:
            lean_ver = verify_lean_cert_code(
                code, thms, module_name=mod_name, paranoid=args.paranoid
            )
        summary = {
            "module_name": mod_name,
            "theorems": thms,
            **cert_meta,
            "independent_check": indep,
            "lean_code_bytes": len(code.encode("utf-8")),
            "out": str(args.out) if args.out is not None else None,
            "lean_verification": lean_ver,
        }
        print(json.dumps(summary, indent=2))
        return 0

    return 1


if __name__ == "__main__":
    raise SystemExit(main())
