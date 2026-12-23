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

    # --- Subcommand 3: doctor (external tool & sandbox discovery) ---
    sub.add_parser("doctor", help="Inspect Lean toolchain, 5-kernel binaries, CaDiCaL, and WSL2 sandbox status.")

    # --- Subcommand 4: bench (stratified velocity benchmark suite) ---
    bench_p = sub.add_parser("bench", help="Run stratified T0/T1 velocity benchmarks or diff JSONL baselines.")
    bench_p.add_argument("bench_args", nargs=argparse.REMAINDER, help="Arguments forwarded to scripts/run_bench.py.")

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

    return 1


if __name__ == "__main__":
    raise SystemExit(main())
