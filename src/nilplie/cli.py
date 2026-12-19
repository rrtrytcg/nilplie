"""Unified `nilplie` CLI (Phase 3 `nilplie certify` + convenience subcommands).

Examples:
    nilplie certify --graph "C~" --h2-neg2 --out K4Cert.lean
    nilplie certify --hypergraph "H3:5:0-1-2;0-3-4" --twist-quad 1,2,3,4 --out Sunflower5Cert.lean
    nilplie certify --showcase "C:\\Games\\LIE math\\outputs\\phase3_lean_certs"
"""

from __future__ import annotations

import argparse
import json
from pathlib import Path

from nilplie.certificates import (
    emit_graph_cert_standalone,
    emit_hypergraph_cert_standalone,
    generate_phase3_showcase_project,
)


def _parse_int_tuple(raw: str, expected_len: int) -> tuple[int, ...]:
    parts = [int(x.strip()) for x in raw.split(",") if x.strip()]
    if len(parts) != expected_len:
        raise ValueError(f"Expected {expected_len} comma-separated integers, got {raw!r}.")
    return tuple(parts)


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(prog="nilplie", description="nilplie exact integral tensor & Lean 4 CLI.")
    sub = parser.add_subparsers(dest="cmd", required=True)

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

    return 1


if __name__ == "__main__":
    raise SystemExit(main())
