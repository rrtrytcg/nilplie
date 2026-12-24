"""Feature #2 tests: Zero-axiom Hilbert Nullstellensatz & scaled ideal membership certs."""

from __future__ import annotations

import json

import pytest

from nilplie.certificates import verify_lean_cert_code
from nilplie.cli import main as cli_main
from nilplie.env_tools import discover_all_tools
from nilplie.nullstellensatz import (
    NullstellensatzCert,
    emit_ideal_membership_lean_cert,
    emit_nullstellensatz_lean_cert,
    find_ideal_membership_cert,
    find_nullstellensatz_cert,
    get_preset_system,
    parse_poly_expr,
    poly_add,
    poly_is_zero,
    poly_mul,
    poly_sub,
    verify_nullstellensatz_independent,
)

_REQUIRED_PARANOID_TOOLS = (
    "lean",
    "leanchecker",
    "leanchecker-paranoid",
    "nanoda_bin",
    "con-leche",
    "con-ron",
    "leanexport",
)


def _missing_5kernel_tools() -> list[str]:
    tools = discover_all_tools().to_dict()["tools"]
    return [name for name in _REQUIRED_PARANOID_TOOLS if not tools.get(name)]


class TestNullstellensatzCore:
    def test_parser_and_exact_arithmetic(self) -> None:
        v = {"x": 1, "y": 2}
        p = parse_poly_expr("(x - y)^2 - (x^2 - 2*x*y + y^2)", v)
        assert poly_is_zero(p)

        a = parse_poly_expr("x + y", v)
        b = parse_poly_expr("x - y", v)
        diff_sq = poly_sub(poly_mul(a, b), parse_poly_expr("x^2 - y^2", v))
        assert poly_is_zero(diff_sq)

        s = poly_add(parse_poly_expr("-3*x + 2", v), parse_poly_expr("3*x - 2", v))
        assert poly_is_zero(s)

    def test_consistent_system_returns_none(self) -> None:
        # (x, y) = (1, 1) and (-1, -1) satisfy both equations.
        v = {"x": 1, "y": 2}
        polys = [parse_poly_expr("x^2 - 1", v), parse_poly_expr("y - x", v)]
        assert find_nullstellensatz_cert(polys, num_vars=2, max_deg=4, p=0) is None
        assert find_nullstellensatz_cert(polys, num_vars=2, max_deg=4, p=3) is None

    def test_negative_controls_corrupted_cert_fails(self) -> None:
        v = {"x": 1}
        polys = [parse_poly_expr("x - 1", v), parse_poly_expr("x - 2", v)]
        cert = find_nullstellensatz_cert(polys, num_vars=1, max_deg=2, p=0)
        assert cert is not None
        assert verify_nullstellensatz_independent(cert)["valid"] is True

        bad_c = NullstellensatzCert(
            num_vars=cert.num_vars,
            degree=cert.degree,
            prime=cert.prime,
            scale_c=cert.scale_c + 1,
            generators=cert.generators,
            cofactors=cert.cofactors,
            mod_p_quotient=cert.mod_p_quotient,
        )
        assert verify_nullstellensatz_independent(bad_c)["valid"] is False

        bad_cof = NullstellensatzCert(
            num_vars=cert.num_vars,
            degree=cert.degree,
            prime=cert.prime,
            scale_c=cert.scale_c,
            generators=cert.generators,
            cofactors=({}, cert.cofactors[1]),
            mod_p_quotient=cert.mod_p_quotient,
        )
        assert verify_nullstellensatz_independent(bad_cof)["valid"] is False

        with pytest.raises(ValueError, match="Refusing to emit invalid"):
            emit_nullstellensatz_lean_cert(bad_c, module_name="BadNS")

    def test_cli_certify_poly_preset_smoke(self, capsys: pytest.CaptureFixture[str]) -> None:
        rc = cli_main(["certify-poly", "--preset", "circle_line_disjoint"])
        assert rc == 0
        out = json.loads(capsys.readouterr().out)
        assert out["independent_check"]["valid"] is True
        assert out["mode"] == "nullstellensatz"
        assert out["prime"] == 0


@pytest.mark.skipif(bool(_missing_5kernel_tools()), reason="Missing external 5-kernel Lean tools")
class TestLive5KernelNullstellensatzSeals:
    def test_live_5kernel_seal_z_nonlinear(self) -> None:
        spec = get_preset_system("circle_line_disjoint")
        var_map = spec["vars"]
        polys = [parse_poly_expr(s, var_map) for s in spec["polys"]]
        cert = find_nullstellensatz_cert(polys, num_vars=3, max_deg=4, p=0)
        assert cert is not None
        assert verify_nullstellensatz_independent(cert)["valid"] is True

        code, thms = emit_nullstellensatz_lean_cert(
            cert, module_name="SealNS_Z_CircleLine", theorem_name="system_inconsistent", standalone=True
        )
        ver = verify_lean_cert_code(code, thms, module_name="SealNS_Z_CircleLine", paranoid=True)
        print(
            "SEAL_NS_Z:",
            json.dumps(
                {
                    "degree": cert.degree,
                    "scale_c": cert.scale_c,
                    "axioms_used": ver["axioms_used"],
                    "leanchecker_ms": ver.get("leanchecker_ms"),
                    "paranoid_kernels_accepted": ver.get("paranoid_kernels_accepted"),
                    "paranoid_timings_ms": ver.get("paranoid_timings_ms"),
                    "export_bytes": ver.get("export_bytes"),
                    "lean_code_bytes": len(code.encode("utf-8")),
                }
            ),
        )
        assert ver["ok"] is True
        assert ver["axioms_used"] == []
        assert set(ver["paranoid_kernels_accepted"]) >= {
            "leanchecker-paranoid",
            "nanoda_bin",
            "con-leche",
            "con-ron",
        }

    def test_live_5kernel_seal_mod3_only_inconsistent(self) -> None:
        spec = get_preset_system("mod3_only_inconsistent")
        var_map = spec["vars"]
        polys = [parse_poly_expr(s, var_map) for s in spec["polys"]]
        # Consistent over QQ (x = y = 1/sqrt(3), z = 1/3), inconsistent over F_3!
        assert find_nullstellensatz_cert(polys, num_vars=3, max_deg=3, p=0) is None

        cert = find_nullstellensatz_cert(polys, num_vars=3, max_deg=4, p=3)
        assert cert is not None
        assert cert.prime == 3
        assert verify_nullstellensatz_independent(cert)["valid"] is True

        code, thms = emit_nullstellensatz_lean_cert(
            cert, module_name="SealNS_Mod3_Only", theorem_name="system_inconsistent_char3", standalone=True
        )
        ver = verify_lean_cert_code(code, thms, module_name="SealNS_Mod3_Only", paranoid=True)
        print(
            "SEAL_NS_MOD3:",
            json.dumps(
                {
                    "degree": cert.degree,
                    "prime": cert.prime,
                    "axioms_used": ver["axioms_used"],
                    "leanchecker_ms": ver.get("leanchecker_ms"),
                    "paranoid_kernels_accepted": ver.get("paranoid_kernels_accepted"),
                    "paranoid_timings_ms": ver.get("paranoid_timings_ms"),
                    "export_bytes": ver.get("export_bytes"),
                    "lean_code_bytes": len(code.encode("utf-8")),
                }
            ),
        )
        assert ver["ok"] is True
        assert ver["axioms_used"] == []
        assert set(ver["paranoid_kernels_accepted"]) >= {
            "leanchecker-paranoid",
            "nanoda_bin",
            "con-leche",
            "con-ron",
        }

    def test_live_5kernel_seal_ideal_membership(self) -> None:
        spec = get_preset_system("deformation_sq_obstruction")
        var_map = spec["vars"]
        polys = [parse_poly_expr(s, var_map) for s in spec["polys"]]
        target = parse_poly_expr(spec["target"], var_map)
        cert = find_ideal_membership_cert(target, polys, num_vars=3, max_deg=4, p=0)
        assert cert is not None
        # x^3 - y^3 = (x-y)(x^2+xy+y^2) -> wait: target needs z*(x-y) too! Let's check what we got.
        assert verify_nullstellensatz_independent(cert)["valid"] is True

        code, thms = emit_ideal_membership_lean_cert(
            cert, module_name="SealNS_IdealMembership", theorem_name="in_ideal", standalone=True
        )
        ver = verify_lean_cert_code(code, thms, module_name="SealNS_IdealMembership", paranoid=True)
        print(
            "SEAL_NS_IDEAL:",
            json.dumps(
                {
                    "degree": cert.degree,
                    "scale_c": cert.scale_c,
                    "axioms_used": ver["axioms_used"],
                    "leanchecker_ms": ver.get("leanchecker_ms"),
                    "paranoid_kernels_accepted": ver.get("paranoid_kernels_accepted"),
                    "paranoid_timings_ms": ver.get("paranoid_timings_ms"),
                    "export_bytes": ver.get("export_bytes"),
                    "lean_code_bytes": len(code.encode("utf-8")),
                }
            ),
        )
        assert ver["ok"] is True
        assert ver["axioms_used"] == []
        assert set(ver["paranoid_kernels_accepted"]) >= {
            "leanchecker-paranoid",
            "nanoda_bin",
            "con-leche",
            "con-ron",
        }
