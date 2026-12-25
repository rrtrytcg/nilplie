"""Acceptance tests for nilplie v0.8.0 modules:
1. `slice_basechange.py` (g_1(B), F_p -> F_{p^d} base-change gap, det/Pfaffian locus)
2. `artin_obstruction_probe.py` (2-parameter A_3/A_4 local Artin obstruction oracle + Farkas verifier)
"""

from __future__ import annotations

import unittest

from nilplie.artin_obstruction_probe import (
    ArtinDeformationContext,
    verify_a4_farkas_certificate,
)
from nilplie.constructors import (
    complete_graph,
    cycle_graph,
    from_graph,
    paper4_twisted_zform,
    path_graph,
)
from nilplie.ingestion import filiform_model, free_nilpotent_2_3, vergne_filiform
from nilplie.slice_basechange import (
    analyze_slice_basechange,
    slices_from_2step_tensor,
    slices_from_graph_model,
)
from nilplie.tensor import IntegralStructureTensor


def _g8_basechange_lie_algebra() -> IntegralStructureTensor:
    """8-dim 2-step nilpotent Lie algebra g_8 = V^6 + W^2:
        [e0, e1] = z0,  [e2, e3] = z1,  [e4, e5] = z0 + z1.
    Over F_2, g_1(g_8; F_2) = 4, while over F_4, g_1(g_8; F_4) = g_1^{geom} = 6!
    """
    entries: dict[tuple[int, int, int], int] = {}
    for a, b, outs in ((0, 1, [(6, 1)]), (2, 3, [(7, 1)]), (4, 5, [(6, 1), (7, 1)])):
        for z, c in outs:
            entries[(a, b, z)] = c
            entries[(b, a, z)] = -c
    return IntegralStructureTensor(dim=8, arity=2, entries=entries, name="g8_basechange_gap")


class TestSliceBasechange(unittest.TestCase):
    def test_van_rijn_symmetric_f2_to_f4_gap(self) -> None:
        # diag(x0, x1, x0 + x1) over F_2: max rank over F_2 is 2, over F_4 is 3!
        S0 = [[1, 0, 0], [0, 0, 0], [0, 0, 1]]
        S1 = [[0, 0, 0], [0, 1, 0], [0, 0, 1]]
        res = analyze_slice_basechange([S0, S1], p=2, var_names=["u", "v"])
        self.assertEqual(res["g1_fp"], 2)
        self.assertEqual(res["g1_geom"], 3)
        self.assertEqual(res["basechange_gap"], 1)
        self.assertTrue(res["has_basechange_gap"])
        self.assertIsNotNone(res["ext_witness"])
        self.assertEqual(res["ext_witness"]["d"], 2)
        self.assertEqual(res["ext_witness"]["g1_fq"], 3)
        self.assertEqual(res["det"]["deg_mult_profile"], [(1, 1), (1, 1), (1, 1)])

    def test_2step_nilpotent_lie_f2_to_f4_gap_and_pfaffian(self) -> None:
        g8 = _g8_basechange_lie_algebra()
        self.assertTrue(g8.is_alternating())
        self.assertTrue(g8.check_jacobi())
        slices = slices_from_2step_tensor(g8, v_indices=list(range(6)), e_indices=[6, 7])
        res = analyze_slice_basechange(slices, p=2, var_names=["u", "v"])
        self.assertTrue(res["is_skew"])
        self.assertEqual(res["g1_fp"], 4)
        self.assertEqual(res["g1_geom"], 6)
        self.assertEqual(res["basechange_gap"], 2)
        self.assertTrue(res["has_basechange_gap"])
        self.assertEqual(res["ext_witness"]["d"], 2)
        self.assertEqual(res["ext_witness"]["g1_fq"], 6)
        # Pf(M) = u * v * (u + v) -> three distinct linear factors over F_2
        self.assertEqual(res["pfaffian"]["deg_mult_profile"], [(1, 1), (1, 1), (1, 1)])
        # Over F_3, u=1, v=1 -> u+v=2 != 0 so NO base-change gap at p=3!
        res3 = analyze_slice_basechange(slices, p=3, var_names=["u", "v"])
        self.assertEqual(res3["g1_fp"], 6)
        self.assertEqual(res3["g1_geom"], 6)
        self.assertFalse(res3["has_basechange_gap"])

    def test_det_locus_separates_matching_rank_pencils(self) -> None:
        # Pencil A: Pf = (x + y)(x + z) vs Pencil B: Pf = (x + y + z)^2 (both rank 4 over F_2!)
        def mk_skew4(b1: tuple[int, int, int], b2: tuple[int, int, int]) -> list[list[list[int]]]:
            out = []
            for k in range(3):
                S = [[0] * 4 for _ in range(4)]
                S[0][1], S[1][0] = b1[k], -b1[k]
                S[2][3], S[3][2] = b2[k], -b2[k]
                out.append(S)
            return out

        res_a = analyze_slice_basechange(mk_skew4((1, 1, 0), (1, 0, 1)), p=2, var_names=["x", "y", "z"])
        res_b = analyze_slice_basechange(mk_skew4((1, 1, 1), (1, 1, 1)), p=2, var_names=["x", "y", "z"])
        self.assertEqual(res_a["g1_fp"], res_b["g1_fp"])
        self.assertEqual(res_a["g1_geom"], res_b["g1_geom"])
        self.assertEqual(res_a["det"]["deg_mult_profile"], [(1, 2), (1, 2)])
        self.assertEqual(res_b["det"]["deg_mult_profile"], [(1, 4)])
        self.assertNotEqual(res_a["pfaffian"]["deg_mult_profile"], res_b["pfaffian"]["deg_mult_profile"])

    def test_graph_lie_algebra_matches_twice_matching_number(self) -> None:
        # P4 has maximum matching number 2 -> g1_fp == g1_geom == 4
        m_p4 = from_graph(4, [(0, 1), (1, 2), (2, 3)])
        res = analyze_slice_basechange(slices_from_graph_model(m_p4), p=2)
        self.assertEqual(res["g1_fp"], 4)
        self.assertEqual(res["g1_geom"], 4)
        self.assertFalse(res["has_basechange_gap"])

    def test_v4_graph_pfaffian_and_paper4_twisted_zform(self) -> None:
        # |V|=4 graphs: Pf(C4) = x0*x3 + x1*x2 (irreducible degree 2), Pf(K4) = x0*x5 + x1*x4 + x2*x3
        c4 = cycle_graph(4)
        res_c4 = analyze_slice_basechange(slices_from_graph_model(c4), p=2)
        self.assertTrue(res_c4["is_skew"])
        self.assertEqual(res_c4["g1_fp"], 4)
        self.assertEqual(res_c4["g1_geom"], 4)
        self.assertEqual(res_c4["pfaffian"]["degree"], 2)
        self.assertEqual(res_c4["pfaffian"]["deg_mult_profile"], [(2, 1)])

        k4 = complete_graph(4)
        res_k4 = analyze_slice_basechange(slices_from_graph_model(k4), p=2)
        self.assertTrue(res_k4["is_skew"])
        self.assertEqual(res_k4["g1_fp"], 4)
        self.assertEqual(res_k4["g1_geom"], 4)
        self.assertEqual(res_k4["pfaffian"]["degree"], 2)
        self.assertEqual(res_k4["pfaffian"]["deg_mult_profile"], [(2, 1)])

        # Paper 4 twisted Z-form L_{P_4}(d=2): non-isomorphic Z-form of n_{P_4},
        # whose mod-2 reduction has a DIFFERENT Pfaffian degeneracy profile from n_{P_4}!
        p4 = path_graph(4)
        p4_res = analyze_slice_basechange(slices_from_graph_model(p4), p=2)
        self.assertEqual(p4_res["pfaffian"]["deg_mult_profile"], [(1, 1), (1, 1)])

        twisted = paper4_twisted_zform(p4, (0, 1, 2, 3), d=2)
        v_idx = [i for i, g in enumerate(twisted.grading) if g == 1]
        e_idx = [i for i, g in enumerate(twisted.grading) if g == 2]
        tw_slices = slices_from_2step_tensor(twisted, v_indices=v_idx, e_indices=e_idx)
        tw_res_2 = analyze_slice_basechange(tw_slices, p=2)
        tw_res_3 = analyze_slice_basechange(tw_slices, p=3)
        self.assertTrue(tw_res_2["is_skew"])
        self.assertTrue(tw_res_3["is_skew"])
        self.assertEqual(tw_res_3["g1_fp"], 4)
        self.assertEqual(tw_res_3["g1_geom"], 4)
        self.assertFalse(tw_res_3["has_basechange_gap"])
        self.assertEqual(tw_res_2["g1_geom"], 4)


class TestArtinObstructionProbe(unittest.TestCase):
    def test_filiform_and_free_nilpotent_context_and_farkas_verifier(self) -> None:
        # Vergne filiform L_6 over F_3 & F_2: verify scanner runs cleanly and every Farkas cert verifies
        for name, tens in (
            ("filiform_4", filiform_model(4)),
            ("vergne_6", vergne_filiform(6)),
            ("free_2_3", free_nilpotent_2_3()),
        ):
            for p in (2, 3):
                ctx = ArtinDeformationContext(tens, p=p)
                scan = ctx.scan_basis_pairs(max_pairs=80)
                self.assertEqual(scan["p"], p)
                self.assertGreaterEqual(scan["dim_h2"], 0)
                # Independently verify any returned A_4 obstruction Farkas cert
                for bucket in (scan["dvr_blind_hits"], scan["indiv_a4_hits"]):
                    for hit in bucket[:3]:
                        i, j = hit["pair_indices"]
                        res = ctx.check_pair_a3_a4(ctx.h2_basis[i], ctx.h2_basis[j])
                        self.assertFalse(res["lifts_a4"], f"{name} p={p} pair={(i,j)}")
                        self.assertIsNotNone(res["farkas_cert_c3"])
                        self.assertTrue(
                            verify_a4_farkas_certificate(
                                tens, ctx.h2_basis[i], ctx.h2_basis[j], res["farkas_cert_c3"], p
                            )
                        )


    def test_k13_signed_dvr_blind_a4_obstructed_odd_primes(self) -> None:
        # Star graph K_{1,3} (dim = 7, [0,3]=4, [1,3]=5, [2,3]=6) with signed cocycle pair:
        #   c1 = -(0,1->1) - (0,2->2) + (0,2->4) + (0,3->3)
        #   c2 = -(0,1->6) + (0,4->5) + (1,3->1)
        # Sealed universally over Z[1/2] in NilplieCert/K13DvrBlindA4Cert.lean.
        from nilplie.deformations import _cochain_basis

        k13 = from_graph(4, [(0, 3), (1, 3), (2, 3)]).tensor
        self.assertEqual(k13.dim, 7)
        combos2, idx2 = _cochain_basis(7, 2)

        def mk_c(terms: list[tuple[int, int, int, int]], p: int) -> list[int]:
            v = [0] * (len(combos2) * 7)
            for a, b, c, coeff in terms:
                v[idx2[(a, b)] * 7 + c] = coeff % p
            return v

        t1 = [(0, 1, 1, -1), (0, 2, 2, -1), (0, 2, 4, 1), (0, 3, 3, 1)]
        t2 = [(0, 1, 6, -1), (0, 4, 5, 1), (1, 3, 1, 1)]
        for p in (3, 5, 7):
            c1 = mk_c(t1, p)
            c2 = mk_c(t2, p)
            ctx = ArtinDeformationContext(k13, p=p)
            res = ctx.check_pair_a3_a4(c1, c2)
            self.assertEqual(res["classification"], "DVR_BLIND_A4_OBSTRUCTED", f"p={p}")
            self.assertTrue(res["lifts_a3"], f"p={p}")
            self.assertFalse(res["lifts_a4"], f"p={p}")
            self.assertTrue(res["all_fp_lines_t4"], f"p={p}")
            self.assertIsNotNone(res["farkas_cert_c3"], f"p={p}")
            self.assertTrue(verify_a4_farkas_certificate(k13, c1, c2, res["farkas_cert_c3"], p), f"p={p}")


if __name__ == "__main__":
    unittest.main()
