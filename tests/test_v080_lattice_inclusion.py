"""Acceptance tests for directed minimal lattice-inclusion valuations `lattice_inclusion.py`."""

from __future__ import annotations

import unittest
from fractions import Fraction

from nilplie import (
    bracket_lattice_integrality,
    directed_inclusion_matrix,
    global_minimal_inclusion_scalar,
    lattice_inclusion_valuation,
    padic_elementary_exponents,
)
from nilplie.constructors import (
    from_graph,
    from_hypergraph,
    heisenberg,
    paper4_twisted_zform,
    path_graph,
)


class TestLatticeInclusion(unittest.TestCase):
    def test_asymmetric_mu_p_and_bruhat_tits_distance(self) -> None:
        # L0 = Z^3, L1 = diag(1, 2, 4) Z^3, L2 = diag(1, 1, 2) Z^3, L3 = 2 * L0 (homothetic)
        L0 = [[1, 0, 0], [0, 1, 0], [0, 0, 1]]
        L1 = [[1, 0, 0], [0, 2, 0], [0, 0, 4]]
        L2 = [[1, 0, 0], [0, 1, 0], [0, 0, 2]]
        L3 = [[2, 0, 0], [0, 2, 0], [0, 0, 2]]

        self.assertEqual(padic_elementary_exponents(L0, L1, p=2), [-2, -1, 0])

        v01 = lattice_inclusion_valuation(L0, L1, p=2)
        # 4 * L0 <= L1, L1 <= L0 -> mu_2(L0, L1) = 2, mu_2(L1, L0) = 0, d_2 = 2
        self.assertEqual(v01["mu_p"], 2)
        self.assertEqual(v01["mu_p_reverse"], 0)
        self.assertEqual(v01["bruhat_tits_distance"], 2)
        self.assertEqual(v01["asymmetry"], 2)
        self.assertFalse(v01["is_p_sublattice"])

        v10 = lattice_inclusion_valuation(L1, L0, p=2)
        self.assertEqual(v10["mu_p"], 0)
        self.assertEqual(v10["mu_p_reverse"], 2)
        self.assertTrue(v10["is_p_sublattice"])

        # Homothetic lattices L0 and 2*L0 have d_2 == 0 despite mu_2(L0, L3) = 1, mu_2(L3, L0) = -1
        v03 = lattice_inclusion_valuation(L0, L3, p=2)
        self.assertEqual(v03["mu_p"], 1)
        self.assertEqual(v03["mu_p_reverse"], -1)
        self.assertEqual(v03["bruhat_tits_distance"], 0)
        self.assertTrue(v03["is_p_homothetic"])

        # Directed matrix & triangle inequalities
        mat = directed_inclusion_matrix([L0, L1, L2, L3], p=2, labels=["L0", "L1", "L2", "L3"])
        self.assertTrue(mat["triangle_inequality_ok"])
        self.assertIn(("L0", "L2"), mat["p_neighbor_edges"])
        self.assertIn(("L1", "L2"), mat["p_neighbor_edges"])

        # Global scalar check with rational basis
        L_half = [[Fraction(1, 2), 0, 0], [0, 1, 0], [0, 0, 3]]
        glob = global_minimal_inclusion_scalar(L_half, L0)
        self.assertEqual(glob["min_positive_int_N"], 2)
        self.assertEqual(glob["tight_rational_scalar"], "2")
        self.assertEqual(glob["nonzero_mu_primes"], {2: 1})

    def test_lie_lattice_zform_integrality_heisenberg_and_p4(self) -> None:
        # 3-dim Heisenberg [e0, e1] = e2
        h3 = heisenberg(1)
        # Scale center by 2: b0=e0, b1=e1, b2=2*e2 -> [b0, b1] = (1/2) b2 -> NOT a Z-form!
        B_bad = [[1, 0, 0], [0, 1, 0], [0, 0, 2]]
        res_bad = bracket_lattice_integrality(h3, B_bad, p=2)
        self.assertFalse(res_bad["is_z_form_local"])
        self.assertEqual(res_bad["bracket_mu_p"], 1)
        self.assertEqual(res_bad["min_scale_exp"], 1)

        # Scale all of B_bad by 2 -> 2 * L_bad IS a Z-form!
        B_fixed = [[2, 0, 0], [0, 2, 0], [0, 0, 4]]
        res_ok = bracket_lattice_integrality(h3, B_fixed)
        self.assertTrue(res_ok["is_z_form_global"])
        self.assertEqual(res_ok["min_global_scale"], 1)

        # Graph Lie algebra P4: standard basis is a Z-form; scaling one vertex by 1/3 breaks 3-integrality
        p4 = from_graph(4, [(0, 1), (1, 2), (2, 3)]).tensor
        d = p4.dim
        B_id = [[1 if i == j else 0 for j in range(d)] for i in range(d)]
        self.assertTrue(bracket_lattice_integrality(p4, B_id)["is_z_form_global"])
        B_frac = [[Fraction(1, 3) if (i == 0 and j == 0) else (1 if i == j else 0) for j in range(d)] for i in range(d)]
        res_p4 = bracket_lattice_integrality(p4, B_frac)
        self.assertFalse(res_p4["is_z_form_global"])
        self.assertEqual(res_p4["global_den_lcm"], 3)
        self.assertEqual(res_p4["min_global_scale"], 3)

    def test_paper4_twisted_zform_and_hypergraph_arity3_scaling(self) -> None:
        # Paper 4 twisted Z-form L_{P_4}(d=2) is a valid global Z-form
        tw = paper4_twisted_zform(path_graph(4), (0, 1, 2, 3), d=2)
        dt = tw.dim
        B_id = [[1 if i == j else 0 for j in range(dt)] for i in range(dt)]
        self.assertTrue(bracket_lattice_integrality(tw, B_id)["is_z_form_global"])
        # Scaling vertex 0 by 1/2 introduces denominator 2 in 2-brackets -> min_scale_exp = 1
        B_tw_bad = [[Fraction(1, 2) if (i == 0 and j == 0) else (1 if i == j else 0) for j in range(dt)] for i in range(dt)]
        res_tw = bracket_lattice_integrality(tw, B_tw_bad, p=2)
        self.assertFalse(res_tw["is_z_form_local"])
        self.assertEqual(res_tw["bracket_mu_p"], 1)
        self.assertEqual(res_tw["min_scale_exp"], 1)

        # 3-uniform hypergraph arity-3 Lie tensor: [e0, e1, e2] = +-e4
        # Scaling output e4 by 2^3 = 8 yields denominator 8 (deficit 3).
        # Because arity k = 3, scaling L -> 2^t L multiplies 3-brackets by 2^{2t},
        # so min_scale_exp = ceil(3 / 2) = 2 and global minimal scale = 2^2 = 4.
        hg = from_hypergraph(4, [(0, 1, 2)]).tensor
        dh = hg.dim
        B_hg_bad = [[8 if (i == dh - 1 and j == dh - 1) else (1 if i == j else 0) for j in range(dh)] for i in range(dh)]
        res_hg_local = bracket_lattice_integrality(hg, B_hg_bad, p=2)
        self.assertEqual(res_hg_local["arity"], 3)
        self.assertFalse(res_hg_local["is_z_form_local"])
        self.assertEqual(res_hg_local["bracket_mu_p"], 3)
        self.assertEqual(res_hg_local["min_scale_exp"], 2)

        res_hg_global = bracket_lattice_integrality(hg, B_hg_bad)
        self.assertFalse(res_hg_global["is_z_form_global"])
        self.assertEqual(res_hg_global["global_den_lcm"], 8)
        self.assertEqual(res_hg_global["min_global_scale"], 4)
        self.assertEqual(res_hg_global["per_prime_scale_exps"], {2: 2})

        # Confirm scaling the bad basis by 4 produces a closed global Z-form
        B_hg_fixed = [[4 * x for x in row] for row in B_hg_bad]
        self.assertTrue(bracket_lattice_integrality(hg, B_hg_fixed)["is_z_form_global"])


if __name__ == "__main__":
    unittest.main()
