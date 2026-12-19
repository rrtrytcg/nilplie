"""Exact FLINT core tests: SNF/HNF, torsion primes, mod-2/3 anomalies, classical nilpotent Lie algebras,
and k=3 uniform hypergraph flattening SNFs + mod-2/3 slice ranks + link-vicinal preorder.
"""

from __future__ import annotations

import itertools

from nilplie import (
    ce_h2_adjoint_graded,
    ce_h2_trivial_dim,
    ce_h2_trivial_integral,
    center_dim,
    check_filippov,
    check_jacobi,
    complete_graph,
    cycle_graph,
    decode_graph6,
    der0_dim,
    der_dim,
    derived_series_dims,
    encode_graph6,
    filiform,
    from_graph,
    from_hypergraph,
    graph_flattening_snfs,
    heisenberg,
    hnf_matrix,
    hypergraph_flattening_snfs,
    hypergraph_link_preorder,
    hypergraph_mode4_slice_rank_profile_mod_p,
    is_snf_trivial,
    lower_central_series_dims,
    nilpotency_class,
    nullspace_mod_p,
    nullspace_z,
    path_graph,
    qcent_snf,
    snf_invariants,
    star_graph,
    torsion_primes_from_snf,
)


def test_flint_snf_hnf_and_nullspace() -> None:
    M = [[2, 4, 6], [0, 6, 12]]
    invs = snf_invariants(M)
    assert invs == [2, 6]
    assert torsion_primes_from_snf(invs) == [2, 3]
    assert not is_snf_trivial(M)
    assert hnf_matrix(M) == [[2, 4, 6], [0, 6, 12]]

    ker_z = nullspace_z(M)
    assert len(ker_z) == 1
    v = ker_z[0]
    assert all(sum(M[i][j] * v[j] for j in range(3)) == 0 for i in range(2))

    ker_5 = nullspace_mod_p(M, 5)
    assert len(ker_5) == 1
    assert all(sum(M[i][j] * ker_5[0][j] for j in range(3)) % 5 == 0 for i in range(2))


def test_empty_and_boundary_graphs() -> None:
    k0 = from_graph(0, [])
    assert k0.dim == 0
    assert graph_flattening_snfs(k0) == {1: [], 2: [], 3: []}
    assert center_dim(k0.tensor, p=2) == 0

    k1 = from_graph(1, [])
    assert k1.dim == 1
    assert graph_flattening_snfs(k1) == {1: [], 2: [], 3: []}
    assert center_dim(k1.tensor, p=2) == 1
    assert decode_graph6(encode_graph6(1, [])) == (1, [])

    k2 = complete_graph(2)
    assert encode_graph6(2, k2.edges) == "A_"
    assert decode_graph6("A_") == (2, [(0, 1)])
    assert graph_flattening_snfs(k2) == {1: [1, 1], 2: [1, 1], 3: [1]}


def test_heisenberg_and_filiform_structure() -> None:
    h3 = heisenberg(1)
    assert h3.is_alternating()
    assert check_jacobi(h3)
    assert center_dim(h3) == 1
    assert lower_central_series_dims(h3) == [3, 1, 0]
    assert derived_series_dims(h3) == [3, 1, 0]
    assert nilpotency_class(h3) == 2
    ce = ce_h2_trivial_integral(h3)
    assert ce["dim_Q"] == 2
    assert ce["torsion_primes"] == []
    assert ce_h2_trivial_dim(h3, p=2) == 2

    l4 = filiform(4)
    assert check_jacobi(l4)
    assert nilpotency_class(l4) == 3
    assert der_dim(l4, p=5) == 7  # Standard filiform L_n has dim Der(L_n) = 2n - 1

    l5 = filiform(5)
    assert l5.is_alternating()
    assert check_jacobi(l5)
    assert center_dim(l5) == 1
    assert lower_central_series_dims(l5) == [5, 3, 2, 1, 0]
    assert nilpotency_class(l5) == 4
    assert der_dim(l5, p=5) == 9


def test_integral_snf_exposes_mod2_and_mod3_torsion() -> None:
    # QCent over Z has invariant factor 2 once per leaf vertex!
    for model, expected_twos in [
        (complete_graph(2), 2),
        (path_graph(3), 2),
        (complete_graph(3), 0),
        (star_graph(3), 3),
    ]:
        invs, tprimes = qcent_snf(model.tensor)
        assert invs.count(2) == expected_twos
        assert tprimes == ([2] if expected_twos > 0 else [])

    # Adjoint H^2_CE_{-2} over Z exposes torsion prime 3 on K_3 and K_4,
    # NO torsion on S_2=P_3 (r(r+1) == r*C(r+1,2) == 6 at r=2), and torsion prime 2 on S_3 and P_4!
    k3_h2 = ce_h2_adjoint_graded(complete_graph(3), weight=-2, with_snf=True)
    assert k3_h2["dim"] == 6
    assert k3_h2["torsion_primes"] == [3]

    k4_h2 = ce_h2_adjoint_graded(complete_graph(4), weight=-2, with_snf=True)
    assert k4_h2["dim"] == 10
    assert k4_h2["torsion_primes"] == [3]

    p3_h2 = ce_h2_adjoint_graded(path_graph(3), weight=-2, with_snf=True)
    assert p3_h2["dim"] == 6
    assert p3_h2["torsion_primes"] == []

    s3_h2 = ce_h2_adjoint_graded(star_graph(3), weight=-2, with_snf=True)
    assert s3_h2["dim"] == 12
    assert s3_h2["torsion_primes"] == [2]

    p4_h2 = ce_h2_adjoint_graded(path_graph(4), weight=-2, with_snf=True)
    assert p4_h2["torsion_primes"] == [2]

    c5_h2 = ce_h2_adjoint_graded(cycle_graph(5), weight=-2, with_snf=True)
    assert c5_h2["dim"] == 0
    assert c5_h2["torsion_primes"] == []


def test_k3_hypergraph_snfs_filippov_der0_and_slice_ranks() -> None:
    """Phase 1 Exit Criterion 2: exact k=3 hypergraph constructor builds and computes
    flattening SNFs + mod-2/3 slice ranks + Der_0 link-preorder on small 3-uniform hypergraphs (|V| <= 6).
    """
    cases = [
        ("K4_3", 4, [(0, 1, 2), (0, 1, 3), (0, 2, 3), (1, 2, 3)]),
        ("K4_3_minus_e", 4, [(0, 1, 2), (0, 1, 3), (0, 2, 3)]),
        ("tight_P5", 5, [(0, 1, 2), (1, 2, 3), (2, 3, 4)]),
        ("2K3_3", 6, [(0, 1, 2), (3, 4, 5)]),
        ("loose_C6", 6, [(0, 1, 2), (2, 3, 4), (4, 5, 0)]),
        ("sunflower_6", 6, [(0, 1, 2), (0, 2, 3), (0, 3, 4), (0, 4, 5), (0, 5, 1)]),
    ]
    for name, n, he in cases:
        hm = from_hypergraph(n, he, k=3, name=name)
        assert hm.tensor.is_alternating()
        assert check_filippov(hm.tensor)

        # Universal 4-mode flattening SNF triviality: (1^{n>=1}, 1^{n>=1}, 1^{n>=1}, 1^m)
        snfs = hypergraph_flattening_snfs(hm)
        non_iso = len(hm.non_isolated_vertices)
        assert snfs[1] == [1] * non_iso
        assert snfs[2] == [1] * non_iso
        assert snfs[3] == [1] * non_iso
        assert snfs[4] == [1] * hm.m

        # Exact Der_0 matches hypergraph link-vicinal preorder across Q, F_2, F_3, F_5
        pre_sz = len(hypergraph_link_preorder(hm))
        for p in (2, 3, 5):
            assert der0_dim(hm, p=p) == pre_sz

        # Mod-2 and mod-3 mode-4 slice-rank distributions (exact, zero floats)
        prof2 = hypergraph_mode4_slice_rank_profile_mod_p(hm, 2)
        prof3 = hypergraph_mode4_slice_rank_profile_mod_p(hm, 3)
        assert sum(prof2.values()) == 2**hm.m
        assert sum(prof3.values()) == 3**hm.m
        assert prof2[0] == 1 and prof3[0] == 1

    # Also verify all 16 labeled 3-uniform hypergraphs on n=4
    all_t4 = list(itertools.combinations(range(4), 3))
    for mask in range(1 << len(all_t4)):
        ed = [all_t4[i] for i in range(len(all_t4)) if (mask >> i) & 1]
        hm = from_hypergraph(4, ed, k=3)
        snfs = hypergraph_flattening_snfs(hm)
        ni = len(hm.non_isolated_vertices)
        assert snfs == {1: [1] * ni, 2: [1] * ni, 3: [1] * ni, 4: [1] * hm.m}
        assert der0_dim(hm, p=2) == len(hypergraph_link_preorder(hm))
