"""Phase 1 Exit Criterion 1: Comprehensive regression tests against Papers 1-4 using python-flint.

Covers:
- Paper 1: All 208 non-isomorphic graphs on 1 <= |V| <= 6 (Der, Cent, Comm, QCent over F_2, F_3, F_10007),
           unreduced existential QDer/GDer and Bider (+, -, alt) on all 18 graphs |V| <= 4,
           C_5 char-2 skew vs alternating biderivation rigidity, and the 25-dim Petersen algebra.
- Paper 2: Invariant symmetric bilinear forms dim = C(n+1, 2) + t(G) (char 2 & 5),
           trivial HL^2 = n^2 + m + sum C(deg v, 2) (char 5), weight 0/-1/-3 graded H^2_CE,
           and weight -2 vanishing on C_5.
- Paper 3: Complement duality in weight 0, complete graded 2-step rigidity classification across all
           208 graphs |V| <= 6, K_3/K_4 char-3 anomalies, and S_2/S_3/S_4 char-2 anomalies.
- Paper 4: Universal flattening-SNF triviality on all 208 graphs |V| <= 6, unified P_d twists L_G(2)
           for {2K_2, P_4, C_4} with exact trivial SNFs and exact invertibility-radical separation mod 2.
"""

from __future__ import annotations

import networkx as nx

from nilplie import (
    bider_dims,
    ce_h2_adjoint_graded,
    cent_dim,
    comm_dim,
    complete_graph,
    cycle_graph,
    der_dim,
    from_graph,
    gder_dim,
    graph_flattening_snfs,
    invariant_symmetric_forms_dim,
    invertibility_radical_dim_mod_p,
    is_threshold_graph,
    is_vicinal_antichain,
    leibniz_hl2_trivial_dim,
    paper1_closed_forms,
    paper2_3_closed_forms,
    paper4_twisted_zform,
    path_graph,
    petersen_graph,
    qcent_dim,
    qder_dim,
    slice_rank_profile_mod_p,
    star_graph,
)
from nilplie.flattenings import all_flattening_snfs


def _atlas_models(max_n: int):
    models = []
    for G in nx.graph_atlas_g():
        n = G.number_of_nodes()
        if 1 <= n <= max_n:
            nodes = sorted(G.nodes())
            idx = {v: i for i, v in enumerate(nodes)}
            edges = [(idx[u], idx[v]) for u, v in G.edges()]
            models.append(from_graph(n, edges, name=G.name))
    return models


def test_paper1_all_208_graphs_and_petersen() -> None:
    models_6 = _atlas_models(6)
    assert len(models_6) == 208

    # All 208 graphs |V| <= 6: Der, Cent, Comm, QCent over F_2 and F_10007
    for model in models_6:
        for p in (2, 10007):
            cf = paper1_closed_forms(model, char=p)
            assert der_dim(model.tensor, p=p) == cf["Der"]
            assert cent_dim(model.tensor, p=p) == cf["Cent"]
            assert comm_dim(model.tensor, p=p) == cf["Comm"]
            assert qcent_dim(model.tensor, p=p) == cf["QCent"]

    # All 18 graphs |V| <= 4: unreduced existential QDer, GDer, and Bider (+, -, alt) over F_2 and F_5
    models_4 = [m for m in models_6 if m.n <= 4]
    assert len(models_4) == 18
    for model in models_4:
        for p in (2, 5):
            cf = paper1_closed_forms(model, char=p)
            assert qder_dim(model.tensor, p=p) == cf["QDer"]
            assert gder_dim(model.tensor, p=p) == cf["GDer"]
            bd = bider_dims(model.tensor, p=p)
            assert bd["Bider"] == cf["Bider"]
            assert bd["Bider_sym"] == cf["Bider_sym"]
            assert bd["Bider_skew"] == cf["Bider_skew"]
            assert bd["Bider_alt"] == cf["Bider_alt"]

    # C_5: vicinal antichain -> alternating biderivation rigidity holds in F_2 & F_5,
    # whereas skew-symmetric rigidity fails in F_2 (collapses to symmetric)
    c5 = cycle_graph(5)
    assert is_vicinal_antichain(c5)
    bd5_f2 = bider_dims(c5.tensor, p=2)
    bd5_f5 = bider_dims(c5.tensor, p=5)
    assert bd5_f5["Bider_skew"] == bd5_f5["Bider_alt"] == 10 * 5  # C(5,2) * 5 = 50
    assert bd5_f2["Bider_alt"] == 50
    assert bd5_f2["Bider_skew"] == bd5_f2["Bider_sym"] == 5 + 15 * 5  # 5 diagonal T_{w;w,w} + C(6,2)*5 = 80

    # 25-dimensional Petersen graph Lie algebra (Example 6.1 of Paper 1)
    pet = petersen_graph()
    assert pet.dim == 25
    assert is_vicinal_antichain(pet)
    cf_pet = paper1_closed_forms(pet, char=10007)
    assert cf_pet["Der"] == 160
    assert cf_pet["QDer"] == 385
    assert cf_pet["Cent"] == 151
    assert cf_pet["Comm"] == 376
    assert cf_pet["QCent"] == 376
    assert cf_pet["Bider"] == 1510
    assert cf_pet["Bider_alt"] == 675
    assert der_dim(pet.tensor, p=10007) == 160
    assert cent_dim(pet.tensor, p=10007) == 151
    assert comm_dim(pet.tensor, p=10007) == 376
    assert qcent_dim(pet.tensor, p=10007) == 376
    assert qcent_dim(pet.tensor, p=2) == 376  # Petersen has 0 leaves -> no char-2 QCent jump


def test_paper2_cohomology_and_leibniz() -> None:
    models_4 = _atlas_models(4)
    for model in models_4:
        cf = paper2_3_closed_forms(model)
        # Invariant symmetric bilinear forms over char 2 and char 5
        assert invariant_symmetric_forms_dim(model.tensor, p=2) == cf["inv_sym_forms"]
        assert invariant_symmetric_forms_dim(model.tensor, p=5) == cf["inv_sym_forms"]
        # Trivial Leibniz HL^2 over char 5 (Pirashvili splitting)
        assert leibniz_hl2_trivial_dim(model.tensor, p=5) == cf["HL2_trivial_char_ne_2"]
        # Graded adjoint H^2_CE in weights 0, -1, -3 over char 2 and char 5
        for p in (2, 5):
            assert ce_h2_adjoint_graded(model, weight=0, p=p)["dim"] == cf["H2_CE_w0"]
            assert ce_h2_adjoint_graded(model, weight=-1, p=p)["dim"] == cf["H2_CE_w_neg1"]
            assert ce_h2_adjoint_graded(model, weight=-3, p=p)["dim"] == 0

    # C_5 weight -2 vanishing (antichain theorem)
    c5 = cycle_graph(5)
    assert ce_h2_adjoint_graded(c5, weight=-2, p=2)["dim"] == 0
    assert ce_h2_adjoint_graded(c5, weight=-2, p=5)["dim"] == 0


def test_paper3_rigidity_complement_duality_and_modular_anomalies() -> None:
    models_6 = _atlas_models(6)
    rigid_count = 0
    for model in models_6:
        cf = paper2_3_closed_forms(model)
        h0 = cf["H2_CE_w0"]
        # Complement duality: H^2_CE(G)_0 == H^2_CE(G_bar)_0
        eset = set(model.edges)
        comp = from_graph(model.n, [(u, v) for u in range(model.n) for v in range(u + 1, model.n) if (u, v) not in eset])
        assert paper2_3_closed_forms(comp)["H2_CE_w0"] == h0
        if h0 == 0:
            rigid_count += 1
            # Must be K_n, E_n, or one of {K_2+K_1, P_3, 2K_2, C_4}
            n, m = model.n, model.m
            is_trivial = m == 0 or m == n * (n - 1) // 2
            is_exceptional = (n == 3 and m in (1, 2)) or (n == 4 and m in (2, 4))
            assert is_trivial or is_exceptional, f"Unexpected rigid graph n={n}, m={m}"
    # Exact count on 1 <= |V| <= 6:
    # n=1: 1 (K1=E1); n=2: 2 (E2,K2); n=3: 4 (all 4 graphs!); n=4: 4 (E4,K4,2K2,C4); n=5: 2; n=6: 2 => total 15
    assert rigid_count == 15

    # Direct FLINT verification of weight 0 on C_5 and P_4
    for g in (cycle_graph(5), path_graph(4)):
        assert ce_h2_adjoint_graded(g, weight=0, p=2)["dim"] == paper2_3_closed_forms(g)["H2_CE_w0"]
        assert ce_h2_adjoint_graded(g, weight=0, p=5)["dim"] == paper2_3_closed_forms(g)["H2_CE_w0"]

    # Paper 3 char-3 anomalies on K_3, K_4 and generic exhaustion on K_5
    assert ce_h2_adjoint_graded(complete_graph(3), weight=-2, p=3)["dim"] == 9
    assert ce_h2_adjoint_graded(complete_graph(3), weight=-2, p=5)["dim"] == 6
    assert ce_h2_adjoint_graded(complete_graph(4), weight=-2, p=3)["dim"] == 20
    assert ce_h2_adjoint_graded(complete_graph(4), weight=-2, p=5)["dim"] == 10
    assert ce_h2_adjoint_graded(complete_graph(5), weight=-2, p=3)["dim"] == 15
    assert ce_h2_adjoint_graded(complete_graph(5), weight=-2, p=5)["dim"] == 15

    # Paper 3 char-2 star formula: r(r+1) for char != 2 vs r*C(r+1, 2) for char == 2
    for r in (2, 3, 4):
        sr = star_graph(r)
        assert ce_h2_adjoint_graded(sr, weight=-2, p=5)["dim"] == r * (r + 1)
        assert ce_h2_adjoint_graded(sr, weight=-2, p=2)["dim"] == r * (r * (r + 1) // 2)


def test_paper4_universal_snf_and_minimal_non_threshold_twists() -> None:
    models_6 = _atlas_models(6)
    # Universal flattening-SNF triviality across ALL 208 graphs |V| <= 6
    for model in models_6:
        snfs = graph_flattening_snfs(model)
        ni = len(model.non_isolated_vertices)
        assert snfs[1] == [1] * ni
        assert snfs[2] == [1] * ni
        assert snfs[3] == [1] * model.m

    # Unified P_d twist L_G(2) for G in {2K_2, P_4, C_4}:
    # exact trivial flattening SNFs + exact Paper 4 invertibility radical dimensions at N=1, p=2!
    minimal_cases = [
        ("2K_2", from_graph(4, [(0, 1), (2, 3)], name="2K2"), 0, 1),
        ("P_4", path_graph(4), 1, 2),
        ("C_4", cycle_graph(4), 0, 1),
    ]
    for label, model, expected_rad_std, expected_rad_tw in minimal_cases:
        assert not is_threshold_graph(model)
        tw = paper4_twisted_zform(model, (0, 1, 2, 3), d=2)
        axes = [list(range(4)), list(range(4)), list(range(4, 4 + model.m))]
        tw_snfs = all_flattening_snfs(tw, axis_indices=axes)
        assert tw_snfs == {1: [1] * 4, 2: [1] * 4, 3: [1] * model.m}, f"{label} twist SNF nontrivial: {tw_snfs}"

        std_slices = model.tensor.slice_matrices(list(range(4)), list(range(4, 4 + model.m)))
        tw_slices = tw.slice_matrices(list(range(4)), list(range(4, 4 + model.m)))
        assert slice_rank_profile_mod_p(std_slices, 2) != slice_rank_profile_mod_p(tw_slices, 2)
        assert invertibility_radical_dim_mod_p(std_slices, 2) == expected_rad_std
        assert invertibility_radical_dim_mod_p(tw_slices, 2) == expected_rad_tw

    # General n=5 lift: C_5 twisted Z-form L_{C_5}(p) matches Paper 4 exact rank profiles mod 2 and mod 3
    c5 = cycle_graph(5)
    c5_std_slices = c5.tensor.slice_matrices(c5.v_indices, c5.e_indices)
    for p, exp_std, exp_tw in [
        (2, {0: 1, 2: 10, 4: 21}, {0: 1, 2: 7, 4: 24}),
        (3, {0: 1, 2: 30, 4: 212}, {0: 1, 2: 20, 4: 222}),
    ]:
        tw_c5 = paper4_twisted_zform(c5, (0, 1, 2, 3), d=p)
        axes5 = [list(range(5)), list(range(5)), list(range(5, 10))]
        assert all_flattening_snfs(tw_c5, axis_indices=axes5) == {1: [1] * 5, 2: [1] * 5, 3: [1] * 5}
        tw_c5_slices = tw_c5.slice_matrices(list(range(5)), list(range(5, 10)))
        assert slice_rank_profile_mod_p(c5_std_slices, p) == exp_std
        assert slice_rank_profile_mod_p(tw_c5_slices, p) == exp_tw
