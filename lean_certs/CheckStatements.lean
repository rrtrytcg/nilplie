import NilplieCert

/-!
# CheckStatements.lean — Independent No-Alias Statement Contract

ZERO custom `def`, `abbrev`, `structure`, `inductive`, `class`, `instance`,
`axiom`, `opaque`, or `theorem` declarations are permitted in this file.
This contract is enforced mechanically by `check_source.py`.

Every `example` below re-states an exported headline claim using raw primitive
types and checks it directly against the proof term in `NilplieCert`.
-/

-- 1. Zero-dep finite pigeonhole: unequal target-rank counts forbid any rank-preserving bijection.
example {α β : Type} [BEq α] [LawfulBEq α] [BEq β] [LawfulBEq β]
    (xs : List α) (ys : List β) (r1 : α → Nat) (r2 : β → Nat) (target : Nat)
    (h_ne : (xs.filter (fun a => r1 a == target)).length ≠
            (ys.filter (fun b => r2 b == target)).length)
    (f : α → β) (g : β → α)
    (h_mem_f : ∀ a, a ∈ xs → f a ∈ ys)
    (h_mem_g : ∀ b, b ∈ ys → g b ∈ xs)
    (h_fg : ∀ b, b ∈ ys → f (g b) = b)
    (h_gf : ∀ a, a ∈ xs → g (f a) = a)
    (h_nd_x : xs.Nodup) (h_nd_y : ys.Nodup)
    (h_rank : ∀ a, a ∈ xs → r2 (f a) = r1 a) : False :=
  NilplieCert.not_rank_preserving_bijection_of_count_ne
    xs ys r1 r2 target h_ne f g h_mem_f h_mem_g h_fg h_gf h_nd_x h_nd_y h_rank

-- 2. TextbookBridge: sparse multiplication agrees entry-for-entry with dense Fin-indexed Int matmul.
example {m k n : Nat} (A B : NilplieCert.SparseMat)
    (hA : NilplieCert.isValidMat m k A = true)
    (hB : NilplieCert.isValidMat k n B = true)
    (i : Fin m) (j : Fin n) :
    NilplieCert.toDense (m := m) (n := n) (NilplieCert.sparseMul A B) i j =
      NilplieCert.denseMul
        (NilplieCert.toDense (m := m) (n := k) A)
        (NilplieCert.toDense (m := k) (n := n) B) i j :=
  NilplieCert.toDense_sparseMul A B hA hB i j

-- 3. Dense right-inverse contract for TrivialSNFRightInvCert.
example {m n : Nat} {M R : NilplieCert.SparseMat}
    (cert : NilplieCert.TrivialSNFRightInvCert m n M R) (i j : Fin m) :
    NilplieCert.denseMul
      (NilplieCert.toDense (m := m) (n := n) M)
      (NilplieCert.toDense (m := n) (n := m) R) i j =
    if i = j then (1 : Int) else (0 : Int) :=
  cert.dense_right_inv i j

-- 4. Dense factorization contract for TrivialSNFFactorizationCert.
example {m n r : Nat} {M P Lp Q Rq : NilplieCert.SparseMat}
    (cert : NilplieCert.TrivialSNFFactorizationCert m n r M P Lp Q Rq) :
    (∀ (i : Fin m) (j : Fin n),
      NilplieCert.denseMul
        (NilplieCert.toDense (m := m) (n := r) P)
        (NilplieCert.toDense (m := r) (n := n) Q) i j =
      NilplieCert.toDense (m := m) (n := n) M i j) ∧
    (∀ (i j : Fin r),
      NilplieCert.denseMul
        (NilplieCert.toDense (m := r) (n := m) Lp)
        (NilplieCert.toDense (m := m) (n := r) P) i j =
      if i = j then (1 : Int) else (0 : Int)) ∧
    (∀ (i j : Fin r),
      NilplieCert.denseMul
        (NilplieCert.toDense (m := r) (n := n) Q)
        (NilplieCert.toDense (m := n) (n := r) Rq) i j =
      if i = j then (1 : Int) else (0 : Int)) :=
  cert.dense_sound

-- 5. Dense unimodular SNF contract for ExtendedSNFCert.
example {m n r : Nat} {ds : NilplieCert.BTree Int} {M U Uinv V Vinv : NilplieCert.SparseMat}
    (cert : NilplieCert.ExtendedSNFCert m n r ds M U Uinv V Vinv) :
    (∀ (i j : Fin m),
      NilplieCert.denseMul
        (NilplieCert.toDense (m := m) (n := m) U)
        (NilplieCert.toDense (m := m) (n := m) Uinv) i j =
      if i = j then (1 : Int) else (0 : Int)) ∧
    (∀ (i j : Fin m),
      NilplieCert.denseMul
        (NilplieCert.toDense (m := m) (n := m) Uinv)
        (NilplieCert.toDense (m := m) (n := m) U) i j =
      if i = j then (1 : Int) else (0 : Int)) ∧
    (∀ (i j : Fin n),
      NilplieCert.denseMul
        (NilplieCert.toDense (m := n) (n := n) V)
        (NilplieCert.toDense (m := n) (n := n) Vinv) i j =
      if i = j then (1 : Int) else (0 : Int)) ∧
    (∀ (i j : Fin n),
      NilplieCert.denseMul
        (NilplieCert.toDense (m := n) (n := n) Vinv)
        (NilplieCert.toDense (m := n) (n := n) V) i j =
      if i = j then (1 : Int) else (0 : Int)) ∧
    (∀ (i : Fin m) (j : Fin n),
      NilplieCert.denseMul
        (NilplieCert.denseMul
          (NilplieCert.toDense (m := m) (n := m) U)
          (NilplieCert.toDense (m := m) (n := n) M))
        (NilplieCert.toDense (m := n) (n := n) V) i j =
      if i.val = j.val then ds.lookup 0 i.val else (0 : Int)) :=
  cert.dense_sound

-- 6. K_3 and K_4 char-3 weight -2 cohomology torsion & nullity contracts.
example : NilplieCert.K3Char3Cert.d2_neg2_extended_snf.nullityQ = (6 : Nat) :=
  NilplieCert.K3Char3Cert.h2_neg2_nullity_Q

example : NilplieCert.torsionCount 3 NilplieCert.K3Char3Cert.d2_neg2_diag = (3 : Nat) :=
  NilplieCert.K3Char3Cert.h2_neg2_torsion_count_p3

example : NilplieCert.K3Char3Cert.d2_neg2_extended_snf.nullityModP 3 = (9 : Nat) :=
  NilplieCert.K3Char3Cert.h2_neg2_nullity_F3

example : NilplieCert.K4Char3Cert.d2_neg2_extended_snf.nullityQ = (10 : Nat) :=
  NilplieCert.K4Char3Cert.h2_neg2_nullity_Q

example : NilplieCert.torsionCount 3 NilplieCert.K4Char3Cert.d2_neg2_diag = (10 : Nat) :=
  NilplieCert.K4Char3Cert.h2_neg2_torsion_count_p3

example : NilplieCert.K4Char3Cert.d2_neg2_extended_snf.nullityModP 3 = (20 : Nat) :=
  NilplieCert.K4Char3Cert.h2_neg2_nullity_F3

-- 7. H_{3,5,4} twisted balanced 2|2 cut 2-torsion rank-drop contracts (all 3 cuts).
example :
    NilplieCert.H3_5_4_Torsion2v2Cert.tw_cut2v2_1_extended_snf.rankModP 2 = (9 : Nat) ∧
    NilplieCert.H3_5_4_Torsion2v2Cert.tw_cut2v2_1_diag.size = (10 : Nat) :=
  NilplieCert.H3_5_4_Torsion2v2Cert.tw_cut2v2_1_mod2_rank_drop

example :
    NilplieCert.H3_5_4_Torsion2v2Cert.tw_cut2v2_2_extended_snf.rankModP 2 = (9 : Nat) ∧
    NilplieCert.H3_5_4_Torsion2v2Cert.tw_cut2v2_2_diag.size = (10 : Nat) :=
  NilplieCert.H3_5_4_Torsion2v2Cert.tw_cut2v2_2_mod2_rank_drop

example :
    NilplieCert.H3_5_4_Torsion2v2Cert.tw_cut2v2_3_extended_snf.rankModP 2 = (9 : Nat) ∧
    NilplieCert.H3_5_4_Torsion2v2Cert.tw_cut2v2_3_diag.size = (10 : Nat) :=
  NilplieCert.H3_5_4_Torsion2v2Cert.tw_cut2v2_3_mod2_rank_drop

-- 8. Seven-flattening-blind mod-2 non-equivalence contracts (Sunflower5 & TwoK3).
example (f g : Fin 4 → Fin 4)
    (h_fg : ∀ b, b ∈ NilplieCert.fin4Coords → f (g b) = b)
    (h_gf : ∀ a, a ∈ NilplieCert.fin4Coords → g (f a) = a)
    (h_rank : ∀ a, a ∈ NilplieCert.fin4Coords →
      NilplieCert.Sunflower5Cert.sep_twRank (f a) = NilplieCert.Sunflower5Cert.sep_stdRank a) :
    False :=
  NilplieCert.Sunflower5Cert.sep_no_mod2_rank_preserving_equiv f g h_fg h_gf h_rank

example (f g : Fin 4 → Fin 4)
    (h_fg : ∀ b, b ∈ NilplieCert.fin4Coords → f (g b) = b)
    (h_gf : ∀ a, a ∈ NilplieCert.fin4Coords → g (f a) = a)
    (h_rank : ∀ a, a ∈ NilplieCert.fin4Coords →
      NilplieCert.TwoK3Cert.sep_twRank (f a) = NilplieCert.TwoK3Cert.sep_stdRank a) :
    False :=
  NilplieCert.TwoK3Cert.sep_no_mod2_rank_preserving_equiv f g h_fg h_gf h_rank

-- 9. Auto-refutation contracts: K2 QCent != Comm (mod 2), F23 H2 (mod 5), Q6 Gerstenhaber (Z & F2).
example : (9 - 3 : Nat) ≠ (9 - 5 : Nat) :=
  NilplieCert.RefuteK2QCentNeComm.refutation_nullity_diff.nullity_ne

example : (50 - 24 : Nat) ≠ (24 : Nat) :=
  NilplieCert.RefuteF23Char5H2.refutation_nullity_ne_target.nullity_ne

example :
    NilplieCert.matGet (NilplieCert.sparseMul NilplieCert.RefuteQ6ObsZ.obs_lam NilplieCert.RefuteQ6ObsZ.obs_sq) 0 0 ≠ (0 : Int) :=
  NilplieCert.RefuteQ6ObsZ.refutation_obstructed_deformation.pairing_nonzero

example :
    NilplieCert.matGet (NilplieCert.sparseMulMod 2 NilplieCert.RefuteQ6ObsF2.obs_lam NilplieCert.RefuteQ6ObsF2.obs_sq) 0 0 % (2 : Int) ≠ (0 : Int) :=
  NilplieCert.RefuteQ6ObsF2.refutation_obstructed_deformation.pairing_nonzero

-- 10. Zero-dep Homology & spectral-sequence contracts (NilplieCert.Homology).
example {S1 S2 : NilplieCert.Homology.FirstQuadSS} (f : NilplieCert.Homology.SSMorphism S1 S2)
    {A1 : NilplieCert.Homology.FilteredAbutment S1} {A2 : NilplieCert.Homology.FilteredAbutment S2}
    (φ : NilplieCert.Homology.AbutmentMor f A1 A2)
    (hE2 : ∀ p q, NilplieCert.Homology.IsBijective ((f.mor 0).map p q).toFun) (n : Nat) :
    NilplieCert.Homology.IsBijective (φ.mapH n).toFun :=
  NilplieCert.Homology.ss_comparison_forward f φ hE2 n

example {S1 S2 : NilplieCert.Homology.FirstQuadSS} (f : NilplieCert.Homology.SSMorphism S1 S2)
    {A1 : NilplieCert.Homology.FilteredAbutment S1} {A2 : NilplieCert.Homology.FilteredAbutment S2}
    (φ : NilplieCert.Homology.AbutmentMor f A1 A2)
    (hH : ∀ n : Nat, NilplieCert.Homology.IsBijective (φ.mapH n).toFun)
    (hBase : ∀ p : Int, NilplieCert.Homology.IsBijective ((f.mor 0).map p 0).toFun)
    (hRow : ∀ q : Nat, NilplieCert.Homology.IsBijective ((f.mor 0).map 0 (q : Int)).toFun →
      ∀ p : Nat, NilplieCert.Homology.IsBijective ((f.mor 0).map (p : Int) (q : Int)).toFun)
    (hEdge : ∀ q : Nat,
      (∀ q' < q, ∀ p : Nat, NilplieCert.Homology.IsBijective ((f.mor 0).map (p : Int) (q' : Int)).toFun) →
      (∀ r, r < NilplieCert.Homology.stabIdx 0 q →
        NilplieCert.Homology.IsInjective ((f.mor r).map (0 + (r + 2 : Nat)) ((q : Int) - (r + 2 : Nat) + 1)).toFun) ∧
      (∀ r, r < NilplieCert.Homology.stabIdx 0 q → ∀ y2 : (S2.page r).E 0 (q : Int),
        ∃ x1 : (S1.page r).E 0 (q : Int),
          ((f.mor r).map (0 + (r + 2 : Nat)) ((q : Int) - (r + 2 : Nat) + 1)).toFun (((S1.page r).d 0 (q : Int)).toFun x1) =
          ((S2.page r).d 0 (q : Int)).toFun y2))
    (hLowerInf : ∀ q : Nat,
      (∀ q' < q, ∀ p : Nat, NilplieCert.Homology.IsBijective ((f.mor 0).map (p : Int) (q' : Int)).toFun) →
      ∀ p, 1 ≤ p → p ≤ q → NilplieCert.Homology.IsBijective (f.mapInf p (q - p)).toFun) :
    ∀ q : Nat, NilplieCert.Homology.IsBijective ((f.mor 0).map 0 (q : Int)).toFun :=
  NilplieCert.Homology.zeeman_comparison_converse f φ hH hBase hRow hEdge hLowerInf

example (F : NilplieCert.Homology.BoundedFilteredComplex) (r : Nat) (p q : Int) :
    NilplieCert.Homology.IsBijective (NilplieCert.Homology.stepMapHom F r p q).toFun :=
  NilplieCert.Homology.stepMapHom_bijective F r p q

noncomputable example (F : NilplieCert.Homology.BoundedFilteredComplex) :
    NilplieCert.Homology.FirstQuadSS :=
  NilplieCert.Homology.filteredSS F

noncomputable example (F : NilplieCert.Homology.BoundedFilteredComplex) :
    NilplieCert.Homology.FilteredAbutment (NilplieCert.Homology.filteredSS F) :=
  NilplieCert.Homology.filteredAbutment F

-- 11. Dual-annihilator obstruction & p-torsion cohomology bridges.
example (K : NilplieCert.Homology.CochainComplex) (n : Int)
    (z : NilplieCert.Homology.CCocycle K n) {A : Type} (abA : NilplieCert.Homology.AbGrp A)
    (lam : NilplieCert.Homology.AbHom (K.ab n) abA)
    (hvanish : ∀ w : K.C (n - 1), lam.toFun ((K.dIn n).toFun w) = abA.zero)
    (hnonzero : lam.toFun z.val ≠ abA.zero) :
    NilplieCert.Homology.ccohomClass K z ≠ (NilplieCert.Homology.ccohomAbGrp K n).zero :=
  NilplieCert.Homology.cohomClass_ne_zero_of_pairing K n z abA lam hvanish hnonzero

example (K : NilplieCert.Homology.CochainComplex) (n : Int)
    (z : NilplieCert.Homology.CCocycle K n) {A : Type} (abA : NilplieCert.Homology.AbGrp A)
    (lam : NilplieCert.Homology.AbHom (K.ab n) abA)
    (inSub : A → Prop)
    (hvanish : ∀ w : K.C (n - 1), inSub (lam.toFun ((K.dIn n).toFun w)))
    (hnonzero : ¬ inSub (lam.toFun z.val)) :
    NilplieCert.Homology.ccohomClass K z ≠ (NilplieCert.Homology.ccohomAbGrp K n).zero :=
  NilplieCert.Homology.cohomClass_ne_zero_of_modP_pairing K n z abA lam inSub hvanish hnonzero

example (K : NilplieCert.Homology.CochainComplex) (n : Int) (p : Nat)
    (z : NilplieCert.Homology.CCocycle K n) (w : K.C (n - 1))
    (htor : (K.dIn n).toFun w = NilplieCert.Homology.abNSmul (K.ab n) p z.val)
    (hnondiv : ∀ u : K.C (n - 1), (K.dIn n).toFun w ≠ (K.dIn n).toFun (NilplieCert.Homology.abNSmul (K.ab (n - 1)) p u)) :
    NilplieCert.Homology.abNSmul (NilplieCert.Homology.ccohomAbGrp K n) p (NilplieCert.Homology.ccohomClass K z) =
      (NilplieCert.Homology.ccohomAbGrp K n).zero ∧
    (∀ u : K.C (n - 1), w ≠ NilplieCert.Homology.abNSmul (K.ab (n - 1)) p u) :=
  NilplieCert.Homology.bockstein_p_torsion_criterion K n p z w htor hnondiv

-- 12. Live ExtendedSNFCert -> bockstein_p_torsion_criterion bridge pins.
example {m n r p k : Nat} {ds : NilplieCert.BTree Int} {M U Uinv V Vinv : NilplieCert.SparseMat}
    (cert : NilplieCert.ExtendedSNFCert m n r ds M U Uinv V Vinv)
    (hp : p ≥ 2) (hkm : k < m) (hkn : k < n)
    (hdiag : ds.lookup 0 k = (p : Int)) :
    let Md := NilplieCert.toDense (m := m) (n := n) M
    let K := NilplieCert.HomologyBridge.twoTermComplex Md
    let z : NilplieCert.Homology.CCocycle K 2 :=
      ⟨fun i => NilplieCert.toDense (m := m) (n := m) Uinv i ⟨k, hkm⟩, rfl⟩
    let w : K.C (2 - 1) := fun j => NilplieCert.toDense (m := n) (n := n) V j ⟨k, hkn⟩
    NilplieCert.Homology.abNSmul (NilplieCert.Homology.ccohomAbGrp K 2) p
      (NilplieCert.Homology.ccohomClass K z) = (NilplieCert.Homology.ccohomAbGrp K 2).zero ∧
    (∀ u : K.C (2 - 1), w ≠ NilplieCert.Homology.abNSmul (K.ab (2 - 1)) p u) ∧
    NilplieCert.Homology.ccohomClass K z ≠ (NilplieCert.Homology.ccohomAbGrp K 2).zero :=
  NilplieCert.HomologyBridge.extendedSNF_bockstein_p_torsion cert hp hkm hkn hdiag

example :
    let K := NilplieCert.HomologyBridge.twoTermComplex
      (NilplieCert.toDense (m := 30) (n := 36) NilplieCert.K3Char3Cert.d2_neg2_M)
    let z : NilplieCert.Homology.CCocycle K 2 :=
      ⟨fun i => NilplieCert.toDense (m := 30) (n := 30) NilplieCert.K3Char3Cert.d2_neg2_Uinv i ⟨27, by omega⟩, rfl⟩
    let w : K.C (2 - 1) :=
      fun j => NilplieCert.toDense (m := 36) (n := 36) NilplieCert.K3Char3Cert.d2_neg2_V j ⟨27, by omega⟩
    NilplieCert.Homology.abNSmul (NilplieCert.Homology.ccohomAbGrp K 2) 3
      (NilplieCert.Homology.ccohomClass K z) = (NilplieCert.Homology.ccohomAbGrp K 2).zero ∧
    (∀ u : K.C (2 - 1), w ≠ NilplieCert.Homology.abNSmul (K.ab (2 - 1)) 3 u) ∧
    NilplieCert.Homology.ccohomClass K z ≠ (NilplieCert.Homology.ccohomAbGrp K 2).zero :=
  NilplieCert.HomologyBridge.k3_char3_live_torsion

example :
    let K := NilplieCert.HomologyBridge.twoTermComplex
      (NilplieCert.toDense (m := 226) (n := 186) NilplieCert.K4Char3Cert.d2_neg2_M)
    let z : NilplieCert.Homology.CCocycle K 2 :=
      ⟨fun i => NilplieCert.toDense (m := 226) (n := 226) NilplieCert.K4Char3Cert.d2_neg2_Uinv i ⟨175, by omega⟩, rfl⟩
    let w : K.C (2 - 1) :=
      fun j => NilplieCert.toDense (m := 186) (n := 186) NilplieCert.K4Char3Cert.d2_neg2_V j ⟨175, by omega⟩
    NilplieCert.Homology.abNSmul (NilplieCert.Homology.ccohomAbGrp K 2) 3
      (NilplieCert.Homology.ccohomClass K z) = (NilplieCert.Homology.ccohomAbGrp K 2).zero ∧
    (∀ u : K.C (2 - 1), w ≠ NilplieCert.Homology.abNSmul (K.ab (2 - 1)) 3 u) ∧
    NilplieCert.Homology.ccohomClass K z ≠ (NilplieCert.Homology.ccohomAbGrp K 2).zero :=
  NilplieCert.HomologyBridge.k4_char3_live_torsion

-- 13. Live GerstenhaberObstructionCert -> [Sq(c)] ≠ 0 ∈ CCohom bridge pins.
example {d nrows3 ncols2 : Nat} {d2 cCol sqCol lamRow : NilplieCert.SparseMat}
    (cert : NilplieCert.GerstenhaberObstructionCert 0 d nrows3 ncols2 d2 cCol sqCol lamRow) :
    let K := NilplieCert.HomologyBridge.twoTermComplex (NilplieCert.toDense (m := nrows3) (n := ncols2) d2)
    let sq : NilplieCert.Homology.CCocycle K 2 :=
      ⟨fun i => NilplieCert.toDense (m := nrows3) (n := 1) sqCol i ⟨0, by omega⟩, rfl⟩
    NilplieCert.Homology.ccohomClass K sq ≠ (NilplieCert.Homology.ccohomAbGrp K 2).zero :=
  NilplieCert.HomologyBridge.gerstenhaber_cohom_ne_zero cert

example :
    let K := NilplieCert.HomologyBridge.twoTermComplex
      (NilplieCert.toDense (m := 120) (n := 90) NilplieCert.RefuteQ6ObsZ.obs_d2)
    let sq : NilplieCert.Homology.CCocycle K 2 :=
      ⟨fun i => NilplieCert.toDense (m := 120) (n := 1) NilplieCert.RefuteQ6ObsZ.obs_sq i ⟨0, by omega⟩, rfl⟩
    NilplieCert.Homology.ccohomClass K sq ≠ (NilplieCert.Homology.ccohomAbGrp K 2).zero :=
  NilplieCert.HomologyBridge.q6_obs_Z_live_cohom_ne_zero

example :
    let K := NilplieCert.HomologyBridge.twoTermComplex
      (NilplieCert.toDense (m := 120) (n := 90) NilplieCert.RefuteQ6ObsF2.obs_d2)
    let sq : NilplieCert.Homology.CCocycle K 2 :=
      ⟨fun i => NilplieCert.toDense (m := 120) (n := 1) NilplieCert.RefuteQ6ObsF2.obs_sq i ⟨0, by omega⟩, rfl⟩
    NilplieCert.Homology.ccohomClass K sq ≠ (NilplieCert.Homology.ccohomAbGrp K 2).zero :=
  NilplieCert.HomologyBridge.q6_obs_F2_live_cohom_ne_zero

-- 14. RefuteF23Char5H2 (mod 5), Bockstein exactness, & Heisenberg Lie-HS transgression pins.
example :
    let K := NilplieCert.HomologyBridge.twoTermComplex
      (NilplieCert.toDense (m := 37) (n := 50) NilplieCert.RefuteF23Char5H2.d2_f23_M)
    let z : NilplieCert.Homology.CCocycle K 2 := ⟨fun i => if i.val = 11 then 1 else 0, rfl⟩
    NilplieCert.Homology.ccohomClass K z ≠ (NilplieCert.Homology.ccohomAbGrp K 2).zero :=
  NilplieCert.HomologyBridge.f23_char5_live_cohom_ne_zero

example (K : NilplieCert.Homology.CochainComplex) (n : Int) (p : Nat)
    (htf : ∀ x : K.C (n + 1), NilplieCert.Homology.abNSmul (K.ab (n + 1)) p x = (K.ab (n + 1)).zero → x = (K.ab (n + 1)).zero)
    (w : K.C (n - 1)) (z : K.C n)
    (hd : (K.dIn n).toFun w = NilplieCert.Homology.abNSmul (K.ab n) p z) :
    NilplieCert.Homology.CIsCocycle K n z :=
  NilplieCert.HomologyBridge.bockstein_lift_is_cocycle K n p htf w z hd

example :
    let K := NilplieCert.HomologyBridge.twoTermComplex
      (NilplieCert.toDense (m := 30) (n := 36) NilplieCert.K3Char3Cert.d2_neg2_M)
    let w : K.C (2 - 1) :=
      fun j => NilplieCert.toDense (m := 36) (n := 36) NilplieCert.K3Char3Cert.d2_neg2_V j ⟨27, by omega⟩
    ¬ ∃ (u w' : K.C (2 - 1)),
        w = (K.ab (2 - 1)).add (NilplieCert.Homology.abNSmul (K.ab (2 - 1)) 3 u) w' ∧
        (K.dIn 2).toFun w' = (K.ab 2).zero :=
  NilplieCert.HomologyBridge.k3_char3_bockstein_no_lift

noncomputable example : NilplieCert.Homology.FirstQuadSS :=
  NilplieCert.HomologyBridge.heisenbergSS

noncomputable example : NilplieCert.Homology.FilteredAbutment NilplieCert.HomologyBridge.heisenbergSS :=
  NilplieCert.HomologyBridge.heisenbergAbutment

example :
    let K := NilplieCert.HomologyBridge.twoTermComplex
      (NilplieCert.toDense (m := 226) (n := 186) NilplieCert.K4Char3Cert.d2_neg2_M)
    let w : K.C (2 - 1) :=
      fun j => NilplieCert.toDense (m := 186) (n := 186) NilplieCert.K4Char3Cert.d2_neg2_V j ⟨175, by omega⟩
    ¬ ∃ (u w' : K.C (2 - 1)),
        w = (K.ab (2 - 1)).add (NilplieCert.Homology.abNSmul (K.ab (2 - 1)) 3 u) w' ∧
        (K.dIn 2).toFun w' = (K.ab 2).zero :=
  NilplieCert.HomologyBridge.k4_char3_bockstein_no_lift

-- 15. Arbitrary p^r-torsion Bockstein spectral sequence pins.
example (K : NilplieCert.Homology.CochainComplex) (n : Int) (p r : Nat)
    (z : NilplieCert.Homology.CCocycle K n) (w : K.C (n - 1))
    (htor : (K.dIn n).toFun w = NilplieCert.Homology.abNSmul (K.ab n) (NilplieCert.Homology.natPow p r) z.val) :
    NilplieCert.Homology.abNSmul (NilplieCert.Homology.ccohomAbGrp K n) (NilplieCert.Homology.natPow p r)
      (NilplieCert.Homology.ccohomClass K z) = (NilplieCert.Homology.ccohomAbGrp K n).zero ∧
    (∀ s : Nat, s < r → NilplieCert.Homology.IsBocksteinZr K p s (n - 1) w) ∧
    (∀ s : Nat, s < r → ∃ y : K.C n,
      (K.dIn n).toFun w = NilplieCert.Homology.abNSmul (K.ab n) (NilplieCert.Homology.natPow p s) y ∧
      NilplieCert.Homology.IsModPMult K n p y) ∧
    NilplieCert.Homology.IsBocksteinZr K p r (n - 1) w ∧
    NilplieCert.Homology.IsBocksteinBr K p (r + 1) n z.val :=
  NilplieCert.Homology.bockstein_pr_torsion_page_r K n p r z w htor

example :
    let K := NilplieCert.HomologyBridge.twoTermComplex
      (NilplieCert.toDense (m := 2) (n := 2) NilplieCert.HomologyBridge.diag4_8_Mat)
    let z : NilplieCert.Homology.CCocycle K 2 :=
      ⟨fun i => NilplieCert.toDense (m := 2) (n := 2) NilplieCert.HomologyBridge.eye2Mat i ⟨0, by omega⟩, rfl⟩
    let w : K.C (2 - 1) :=
      fun j => NilplieCert.toDense (m := 2) (n := 2) NilplieCert.HomologyBridge.eye2Mat j ⟨0, by omega⟩
    NilplieCert.Homology.abNSmul (NilplieCert.Homology.ccohomAbGrp K 2) (NilplieCert.Homology.natPow 2 2)
      (NilplieCert.Homology.ccohomClass K z) = (NilplieCert.Homology.ccohomAbGrp K 2).zero ∧
    (∀ s : Nat, s < 2 → NilplieCert.Homology.abNSmul (NilplieCert.Homology.ccohomAbGrp K 2)
      (NilplieCert.Homology.natPow 2 s) (NilplieCert.Homology.ccohomClass K z) ≠ (NilplieCert.Homology.ccohomAbGrp K 2).zero) ∧
    (∀ s : Nat, s < 2 → NilplieCert.Homology.IsBocksteinZr K 2 s (2 - 1) w) ∧
    (∀ s : Nat, s < 2 → ∃ y : K.C 2,
      (K.dIn 2).toFun w = NilplieCert.Homology.abNSmul (K.ab 2) (NilplieCert.Homology.natPow 2 s) y ∧
      NilplieCert.Homology.IsModPMult K 2 2 y) ∧
    NilplieCert.Homology.IsBocksteinZr K 2 2 (2 - 1) w ∧
    ¬ NilplieCert.Homology.IsBocksteinBr K 2 2 2 z.val ∧
    NilplieCert.Homology.IsBocksteinBr K 2 (2 + 1) 2 z.val :=
  NilplieCert.HomologyBridge.h3_4_p2_live_bockstein_r2

example :
    let K := NilplieCert.HomologyBridge.twoTermComplex
      (NilplieCert.toDense (m := 2) (n := 2) NilplieCert.HomologyBridge.diag4_8_Mat)
    let z : NilplieCert.Homology.CCocycle K 2 :=
      ⟨fun i => NilplieCert.toDense (m := 2) (n := 2) NilplieCert.HomologyBridge.eye2Mat i ⟨1, by omega⟩, rfl⟩
    let w : K.C (2 - 1) :=
      fun j => NilplieCert.toDense (m := 2) (n := 2) NilplieCert.HomologyBridge.eye2Mat j ⟨1, by omega⟩
    NilplieCert.Homology.abNSmul (NilplieCert.Homology.ccohomAbGrp K 2) (NilplieCert.Homology.natPow 2 3)
      (NilplieCert.Homology.ccohomClass K z) = (NilplieCert.Homology.ccohomAbGrp K 2).zero ∧
    (∀ s : Nat, s < 3 → NilplieCert.Homology.abNSmul (NilplieCert.Homology.ccohomAbGrp K 2)
      (NilplieCert.Homology.natPow 2 s) (NilplieCert.Homology.ccohomClass K z) ≠ (NilplieCert.Homology.ccohomAbGrp K 2).zero) ∧
    (∀ s : Nat, s < 3 → NilplieCert.Homology.IsBocksteinZr K 2 s (2 - 1) w) ∧
    (∀ s : Nat, s < 3 → ∃ y : K.C 2,
      (K.dIn 2).toFun w = NilplieCert.Homology.abNSmul (K.ab 2) (NilplieCert.Homology.natPow 2 s) y ∧
      NilplieCert.Homology.IsModPMult K 2 2 y) ∧
    NilplieCert.Homology.IsBocksteinZr K 2 3 (2 - 1) w ∧
    ¬ NilplieCert.Homology.IsBocksteinBr K 2 3 2 z.val ∧
    NilplieCert.Homology.IsBocksteinBr K 2 (3 + 1) 2 z.val :=
  NilplieCert.HomologyBridge.h3_8_p2_live_bockstein_r3

example :
    let K := NilplieCert.HomologyBridge.twoTermComplex
      (NilplieCert.toDense (m := 2) (n := 2) NilplieCert.HomologyBridge.diag9_27_Mat)
    let z : NilplieCert.Homology.CCocycle K 2 :=
      ⟨fun i => NilplieCert.toDense (m := 2) (n := 2) NilplieCert.HomologyBridge.eye2Mat i ⟨0, by omega⟩, rfl⟩
    let w : K.C (2 - 1) :=
      fun j => NilplieCert.toDense (m := 2) (n := 2) NilplieCert.HomologyBridge.eye2Mat j ⟨0, by omega⟩
    NilplieCert.Homology.abNSmul (NilplieCert.Homology.ccohomAbGrp K 2) (NilplieCert.Homology.natPow 3 2)
      (NilplieCert.Homology.ccohomClass K z) = (NilplieCert.Homology.ccohomAbGrp K 2).zero ∧
    (∀ s : Nat, s < 2 → NilplieCert.Homology.abNSmul (NilplieCert.Homology.ccohomAbGrp K 2)
      (NilplieCert.Homology.natPow 3 s) (NilplieCert.Homology.ccohomClass K z) ≠ (NilplieCert.Homology.ccohomAbGrp K 2).zero) ∧
    (∀ s : Nat, s < 2 → NilplieCert.Homology.IsBocksteinZr K 3 s (2 - 1) w) ∧
    (∀ s : Nat, s < 2 → ∃ y : K.C 2,
      (K.dIn 2).toFun w = NilplieCert.Homology.abNSmul (K.ab 2) (NilplieCert.Homology.natPow 3 s) y ∧
      NilplieCert.Homology.IsModPMult K 2 3 y) ∧
    NilplieCert.Homology.IsBocksteinZr K 3 2 (2 - 1) w ∧
    ¬ NilplieCert.Homology.IsBocksteinBr K 3 2 2 z.val ∧
    NilplieCert.Homology.IsBocksteinBr K 3 (2 + 1) 2 z.val :=
  NilplieCert.HomologyBridge.h4_9_p3_live_bockstein_r2

example :
    let K := NilplieCert.HomologyBridge.twoTermComplex
      (NilplieCert.toDense (m := 2) (n := 2) NilplieCert.HomologyBridge.diag9_27_Mat)
    let z : NilplieCert.Homology.CCocycle K 2 :=
      ⟨fun i => NilplieCert.toDense (m := 2) (n := 2) NilplieCert.HomologyBridge.eye2Mat i ⟨1, by omega⟩, rfl⟩
    let w : K.C (2 - 1) :=
      fun j => NilplieCert.toDense (m := 2) (n := 2) NilplieCert.HomologyBridge.eye2Mat j ⟨1, by omega⟩
    NilplieCert.Homology.abNSmul (NilplieCert.Homology.ccohomAbGrp K 2) (NilplieCert.Homology.natPow 3 3)
      (NilplieCert.Homology.ccohomClass K z) = (NilplieCert.Homology.ccohomAbGrp K 2).zero ∧
    (∀ s : Nat, s < 3 → NilplieCert.Homology.abNSmul (NilplieCert.Homology.ccohomAbGrp K 2)
      (NilplieCert.Homology.natPow 3 s) (NilplieCert.Homology.ccohomClass K z) ≠ (NilplieCert.Homology.ccohomAbGrp K 2).zero) ∧
    (∀ s : Nat, s < 3 → NilplieCert.Homology.IsBocksteinZr K 3 s (2 - 1) w) ∧
    (∀ s : Nat, s < 3 → ∃ y : K.C 2,
      (K.dIn 2).toFun w = NilplieCert.Homology.abNSmul (K.ab 2) (NilplieCert.Homology.natPow 3 s) y ∧
      NilplieCert.Homology.IsModPMult K 2 3 y) ∧
    NilplieCert.Homology.IsBocksteinZr K 3 3 (2 - 1) w ∧
    ¬ NilplieCert.Homology.IsBocksteinBr K 3 3 2 z.val ∧
    NilplieCert.Homology.IsBocksteinBr K 3 (3 + 1) 2 z.val :=
  NilplieCert.HomologyBridge.h4_27_p3_live_bockstein_r3

-- 13. Zero-dep, choice-free RUP UNSAT verifier & bridge pins (NilplieCert.SatRUP).
example (F : List (List NilplieCert.SatRUP.Lit)) (proof : List NilplieCert.SatRUP.RUPAction)
    (h : NilplieCert.SatRUP.verifyRUPRefutation F proof = true) :
    ∀ ρ : NilplieCert.SatRUP.Pos → Bool, NilplieCert.SatRUP.evalFormula ρ F = false :=
  NilplieCert.SatRUP.verifyRUPRefutation_sound F proof h

example (ρ : NilplieCert.SatRUP.Pos → Bool) (x y z : NilplieCert.SatRUP.Pos) :
    (NilplieCert.SatRUP.evalClause ρ [.neg x, .neg y, .pos z] = true ∧
     NilplieCert.SatRUP.evalClause ρ [.pos x, .neg z] = true ∧
     NilplieCert.SatRUP.evalClause ρ [.pos y, .neg z] = true) ↔
    ρ z = (ρ x && ρ y) :=
  NilplieCert.SatRUP.tseitin_and_sound ρ x y z

example (ρ : NilplieCert.SatRUP.Pos → Bool) (a b c z : NilplieCert.SatRUP.Pos) :
    (NilplieCert.SatRUP.evalClause ρ [.pos a, .pos b, .pos c, .neg z] = true ∧
     NilplieCert.SatRUP.evalClause ρ [.pos a, .neg b, .neg c, .neg z] = true ∧
     NilplieCert.SatRUP.evalClause ρ [.neg a, .pos b, .neg c, .neg z] = true ∧
     NilplieCert.SatRUP.evalClause ρ [.neg a, .neg b, .pos c, .neg z] = true ∧
     NilplieCert.SatRUP.evalClause ρ [.neg a, .neg b, .neg c, .pos z] = true ∧
     NilplieCert.SatRUP.evalClause ρ [.neg a, .pos b, .pos c, .pos z] = true ∧
     NilplieCert.SatRUP.evalClause ρ [.pos a, .neg b, .pos c, .pos z] = true ∧
     NilplieCert.SatRUP.evalClause ρ [.pos a, .pos b, .neg c, .pos z] = true) ↔
    ρ z = Bool.xor (Bool.xor (ρ a) (ρ b)) (ρ c) :=
  NilplieCert.SatRUP.tseitin_xor3_sound ρ a b c z

example (P : List (List Bool) → Prop) (hinv : NilplieCert.SatRUP.AdjSwapInv P) :
    (∃ xs, P xs) → ∃ xs, P xs ∧ NilplieCert.SatRUP.IsLexSorted xs :=
  NilplieCert.SatRUP.exists_lex_sorted_perm P hinv

-- 14. Zero-axiom, zero-Nat/Int Hilbert Nullstellensatz & ideal membership pins (NilplieCert.Nullstellensatz).
example {α : Type} (R : NilplieCert.Nullstellensatz.CommRing α)
    (ρ : NilplieCert.Nullstellensatz.Pos → α)
    (c : NilplieCert.Nullstellensatz.ZInt)
    (hs fs : List NilplieCert.Nullstellensatz.Poly)
    (hcheck : NilplieCert.Nullstellensatz.polyBeq
      (NilplieCert.Nullstellensatz.polyLinComb hs fs)
      (List.cons (Prod.mk List.nil c) List.nil) = true)
    (hc_ne : NilplieCert.Nullstellensatz.evalZInt R c ≠ R.zero) :
    NilplieCert.Nullstellensatz.AllPolyZero R ρ fs → False :=
  NilplieCert.Nullstellensatz.nullstellensatz_z_sound R ρ c hs fs hcheck hc_ne

example {α : Type} (R : NilplieCert.Nullstellensatz.CommRing α)
    (ρ : NilplieCert.Nullstellensatz.Pos → α)
    (p : NilplieCert.Nullstellensatz.Pos)
    (hs fs : List NilplieCert.Nullstellensatz.Poly)
    (q : NilplieCert.Nullstellensatz.Poly)
    (hchar : NilplieCert.Nullstellensatz.evalPos R p = R.zero)
    (hone_ne : R.one ≠ R.zero)
    (hcheck : NilplieCert.Nullstellensatz.polyBeq
      (NilplieCert.Nullstellensatz.polyAdd
        (NilplieCert.Nullstellensatz.polyLinComb hs fs)
        (NilplieCert.Nullstellensatz.polyMul
          (List.cons (Prod.mk List.nil (.pos p)) List.nil) q))
      (List.cons (Prod.mk List.nil (.pos .xH)) List.nil) = true) :
    NilplieCert.Nullstellensatz.AllPolyZero R ρ fs → False :=
  NilplieCert.Nullstellensatz.nullstellensatz_mod_p_sound R ρ p hs fs q hchar hone_ne hcheck

example {α : Type} (R : NilplieCert.Nullstellensatz.CommRing α)
    (ρ : NilplieCert.Nullstellensatz.Pos → α)
    (c : NilplieCert.Nullstellensatz.ZInt)
    (g : NilplieCert.Nullstellensatz.Poly)
    (hs fs : List NilplieCert.Nullstellensatz.Poly)
    (hcheck : NilplieCert.Nullstellensatz.polyBeq
      (NilplieCert.Nullstellensatz.polyLinComb hs fs)
      (NilplieCert.Nullstellensatz.polyMul
        (List.cons (Prod.mk List.nil c) List.nil) g) = true) :
    NilplieCert.Nullstellensatz.AllPolyZero R ρ fs →
      R.mul (NilplieCert.Nullstellensatz.evalZInt R c)
        (NilplieCert.Nullstellensatz.evalPoly R ρ g) = R.zero :=
  NilplieCert.Nullstellensatz.ideal_membership_sound R ρ c g hs fs hcheck

-- 15. Universal Z[1/2] K_{1,3} (dim = 7) DVR_BLIND_A4_OBSTRUCTED certificate pins (NilplieCert.K13DvrBlindA4Cert).
example :
    NilplieCert.isValidMat 245 147 NilplieCert.K13DvrBlindA4Cert.k13_d2 = true ∧
    NilplieCert.isValidMat 245 147 NilplieCert.K13DvrBlindA4Cert.k13_nr1 = true ∧
    NilplieCert.isValidMat 245 147 NilplieCert.K13DvrBlindA4Cert.k13_nr2 = true :=
  NilplieCert.K13DvrBlindA4Cert.k13_matrices_valid

example {R : Type} (cr : NilplieCert.K13DvrBlindA4Cert.CommRingR R)
    (h2ne : cr.add cr.one cr.one ≠ cr.zero)
    (a20 a11 a02 a30 a21 a12 a03 : Nat → R)
    (h20 : ∀ r, r < 245 →
      NilplieCert.K13DvrBlindA4Cert.pairR cr (NilplieCert.K13DvrBlindA4Cert.k13_d2.lookup [] r) a20 =
        cr.neg (NilplieCert.K13DvrBlindA4Cert.rowToVecR cr NilplieCert.K13DvrBlindA4Cert.k13_sq1 r))
    (h11 : ∀ r, r < 245 →
      NilplieCert.K13DvrBlindA4Cert.pairR cr (NilplieCert.K13DvrBlindA4Cert.k13_d2.lookup [] r) a11 =
        cr.neg (NilplieCert.K13DvrBlindA4Cert.rowToVecR cr NilplieCert.K13DvrBlindA4Cert.k13_nr12 r))
    (h02 : ∀ r, r < 245 →
      NilplieCert.K13DvrBlindA4Cert.pairR cr (NilplieCert.K13DvrBlindA4Cert.k13_d2.lookup [] r) a02 =
        cr.neg (NilplieCert.K13DvrBlindA4Cert.rowToVecR cr NilplieCert.K13DvrBlindA4Cert.k13_sq2 r))
    (h30 : ∀ r, r < 245 →
      cr.add
        (NilplieCert.K13DvrBlindA4Cert.pairR cr (NilplieCert.K13DvrBlindA4Cert.k13_nr1.lookup [] r) a20)
        (NilplieCert.K13DvrBlindA4Cert.pairR cr (NilplieCert.K13DvrBlindA4Cert.k13_d2.lookup [] r) a30) = cr.zero)
    (h21 : ∀ r, r < 245 →
      cr.add
        (cr.add
          (NilplieCert.K13DvrBlindA4Cert.pairR cr (NilplieCert.K13DvrBlindA4Cert.k13_nr1.lookup [] r) a11)
          (NilplieCert.K13DvrBlindA4Cert.pairR cr (NilplieCert.K13DvrBlindA4Cert.k13_nr2.lookup [] r) a20))
        (NilplieCert.K13DvrBlindA4Cert.pairR cr (NilplieCert.K13DvrBlindA4Cert.k13_d2.lookup [] r) a21) = cr.zero)
    (h12 : ∀ r, r < 245 →
      cr.add
        (cr.add
          (NilplieCert.K13DvrBlindA4Cert.pairR cr (NilplieCert.K13DvrBlindA4Cert.k13_nr1.lookup [] r) a02)
          (NilplieCert.K13DvrBlindA4Cert.pairR cr (NilplieCert.K13DvrBlindA4Cert.k13_nr2.lookup [] r) a11))
        (NilplieCert.K13DvrBlindA4Cert.pairR cr (NilplieCert.K13DvrBlindA4Cert.k13_d2.lookup [] r) a12) = cr.zero)
    (h03 : ∀ r, r < 245 →
      cr.add
        (NilplieCert.K13DvrBlindA4Cert.pairR cr (NilplieCert.K13DvrBlindA4Cert.k13_nr2.lookup [] r) a02)
        (NilplieCert.K13DvrBlindA4Cert.pairR cr (NilplieCert.K13DvrBlindA4Cert.k13_d2.lookup [] r) a03) = cr.zero) :
    False :=
  NilplieCert.K13DvrBlindA4Cert.k13_a4_farkas_obstructed cr h2ne a20 a11 a02 a30 a21 a12 a03
    h20 h11 h02 h30 h21 h12 h03
