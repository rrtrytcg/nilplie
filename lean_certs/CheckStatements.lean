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
