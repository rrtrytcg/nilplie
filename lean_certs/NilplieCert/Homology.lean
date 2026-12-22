/-!
# NilplieCert.Homology — Zero-Dependency Homological Algebra & Spectral Sequences

Carved directly from the verified Friedlander-Milnor Lean 4.36.0 depot
(abstract `AbGrp`, Rounds 26, 27, and 30). Has zero imports, zero coupling
to `NilplieCert.Prelude`, and zero impact on `nilplie snipe --verify-lean`.

Contents:
  1. `AbGrp`, `AbHom`, `AbIso`, `IsInjective`, `IsSurjective`, `IsBijective`.
  2. First-quadrant cohomological spectral sequence pages (`SSPage r`, `ssHom`,
     `FirstQuadSS`, `ss_stabilizes`, `SSMorphism`, `ssMorphism_iso_E2_imp_iso_Einf`).
  3. `short_five_lemma`, `FilteredAbutment`, and `ss_comparison_forward`.
  4. `ses_iso_of_left_mid`, `zeeman_einf_from_abutment`, and `zeeman_comparison_converse`.
  5. `CochainComplex`, `CCohom`, `BoundedFilteredComplex`, `ssPageOf`,
     `stepMapHom_bijective`, `filteredSS`, and `filteredAbutment`.

All proofs are strictly inside `{propext, Classical.choice, Quot.sound}`
(sections 1-4 use zero `Classical.choice`).
-/

namespace NilplieCert.Homology

/-- Minimal abelian group structure. -/
structure AbGrp (A : Type) where
  zero : A
  add  : A → A → A
  neg  : A → A
  add_comm  : ∀ a b, add a b = add b a
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  zero_add  : ∀ a, add zero a = a
  add_neg   : ∀ a, add a (neg a) = zero

/-! ## Part I: First-Quadrant Spectral Sequence Engine & Forward Comparison (Round 26) -/

/-! ## Section 1: Additive Homomorphisms & Bijectivity -/

/-- Additive homomorphism between `AbGrp`s. -/
structure AbHom {A B : Type} (abA : AbGrp A) (abB : AbGrp B) where
  toFun : A → B
  map_add : ∀ x y : A, toFun (abA.add x y) = abB.add (toFun x) (toFun y)

private theorem ab_add_zero {A : Type} (ab : AbGrp A) (a : A) : ab.add a ab.zero = a := by
  rw [ab.add_comm]; exact ab.zero_add a

private theorem ab_neg_zero {A : Type} (ab : AbGrp A) : ab.neg ab.zero = ab.zero := by
  calc ab.neg ab.zero = ab.add ab.zero (ab.neg ab.zero) := (ab.zero_add _).symm
    _ = ab.zero := ab.add_neg _

private theorem ab_neg_neg {A : Type} (ab : AbGrp A) (a : A) : ab.neg (ab.neg a) = a := by
  calc ab.neg (ab.neg a)
      = ab.add ab.zero (ab.neg (ab.neg a)) := (ab.zero_add _).symm
    _ = ab.add (ab.add a (ab.neg a)) (ab.neg (ab.neg a)) := by rw [ab.add_neg]
    _ = ab.add a (ab.add (ab.neg a) (ab.neg (ab.neg a))) := ab.add_assoc _ _ _
    _ = ab.add a ab.zero := by rw [ab.add_neg]
    _ = a := ab_add_zero ab _

private theorem ab_neg_add {A : Type} (ab : AbGrp A) (a b : A) :
    ab.neg (ab.add a b) = ab.add (ab.neg a) (ab.neg b) := by
  have h : ab.add (ab.add a b) (ab.add (ab.neg a) (ab.neg b)) = ab.zero := by
    rw [ab.add_assoc, ← ab.add_assoc b (ab.neg a) (ab.neg b), ab.add_comm b (ab.neg a),
        ab.add_assoc (ab.neg a) b (ab.neg b), ab.add_neg, ab_add_zero ab, ab.add_neg]
  calc ab.neg (ab.add a b)
      = ab.add (ab.neg (ab.add a b)) ab.zero := (ab_add_zero ab _).symm
    _ = ab.add (ab.neg (ab.add a b)) (ab.add (ab.add a b) (ab.add (ab.neg a) (ab.neg b))) := by rw [h]
    _ = ab.add (ab.add (ab.neg (ab.add a b)) (ab.add a b)) (ab.add (ab.neg a) (ab.neg b)) := (ab.add_assoc _ _ _).symm
    _ = ab.add ab.zero (ab.add (ab.neg a) (ab.neg b)) := by rw [ab.add_comm (ab.neg (ab.add a b)), ab.add_neg]
    _ = ab.add (ab.neg a) (ab.neg b) := ab.zero_add _

theorem AbHom.map_zero {A B : Type} {abA : AbGrp A} {abB : AbGrp B}
    (f : AbHom abA abB) : f.toFun abA.zero = abB.zero := by
  have h := f.map_add abA.zero abA.zero
  rw [abA.zero_add] at h
  calc f.toFun abA.zero
      = abB.add (f.toFun abA.zero) abB.zero := (ab_add_zero abB _).symm
    _ = abB.add (f.toFun abA.zero) (abB.add (f.toFun abA.zero) (abB.neg (f.toFun abA.zero))) := by rw [abB.add_neg]
    _ = abB.add (abB.add (f.toFun abA.zero) (f.toFun abA.zero)) (abB.neg (f.toFun abA.zero)) := (abB.add_assoc _ _ _).symm
    _ = abB.add (f.toFun abA.zero) (abB.neg (f.toFun abA.zero)) := by rw [← h]
    _ = abB.zero := abB.add_neg _

theorem AbHom.map_neg {A B : Type} {abA : AbGrp A} {abB : AbGrp B}
    (f : AbHom abA abB) (x : A) : f.toFun (abA.neg x) = abB.neg (f.toFun x) := by
  have h : abB.add (f.toFun x) (f.toFun (abA.neg x)) = abB.zero := by
    rw [← f.map_add, abA.add_neg, f.map_zero]
  calc f.toFun (abA.neg x)
      = abB.add abB.zero (f.toFun (abA.neg x)) := (abB.zero_add _).symm
    _ = abB.add (abB.add (abB.neg (f.toFun x)) (f.toFun x)) (f.toFun (abA.neg x)) := by
          rw [abB.add_comm (abB.neg _), abB.add_neg]
    _ = abB.add (abB.neg (f.toFun x)) (abB.add (f.toFun x) (f.toFun (abA.neg x))) := abB.add_assoc _ _ _
    _ = abB.neg (f.toFun x) := by rw [h, ab_add_zero abB]

def IsInjective {A B : Type} (f : A → B) : Prop := ∀ x y : A, f x = f y → x = y
def IsSurjective {A B : Type} (f : A → B) : Prop := ∀ y : B, ∃ x : A, f x = y
def IsBijective {A B : Type} (f : A → B) : Prop := IsInjective f ∧ IsSurjective f

/-- Additive bijection `A ≃+ B`. -/
structure AbIso {A B : Type} (abA : AbGrp A) (abB : AbGrp B) where
  hom : AbHom abA abB
  inv : B → A
  left_inv : ∀ x : A, inv (hom.toFun x) = x
  right_inv : ∀ y : B, hom.toFun (inv y) = y

theorem AbIso.bijective {A B : Type} {abA : AbGrp A} {abB : AbGrp B}
    (e : AbIso abA abB) : IsBijective e.hom.toFun :=
  ⟨fun x y h => by have := congrArg e.inv h; rwa [e.left_inv, e.left_inv] at this,
   fun y => ⟨e.inv y, e.right_inv y⟩⟩

/-! ## Section 2: Cohomological Spectral Sequence Pages & Homology -/

/-- A first-quadrant cohomological spectral sequence page `E_r` (`r ≥ 2`). -/
structure SSPage (r : Nat) where
  E : Int → Int → Type
  ab : ∀ p q, AbGrp (E p q)
  d : ∀ p q, AbHom (ab p q) (ab (p + r) (q - r + 1))
  d_zero_out_neg : ∀ p q (x : E p q), p < 0 ∨ q < 0 → x = (ab p q).zero
  d_comp_d_zero : ∀ p q (x : E p q),
    (d (p + r) (q - r + 1)).toFun ((d p q).toFun x) =
      (ab (p + r + r) (q - r + 1 - r + 1)).zero

def SSIsCycle {r : Nat} (P : SSPage r) (p q : Int) (x : P.E p q) : Prop :=
  (P.d p q).toFun x = (P.ab (p + r) (q - r + 1)).zero

/-- Helper avoiding dependent casts: direct incoming differential `d_r : E(p - r, q + r - 1) → E(p, q)`. -/
def SSPage.dIn {r : Nat} (P : SSPage r) (p q : Int) :
    AbHom (P.ab (p - r) (q + r - 1)) (P.ab p q) where
  toFun y := (show (p - r) + r = p by omega) ▸ (show (q + r - 1) - r + 1 = q by omega) ▸
             (P.d (p - r) (q + r - 1)).toFun y
  map_add x y := by
    have haux : ∀ (p1 p2 q1 q2 : Int) (hp : p1 = p2) (hq : q1 = q2)
        (a b : P.E p1 q1),
        hp ▸ hq ▸ (P.ab p1 q1).add a b = (P.ab p2 q2).add (hp ▸ hq ▸ a) (hp ▸ hq ▸ b) := by
      rintro _ _ _ _ rfl rfl _ _; rfl
    rw [(P.d (p - r) (q + r - 1)).map_add]
    exact haux _ _ _ _ _ _ _ _

def SSIsBdry' {r : Nat} (P : SSPage r) (p q : Int) (x : P.E p q) : Prop :=
  ∃ y : P.E (p - r) (q + r - 1), (P.dIn p q).toFun y = x

def SSCycle {r : Nat} (P : SSPage r) (p q : Int) : Type :=
  { x : P.E p q // SSIsCycle P p q x }

def ssHomSetoid {r : Nat} (P : SSPage r) (p q : Int) : Setoid (SSCycle P p q) where
  r x y := SSIsBdry' P p q ((P.ab p q).add x.val ((P.ab p q).neg y.val))
  iseqv := by
    refine ⟨?_, ?_, ?_⟩
    · intro x
      refine ⟨(P.ab (p - r) (q + r - 1)).zero, ?_⟩
      rw [(P.dIn p q).map_zero, (P.ab p q).add_neg]
    · intro x y ⟨u, hu⟩
      refine ⟨(P.ab (p - r) (q + r - 1)).neg u, ?_⟩
      rw [(P.dIn p q).map_neg, hu, ab_neg_add (P.ab p q), ab_neg_neg (P.ab p q), (P.ab p q).add_comm]
    · intro x y z ⟨u, hu⟩ ⟨v, hv⟩
      refine ⟨(P.ab (p - r) (q + r - 1)).add u v, ?_⟩
      rw [(P.dIn p q).map_add, hu, hv, (P.ab p q).add_assoc,
          ← (P.ab p q).add_assoc ((P.ab p q).neg y.val),
          (P.ab p q).add_comm ((P.ab p q).neg y.val), (P.ab p q).add_neg, (P.ab p q).zero_add]

/-- Subquotient homology `H(E_r, d_r)^{p, q}`. -/
def SSHom {r : Nat} (P : SSPage r) (p q : Int) : Type :=
  Quotient (ssHomSetoid P p q)

def ssHomClass {r : Nat} {P : SSPage r} {p q : Int} (x : SSCycle P p q) : SSHom P p q :=
  Quotient.mk _ x

def ssHomAbGrp {r : Nat} (P : SSPage r) (p q : Int) : AbGrp (SSHom P p q) where
  zero := ssHomClass ⟨(P.ab p q).zero, (P.d p q).map_zero⟩
  add x y := Quotient.liftOn₂ x y
    (fun a b => ssHomClass ⟨(P.ab p q).add a.val b.val, by
      change (P.d p q).toFun ((P.ab p q).add a.val b.val) = _
      rw [(P.d p q).map_add, a.property, b.property, (P.ab _ _).zero_add]⟩)
    (by
      intro a1 b1 a2 b2 ⟨u, hu⟩ ⟨v, hv⟩
      apply Quotient.sound
      refine ⟨(P.ab (p - r) (q + r - 1)).add u v, ?_⟩
      rw [(P.dIn p q).map_add, hu, hv, ab_neg_add (P.ab p q)]
      calc (P.ab p q).add ((P.ab p q).add a1.val ((P.ab p q).neg a2.val))
                          ((P.ab p q).add b1.val ((P.ab p q).neg b2.val))
          = (P.ab p q).add a1.val ((P.ab p q).add ((P.ab p q).neg a2.val)
                                    ((P.ab p q).add b1.val ((P.ab p q).neg b2.val))) := (P.ab p q).add_assoc _ _ _
        _ = (P.ab p q).add a1.val ((P.ab p q).add b1.val
                                    ((P.ab p q).add ((P.ab p q).neg a2.val) ((P.ab p q).neg b2.val))) := by
              rw [← (P.ab p q).add_assoc ((P.ab p q).neg a2.val),
                  (P.ab p q).add_comm ((P.ab p q).neg a2.val) b1.val, (P.ab p q).add_assoc]
        _ = (P.ab p q).add ((P.ab p q).add a1.val b1.val)
                            ((P.ab p q).add ((P.ab p q).neg a2.val) ((P.ab p q).neg b2.val)) :=
              ((P.ab p q).add_assoc _ _ _).symm)
  neg x := Quotient.liftOn x
    (fun a => ssHomClass ⟨(P.ab p q).neg a.val, by
      change (P.d p q).toFun ((P.ab p q).neg a.val) = _
      rw [(P.d p q).map_neg, a.property, ab_neg_zero (P.ab _ _)]⟩)
    (by
      intro a1 a2 ⟨u, hu⟩
      apply Quotient.sound
      refine ⟨(P.ab (p - r) (q + r - 1)).neg u, ?_⟩
      rw [(P.dIn p q).map_neg, hu, ab_neg_add (P.ab p q)])
  add_comm x y := Quotient.inductionOn₂ x y (fun a b => by
    change ssHomClass _ = ssHomClass _
    congr 1; apply Subtype.ext; exact (P.ab p q).add_comm _ _)
  add_assoc x y z := Quotient.inductionOn₃ x y z (fun a b c => by
    change ssHomClass _ = ssHomClass _
    congr 1; apply Subtype.ext; exact (P.ab p q).add_assoc _ _ _)
  zero_add x := Quotient.inductionOn x (fun a => by
    change ssHomClass _ = ssHomClass a
    congr 1; apply Subtype.ext; exact (P.ab p q).zero_add _)
  add_neg x := Quotient.inductionOn x (fun a => by
    change ssHomClass _ = ssHomClass _
    congr 1; apply Subtype.ext; exact (P.ab p q).add_neg _)

/-! ## Section 3: Morphisms of Pages & Exactness on Homology -/

structure SSPageMor {r : Nat} (P Q : SSPage r) where
  map : ∀ p q, AbHom (P.ab p q) (Q.ab p q)
  comm_d : ∀ p q (x : P.E p q),
    (map (p + r) (q - r + 1)).toFun ((P.d p q).toFun x) =
    (Q.d p q).toFun ((map p q).toFun x)

/-- `SSPageMor` commutes with `dIn` (zero dependent casts!). -/
theorem SSPageMor.comm_dIn {r : Nat} {P Q : SSPage r} (f : SSPageMor P Q) (p q : Int)
    (y : P.E (p - r) (q + r - 1)) :
    (f.map p q).toFun ((P.dIn p q).toFun y) =
    (Q.dIn p q).toFun ((f.map (p - r) (q + r - 1)).toFun y) := by
  have haux : ∀ (p1 p2 q1 q2 : Int) (hp : p1 = p2) (hq : q1 = q2)
      (a : P.E p1 q1),
      (f.map p2 q2).toFun (hp ▸ hq ▸ a) = hp ▸ hq ▸ (f.map p1 q1).toFun a := by
    rintro _ _ _ _ rfl rfl _; rfl
  dsimp only [SSPage.dIn]
  rw [haux _ _ _ _ _ _ _, f.comm_d]

/-- Induced map on homology `H(E_r, d_r) → H(E'_r, d'_r)`. -/
def ssHomMap {r : Nat} {P Q : SSPage r} (f : SSPageMor P Q) (p q : Int) :
    AbHom (ssHomAbGrp P p q) (ssHomAbGrp Q p q) where
  toFun x := Quotient.liftOn x
    (fun a => ssHomClass ⟨(f.map p q).toFun a.val, by
      change (Q.d p q).toFun ((f.map p q).toFun a.val) = _
      rw [← f.comm_d, a.property, (f.map _ _).map_zero]⟩)
    (by
      intro a1 a2 ⟨u, hu⟩
      apply Quotient.sound
      refine ⟨(f.map (p - r) (q + r - 1)).toFun u, ?_⟩
      rw [← f.comm_dIn, hu, (f.map p q).map_add, (f.map p q).map_neg])
  map_add x y := Quotient.inductionOn₂ x y (fun a b => by
    change ssHomClass _ = ssHomClass _
    congr 1; apply Subtype.ext; exact (f.map p q).map_add _ _)

/-- **Page-Step Isomorphism Theorem**: if `f_r` is bijective in all bidegrees,
    then the induced map on homology `H(f_r)` is bijective in all bidegrees! -/
theorem ssHomMap_bijective {r : Nat} {P Q : SSPage r} (f : SSPageMor P Q)
    (hbij : ∀ p q, IsBijective (f.map p q).toFun) (p q : Int) :
    IsBijective (ssHomMap f p q).toFun := by
  constructor
  · intro x y hxy
    refine Quotient.inductionOn₂ x y (fun a b heq => ?_) hxy
    rcases Quotient.exact heq with ⟨v, hv⟩
    apply Quotient.sound
    rcases (hbij (p - r) (q + r - 1)).2 v with ⟨u, hu⟩
    refine ⟨u, ?_⟩
    apply (hbij p q).1
    rw [f.comm_dIn, hu, hv, (f.map p q).map_add, (f.map p q).map_neg]
  · intro y
    refine Quotient.inductionOn y (fun b => ?_)
    rcases (hbij p q).2 b.val with ⟨a, ha⟩
    have ha_cyc : SSIsCycle P p q a := by
      apply (hbij (p + r) (q - r + 1)).1
      rw [f.comm_d, ha, b.property, (f.map _ _).map_zero]
    refine ⟨ssHomClass ⟨a, ha_cyc⟩, ?_⟩
    change ssHomClass _ = ssHomClass b
    congr 1; apply Subtype.ext; exact ha

/-! ## Section 4: First-Quadrant Spectral Sequence & `E_∞` Stabilization -/

/-- A convergent first-quadrant cohomological spectral sequence (`r ≥ 2`). -/
structure FirstQuadSS where
  page : ∀ r : Nat, SSPage (r + 2)
  pageStep : ∀ r p q, AbIso (ssHomAbGrp (page r) p q) ((page (r + 1)).ab p q)

/-- Stabilization page index `R(p, q) = max(p + 2, q + 2)` (shifted by `-2`). -/
def stabIdx (p q : Nat) : Nat := max p q

/-- For `r ≥ stabIdx p q`, the page index `r + 2` kills both incoming and outgoing differentials. -/
theorem ss_stabilizes (S : FirstQuadSS) (p q r : Nat) (hr : stabIdx p q ≤ r) :
    (S.page r).d (p : Int) (q : Int) = { toFun := fun _ => _, map_add := fun _ _ => ((S.page r).ab _ _).zero_add _ |>.symm } := by
  have hp_le : p ≤ r := Nat.le_trans (Nat.le_max_left p q) hr
  have hq_le : q ≤ r := Nat.le_trans (Nat.le_max_right p q) hr
  have hq_neg : (q : Int) - ((r + 2 : Nat) : Int) + 1 < 0 := by omega
  cases hd : (S.page r).d (p : Int) (q : Int) with
  | mk fn hadd =>
    congr 1
    funext x
    exact (S.page r).d_zero_out_neg _ _ (fn x) (Or.inr hq_neg)

/-- `E_∞^{p, q} := E_{stabIdx p q + 2}^{p, q}`. -/
def EInf (S : FirstQuadSS) (p q : Nat) : Type := (S.page (stabIdx p q)).E (p : Int) (q : Int)
def EInfAb (S : FirstQuadSS) (p q : Nat) : AbGrp (EInf S p q) := (S.page (stabIdx p q)).ab (p : Int) (q : Int)

/-- Morphism of first-quadrant spectral sequences. -/
structure SSMorphism (S1 S2 : FirstQuadSS) where
  mor : ∀ r, SSPageMor (S1.page r) (S2.page r)
  comm_step : ∀ r p q (x : SSHom (S1.page r) p q),
    ((mor (r + 1)).map p q).toFun ((S1.pageStep r p q).hom.toFun x) =
    (S2.pageStep r p q).hom.toFun ((ssHomMap (mor r) p q).toFun x)

/-- Induced map `f_∞ : E_∞^{p, q}(S1) → E_∞^{p, q}(S2)`. -/
def SSMorphism.mapInf {S1 S2 : FirstQuadSS} (f : SSMorphism S1 S2) (p q : Nat) :
    AbHom (EInfAb S1 p q) (EInfAb S2 p q) :=
  (f.mor (stabIdx p q)).map (p : Int) (q : Int)

/-- **All-Page Isomorphism Induction**: `f_2` iso everywhere ⟹ `f_r` iso everywhere for ALL `r`! -/
theorem ssMorphism_iso_E2_imp_iso_all {S1 S2 : FirstQuadSS} (f : SSMorphism S1 S2)
    (hE2 : ∀ p q, IsBijective ((f.mor 0).map p q).toFun) (r : Nat) :
    ∀ p q, IsBijective ((f.mor r).map p q).toFun := by
  induction r with
  | zero => exact hE2
  | succ r ih =>
    intro p q
    have hH := ssHomMap_bijective (f.mor r) ih p q
    have hS1 := (S1.pageStep r p q).bijective
    have hS2 := (S2.pageStep r p q).bijective
    constructor
    · intro x y hxy
      let x0 := (S1.pageStep r p q).inv x
      let y0 := (S1.pageStep r p q).inv y
      have hx : (S1.pageStep r p q).hom.toFun x0 = x := (S1.pageStep r p q).right_inv x
      have hy : (S1.pageStep r p q).hom.toFun y0 = y := (S1.pageStep r p q).right_inv y
      have heq : (S2.pageStep r p q).hom.toFun ((ssHomMap (f.mor r) p q).toFun x0) =
                 (S2.pageStep r p q).hom.toFun ((ssHomMap (f.mor r) p q).toFun y0) := by
        rw [← f.comm_step, ← f.comm_step, hx, hy, hxy]
      have h0 := hH.1 _ _ (hS2.1 _ _ heq)
      rw [← hx, ← hy, h0]
    · intro y
      rcases hS2.2 y with ⟨z, hz⟩
      rcases hH.2 z with ⟨x0, hx0⟩
      refine ⟨(S1.pageStep r p q).hom.toFun x0, ?_⟩
      rw [f.comm_step, hx0, hz]

/-- **Headline `E_2 ⇒ E_∞` Theorem**: `f_2` iso everywhere ⟹ `f_∞` iso everywhere! -/
theorem ssMorphism_iso_E2_imp_iso_Einf {S1 S2 : FirstQuadSS} (f : SSMorphism S1 S2)
    (hE2 : ∀ p q, IsBijective ((f.mor 0).map p q).toFun) (p q : Nat) :
    IsBijective (f.mapInf p q).toFun :=
  ssMorphism_iso_E2_imp_iso_all f hE2 (stabIdx p q) (p : Int) (q : Int)

/-! ## Section 5: Filtered Abutment & Forward Spectral-Sequence Comparison Theorem -/

/-- A finite descending filtration of total cohomology `H^n` converging to `E_∞^{p, n-p}` (`p ≤ n`).
    The explicit `p ≤ n` guard prevents truncated `Nat` subtraction from forcing `E_∞^{p, 0} = 0`! -/
structure FilteredAbutment (S : FirstQuadSS) where
  H : Nat → Type
  abH : ∀ n, AbGrp (H n)
  F : Nat → Nat → Type
  abF : ∀ n p, AbGrp (F n p)
  incl : ∀ n p, AbHom (abF n (p + 1)) (abF n p)
  proj : ∀ n p, p ≤ n → AbHom (abF n p) (EInfAb S p (n - p))
  incl_inj : ∀ n p, IsInjective (incl n p).toFun
  proj_surj : ∀ n p (hp : p ≤ n), IsSurjective (proj n p hp).toFun
  proj_incl : ∀ n p (hp : p ≤ n) x, (proj n p hp).toFun ((incl n p).toFun x) = (EInfAb S p (n - p)).zero
  exact : ∀ n p (hp : p ≤ n) x, (proj n p hp).toFun x = (EInfAb S p (n - p)).zero → ∃ y, (incl n p).toFun y = x
  top_zero : ∀ n (x : F n (n + 1)), x = (abF n (n + 1)).zero
  bot_iso : ∀ n, AbIso (abF n 0) (abH n)

/-- Compatible morphism of filtered abutments induced by `f : S1 → S2`. -/
structure AbutmentMor {S1 S2 : FirstQuadSS} (f : SSMorphism S1 S2)
    (A1 : FilteredAbutment S1) (A2 : FilteredAbutment S2) where
  mapH : ∀ n, AbHom (A1.abH n) (A2.abH n)
  mapF : ∀ n p, AbHom (A1.abF n p) (A2.abF n p)
  comm_incl : ∀ n p x, (mapF n p).toFun ((A1.incl n p).toFun x) = (A2.incl n p).toFun ((mapF n (p + 1)).toFun x)
  comm_proj : ∀ n p (hp : p ≤ n) x,
    (f.mapInf p (n - p)).toFun ((A1.proj n p hp).toFun x) = (A2.proj n p hp).toFun ((mapF n p).toFun x)
  comm_bot : ∀ n x, (mapH n).toFun ((A1.bot_iso n).hom.toFun x) = (A2.bot_iso n).hom.toFun ((mapF n 0).toFun x)

/-- Exact Short Five Lemma with `i2_inj` included! -/
theorem short_five_lemma {A1 B1 C1 A2 B2 C2 : Type}
    {abA1 : AbGrp A1} {abB1 : AbGrp B1} {abC1 : AbGrp C1}
    {abA2 : AbGrp A2} {abB2 : AbGrp B2} {abC2 : AbGrp C2}
    (i1 : AbHom abA1 abB1) (p1 : AbHom abB1 abC1)
    (i2 : AbHom abA2 abB2) (p2 : AbHom abB2 abC2)
    (fA : AbHom abA1 abA2) (fB : AbHom abB1 abB2) (fC : AbHom abC1 abC2)
    (hcommL : ∀ a, fB.toFun (i1.toFun a) = i2.toFun (fA.toFun a))
    (hcommR : ∀ b, fC.toFun (p1.toFun b) = p2.toFun (fB.toFun b))
    (hi2_inj : IsInjective i2.toFun)
    (hp1_surj : IsSurjective p1.toFun)
    (hex1 : ∀ b, p1.toFun b = abC1.zero → ∃ a, i1.toFun a = b)
    (hex2 : ∀ b, p2.toFun b = abC2.zero → ∃ a, i2.toFun a = b)
    (hA : IsBijective fA.toFun)
    (hC : IsBijective fC.toFun) :
    IsBijective fB.toFun := by
  constructor
  · intro x y hxy
    have hdiff : fB.toFun (abB1.add x (abB1.neg y)) = abB2.zero := by
      rw [fB.map_add, fB.map_neg, hxy, abB2.add_neg]
    let d := abB1.add x (abB1.neg y)
    have hpd : p1.toFun d = abC1.zero := by
      apply hC.1
      rw [hcommR, hdiff, p2.map_zero, fC.map_zero]
    rcases hex1 d hpd with ⟨a, ha⟩
    have hfa : fA.toFun a = abA2.zero := by
      apply hi2_inj
      rw [← hcommL, ha, hdiff, i2.map_zero]
    have ha0 : a = abA1.zero := hA.1 a abA1.zero (by rw [hfa, fA.map_zero])
    have hd0 : d = abB1.zero := by rw [← ha, ha0, i1.map_zero]
    calc x = abB1.add x abB1.zero := (ab_add_zero abB1 _).symm
      _ = abB1.add x (abB1.add (abB1.neg y) y) := by rw [abB1.add_comm (abB1.neg y), abB1.add_neg]
      _ = abB1.add d y := (abB1.add_assoc _ _ _).symm
      _ = y := by rw [hd0, abB1.zero_add]
  · intro y2
    rcases hC.2 (p2.toFun y2) with ⟨c1, hc1⟩
    rcases hp1_surj c1 with ⟨b1, hb1⟩
    let diff := abB2.add y2 (abB2.neg (fB.toFun b1))
    have hpd : p2.toFun diff = abC2.zero := by
      dsimp only [diff]
      rw [p2.map_add, p2.map_neg, ← hcommR, hb1, hc1, abC2.add_neg]
    rcases hex2 diff hpd with ⟨a2, ha2⟩
    rcases hA.2 a2 with ⟨a1, ha1⟩
    refine ⟨abB1.add b1 (i1.toFun a1), ?_⟩
    rw [fB.map_add, hcommL, ha1, ha2]
    dsimp only [diff]
    rw [abB2.add_comm y2, ← abB2.add_assoc, abB2.add_neg, abB2.zero_add]

/-- **Downward Filtration Induction**: if `f_∞` is bijective on `E_∞^{p, n-p}` for all `p ≥ p0`,
    then `mapF n p0` is bijective! -/
theorem abutment_filt_iso {S1 S2 : FirstQuadSS} {f : SSMorphism S1 S2}
    {A1 : FilteredAbutment S1} {A2 : FilteredAbutment S2}
    (φ : AbutmentMor f A1 A2) (n : Nat)
    (hgr : ∀ p, p ≤ n → IsBijective (f.mapInf p (n - p)).toFun) :
    ∀ k : Nat, k ≤ n + 1 → IsBijective (φ.mapF n (n + 1 - k)).toFun := by
  intro k hk
  induction k with
  | zero =>
    simp only [Nat.sub_zero]
    exact ⟨fun x y _ => by rw [A1.top_zero n x, A1.top_zero n y],
           fun y => ⟨(A1.abF n (n + 1)).zero, by rw [A2.top_zero n y, (φ.mapF n (n + 1)).map_zero]⟩⟩
  | succ k ih =>
    have hprev := ih (by omega)
    let p := n + 1 - (k + 1)
    have hp_eq : n + 1 - k = p + 1 := by omega
    rw [hp_eq] at hprev
    have hp_le : p ≤ n := by omega
    exact short_five_lemma (A1.incl n p) (A1.proj n p hp_le) (A2.incl n p) (A2.proj n p hp_le)
      (φ.mapF n (p + 1)) (φ.mapF n p) (f.mapInf p (n - p))
      (φ.comm_incl n p) (φ.comm_proj n p hp_le) (A2.incl_inj n p) (A1.proj_surj n p hp_le)
      (A1.exact n p hp_le) (A2.exact n p hp_le) hprev (hgr p hp_le)

/-- **Headline Forward Spectral-Sequence Comparison Theorem (Theorem 3.1 `→` direction)**:
    If `f_2 : E_2^{p,q}(S1) → E_2^{p,q}(S2)` is an isomorphism for all `p, q`,
    then `φ_n : H^n(A1) → H^n(A2)` is an isomorphism for ALL `n : Nat`! -/
theorem ss_comparison_forward {S1 S2 : FirstQuadSS} (f : SSMorphism S1 S2)
    {A1 : FilteredAbutment S1} {A2 : FilteredAbutment S2}
    (φ : AbutmentMor f A1 A2)
    (hE2 : ∀ p q, IsBijective ((f.mor 0).map p q).toFun) (n : Nat) :
    IsBijective (φ.mapH n).toFun := by
  have hgr : ∀ p, p ≤ n → IsBijective (f.mapInf p (n - p)).toFun :=
    fun p _ => ssMorphism_iso_E2_imp_iso_Einf f hE2 p (n - p)
  have hF0 : IsBijective (φ.mapF n 0).toFun := by
    have h := abutment_filt_iso φ n hgr (n + 1) (Nat.le_refl _)
    have hsub : n + 1 - (n + 1) = 0 := Nat.sub_self (n + 1)
    rwa [hsub] at h
  have h1 := (A1.bot_iso n).bijective
  have h2 := (A2.bot_iso n).bijective
  constructor
  · intro x y hxy
    let x0 := (A1.bot_iso n).inv x
    let y0 := (A1.bot_iso n).inv y
    have hx : (A1.bot_iso n).hom.toFun x0 = x := (A1.bot_iso n).right_inv x
    have hy : (A1.bot_iso n).hom.toFun y0 = y := (A1.bot_iso n).right_inv y
    have heq : (A2.bot_iso n).hom.toFun ((φ.mapF n 0).toFun x0) =
               (A2.bot_iso n).hom.toFun ((φ.mapF n 0).toFun y0) := by
      rw [← φ.comm_bot, ← φ.comm_bot, hx, hy, hxy]
    rw [← hx, ← hy, hF0.1 _ _ (h2.1 _ _ heq)]
  · intro y
    rcases h2.2 y with ⟨z, hz⟩
    rcases hF0.2 z with ⟨x0, hx0⟩
    refine ⟨(A1.bot_iso n).hom.toFun x0, ?_⟩
    rw [φ.comm_bot, hx0, hz]

/-! ## Part II: Zeeman Comparison Converse (Round 27) -/

private theorem ab_add_zero_r27 {A : Type} (ab : AbGrp A) (a : A) : ab.add a ab.zero = a := by
  rw [ab.add_comm]; exact ab.zero_add a

/-! ## Section 1: Right-End Short Five Lemma -/

/-- **Right-End Short Five Lemma**: given a morphism of short exact sequences where
    `fA` and `fB` are bijective, `fC` is bijective! -/
theorem ses_iso_of_left_mid {A1 B1 C1 A2 B2 C2 : Type}
    {abA1 : AbGrp A1} {abB1 : AbGrp B1} {abC1 : AbGrp C1}
    {abA2 : AbGrp A2} {abB2 : AbGrp B2} {abC2 : AbGrp C2}
    (i1 : AbHom abA1 abB1) (p1 : AbHom abB1 abC1)
    (i2 : AbHom abA2 abB2) (p2 : AbHom abB2 abC2)
    (fA : AbHom abA1 abA2) (fB : AbHom abB1 abB2) (fC : AbHom abC1 abC2)
    (hcommL : ∀ a, fB.toFun (i1.toFun a) = i2.toFun (fA.toFun a))
    (hcommR : ∀ b, fC.toFun (p1.toFun b) = p2.toFun (fB.toFun b))
    (hp1_surj : IsSurjective p1.toFun)
    (hp2_surj : IsSurjective p2.toFun)
    (hp1_i1 : ∀ a, p1.toFun (i1.toFun a) = abC1.zero)
    (hex2 : ∀ b, p2.toFun b = abC2.zero → ∃ a, i2.toFun a = b)
    (hA : IsBijective fA.toFun)
    (hB : IsBijective fB.toFun) :
    IsBijective fC.toFun := by
  constructor
  · intro c1 c2 hcc
    rcases hp1_surj c1 with ⟨b1, rfl⟩
    rcases hp1_surj c2 with ⟨b2, rfl⟩
    let d := abB1.add b1 (abB1.neg b2)
    have hpd2 : p2.toFun (fB.toFun d) = abC2.zero := by
      rw [← hcommR]
      dsimp only [d]
      rw [p1.map_add, p1.map_neg, fC.map_add, fC.map_neg, hcc, abC2.add_neg]
    rcases hex2 (fB.toFun d) hpd2 with ⟨a2, ha2⟩
    rcases hA.2 a2 with ⟨a1, ha1⟩
    have hd_eq : d = i1.toFun a1 := by
      apply hB.1
      rw [hcommL, ha1, ha2]
    have hpd1 : p1.toFun d = abC1.zero := by rw [hd_eq]; exact hp1_i1 a1
    dsimp only [d] at hpd1
    rw [p1.map_add, p1.map_neg] at hpd1
    calc p1.toFun b1
        = abC1.add (p1.toFun b1) abC1.zero := (ab_add_zero_r27 abC1 _).symm
      _ = abC1.add (p1.toFun b1) (abC1.add (abC1.neg (p1.toFun b2)) (p1.toFun b2)) := by
            rw [abC1.add_comm (abC1.neg _), abC1.add_neg]
      _ = abC1.add (abC1.add (p1.toFun b1) (abC1.neg (p1.toFun b2))) (p1.toFun b2) :=
            (abC1.add_assoc _ _ _).symm
      _ = p1.toFun b2 := by rw [hpd1, abC1.zero_add]
  · intro c2
    rcases hp2_surj c2 with ⟨b2, rfl⟩
    rcases hB.2 b2 with ⟨b1, hb1⟩
    refine ⟨p1.toFun b1, ?_⟩
    rw [hcommR, hb1]

/-! ## Section 2: `E_∞^{0, n}` Isomorphism from Abutment & Lower Rows -/

/-- If `φ_n : H₁^n → H₂^n` is bijective and `f_∞^{p, n-p}` is bijective for all `1 ≤ p ≤ n`,
    then **`f_∞^{0, n}` is bijective**! -/
theorem zeeman_einf_from_abutment {S1 S2 : FirstQuadSS} (f : SSMorphism S1 S2)
    {A1 : FilteredAbutment S1} {A2 : FilteredAbutment S2}
    (φ : AbutmentMor f A1 A2) (n : Nat)
    (hH : IsBijective (φ.mapH n).toFun)
    (hlower : ∀ p, 1 ≤ p → p ≤ n → IsBijective (f.mapInf p (n - p)).toFun) :
    IsBijective (f.mapInf 0 n).toFun := by
  -- Step 1: F^{n, 1} is bijective by downward filtration induction on k = 0..n
  have hF1 : IsBijective (φ.mapF n 1).toFun := by
    have haux : ∀ k : Nat, k ≤ n → IsBijective (φ.mapF n (n + 1 - k)).toFun := by
      intro k hk
      induction k with
      | zero =>
        simp only [Nat.sub_zero]
        exact ⟨fun x y _ => by rw [A1.top_zero n x, A1.top_zero n y],
               fun y => ⟨(A1.abF n (n + 1)).zero, by rw [A2.top_zero n y, (φ.mapF n (n + 1)).map_zero]⟩⟩
      | succ k ih =>
        have hprev := ih (by omega)
        let p := n + 1 - (k + 1)
        have hp_eq : n + 1 - k = p + 1 := by omega
        rw [hp_eq] at hprev
        have hp1 : 1 ≤ p := by omega
        have hpn : p ≤ n := by omega
        exact short_five_lemma (A1.incl n p) (A1.proj n p hpn) (A2.incl n p) (A2.proj n p hpn)
          (φ.mapF n (p + 1)) (φ.mapF n p) (f.mapInf p (n - p))
          (φ.comm_incl n p) (φ.comm_proj n p hpn) (A2.incl_inj n p) (A1.proj_surj n p hpn)
          (A1.exact n p hpn) (A2.exact n p hpn) hprev (hlower p hp1 hpn)
    have h := haux n (Nat.le_refl n)
    have hsub : n + 1 - n = 1 := by omega
    rwa [hsub] at h
  -- Step 2: F^{n, 0} is bijective from H^n via bot_iso
  have hF0 : IsBijective (φ.mapF n 0).toFun := by
    have h1 := (A1.bot_iso n).bijective
    have h2 := (A2.bot_iso n).bijective
    constructor
    · intro x y hxy
      apply h1.1; apply hH.1
      rw [φ.comm_bot, φ.comm_bot, hxy]
    · intro y
      rcases hH.2 ((A2.bot_iso n).hom.toFun y) with ⟨z, hz⟩
      rcases h1.2 z with ⟨x, hx⟩
      refine ⟨x, ?_⟩
      apply h2.1
      rw [← φ.comm_bot, hx, hz]
  -- Step 3: Short Five Lemma on 0 → F^{n,1} → F^{n,0} → E_∞^{0,n} → 0!
  have h := ses_iso_of_left_mid
    (A1.incl n 0) (A1.proj n 0 (Nat.zero_le n)) (A2.incl n 0) (A2.proj n 0 (Nat.zero_le n))
    (φ.mapF n 1) (φ.mapF n 0) (f.mapInf 0 (n - 0))
    (φ.comm_incl n 0) (φ.comm_proj n 0 (Nat.zero_le n))
    (A1.proj_surj n 0 (Nat.zero_le n)) (A2.proj_surj n 0 (Nat.zero_le n))
    (A1.proj_incl n 0 (Nat.zero_le n)) (A2.exact n 0 (Nat.zero_le n))
    hF1 hF0
  simpa [Nat.sub_zero] using h

/-! ## Section 3: Column-`0` Edge Homology Exactness & Backward Page Unwinding -/

/-- No differential enters column `p = 0` in a first-quadrant spectral sequence! -/
theorem ss_col0_no_bdry (S : FirstQuadSS) (r : Nat) (q : Int) (x : (S.page r).E 0 q) :
    SSIsBdry' (S.page r) 0 q x → x = ((S.page r).ab 0 q).zero := by
  rintro ⟨y, hy⟩
  have hneg : (0 : Int) - ((r + 2 : Nat) : Int) < 0 := by omega
  have hy0 : y = ((S.page r).ab (0 - ((r + 2 : Nat) : Int)) (q + ((r + 2 : Nat) : Int) - 1)).zero :=
    (S.page r).d_zero_out_neg _ _ y (Or.inl hneg)
  rw [← hy, hy0, ((S.page r).dIn 0 q).map_zero]

/-- **Injectivity Step along Column `p = 0`**:
    If `f_{r+1}^{0, q}` is injective and `f_r^{r+2, q-(r+2)+1}` is injective,
    then **`f_r^{0, q}` is injective**! -/
theorem ss_edge_inj_step {S1 S2 : FirstQuadSS} (f : SSMorphism S1 S2) (r : Nat) (q : Int)
    (hnext : IsInjective ((f.mor (r + 1)).map 0 q).toFun)
    (htgt : IsInjective ((f.mor r).map (0 + (r + 2 : Nat)) (q - (r + 2 : Nat) + 1)).toFun) :
    IsInjective ((f.mor r).map 0 q).toFun := by
  intro x y hxy
  let d := ((S1.page r).ab 0 q).add x (((S1.page r).ab 0 q).neg y)
  have hfd : ((f.mor r).map 0 q).toFun d = ((S2.page r).ab 0 q).zero := by
    dsimp only [d]
    rw [((f.mor r).map 0 q).map_add, ((f.mor r).map 0 q).map_neg, hxy, ((S2.page r).ab 0 q).add_neg]
  have hd_cyc : SSIsCycle (S1.page r) 0 q d := by
    apply htgt
    rw [(f.mor r).comm_d, hfd, ((S2.page r).d 0 q).map_zero, ((f.mor r).map _ _).map_zero]
  let c : SSCycle (S1.page r) 0 q := ⟨d, hd_cyc⟩
  have hf_zero : (ssHomMap (f.mor r) 0 q).toFun (ssHomClass c) =
                 (ssHomAbGrp (S2.page r) 0 q).zero := by
    change ssHomClass _ = ssHomClass _
    congr 1; apply Subtype.ext; exact hfd
  have hstep_zero : ((S1.pageStep r 0 q).hom.toFun (ssHomClass c)) =
                    ((S1.page (r + 1)).ab 0 q).zero := by
    apply hnext
    rw [f.comm_step, hf_zero, (S2.pageStep r 0 q).hom.map_zero, ((f.mor (r + 1)).map 0 q).map_zero]
  have hc_zero : ssHomClass c = (ssHomAbGrp (S1.page r) 0 q).zero := by
    apply (S1.pageStep r 0 q).bijective.1
    rw [hstep_zero, (S1.pageStep r 0 q).hom.map_zero]
  have hbdry : SSIsBdry' (S1.page r) 0 q (((S1.page r).ab 0 q).add d (((S1.page r).ab 0 q).neg ((S1.page r).ab 0 q).zero)) :=
    Quotient.exact hc_zero
  have hd0 : d = ((S1.page r).ab 0 q).zero := by
    have h := ss_col0_no_bdry S1 r q _ hbdry
    have hneg0 : ((S1.page r).ab 0 q).neg ((S1.page r).ab 0 q).zero = ((S1.page r).ab 0 q).zero := by
      calc _ = ((S1.page r).ab 0 q).add ((S1.page r).ab 0 q).zero _ := (((S1.page r).ab 0 q).zero_add _).symm
        _ = _ := ((S1.page r).ab 0 q).add_neg _
    rwa [hneg0, ab_add_zero] at h
  calc x = ((S1.page r).ab 0 q).add x ((S1.page r).ab 0 q).zero := (ab_add_zero _ _).symm
    _ = ((S1.page r).ab 0 q).add x (((S1.page r).ab 0 q).add (((S1.page r).ab 0 q).neg y) y) := by
          rw [((S1.page r).ab 0 q).add_comm (((S1.page r).ab 0 q).neg y), ((S1.page r).ab 0 q).add_neg]
    _ = ((S1.page r).ab 0 q).add d y := (((S1.page r).ab 0 q).add_assoc _ _ _).symm
    _ = y := by rw [hd0, ((S1.page r).ab 0 q).zero_add]

/-- **Surjectivity Step along Column `p = 0`**:
    If `f_{r+1}^{0, q}` is surjective and every differential image `d_r(y_2)` in `S2`
    lifts to a differential image `d_r(x_1)` in `S1`, then **`f_r^{0, q}` is surjective**! -/
theorem ss_edge_surj_step {S1 S2 : FirstQuadSS} (f : SSMorphism S1 S2) (r : Nat) (q : Int)
    (hnext : IsSurjective ((f.mor (r + 1)).map 0 q).toFun)
    (htgt_img : ∀ y2 : (S2.page r).E 0 q,
      ∃ x1 : (S1.page r).E 0 q,
        ((f.mor r).map (0 + (r + 2 : Nat)) (q - (r + 2 : Nat) + 1)).toFun (((S1.page r).d 0 q).toFun x1) =
        ((S2.page r).d 0 q).toFun y2) :
    IsSurjective ((f.mor r).map 0 q).toFun := by
  intro y2
  rcases htgt_img y2 with ⟨x1, hx1⟩
  let z2 := ((S2.page r).ab 0 q).add y2 (((S2.page r).ab 0 q).neg (((f.mor r).map 0 q).toFun x1))
  have hz2_cyc : SSIsCycle (S2.page r) 0 q z2 := by
    dsimp only [SSIsCycle, z2]
    rw [((S2.page r).d 0 q).map_add, ((S2.page r).d 0 q).map_neg, ← (f.mor r).comm_d, hx1,
        ((S2.page r).ab _ _).add_neg]
  let cz2 : SSCycle (S2.page r) 0 q := ⟨z2, hz2_cyc⟩
  let w2 := (S2.pageStep r 0 q).hom.toFun (ssHomClass cz2)
  rcases hnext w2 with ⟨w1, hw1⟩
  rcases (S1.pageStep r 0 q).bijective.2 w1 with ⟨h1, hh1⟩
  refine Quotient.inductionOn h1 (fun cx1 hh1' hw1' => ?_) hh1 hw1
  have hhom_eq : (ssHomMap (f.mor r) 0 q).toFun (ssHomClass cx1) = ssHomClass cz2 := by
    apply (S2.pageStep r 0 q).bijective.1
    rw [← f.comm_step]
    change ((f.mor (r + 1)).map 0 q).toFun ((S1.pageStep r 0 q).hom.toFun (Quotient.mk _ cx1)) = _
    rw [hh1', hw1']
  have hbdry := Quotient.exact hhom_eq
  have hzero := ss_col0_no_bdry S2 r q _ hbdry
  have hfeq : ((f.mor r).map 0 q).toFun cx1.val = z2 := by
    calc ((f.mor r).map 0 q).toFun cx1.val
        = ((S2.page r).ab 0 q).add (((f.mor r).map 0 q).toFun cx1.val) ((S2.page r).ab 0 q).zero :=
            (ab_add_zero _ _).symm
      _ = ((S2.page r).ab 0 q).add (((f.mor r).map 0 q).toFun cx1.val)
            (((S2.page r).ab 0 q).add (((S2.page r).ab 0 q).neg z2) z2) := by
            rw [((S2.page r).ab 0 q).add_comm (((S2.page r).ab 0 q).neg z2), ((S2.page r).ab 0 q).add_neg]
      _ = ((S2.page r).ab 0 q).add
            (((S2.page r).ab 0 q).add (((f.mor r).map 0 q).toFun cx1.val) (((S2.page r).ab 0 q).neg z2)) z2 :=
            (((S2.page r).ab 0 q).add_assoc _ _ _).symm
      _ = z2 := by rw [hzero, ((S2.page r).ab 0 q).zero_add]
  refine ⟨((S1.page r).ab 0 q).add x1 cx1.val, ?_⟩
  rw [((f.mor r).map 0 q).map_add, hfeq]
  dsimp only [z2]
  rw [((S2.page r).ab 0 q).add_comm y2, ← ((S2.page r).ab 0 q).add_assoc,
      ((S2.page r).ab 0 q).add_neg, ((S2.page r).ab 0 q).zero_add]

/-! ## Section 4: Zeeman Backward Page Unwinding & Converse Comparison Theorem -/

/-- **Zeeman Fiber Unwinding**: if `f_∞^{0, q}` is bijective and every outgoing differential
    `d_{r+2}` (`0 ≤ r < stabIdx 0 q`) satisfies injectivity on target and image-lifting,
    then **`f_2^{0, q}` is bijective**! -/
theorem zeeman_fiber_unwind {S1 S2 : FirstQuadSS} (f : SSMorphism S1 S2) (q : Nat)
    (hEinf : IsBijective (f.mapInf 0 q).toFun)
    (hstep_inj : ∀ r, r < stabIdx 0 q →
      IsInjective ((f.mor r).map (0 + (r + 2 : Nat)) ((q : Int) - (r + 2 : Nat) + 1)).toFun)
    (hstep_img : ∀ r, r < stabIdx 0 q → ∀ y2 : (S2.page r).E 0 (q : Int),
      ∃ x1 : (S1.page r).E 0 (q : Int),
        ((f.mor r).map (0 + (r + 2 : Nat)) ((q : Int) - (r + 2 : Nat) + 1)).toFun (((S1.page r).d 0 (q : Int)).toFun x1) =
        ((S2.page r).d 0 (q : Int)).toFun y2) :
    IsBijective ((f.mor 0).map 0 (q : Int)).toFun := by
  have hback : ∀ k : Nat, k ≤ stabIdx 0 q → IsBijective ((f.mor (stabIdx 0 q - k)).map 0 (q : Int)).toFun := by
    intro k hk
    induction k with
    | zero =>
      simp only [Nat.sub_zero]
      exact hEinf
    | succ k ih =>
      have hprev := ih (by omega)
      let r := stabIdx 0 q - (k + 1)
      have hr_succ : stabIdx 0 q - k = r + 1 := by omega
      rw [hr_succ] at hprev
      have hr_lt : r < stabIdx 0 q := by omega
      exact ⟨ss_edge_inj_step f r (q : Int) hprev.1 (hstep_inj r hr_lt),
             ss_edge_surj_step f r (q : Int) hprev.2 (hstep_img r hr_lt)⟩
  have h := hback (stabIdx 0 q) (Nat.le_refl _)
  have hsub : stabIdx 0 q - stabIdx 0 q = 0 := Nat.sub_self _
  rwa [hsub] at h

/-- **Zeeman Comparison Theorem (Converse Direction of Theorem 3.1)**:
    Given a morphism `f : S1 → S2` of first-quadrant cohomological spectral sequences
    compatible with an isomorphism `φ : H₁^n ≃ H₂^n` in ALL degrees `n : Nat`,
    under the explicit hypotheses `hRow` (Künneth / trivial local system),
    `hEdge` (higher-page target injectivity and `d_r` image-lifting along column `0`),
    and `hLowerInf` (`E_2` rows `< q` propagating to `E_∞` lower diagonal `1 ≤ p ≤ q`),
    **`f_2^{0, q}` is bijective for ALL `q : Nat`**! -/
theorem zeeman_comparison_converse {S1 S2 : FirstQuadSS} (f : SSMorphism S1 S2)
    {A1 : FilteredAbutment S1} {A2 : FilteredAbutment S2}
    (φ : AbutmentMor f A1 A2)
    (hH : ∀ n : Nat, IsBijective (φ.mapH n).toFun)
    (hBase : ∀ p : Int, IsBijective ((f.mor 0).map p 0).toFun)
    (hRow : ∀ q : Nat, IsBijective ((f.mor 0).map 0 (q : Int)).toFun →
      ∀ p : Nat, IsBijective ((f.mor 0).map (p : Int) (q : Int)).toFun)
    (hEdge : ∀ q : Nat,
      (∀ q' < q, ∀ p : Nat, IsBijective ((f.mor 0).map (p : Int) (q' : Int)).toFun) →
      (∀ r, r < stabIdx 0 q →
        IsInjective ((f.mor r).map (0 + (r + 2 : Nat)) ((q : Int) - (r + 2 : Nat) + 1)).toFun) ∧
      (∀ r, r < stabIdx 0 q → ∀ y2 : (S2.page r).E 0 (q : Int),
        ∃ x1 : (S1.page r).E 0 (q : Int),
          ((f.mor r).map (0 + (r + 2 : Nat)) ((q : Int) - (r + 2 : Nat) + 1)).toFun (((S1.page r).d 0 (q : Int)).toFun x1) =
          ((S2.page r).d 0 (q : Int)).toFun y2))
    (hLowerInf : ∀ q : Nat,
      (∀ q' < q, ∀ p : Nat, IsBijective ((f.mor 0).map (p : Int) (q' : Int)).toFun) →
      ∀ p, 1 ≤ p → p ≤ q → IsBijective (f.mapInf p (q - p)).toFun) :
    ∀ q : Nat, IsBijective ((f.mor 0).map 0 (q : Int)).toFun := by
  intro q
  induction q using Nat.strongRecOn with
  | ind q ih =>
    cases q with
    | zero => exact hBase 0
    | succ q' =>
      have hprev_rows : ∀ q0 < q' + 1, ∀ p : Nat, IsBijective ((f.mor 0).map (p : Int) (q0 : Int)).toFun :=
        fun q0 hq0 p => hRow q0 (ih q0 hq0) p
      have hEinf : IsBijective (f.mapInf 0 (q' + 1)).toFun :=
        zeeman_einf_from_abutment f φ (q' + 1) (hH (q' + 1)) (hLowerInf (q' + 1) hprev_rows)
      have ⟨hinj, himg⟩ := hEdge (q' + 1) hprev_rows
      exact zeeman_fiber_unwind f (q' + 1) hEinf hinj himg

/-! ## Part III: Filtered Cochain Complex to Spectral Sequence & Convergence (Round 30) -/

section AbHelpers

variable {A : Type} (ab : AbGrp A)

private theorem ab_add_zero_r30 (a : A) : ab.add a ab.zero = a := by
  rw [ab.add_comm]; exact ab.zero_add a

private theorem ab_neg_zero_r30 : ab.neg ab.zero = ab.zero := by
  calc ab.neg ab.zero = ab.add ab.zero (ab.neg ab.zero) := (ab.zero_add _).symm
    _ = ab.zero := ab.add_neg _

private theorem ab_neg_neg_r30 (a : A) : ab.neg (ab.neg a) = a := by
  calc ab.neg (ab.neg a)
      = ab.add ab.zero (ab.neg (ab.neg a)) := (ab.zero_add _).symm
    _ = ab.add (ab.add a (ab.neg a)) (ab.neg (ab.neg a)) := by rw [ab.add_neg]
    _ = ab.add a (ab.add (ab.neg a) (ab.neg (ab.neg a))) := ab.add_assoc _ _ _
    _ = ab.add a ab.zero := by rw [ab.add_neg]
    _ = a := ab_add_zero_r30 ab _

private theorem ab_neg_add_r30 (a b : A) : ab.neg (ab.add a b) = ab.add (ab.neg a) (ab.neg b) := by
  have h : ab.add (ab.add a b) (ab.add (ab.neg a) (ab.neg b)) = ab.zero := by
    rw [ab.add_assoc, ← ab.add_assoc b (ab.neg a) (ab.neg b), ab.add_comm b (ab.neg a),
        ab.add_assoc (ab.neg a) b (ab.neg b), ab.add_neg, ab_add_zero_r30 ab, ab.add_neg]
  calc ab.neg (ab.add a b)
      = ab.add (ab.neg (ab.add a b)) ab.zero := (ab_add_zero_r30 ab _).symm
    _ = ab.add (ab.neg (ab.add a b)) (ab.add (ab.add a b) (ab.add (ab.neg a) (ab.neg b))) := by rw [h]
    _ = ab.add (ab.add (ab.neg (ab.add a b)) (ab.add a b)) (ab.add (ab.neg a) (ab.neg b)) := (ab.add_assoc _ _ _).symm
    _ = ab.add ab.zero (ab.add (ab.neg a) (ab.neg b)) := by rw [ab.add_comm (ab.neg (ab.add a b)), ab.add_neg]
    _ = ab.add (ab.neg a) (ab.neg b) := ab.zero_add _

private theorem ab_eq_of_sub_zero {a b : A} (h : ab.add a (ab.neg b) = ab.zero) : a = b := by
  calc a = ab.add a ab.zero := (ab_add_zero_r30 ab _).symm
    _ = ab.add a (ab.add (ab.neg b) b) := by rw [ab.add_comm (ab.neg b), ab.add_neg]
    _ = ab.add (ab.add a (ab.neg b)) b := (ab.add_assoc _ _ _).symm
    _ = b := by rw [h, ab.zero_add]

private theorem ab_sub_trans (a b c : A) :
    ab.add a (ab.neg c) = ab.add (ab.add a (ab.neg b)) (ab.add b (ab.neg c)) := by
  rw [ab.add_assoc, ← ab.add_assoc (ab.neg b) b, ab.add_comm (ab.neg b) b, ab.add_neg, ab.zero_add]

private theorem ab_sub_add (a b c d : A) :
    ab.add (ab.add a b) (ab.neg (ab.add c d)) =
      ab.add (ab.add a (ab.neg c)) (ab.add b (ab.neg d)) := by
  rw [ab_neg_add_r30 ab]
  calc ab.add (ab.add a b) (ab.add (ab.neg c) (ab.neg d))
      = ab.add a (ab.add b (ab.add (ab.neg c) (ab.neg d))) := ab.add_assoc _ _ _
    _ = ab.add a (ab.add (ab.neg c) (ab.add b (ab.neg d))) := by
          congr 1; rw [← ab.add_assoc, ab.add_comm b (ab.neg c), ab.add_assoc]
    _ = ab.add (ab.add a (ab.neg c)) (ab.add b (ab.neg d)) := (ab.add_assoc _ _ _).symm

end AbHelpers

/-- Invert a bijective `AbHom` into an `AbIso` using `Classical.choose`. -/
noncomputable def abIsoOfBijective {A B : Type} {abA : AbGrp A} {abB : AbGrp B}
    (f : AbHom abA abB) (hbij : IsBijective f.toFun) : AbIso abA abB where
  hom := f
  inv y := Classical.choose (hbij.2 y)
  left_inv x := hbij.1 _ _ (Classical.choose_spec (hbij.2 (f.toFun x)))
  right_inv y := Classical.choose_spec (hbij.2 y)

def abIsoSymm {A B : Type} {abA : AbGrp A} {abB : AbGrp B} (e : AbIso abA abB) : AbIso abB abA where
  hom := {
    toFun := e.inv
    map_add := fun y1 y2 => by
      apply e.bijective.1
      rw [e.right_inv, e.hom.map_add, e.right_inv, e.right_inv]
  }
  inv := e.hom.toFun
  left_inv := e.right_inv
  right_inv := e.left_inv

/-! ## Section 1: First-Quadrant Cochain Complex, Degree Transport, and Total Cohomology -/

/-- A `ℤ`-indexed cochain complex vanishing in negative degrees. -/
structure CochainComplex where
  C : Int → Type
  ab : ∀ n, AbGrp (C n)
  d : ∀ n, AbHom (ab n) (ab (n + 1))
  zero_neg : ∀ n (x : C n), n < 0 → x = (ab n).zero
  d_comp_d_zero : ∀ n (x : C n),
    (d (n + 1)).toFun ((d n).toFun x) = (ab (n + 1 + 1)).zero

/-- Transport along a degree equality `m = n`. -/
def castC (K : CochainComplex) {m n : Int} (h : m = n) (x : K.C m) : K.C n := h ▸ x

@[simp] theorem castC_rfl (K : CochainComplex) {n : Int} (x : K.C n) : castC K rfl x = x := rfl

theorem castC_trans (K : CochainComplex) {l m n : Int} (h1 : l = m) (h2 : m = n) (x : K.C l) :
    castC K h2 (castC K h1 x) = castC K (h1.trans h2) x := by
  subst h1; subst h2; rfl

theorem castC_zero (K : CochainComplex) {m n : Int} (h : m = n) :
    castC K h (K.ab m).zero = (K.ab n).zero := by
  subst h; rfl

theorem castC_add (K : CochainComplex) {m n : Int} (h : m = n) (x y : K.C m) :
    castC K h ((K.ab m).add x y) = (K.ab n).add (castC K h x) (castC K h y) := by
  subst h; rfl

theorem castC_neg (K : CochainComplex) {m n : Int} (h : m = n) (x : K.C m) :
    castC K h ((K.ab m).neg x) = (K.ab n).neg (castC K h x) := by
  subst h; rfl

theorem castC_d (K : CochainComplex) {m n : Int} (h : m = n) (x : K.C m) :
    (K.d n).toFun (castC K h x) = castC K (by omega : m + 1 = n + 1) ((K.d m).toFun x) := by
  subst h; rfl

theorem castC_d_d (K : CochainComplex) {m n : Int} (h : m + 1 = n) (x : K.C m) :
    (K.d n).toFun (castC K h ((K.d m).toFun x)) = (K.ab (n + 1)).zero := by
  subst h; exact K.d_comp_d_zero m x

/-- Incoming differential `d : C^{n-1} → C^n` (built via `castC`). -/
def CochainComplex.dIn (K : CochainComplex) (n : Int) : AbHom (K.ab (n - 1)) (K.ab n) where
  toFun y := castC K (by omega : (n - 1) + 1 = n) ((K.d (n - 1)).toFun y)
  map_add x y := by rw [(K.d (n - 1)).map_add, castC_add]

theorem CochainComplex.d_dIn_zero (K : CochainComplex) (n : Int) (y : K.C (n - 1)) :
    (K.d n).toFun ((K.dIn n).toFun y) = (K.ab (n + 1)).zero :=
  castC_d_d K (by omega : (n - 1) + 1 = n) y

theorem castC_dIn (K : CochainComplex) {m n : Int} (h : m = n) (y : K.C (m - 1)) :
    castC K h ((K.dIn m).toFun y) = (K.dIn n).toFun (castC K (by omega : m - 1 = n - 1) y) := by
  subst h; rfl

def CIsCocycle (K : CochainComplex) (n : Int) (x : K.C n) : Prop :=
  (K.d n).toFun x = (K.ab (n + 1)).zero

abbrev CCocycle (K : CochainComplex) (n : Int) : Type := { x : K.C n // CIsCocycle K n x }

def ccohomSetoid (K : CochainComplex) (n : Int) : Setoid (CCocycle K n) where
  r x y := ∃ w : K.C (n - 1), (K.dIn n).toFun w = (K.ab n).add x.val ((K.ab n).neg y.val)
  iseqv := {
    refl := fun x => ⟨(K.ab (n - 1)).zero, by rw [(K.dIn n).map_zero, (K.ab n).add_neg]⟩
    symm := fun {x y} ⟨w, hw⟩ => ⟨(K.ab (n - 1)).neg w, by
      rw [(K.dIn n).map_neg, hw, ab_neg_add_r30 (K.ab n), ab_neg_neg_r30 (K.ab n), (K.ab n).add_comm]⟩
    trans := fun {x y z} ⟨w1, hw1⟩ ⟨w2, hw2⟩ => ⟨(K.ab (n - 1)).add w1 w2, by
      rw [(K.dIn n).map_add, hw1, hw2, ← ab_sub_trans (K.ab n)]⟩
  }

def CCohom (K : CochainComplex) (n : Int) : Type := Quotient (ccohomSetoid K n)

def ccohomClass (K : CochainComplex) {n : Int} (z : CCocycle K n) : CCohom K n :=
  Quotient.mk (ccohomSetoid K n) z

def ccohomAbGrp (K : CochainComplex) (n : Int) : AbGrp (CCohom K n) where
  zero := ccohomClass K ⟨(K.ab n).zero, (K.d n).map_zero⟩
  add := Quotient.lift₂
    (fun x y => ccohomClass K ⟨(K.ab n).add x.val y.val, by
      change (K.d n).toFun _ = _
      rw [(K.d n).map_add, x.property, y.property, (K.ab (n + 1)).zero_add]⟩)
    (fun x1 y1 x2 y2 ⟨w1, hw1⟩ ⟨w2, hw2⟩ => by
      apply Quotient.sound
      refine ⟨(K.ab (n - 1)).add w1 w2, ?_⟩
      rw [(K.dIn n).map_add, hw1, hw2]
      exact (ab_sub_add (K.ab n) x1.val y1.val x2.val y2.val).symm)
  neg := Quotient.lift
    (fun x => ccohomClass K ⟨(K.ab n).neg x.val, by
      change (K.d n).toFun _ = _
      rw [(K.d n).map_neg, x.property, ab_neg_zero_r30 (K.ab (n + 1))]⟩)
    (fun x y ⟨w, hw⟩ => by
      apply Quotient.sound
      refine ⟨(K.ab (n - 1)).neg w, ?_⟩
      rw [(K.dIn n).map_neg, hw]
      exact ab_neg_add_r30 (K.ab n) x.val ((K.ab n).neg y.val))
  add_comm := fun a b => Quotient.inductionOn₂ a b (fun x y => by
    change ccohomClass K _ = ccohomClass K _
    congr 1; apply Subtype.ext; exact (K.ab n).add_comm _ _)
  add_assoc := fun a b c => Quotient.inductionOn₃ a b c (fun x y z => by
    change ccohomClass K _ = ccohomClass K _
    congr 1; apply Subtype.ext; exact (K.ab n).add_assoc _ _ _)
  zero_add := fun a => Quotient.inductionOn a (fun x => by
    change ccohomClass K _ = ccohomClass K _
    congr 1; apply Subtype.ext; exact (K.ab n).zero_add _)
  add_neg := fun a => Quotient.inductionOn a (fun x => by
    change ccohomClass K _ = ccohomClass K _
    congr 1; apply Subtype.ext; exact (K.ab n).add_neg _)

/-! ## Section 2: Bounded Filtered Cochain Complex & Weibel §5.4 Subquotients -/

/-- A bounded decreasing filtration `F^p C^n` on a first-quadrant cochain complex. -/
structure BoundedFilteredComplex where
  cc : CochainComplex
  inF : ∀ (_p n : Int), cc.C n → Prop
  inF_zero : ∀ p n, inF p n (cc.ab n).zero
  inF_add : ∀ p n x y, inF p n x → inF p n y → inF p n ((cc.ab n).add x y)
  inF_neg : ∀ p n x, inF p n x → inF p n ((cc.ab n).neg x)
  inF_mono : ∀ p n x, inF (p + 1) n x → inF p n x
  inF_d : ∀ p n x, inF p n x → inF p (n + 1) ((cc.d n).toFun x)
  inF_bot : ∀ p n x, p ≤ 0 → inF p n x
  inF_top : ∀ p n x, n < p → (inF p n x ↔ x = (cc.ab n).zero)

theorem BoundedFilteredComplex.inF_castC (F : BoundedFilteredComplex)
    {p1 p2 m n : Int} (hp : p1 = p2) (hn : m = n) {x : F.cc.C m} (hx : F.inF p1 m x) :
    F.inF p2 n (castC F.cc hn x) := by
  subst hp; subst hn; exact hx

theorem BoundedFilteredComplex.inF_mono_le (F : BoundedFilteredComplex)
    {p1 p2 n : Int} (hle : p1 ≤ p2) {x : F.cc.C n} (hx : F.inF p2 n x) : F.inF p1 n x := by
  have haux : ∀ k : Nat, F.inF (p1 + (k : Int)) n x → F.inF p1 n x := by
    intro k
    induction k with
    | zero => intro h; simpa using h
    | succ k ih =>
      intro h
      apply ih
      have hp : p1 + ((k + 1 : Nat) : Int) = (p1 + (k : Int)) + 1 := by omega
      have h' : F.inF ((p1 + (k : Int)) + 1) n x := hp ▸ h
      exact F.inF_mono (p1 + (k : Int)) n x h'
  have hk : p2 = p1 + ((p2 - p1).toNat : Int) := by omega
  apply haux (p2 - p1).toNat
  exact hk ▸ hx

theorem BoundedFilteredComplex.inF_dIn (F : BoundedFilteredComplex) (p n : Int) (y : F.cc.C (n - 1))
    (hy : F.inF p (n - 1) y) : F.inF p n ((F.cc.dIn n).toFun y) :=
  F.inF_castC rfl (by omega : (n - 1) + 1 = n) (F.inF_d p (n - 1) y hy)

/-- `Z_r^{p,q} = { x ∈ F^p C^{p+q} | dx ∈ F^{p+r} C^{p+q+1} }`. -/
def isZr (F : BoundedFilteredComplex) (r : Nat) (p q : Int) (x : F.cc.C (p + q)) : Prop :=
  F.inF p (p + q) x ∧ F.inF (p + r) (p + q + 1) ((F.cc.d (p + q)).toFun x)

/-- `B_r^{p,q} = F^p C^{p+q} ∩ d(F^{p-r+1} C^{p+q-1})`. -/
def isBr (F : BoundedFilteredComplex) (r : Nat) (p q : Int) (x : F.cc.C (p + q)) : Prop :=
  F.inF p (p + q) x ∧ ∃ y : F.cc.C (p + q - 1), F.inF (p - r + 1) (p + q - 1) y ∧ (F.cc.dIn (p + q)).toFun y = x

/-- Denominator `D_r^{p,q} = Z_{r-1}^{p+1,q-1} + B_r^{p,q}` inside `F^p C^{p+q}`. -/
def isDr (F : BoundedFilteredComplex) (r : Nat) (p q : Int) (x : F.cc.C (p + q)) : Prop :=
  ∃ z b : F.cc.C (p + q),
    F.inF (p + 1) (p + q) z ∧
    F.inF (p + r) (p + q + 1) ((F.cc.d (p + q)).toFun z) ∧
    isBr F r p q b ∧
    x = (F.cc.ab (p + q)).add z b

theorem isZr_zero (F : BoundedFilteredComplex) (r : Nat) (p q : Int) :
    isZr F r p q (F.cc.ab (p + q)).zero :=
  ⟨F.inF_zero _ _, by rw [(F.cc.d _).map_zero]; exact F.inF_zero _ _⟩

theorem isZr_add (F : BoundedFilteredComplex) (r : Nat) (p q : Int) {x y : F.cc.C (p + q)}
    (hx : isZr F r p q x) (hy : isZr F r p q y) : isZr F r p q ((F.cc.ab (p + q)).add x y) :=
  ⟨F.inF_add _ _ _ _ hx.1 hy.1, by rw [(F.cc.d _).map_add]; exact F.inF_add _ _ _ _ hx.2 hy.2⟩

theorem isZr_neg (F : BoundedFilteredComplex) (r : Nat) (p q : Int) {x : F.cc.C (p + q)}
    (hx : isZr F r p q x) : isZr F r p q ((F.cc.ab (p + q)).neg x) :=
  ⟨F.inF_neg _ _ _ hx.1, by rw [(F.cc.d _).map_neg]; exact F.inF_neg _ _ _ hx.2⟩

theorem isBr_zero (F : BoundedFilteredComplex) (r : Nat) (p q : Int) :
    isBr F r p q (F.cc.ab (p + q)).zero :=
  ⟨F.inF_zero _ _, (F.cc.ab _).zero, F.inF_zero _ _, (F.cc.dIn _).map_zero⟩

theorem isBr_add (F : BoundedFilteredComplex) (r : Nat) (p q : Int) {x y : F.cc.C (p + q)}
    (hx : isBr F r p q x) (hy : isBr F r p q y) : isBr F r p q ((F.cc.ab (p + q)).add x y) := by
  rcases hx with ⟨hxf, y1, hy1, hdy1⟩
  rcases hy with ⟨hyf, y2, hy2, hdy2⟩
  exact ⟨F.inF_add _ _ _ _ hxf hyf, (F.cc.ab _).add y1 y2, F.inF_add _ _ _ _ hy1 hy2, by
    rw [(F.cc.dIn _).map_add, hdy1, hdy2]⟩

theorem isBr_neg (F : BoundedFilteredComplex) (r : Nat) (p q : Int) {x : F.cc.C (p + q)}
    (hx : isBr F r p q x) : isBr F r p q ((F.cc.ab (p + q)).neg x) := by
  rcases hx with ⟨hxf, y, hy, hdy⟩
  exact ⟨F.inF_neg _ _ _ hxf, (F.cc.ab _).neg y, F.inF_neg _ _ _ hy, by
    rw [(F.cc.dIn _).map_neg, hdy]⟩

theorem isDr_zero (F : BoundedFilteredComplex) (r : Nat) (p q : Int) :
    isDr F r p q (F.cc.ab (p + q)).zero :=
  ⟨(F.cc.ab _).zero, (F.cc.ab _).zero, F.inF_zero _ _, by rw [(F.cc.d _).map_zero]; exact F.inF_zero _ _,
   isBr_zero F r p q, ((F.cc.ab _).zero_add _).symm⟩

theorem isDr_add (F : BoundedFilteredComplex) (r : Nat) (p q : Int) {x y : F.cc.C (p + q)}
    (hx : isDr F r p q x) (hy : isDr F r p q y) : isDr F r p q ((F.cc.ab (p + q)).add x y) := by
  rcases hx with ⟨z1, b1, hz1, hdz1, hb1, rfl⟩
  rcases hy with ⟨z2, b2, hz2, hdz2, hb2, rfl⟩
  refine ⟨(F.cc.ab _).add z1 z2, (F.cc.ab _).add b1 b2, F.inF_add _ _ _ _ hz1 hz2,
          by rw [(F.cc.d _).map_add]; exact F.inF_add _ _ _ _ hdz1 hdz2,
          isBr_add F r p q hb1 hb2, ?_⟩
  rw [(F.cc.ab _).add_assoc, ← (F.cc.ab _).add_assoc b1 z2 b2, (F.cc.ab _).add_comm b1 z2,
      (F.cc.ab _).add_assoc z2 b1 b2, ← (F.cc.ab _).add_assoc]

theorem isDr_neg (F : BoundedFilteredComplex) (r : Nat) (p q : Int) {x : F.cc.C (p + q)}
    (hx : isDr F r p q x) : isDr F r p q ((F.cc.ab (p + q)).neg x) := by
  rcases hx with ⟨z, b, hz, hdz, hb, rfl⟩
  exact ⟨(F.cc.ab _).neg z, (F.cc.ab _).neg b, F.inF_neg _ _ _ hz,
         by rw [(F.cc.d _).map_neg]; exact F.inF_neg _ _ _ hdz,
         isBr_neg F r p q hb, ab_neg_add_r30 (F.cc.ab _) z b⟩

theorem isBr_imp_isZr (F : BoundedFilteredComplex) (r : Nat) (p q : Int) {x : F.cc.C (p + q)}
    (hx : isBr F r p q x) : isZr F r p q x := by
  rcases hx with ⟨hxf, y, _, rfl⟩
  exact ⟨hxf, by rw [F.cc.d_dIn_zero]; exact F.inF_zero _ _⟩

theorem isZr_zero_of_neg (F : BoundedFilteredComplex) (r : Nat) (p q : Int) (hpq : p < 0 ∨ q < 0)
    (x : F.cc.C (p + q)) (hx : isZr F r p q x) : isDr F r p q x := by
  cases hpq with
  | inl hp =>
    exact ⟨x, (F.cc.ab _).zero, F.inF_bot (p + 1) (p + q) x (by omega), hx.2,
           isBr_zero F r p q, (ab_add_zero_r30 (F.cc.ab _) x).symm⟩
  | inr hq =>
    have hx0 : x = (F.cc.ab (p + q)).zero := (F.inF_top p (p + q) x (by omega)).mp hx.1
    rw [hx0]
    exact isDr_zero F r p q

/-! ## Section 3: Spectral Sequence Pages `E_r^{p,q}` and Differential `d_r` -/

abbrev ZrSub (F : BoundedFilteredComplex) (r : Nat) (p q : Int) : Type :=
  { x : F.cc.C (p + q) // isZr F r p q x }

def eSetoid (F : BoundedFilteredComplex) (r : Nat) (p q : Int) : Setoid (ZrSub F r p q) where
  r x y := isDr F r p q ((F.cc.ab (p + q)).add x.val ((F.cc.ab (p + q)).neg y.val))
  iseqv := {
    refl := fun x => by rw [(F.cc.ab _).add_neg]; exact isDr_zero F r p q
    symm := fun {x y} hxy => by
      have h := isDr_neg F r p q hxy
      rwa [ab_neg_add_r30 (F.cc.ab _), ab_neg_neg_r30 (F.cc.ab _), (F.cc.ab _).add_comm] at h
    trans := fun {x y z} hxy hyz => by
      rw [ab_sub_trans (F.cc.ab _) x.val y.val z.val]
      exact isDr_add F r p q hxy hyz
  }

def EMod (F : BoundedFilteredComplex) (r : Nat) (p q : Int) : Type := Quotient (eSetoid F r p q)

def eClass (F : BoundedFilteredComplex) (r : Nat) (p q : Int) (x : ZrSub F r p q) : EMod F r p q :=
  Quotient.mk (eSetoid F r p q) x

def eAbGrp (F : BoundedFilteredComplex) (r : Nat) (p q : Int) : AbGrp (EMod F r p q) where
  zero := eClass F r p q ⟨(F.cc.ab (p + q)).zero, isZr_zero F r p q⟩
  add := Quotient.lift₂
    (fun x y => eClass F r p q ⟨(F.cc.ab (p + q)).add x.val y.val, isZr_add F r p q x.property y.property⟩)
    (fun x1 y1 x2 y2 hx hy => by
      apply Quotient.sound
      change isDr F r p q _
      rw [ab_sub_add (F.cc.ab _)]
      exact isDr_add F r p q hx hy)
  neg := Quotient.lift
    (fun x => eClass F r p q ⟨(F.cc.ab (p + q)).neg x.val, isZr_neg F r p q x.property⟩)
    (fun x y hxy => by
      apply Quotient.sound
      change isDr F r p q _
      rw [← ab_neg_add_r30 (F.cc.ab _)]
      exact isDr_neg F r p q hxy)
  add_comm := fun a b => Quotient.inductionOn₂ a b (fun x y => by
    change eClass F r p q _ = eClass F r p q _
    congr 1; apply Subtype.ext; exact (F.cc.ab _).add_comm _ _)
  add_assoc := fun a b c => Quotient.inductionOn₃ a b c (fun x y z => by
    change eClass F r p q _ = eClass F r p q _
    congr 1; apply Subtype.ext; exact (F.cc.ab _).add_assoc _ _ _)
  zero_add := fun a => Quotient.inductionOn a (fun x => by
    change eClass F r p q _ = eClass F r p q _
    congr 1; apply Subtype.ext; exact (F.cc.ab _).zero_add _)
  add_neg := fun a => Quotient.inductionOn a (fun x => by
    change eClass F r p q _ = eClass F r p q _
    congr 1; apply Subtype.ext; exact (F.cc.ab _).add_neg _)

/-- Cast-free shifted differential `d : C^{p+q} → C^{(p+r)+(q-r+1)}`. -/
def dShift (F : BoundedFilteredComplex) (r : Nat) (p q : Int) :
    AbHom (F.cc.ab (p + q)) (F.cc.ab ((p + r) + (q - r + 1))) where
  toFun x := castC F.cc (by omega : (p + q) + 1 = (p + r) + (q - r + 1)) ((F.cc.d (p + q)).toFun x)
  map_add x y := by rw [(F.cc.d (p + q)).map_add, castC_add]

theorem dShift_dIn_zero (F : BoundedFilteredComplex) (r : Nat) (p q : Int) (y : F.cc.C (p + q - 1)) :
    (dShift F r p q).toFun ((F.cc.dIn (p + q)).toFun y) = (F.cc.ab ((p + r) + (q - r + 1))).zero := by
  dsimp only [dShift]
  rw [F.cc.d_dIn_zero, castC_zero]

theorem dShift_isZr (F : BoundedFilteredComplex) (r : Nat) (p q : Int)
    (x : F.cc.C (p + q)) (hx : isZr F r p q x) :
    isZr F r (p + r) (q - r + 1) ((dShift F r p q).toFun x) := by
  constructor
  · exact F.inF_castC rfl (by omega) hx.2
  · dsimp only [dShift]
    rw [castC_d_d F.cc (by omega : (p + q) + 1 = (p + r) + (q - r + 1)) x]
    exact F.inF_zero _ _

theorem dShift_isDr (F : BoundedFilteredComplex) (r : Nat) (p q : Int)
    (x : F.cc.C (p + q)) (hx : isDr F r p q x) :
    isDr F r (p + r) (q - r + 1) ((dShift F r p q).toFun x) := by
  rcases hx with ⟨z, b, hz, hdz, ⟨_, y, _, rfl⟩, rfl⟩
  rw [(dShift F r p q).map_add, dShift_dIn_zero, ab_add_zero_r30 (F.cc.ab _)]
  refine ⟨(F.cc.ab _).zero, (dShift F r p q).toFun z, F.inF_zero _ _,
          by rw [(F.cc.d _).map_zero]; exact F.inF_zero _ _,
          ⟨F.inF_castC rfl (by omega) hdz,
           castC F.cc (by omega : p + q = (p + r) + (q - r + 1) - 1) z,
           F.inF_mono_le (by omega) (F.inF_castC rfl (by omega) hz),
           by dsimp only [CochainComplex.dIn, dShift]
              rw [castC_d, castC_trans]⟩,
          ((F.cc.ab _).zero_add _).symm⟩

/-- Differential `d_r : E_r^{p,q} → E_r^{p+r, q-r+1}`. -/
def eDiff (F : BoundedFilteredComplex) (r : Nat) (p q : Int) :
    AbHom (eAbGrp F r p q) (eAbGrp F r (p + r) (q - r + 1)) where
  toFun := Quotient.lift
    (fun x => eClass F r (p + r) (q - r + 1) ⟨(dShift F r p q).toFun x.val, dShift_isZr F r p q x.val x.property⟩)
    (fun x y hxy => by
      apply Quotient.sound
      change isDr F r (p + r) (q - r + 1) _
      rw [← (dShift F r p q).map_neg, ← (dShift F r p q).map_add]
      exact dShift_isDr F r p q _ hxy)
  map_add a b := Quotient.inductionOn₂ a b (fun x y => by
    change eClass F r _ _ _ = eClass F r _ _ _
    congr 1; apply Subtype.ext; exact (dShift F r p q).map_add x.val y.val)

/-- **`SSPage r` constructed directly from any `BoundedFilteredComplex`!** -/
def ssPageOf (F : BoundedFilteredComplex) (r : Nat) : SSPage r where
  E := EMod F r
  ab := eAbGrp F r
  d := eDiff F r
  d_zero_out_neg := fun p q x hpq => Quotient.inductionOn x (fun z => by
    change eClass F r p q z = eClass F r p q ⟨(F.cc.ab (p + q)).zero, isZr_zero F r p q⟩
    apply Quotient.sound
    change isDr F r p q _
    rw [ab_neg_zero_r30 (F.cc.ab _), ab_add_zero_r30 (F.cc.ab _)]
    exact isZr_zero_of_neg F r p q hpq z.val z.property)
  d_comp_d_zero := fun p q x => Quotient.inductionOn x (fun z => by
    change eClass F r _ _ _ = eClass F r _ _ _
    congr 1; apply Subtype.ext
    dsimp only [dShift]
    rw [castC_d_d F.cc (by omega : (p + q) + 1 = (p + r) + (q - r + 1)) z.val, castC_zero])

/-! ## Section 4: Fundamental Theorem `E_{r+1}^{p,q} ≃+ H(E_r^{p,q})` & `FirstQuadSS` -/

theorem isZr_succ_imp_isZr (F : BoundedFilteredComplex) (r : Nat) (p q : Int) {x : F.cc.C (p + q)}
    (hx : isZr F (r + 1) p q x) : isZr F r p q x :=
  ⟨hx.1, F.inF_mono_le (by omega) hx.2⟩

/-- Helper relating `SSPage.dIn` on `ssPageOf F r` to `F.cc.dIn`. -/
private theorem ssPageOf_dIn_rep (F : BoundedFilteredComplex) (r : Nat) (p q : Int)
    (w : F.cc.C ((p - r) + (q + r - 1))) :
    ((show (p - r) + r = p by omega) ▸ (show (q + r - 1) - r + 1 = q by omega) ▸
      (dShift F r (p - r) (q + r - 1)).toFun w) =
    (F.cc.dIn (p + q)).toFun (castC F.cc (by omega : (p - r) + (q + r - 1) = p + q - 1) w) := by
  have h1 : ∀ (a b : Int) (ha : a = p) (hb : b = q)
      (u : F.cc.C (a + b)),
      (ha ▸ hb ▸ u) = castC F.cc (by omega : a + b = p + q) u := by
    intro a b ha hb u; subst ha; subst hb; rfl
  rw [h1 (p - r + r) (q + r - 1 - r + 1) (by omega) (by omega)]
  dsimp only [dShift, CochainComplex.dIn]
  rw [castC_trans, castC_d, castC_trans]

/-- Inclusion `E_{r+1}^{p,q} → H(E_r^{p,q})` sending `[x]_{r+1}` to `[[x]_r]`. -/
def stepMapHom (F : BoundedFilteredComplex) (r : Nat) (p q : Int) :
    AbHom (eAbGrp F (r + 1) p q) (ssHomAbGrp (ssPageOf F r) p q) where
  toFun := Quotient.lift
    (fun x => ssHomClass ⟨eClass F r p q ⟨x.val, isZr_succ_imp_isZr F r p q x.property⟩, by
      change eClass F r (p + r) (q - r + 1) _ = eClass F r (p + r) (q - r + 1) _
      apply Quotient.sound
      change isDr F r (p + r) (q - r + 1) _
      rw [ab_neg_zero_r30 (F.cc.ab _), ab_add_zero_r30 (F.cc.ab _)]
      refine ⟨(dShift F r p q).toFun x.val, (F.cc.ab _).zero, ?_, ?_,
              isBr_zero F r (p + r) (q - r + 1), (ab_add_zero_r30 (F.cc.ab _) _).symm⟩
      · exact F.inF_castC (by omega) (by omega) x.property.2
      · dsimp only [dShift]
        rw [castC_d_d F.cc (by omega : (p + q) + 1 = (p + r) + (q - r + 1)) x.val]
        exact F.inF_zero _ _⟩)
    (fun x y hxy => by
      apply Quotient.sound
      rcases hxy with ⟨z, b, hz, hdz, ⟨hbf, w, hw, hdw⟩, heq⟩
      let w0 : F.cc.C ((p - r) + (q + r - 1)) := castC F.cc (by omega : p + q - 1 = (p - r) + (q + r - 1)) w
      have hw0_zr : isZr F r (p - r) (q + r - 1) w0 := by
        constructor
        · exact F.inF_castC (by omega) (by omega) hw
        · dsimp only [w0]
          rw [castC_d]
          have hdw_f : F.inF p (p + q) ((F.cc.dIn (p + q)).toFun w) := hdw ▸ hbf
          have hdw_f' : F.inF p (p + q - 1 + 1) ((F.cc.d (p + q - 1)).toFun w) := by
            have := F.inF_castC rfl (by omega : p + q = p + q - 1 + 1) hdw_f
            dsimp only [CochainComplex.dIn] at this
            rwa [castC_trans, castC_rfl] at this
          exact F.inF_castC (by omega) (by omega) hdw_f'
      refine ⟨eClass F r (p - r) (q + r - 1) ⟨w0, hw0_zr⟩, ?_⟩
      have hd_eq : ((ssPageOf F r).dIn p q).toFun (eClass F r (p - r) (q + r - 1) ⟨w0, hw0_zr⟩) =
          eClass F r p q ⟨b, isZr_succ_imp_isZr F r p q (isBr_imp_isZr F (r + 1) p q ⟨hbf, w, hw, hdw⟩)⟩ := by
        have hrep : ((show (p - r) + r = p by omega) ▸ (show (q + r - 1) - r + 1 = q by omega) ▸
            (dShift F r (p - r) (q + r - 1)).toFun w0) = b := by
          rw [ssPageOf_dIn_rep]
          dsimp only [w0]; rw [castC_trans, castC_rfl, hdw]
        change ((show (p - r) + r = p by omega) ▸ (show (q + r - 1) - r + 1 = q by omega) ▸
          eClass F r (p - r + r) (q + r - 1 - r + 1) ⟨(dShift F r (p - r) (q + r - 1)).toFun w0, _⟩) = _
        have h1 : ∀ (a c : Int) (ha : a = p) (hc : c = q) (u : ZrSub F r a c),
            (ha ▸ hc ▸ eClass F r a c u) =
            eClass F r p q ⟨(ha ▸ hc ▸ u.val), by subst ha; subst hc; exact u.property⟩ := by
          intro a c ha hc u; subst ha; subst hc; rfl
        rw [h1 (p - r + r) (q + r - 1 - r + 1) (by omega) (by omega)]
        congr 1; exact Subtype.ext hrep
      rw [hd_eq]
      change eClass F r p q _ = eClass F r p q _
      apply Quotient.sound
      change isDr F r p q _
      have hsub_eq : (F.cc.ab (p + q)).add b
          ((F.cc.ab (p + q)).neg ((F.cc.ab (p + q)).add x.val ((F.cc.ab (p + q)).neg y.val))) =
          (F.cc.ab (p + q)).neg z := by
        rw [heq, ab_neg_add_r30 (F.cc.ab _), (F.cc.ab _).add_comm ((F.cc.ab _).neg z),
            ← (F.cc.ab _).add_assoc, (F.cc.ab _).add_neg, (F.cc.ab _).zero_add]
      refine ⟨(F.cc.ab _).neg z, (F.cc.ab _).zero, F.inF_neg _ _ _ hz,
              by rw [(F.cc.d _).map_neg]; exact F.inF_neg _ _ _ (F.inF_mono_le (by omega : p + (r : Int) ≤ p + ((r + 1 : Nat) : Int)) hdz),
              isBr_zero F r p q, ?_⟩
      rw [ab_add_zero_r30 (F.cc.ab _)]
      exact hsub_eq)
  map_add a b := Quotient.inductionOn₂ a b (fun x y => by
    change ssHomClass _ = ssHomClass _
    congr 1)

/-- **Fundamental Theorem of Spectral Sequences**:
    `stepMapHom : E_{r+1}^{p,q} → H(E_r^{p,q})` is bijective for ALL `r : Nat`, `p, q : Int`! -/
theorem stepMapHom_bijective (F : BoundedFilteredComplex) (r : Nat) (p q : Int) :
    IsBijective (stepMapHom F r p q).toFun := by
  constructor
  -- Injectivity
  · intro a b hab
    refine Quotient.inductionOn₂ a b (fun x y hxy => ?_) hab
    rcases Quotient.exact hxy with ⟨u, hu⟩
    refine Quotient.inductionOn u (fun w hw => ?_) hu
    apply Quotient.sound
    have hd_val : ((ssPageOf F r).dIn p q).toFun (Quotient.mk (eSetoid F r (p - r) (q + r - 1)) w) =
        eClass F r p q ⟨(F.cc.dIn (p + q)).toFun (castC F.cc (by omega : (p - r) + (q + r - 1) = p + q - 1) w.val),
          ⟨by dsimp only [CochainComplex.dIn]
              have hd_w : F.inF ((p - r) + r) ((p - r) + (q + r - 1) + 1) ((F.cc.d ((p - r) + (q + r - 1))).toFun w.val) := w.property.2
              have hd_w' := F.inF_castC (by omega : (p - r) + r = p) (by omega : (p - r) + (q + r - 1) + 1 = p + q) hd_w
              have hcast : (F.cc.d (p + q - 1)).toFun (castC F.cc (by omega : (p - r) + (q + r - 1) = p + q - 1) w.val) =
                  castC F.cc (by omega : (p - r) + (q + r - 1) + 1 = p + q - 1 + 1) ((F.cc.d ((p - r) + (q + r - 1))).toFun w.val) :=
                castC_d F.cc _ w.val
              rw [hcast, castC_trans]
              exact hd_w',
           by rw [F.cc.d_dIn_zero]; exact F.inF_zero _ _⟩⟩ := by
      change ((show (p - r) + r = p by omega) ▸ (show (q + r - 1) - r + 1 = q by omega) ▸
        eClass F r (p - r + r) (q + r - 1 - r + 1) ⟨(dShift F r (p - r) (q + r - 1)).toFun w.val, _⟩) = _
      have h1 : ∀ (a c : Int) (ha : a = p) (hc : c = q) (v : ZrSub F r a c),
          (ha ▸ hc ▸ eClass F r a c v) =
          eClass F r p q ⟨(ha ▸ hc ▸ v.val), by subst ha; subst hc; exact v.property⟩ := by
        intro a c ha hc v; subst ha; subst hc; rfl
      rw [h1 (p - r + r) (q + r - 1 - r + 1) (by omega) (by omega)]
      congr 1; exact Subtype.ext (ssPageOf_dIn_rep F r p q w.val)
    rw [hd_val] at hw
    rcases Quotient.exact hw with ⟨z, b, hz, hdz, ⟨hbf, v, hv, hdv⟩, hsum⟩
    let dw : F.cc.C (p + q) := (F.cc.dIn (p + q)).toFun
      (castC F.cc (by omega : (p - r) + (q + r - 1) = p + q - 1) w.val)
    let xy := (F.cc.ab (p + q)).add x.val ((F.cc.ab (p + q)).neg y.val)
    let dwb := (F.cc.ab (p + q)).add dw ((F.cc.ab (p + q)).neg b)
    have hsum' : (F.cc.ab (p + q)).add dw ((F.cc.ab (p + q)).neg xy) = (F.cc.ab (p + q)).add z b := hsum
    have hxy_eq : xy = (F.cc.ab (p + q)).add ((F.cc.ab (p + q)).neg z) dwb := by
      have h2 : xy = (F.cc.ab (p + q)).add ((F.cc.ab (p + q)).neg ((F.cc.ab (p + q)).add z b)) dw := by
        apply ab_eq_of_sub_zero (F.cc.ab _)
        calc (F.cc.ab _).add xy ((F.cc.ab _).neg ((F.cc.ab _).add ((F.cc.ab _).neg ((F.cc.ab _).add z b)) dw))
            = (F.cc.ab _).add xy ((F.cc.ab _).add ((F.cc.ab _).add z b) ((F.cc.ab _).neg dw)) := by
                rw [ab_neg_add_r30 (F.cc.ab _), ab_neg_neg_r30 (F.cc.ab _)]
          _ = (F.cc.ab _).add ((F.cc.ab _).add z b) ((F.cc.ab _).add xy ((F.cc.ab _).neg dw)) := by
                rw [← (F.cc.ab _).add_assoc, (F.cc.ab _).add_comm xy, (F.cc.ab _).add_assoc]
          _ = (F.cc.ab _).add ((F.cc.ab _).add dw ((F.cc.ab _).neg xy)) ((F.cc.ab _).add xy ((F.cc.ab _).neg dw)) := by
                rw [hsum']
          _ = (F.cc.ab _).zero := by
                have hneg : (F.cc.ab _).neg ((F.cc.ab _).add dw ((F.cc.ab _).neg xy)) =
                    (F.cc.ab _).add xy ((F.cc.ab _).neg dw) := by
                  rw [ab_neg_add_r30 (F.cc.ab _), ab_neg_neg_r30 (F.cc.ab _), (F.cc.ab _).add_comm]
                rw [← hneg, (F.cc.ab _).add_neg]
      rw [h2, ab_neg_add_r30 (F.cc.ab _)]
      dsimp only [dwb]
      rw [(F.cc.ab _).add_assoc, (F.cc.ab _).add_comm ((F.cc.ab _).neg b) dw]
    have hdw_br : isBr F (r + 1) p q dw :=
      ⟨by dsimp only [dw, CochainComplex.dIn]; rw [castC_d, castC_trans]
          exact F.inF_castC (by omega : (p - (r : Int)) + (r : Int) = p) (by omega) w.property.2,
       castC F.cc (by omega : (p - r) + (q + r - 1) = p + q - 1) w.val,
       F.inF_mono_le (by omega : p - ((r + 1 : Nat) : Int) + 1 ≤ p - (r : Int)) (F.inF_castC rfl (by omega) w.property.1),
       rfl⟩
    have hb_br : isBr F (r + 1) p q b := ⟨hbf, v, F.inF_mono_le (by omega) hv, hdv⟩
    have hdwb_br : isBr F (r + 1) p q dwb := isBr_add F (r + 1) p q hdw_br (isBr_neg F (r + 1) p q hb_br)
    have hz_d : F.inF (p + (r + 1)) (p + q + 1) ((F.cc.d (p + q)).toFun ((F.cc.ab (p + q)).neg z)) := by
      have hz_eq : (F.cc.ab (p + q)).neg z = (F.cc.ab (p + q)).add xy ((F.cc.ab (p + q)).neg dwb) := by
        rw [hxy_eq, (F.cc.ab _).add_assoc, (F.cc.ab _).add_neg, ab_add_zero_r30 (F.cc.ab _)]
      rw [hz_eq, (F.cc.d _).map_add, (F.cc.d _).map_neg]
      have hdxy : F.inF (p + (r + 1)) (p + q + 1) ((F.cc.d (p + q)).toFun xy) :=
        (isZr_add F (r + 1) p q x.property (isZr_neg F (r + 1) p q y.property)).2
      rcases hdwb_br with ⟨_, u0, _, hu0⟩
      rw [← hu0, F.cc.d_dIn_zero, ab_neg_zero_r30 (F.cc.ab _), ab_add_zero_r30 (F.cc.ab _)]
      exact hdxy
    exact ⟨(F.cc.ab _).neg z, dwb, F.inF_neg _ _ _ hz, hz_d,
           isBr_add F (r + 1) p q hdw_br (isBr_neg F (r + 1) p q hb_br), hxy_eq⟩
  -- Surjectivity
  · intro c
    refine Quotient.inductionOn c (fun sc => ?_)
    rcases sc with ⟨ec, hcyc⟩
    refine Quotient.inductionOn ec (fun x hxcyc => ?_) hcyc
    rcases Quotient.exact hxcyc with ⟨z, b, hz, hdz, ⟨_, w, hw, hdw⟩, heq⟩
    rw [ab_neg_zero_r30 (F.cc.ab _), ab_add_zero_r30 (F.cc.ab _)] at heq
    let w' : F.cc.C (p + q) := castC F.cc (by omega : (p + r) + (q - r + 1) - 1 = p + q) w
    have hw'_inF : F.inF (p + 1) (p + q) w' := F.inF_castC (by omega) (by omega) hw
    have hdw'_eq : (F.cc.d (p + q)).toFun w' = castC F.cc (by omega : (p + r) + (q - r + 1) = p + q + 1) b := by
      dsimp only [w']; rw [castC_d, ← hdw]; dsimp only [CochainComplex.dIn]; rw [castC_trans]
    let z' : F.cc.C (p + q + 1) := castC F.cc (by omega : (p + r) + (q - r + 1) = p + q + 1) z
    let b' : F.cc.C (p + q + 1) := castC F.cc (by omega : (p + r) + (q - r + 1) = p + q + 1) b
    have hdx_eq : (F.cc.d (p + q)).toFun x.val = (F.cc.ab (p + q + 1)).add z' b' := by
      have h := congrArg (castC F.cc (by omega : (p + r) + (q - r + 1) = p + q + 1)) heq
      dsimp only [dShift] at h
      rw [castC_trans, castC_rfl, castC_add] at h
      exact h
    let x' : F.cc.C (p + q) := (F.cc.ab (p + q)).add x.val ((F.cc.ab (p + q)).neg w')
    have hx'_zr : isZr F (r + 1) p q x' := by
      constructor
      · exact F.inF_add _ _ _ _ x.property.1 (F.inF_neg _ _ _ (F.inF_mono _ _ _ hw'_inF))
      · dsimp only [x']
        rw [(F.cc.d _).map_add, (F.cc.d _).map_neg, hdw'_eq, hdx_eq,
            (F.cc.ab _).add_assoc, (F.cc.ab _).add_neg, ab_add_zero_r30 (F.cc.ab _)]
        exact F.inF_castC (by omega) (by omega) hz
    refine ⟨eClass F (r + 1) p q ⟨x', hx'_zr⟩, ?_⟩
    apply Quotient.sound
    refine ⟨(eAbGrp F r (p - r) (q + r - 1)).zero, ?_⟩
    have hzero : ((ssPageOf F r).dIn p q).toFun (eAbGrp F r (p - r) (q + r - 1)).zero = (eAbGrp F r p q).zero :=
      ((ssPageOf F r).dIn p q).map_zero
    rw [hzero]
    symm
    change eClass F r p q _ = eClass F r p q _
    apply Quotient.sound
    change isDr F r p q _
    rw [ab_neg_zero_r30 (F.cc.ab _), ab_add_zero_r30 (F.cc.ab _)]
    have hsub : (F.cc.ab (p + q)).add x' ((F.cc.ab (p + q)).neg x.val) = (F.cc.ab (p + q)).neg w' := by
      dsimp only [x']
      rw [(F.cc.ab _).add_comm x.val, (F.cc.ab _).add_assoc, (F.cc.ab _).add_neg, ab_add_zero_r30 (F.cc.ab _)]
    change isDr F r p q ((F.cc.ab (p + q)).add x' ((F.cc.ab (p + q)).neg x.val))
    rw [hsub]
    refine ⟨(F.cc.ab _).neg w', (F.cc.ab _).zero, F.inF_neg _ _ _ hw'_inF, ?_,
            isBr_zero F r p q, (ab_add_zero_r30 (F.cc.ab _) _).symm⟩
    rw [(F.cc.d _).map_neg, hdw'_eq]
    apply F.inF_neg
    have hb'_eq : b' = (F.cc.ab (p + q + 1)).add ((F.cc.d (p + q)).toFun x.val) ((F.cc.ab (p + q + 1)).neg z') := by
      rw [hdx_eq, (F.cc.ab _).add_comm z' b', (F.cc.ab _).add_assoc, (F.cc.ab _).add_neg, ab_add_zero_r30 (F.cc.ab _)]
    change F.inF (p + r) (p + q + 1) b'
    rw [hb'_eq]
    exact F.inF_add _ _ _ _ x.property.2 (F.inF_neg _ _ _ (F.inF_mono _ _ _ (F.inF_castC (by omega) (by omega) hz)))

/-- **Genuine `FirstQuadSS` constructed from any `BoundedFilteredComplex`!** -/
noncomputable def filteredSS (F : BoundedFilteredComplex) : FirstQuadSS where
  page r := ssPageOf F (r + 2)
  pageStep r p q := abIsoSymm (abIsoOfBijective (stepMapHom F (r + 2) p q) (stepMapHom_bijective F (r + 2) p q))

/-! ## Section 5: Induced Filtration on `H^n(C)` & Convergence (`FilteredAbutment`) -/

/-- `F^p H^n(C)`: cohomology classes represented by a cocycle in `F^p C^n`. -/
abbrev FiltH (F : BoundedFilteredComplex) (n p : Nat) : Type :=
  { c : CCohom F.cc (n : Int) //
    ∃ z : CCocycle F.cc (n : Int), F.inF (p : Int) (n : Int) z.val ∧ ccohomClass F.cc z = c }

def filtHAbGrp (F : BoundedFilteredComplex) (n p : Nat) : AbGrp (FiltH F n p) where
  zero := ⟨(ccohomAbGrp F.cc n).zero, ⟨⟨(F.cc.ab n).zero, (F.cc.d n).map_zero⟩, F.inF_zero _ _, rfl⟩⟩
  add x y := ⟨(ccohomAbGrp F.cc n).add x.val y.val, by
    rcases x.property with ⟨z1, hz1, hz1eq⟩
    rcases y.property with ⟨z2, hz2, hz2eq⟩
    exact ⟨⟨(F.cc.ab n).add z1.val z2.val, by
      change (F.cc.d n).toFun _ = _
      rw [(F.cc.d n).map_add, z1.property, z2.property, (F.cc.ab _).zero_add]⟩,
      F.inF_add _ _ _ _ hz1 hz2, by rw [← hz1eq, ← hz2eq]; rfl⟩⟩
  neg x := ⟨(ccohomAbGrp F.cc n).neg x.val, by
    rcases x.property with ⟨z, hz, hzeq⟩
    exact ⟨⟨(F.cc.ab n).neg z.val, by
      change (F.cc.d n).toFun _ = _
      rw [(F.cc.d n).map_neg, z.property, ab_neg_zero_r30 (F.cc.ab _)]⟩,
      F.inF_neg _ _ _ hz, by rw [← hzeq]; rfl⟩⟩
  add_comm x y := Subtype.ext ((ccohomAbGrp F.cc n).add_comm x.val y.val)
  add_assoc x y z := Subtype.ext ((ccohomAbGrp F.cc n).add_assoc x.val y.val z.val)
  zero_add x := Subtype.ext ((ccohomAbGrp F.cc n).zero_add x.val)
  add_neg x := Subtype.ext ((ccohomAbGrp F.cc n).add_neg x.val)

/-- Projection `F^p H^n(C) → E_∞^{p, n-p}` (for `p ≤ n`). -/
noncomputable def filtHProj (F : BoundedFilteredComplex) (n p : Nat) (hp : p ≤ n) :
    AbHom (filtHAbGrp F n p) (EInfAb (filteredSS F) p (n - p)) where
  toFun c :=
    let z := Classical.choose c.property
    let hz := (Classical.choose_spec c.property).1
    let r := stabIdx p (n - p) + 2
    eClass F r (p : Int) ((n - p : Nat) : Int)
      ⟨castC F.cc (by omega : (n : Int) = (p : Int) + ((n - p : Nat) : Int)) z.val,
        ⟨F.inF_castC rfl (by omega) hz, by
          rw [castC_d, z.property, castC_zero]; exact F.inF_zero _ _⟩⟩
  map_add a b := by
    let za := Classical.choose a.property
    let hza := Classical.choose_spec a.property
    let zb := Classical.choose b.property
    let hzb := Classical.choose_spec b.property
    let zab := Classical.choose ((filtHAbGrp F n p).add a b).property
    let hzab := Classical.choose_spec ((filtHAbGrp F n p).add a b).property
    let r := stabIdx p (n - p) + 2
    have hcl : ccohomClass F.cc zab =
        ccohomClass F.cc ⟨(F.cc.ab (n : Int)).add za.val zb.val, by
          change (F.cc.d _).toFun _ = _
          rw [(F.cc.d _).map_add, za.property, zb.property, (F.cc.ab _).zero_add]⟩ := by
      rw [hzab.2]
      change (ccohomAbGrp F.cc n).add a.val b.val = _
      rw [← hza.2, ← hzb.2]; rfl
    rcases Quotient.exact hcl with ⟨w, hw⟩
    apply Quotient.sound
    change isDr F r (p : Int) ((n - p : Nat) : Int) _
    change isDr F r (p : Int) ((n - p : Nat) : Int)
      ((F.cc.ab _).add (castC F.cc _ zab.val)
        ((F.cc.ab _).neg ((F.cc.ab _).add (castC F.cc _ za.val) (castC F.cc _ zb.val))))
    rw [← castC_add, ← castC_neg, ← castC_add]
    refine ⟨(F.cc.ab _).zero,
            castC F.cc (by omega : (n : Int) = (p : Int) + ((n - p : Nat) : Int))
              ((F.cc.ab (n : Int)).add zab.val ((F.cc.ab (n : Int)).neg ((F.cc.ab (n : Int)).add za.val zb.val))),
            F.inF_zero _ _, by rw [(F.cc.d _).map_zero]; exact F.inF_zero _ _,
            ⟨F.inF_castC rfl (by omega) (F.inF_add _ _ _ _ hzab.1 (F.inF_neg _ _ _ (F.inF_add _ _ _ _ hza.1 hzb.1))),
             castC F.cc (by omega : (n : Int) - 1 = (p : Int) + ((n - p : Nat) : Int) - 1) w,
             F.inF_bot _ _ _ (by dsimp only [r, stabIdx]; omega),
             by rw [← castC_dIn, hw]⟩,
            ((F.cc.ab _).zero_add _).symm⟩

/-- **Exact Convergence Receipt**: `filteredAbutment F : FilteredAbutment (filteredSS F)`!
    Proves `F^p H^n(C) / F^{p+1} H^n(C) ≃+ E_∞^{p, n-p}` for every `p ≤ n`! -/
noncomputable def filteredAbutment (F : BoundedFilteredComplex) : FilteredAbutment (filteredSS F) where
  H n := CCohom F.cc (n : Int)
  abH n := ccohomAbGrp F.cc (n : Int)
  F n p := FiltH F n p
  abF n p := filtHAbGrp F n p
  incl n p := {
    toFun := fun x => ⟨x.val, by
      rcases x.property with ⟨z, hz, hzc⟩
      exact ⟨z, F.inF_mono (p : Int) (n : Int) z.val hz, hzc⟩⟩
    map_add := fun _ _ => Subtype.ext rfl
  }
  proj n p hp := filtHProj F n p hp
  incl_inj _ _ _ _ h := by
    have hv := congrArg Subtype.val h
    exact Subtype.ext hv
  proj_surj n p hp y := by
    let r := stabIdx p (n - p) + 2
    refine Quotient.inductionOn y (fun z => ?_)
    have hdz_zero : (F.cc.d (n : Int)).toFun
        (castC F.cc (by omega : (p : Int) + ((n - p : Nat) : Int) = (n : Int)) z.val) = (F.cc.ab _).zero := by
      rw [castC_d]
      have hgt : (p : Int) + ((n - p : Nat) : Int) + 1 < (p : Int) + (r : Int) := by
        dsimp only [r, stabIdx]; omega
      rw [(F.inF_top _ _ _ hgt).mp z.property.2, castC_zero]
    let zc : CCocycle F.cc (n : Int) :=
      ⟨castC F.cc (by omega : (p : Int) + ((n - p : Nat) : Int) = (n : Int)) z.val, hdz_zero⟩
    have hzc_inF : F.inF (p : Int) (n : Int) zc.val := F.inF_castC rfl (by omega) z.property.1
    refine ⟨⟨ccohomClass F.cc zc, ⟨zc, hzc_inF, rfl⟩⟩, ?_⟩
    let z' := Classical.choose (show ∃ z0 : CCocycle F.cc (n : Int),
      F.inF (p : Int) (n : Int) z0.val ∧ ccohomClass F.cc z0 = ccohomClass F.cc zc from ⟨zc, hzc_inF, rfl⟩)
    have hz' := Classical.choose_spec (show ∃ z0 : CCocycle F.cc (n : Int),
      F.inF (p : Int) (n : Int) z0.val ∧ ccohomClass F.cc z0 = ccohomClass F.cc zc from ⟨zc, hzc_inF, rfl⟩)
    rcases Quotient.exact hz'.2 with ⟨w, hw⟩
    apply Quotient.sound
    change isDr F r (p : Int) ((n - p : Nat) : Int) _
    have hzz : z.val = castC F.cc (by omega : (n : Int) = (p : Int) + ((n - p : Nat) : Int)) zc.val := by
      dsimp only [zc]; rw [castC_trans, castC_rfl]
    rw [hzz, ← castC_neg, ← castC_add]
    refine ⟨(F.cc.ab _).zero, _, F.inF_zero _ _, by rw [(F.cc.d _).map_zero]; exact F.inF_zero _ _,
            ⟨F.inF_castC rfl (by omega) (F.inF_add _ _ _ _ hz'.1 (F.inF_neg _ _ _ hzc_inF)),
             castC F.cc (by omega : (n : Int) - 1 = (p : Int) + ((n - p : Nat) : Int) - 1) w,
             F.inF_bot _ _ _ (by dsimp only [r, stabIdx]; omega),
             by rw [← castC_dIn, hw]⟩,
            ((F.cc.ab _).zero_add _).symm⟩
  proj_incl n p hp x := by
    let r := stabIdx p (n - p) + 2
    let z := Classical.choose (show ∃ z0 : CCocycle F.cc (n : Int),
      F.inF (p : Int) (n : Int) z0.val ∧ ccohomClass F.cc z0 = x.val from
        let ⟨z1, hz1, hzc1⟩ := x.property; ⟨z1, F.inF_mono _ _ _ hz1, hzc1⟩)
    have hz := Classical.choose_spec (show ∃ z0 : CCocycle F.cc (n : Int),
      F.inF (p : Int) (n : Int) z0.val ∧ ccohomClass F.cc z0 = x.val from
        let ⟨z1, hz1, hzc1⟩ := x.property; ⟨z1, F.inF_mono _ _ _ hz1, hzc1⟩)
    rcases x.property with ⟨z1, hz1, hzc1⟩
    rcases Quotient.exact (hz.2.trans hzc1.symm) with ⟨w, hw⟩
    apply Quotient.sound
    change isDr F r (p : Int) ((n - p : Nat) : Int) _
    rw [ab_neg_zero_r30 (F.cc.ab _), ab_add_zero_r30 (F.cc.ab _)]
    have hsplit : z.val = (F.cc.ab (n : Int)).add z1.val ((F.cc.dIn (n : Int)).toFun w) := by
      rw [hw, (F.cc.ab _).add_comm z.val, ← (F.cc.ab _).add_assoc, (F.cc.ab _).add_neg, (F.cc.ab _).zero_add]
    refine ⟨castC F.cc (by omega : (n : Int) = (p : Int) + ((n - p : Nat) : Int)) z1.val,
            castC F.cc (by omega : (n : Int) = (p : Int) + ((n - p : Nat) : Int)) ((F.cc.dIn (n : Int)).toFun w),
            F.inF_castC (by omega) (by omega) hz1,
            by rw [castC_d, z1.property, castC_zero]; exact F.inF_zero _ _,
            ⟨F.inF_castC rfl (by omega) (by rw [hw]; exact F.inF_add _ _ _ _ hz.1 (F.inF_neg _ _ _ (F.inF_mono _ _ _ hz1))),
             castC F.cc (by omega : (n : Int) - 1 = (p : Int) + ((n - p : Nat) : Int) - 1) w,
             F.inF_bot _ _ _ (by dsimp only [r, stabIdx]; omega),
             by rw [← castC_dIn]⟩,
            by rw [← castC_add, ← hsplit]⟩
  exact n p hp x hx := by
    let r := stabIdx p (n - p) + 2
    let z := Classical.choose x.property
    have hz := Classical.choose_spec x.property
    rcases Quotient.exact hx with ⟨z1, b, hz1, _, ⟨_, w, _, hdw⟩, heq⟩
    rw [ab_neg_zero_r30 (F.cc.ab _), ab_add_zero_r30 (F.cc.ab _)] at heq
    let z1' : F.cc.C (n : Int) := castC F.cc (by omega : (p : Int) + ((n - p : Nat) : Int) = (n : Int)) z1
    let w' : F.cc.C ((n : Int) - 1) := castC F.cc (by omega : (p : Int) + ((n - p : Nat) : Int) - 1 = (n : Int) - 1) w
    have hsplit : z.val = (F.cc.ab (n : Int)).add z1' ((F.cc.dIn (n : Int)).toFun w') := by
      have h := congrArg (castC F.cc (by omega : (p : Int) + ((n - p : Nat) : Int) = (n : Int))) heq
      rw [castC_trans, castC_rfl, castC_add, ← hdw, castC_dIn] at h
      exact h
    have hz1_d : (F.cc.d (n : Int)).toFun z1' = (F.cc.ab _).zero := by
      have hd : (F.cc.d (n : Int)).toFun z.val = (F.cc.ab _).zero := z.property
      rw [hsplit, (F.cc.d _).map_add, F.cc.d_dIn_zero, ab_add_zero_r30 (F.cc.ab _)] at hd
      exact hd
    let z1c : CCocycle F.cc (n : Int) := ⟨z1', hz1_d⟩
    have hcl : ccohomClass F.cc z1c = x.val := by
      rw [← hz.2]; apply Quotient.sound
      refine ⟨(F.cc.ab _).neg w', ?_⟩
      rw [(F.cc.dIn _).map_neg]
      change (F.cc.ab (n : Int)).neg ((F.cc.dIn (n : Int)).toFun w') =
        (F.cc.ab (n : Int)).add z1' ((F.cc.ab (n : Int)).neg z.val)
      rw [hsplit, ab_neg_add_r30 (F.cc.ab _), (F.cc.ab _).add_comm ((F.cc.ab _).neg z1'),
          ← (F.cc.ab _).add_assoc, (F.cc.ab _).add_comm z1' ((F.cc.ab _).neg ((F.cc.dIn (n : Int)).toFun w')),
          (F.cc.ab _).add_assoc, (F.cc.ab _).add_neg, ab_add_zero_r30 (F.cc.ab _)]
    have hz1_inF : F.inF ((p + 1 : Nat) : Int) (n : Int) z1c.val :=
      F.inF_castC (by omega) (by omega) hz1
    exact ⟨⟨x.val, ⟨z1c, hz1_inF, hcl⟩⟩, Subtype.ext rfl⟩
  top_zero n x := by
    apply Subtype.ext
    rcases x.property with ⟨z, hz, hzc⟩
    have hz0 : z.val = (F.cc.ab (n : Int)).zero := (F.inF_top _ _ _ (by omega)).mp hz
    rw [← hzc]
    change ccohomClass F.cc z = ccohomClass F.cc ⟨(F.cc.ab (n : Int)).zero, (F.cc.d _).map_zero⟩
    congr 1; exact Subtype.ext hz0
  bot_iso n := {
    hom := { toFun := fun x => x.val, map_add := fun _ _ => rfl }
    inv := fun c => ⟨c, Quotient.inductionOn c (fun z => ⟨z, F.inF_bot 0 (n : Int) z.val (Int.le_refl 0), rfl⟩)⟩
    left_inv := fun _ => Subtype.ext rfl
    right_inv := fun _ => rfl
  }

/-! ## Part IV: Dual-Annihilator Obstruction & `p`-Torsion Cohomology Bridges -/

/-- **Dual-Annihilator Non-Vanishing Theorem** (abstract bridge for `GerstenhaberObstructionCert`):
    Given any `CochainComplex` `K`, degree `n`, cocycle `z ∈ Z^n(K)`, and additive functional
    `lam : K.C n → A` vanishing on `im(d^{n-1})` with `lam(z) ≠ 0`, the cohomology class
    `[z] ∈ H^n(K)` is provably nonzero (`[z] ≠ 0`)! -/
theorem cohomClass_ne_zero_of_pairing (K : CochainComplex) (n : Int)
    (z : CCocycle K n) {A : Type} (abA : AbGrp A)
    (lam : AbHom (K.ab n) abA)
    (hvanish : ∀ w : K.C (n - 1), lam.toFun ((K.dIn n).toFun w) = abA.zero)
    (hnonzero : lam.toFun z.val ≠ abA.zero) :
    ccohomClass K z ≠ (ccohomAbGrp K n).zero := by
  intro hzero
  rcases Quotient.exact hzero with ⟨w, hw⟩
  have h1 : lam.toFun ((K.dIn n).toFun w) = lam.toFun z.val := by
    rw [hw, ab_neg_zero_r30 (K.ab n), ab_add_zero_r30 (K.ab n)]
  rw [hvanish w] at h1
  exact hnonzero h1.symm

/-- **Mod-`p` Dual-Annihilator Non-Vanishing Theorem**:
    If `lam : K.C n → A` vanishes on `im(d^{n-1})` modulo a subgroup predicate `inSub`
    (such as `p ∣ x` on `ℤ`) and `lam(z)` lies outside `inSub`, then `[z] ≠ 0 ∈ H^n(K)`! -/
theorem cohomClass_ne_zero_of_modP_pairing (K : CochainComplex) (n : Int)
    (z : CCocycle K n) {A : Type} (abA : AbGrp A)
    (lam : AbHom (K.ab n) abA)
    (inSub : A → Prop)
    (hvanish : ∀ w : K.C (n - 1), inSub (lam.toFun ((K.dIn n).toFun w)))
    (hnonzero : ¬ inSub (lam.toFun z.val)) :
    ccohomClass K z ≠ (ccohomAbGrp K n).zero := by
  intro hzero
  rcases Quotient.exact hzero with ⟨w, hw⟩
  have h1 : lam.toFun ((K.dIn n).toFun w) = lam.toFun z.val := by
    rw [hw, ab_neg_zero_r30 (K.ab n), ab_add_zero_r30 (K.ab n)]
  exact hnonzero (h1 ▸ hvanish w)

/-- Repeated addition `m • x` in any `AbGrp`. -/
def abNSmul {A : Type} (ab : AbGrp A) : Nat → A → A
  | 0, _ => ab.zero
  | m + 1, x => ab.add x (abNSmul ab m x)

theorem abNSmul_map {A B : Type} {abA : AbGrp A} {abB : AbGrp B}
    (f : AbHom abA abB) (m : Nat) (x : A) :
    f.toFun (abNSmul abA m x) = abNSmul abB m (f.toFun x) := by
  induction m with
  | zero => exact f.map_zero
  | succ m ih =>
    change f.toFun (abA.add x (abNSmul abA m x)) = abB.add (f.toFun x) (abNSmul abB m (f.toFun x))
    rw [f.map_add, ih]

/-- **Universal-Coefficient / Bockstein `p`-Torsion Criterion** (abstract bridge for `ExtendedSNFCert`):
    If a cocycle `z ∈ Z^n(K)` satisfies `p • z = d(w)` for some `w ∈ C^{n-1}(K)` (an integral
    `p`-torsion class in `H^n(K)`), and `w` is NOT itself a `p`-multiple modulo cocycles
    (i.e. `∀ u ∈ C^{n-1}(K), d(w) ≠ p • d(u)`), then `p • [z] = 0` in `H^n(K)` AND
    `w` is NOT `p`-divisible in `C^{n-1}(K)`! -/
theorem bockstein_p_torsion_criterion (K : CochainComplex) (n : Int) (p : Nat)
    (z : CCocycle K n) (w : K.C (n - 1))
    (htor : (K.dIn n).toFun w = abNSmul (K.ab n) p z.val)
    (hnondiv : ∀ u : K.C (n - 1), (K.dIn n).toFun w ≠ (K.dIn n).toFun (abNSmul (K.ab (n - 1)) p u)) :
    abNSmul (ccohomAbGrp K n) p (ccohomClass K z) = (ccohomAbGrp K n).zero ∧
    (∀ u : K.C (n - 1), w ≠ abNSmul (K.ab (n - 1)) p u) := by
  constructor
  · have hcl : abNSmul (ccohomAbGrp K n) p (ccohomClass K z) =
        ccohomClass K ⟨abNSmul (K.ab n) p z.val, by
          change (K.d n).toFun (abNSmul (K.ab n) p z.val) = (K.ab (n + 1)).zero
          rw [← htor, K.d_dIn_zero]⟩ := by
      induction p with
      | zero => rfl
      | succ k ih =>
        have hstep : ∀ (m : Nat),
            abNSmul (ccohomAbGrp K n) m (ccohomClass K z) =
            ccohomClass K ⟨abNSmul (K.ab n) m z.val, by
              change (K.d n).toFun (abNSmul (K.ab n) m z.val) = (K.ab (n + 1)).zero
              rw [abNSmul_map]
              have hz0 : (K.d n).toFun z.val = (K.ab (n + 1)).zero := z.property
              rw [hz0]
              clear htor hnondiv ih
              induction m with
              | zero => rfl
              | succ j ihj => change (K.ab (n + 1)).add _ _ = _; rw [ihj, (K.ab (n + 1)).zero_add]⟩ := by
          intro m
          induction m with
          | zero => rfl
          | succ j ihj =>
            change (ccohomAbGrp K n).add (ccohomClass K z) (abNSmul (ccohomAbGrp K n) j (ccohomClass K z)) = _
            rw [ihj]; rfl
        exact hstep (k + 1)
    rw [hcl]
    apply Quotient.sound
    refine ⟨w, ?_⟩
    change (K.dIn n).toFun w = (K.ab n).add (abNSmul (K.ab n) p z.val) ((K.ab n).neg (K.ab n).zero)
    rw [htor, ab_neg_zero_r30 (K.ab n), ab_add_zero_r30 (K.ab n)]
  · intro u hu
    exact hnondiv u (congrArg (K.dIn n).toFun hu)

-- ============================================================================
-- Part V: Full Bockstein Spectral Sequence for Arbitrary p^r-Torsion
-- ============================================================================

/-- Pure structural natural-number power `p^r`. -/
def natPow (p : Nat) : Nat → Nat
  | 0 => 1
  | r + 1 => p * natPow p r

theorem natPow_pos {p : Nat} (hp : p ≥ 1) : ∀ r : Nat, natPow p r ≥ 1
  | 0 => Nat.le_refl 1
  | r + 1 => by
    have ih := natPow_pos hp r
    dsimp only [natPow]
    have : 1 * 1 ≤ p * natPow p r := Nat.mul_le_mul hp ih
    omega

theorem natPow_add (p a b : Nat) : natPow p (a + b) = natPow p a * natPow p b := by
  induction a with
  | zero => simp [natPow]
  | succ k ih =>
    have : k + 1 + b = (k + b) + 1 := by omega
    rw [this]
    dsimp only [natPow]
    rw [ih, Nat.mul_assoc]

theorem natPow_dvd_of_le (p : Nat) {s r : Nat} (h : s ≤ r) :
    natPow p r = natPow p s * natPow p (r - s) := by
  have heq : r = s + (r - s) := by omega
  conv => lhs; rw [heq]
  exact natPow_add p s (r - s)

theorem abNSmul_zero_n {A : Type} (ab : AbGrp A) (a : A) : abNSmul ab 0 a = ab.zero := rfl

theorem abNSmul_zero_a {A : Type} (ab : AbGrp A) (n : Nat) : abNSmul ab n ab.zero = ab.zero := by
  induction n with
  | zero => rfl
  | succ k ih =>
    change ab.add ab.zero (abNSmul ab k ab.zero) = ab.zero
    rw [ih, ab.zero_add]

theorem abNSmul_add_n {A : Type} (ab : AbGrp A) (m n : Nat) (a : A) :
    abNSmul ab (m + n) a = ab.add (abNSmul ab m a) (abNSmul ab n a) := by
  induction m with
  | zero =>
    rw [Nat.zero_add]
    change abNSmul ab n a = ab.add ab.zero (abNSmul ab n a)
    exact (ab.zero_add _).symm
  | succ k ih =>
    have h1 : k + 1 + n = (k + n) + 1 := by omega
    rw [h1]
    change ab.add a (abNSmul ab (k + n) a) = ab.add (ab.add a (abNSmul ab k a)) (abNSmul ab n a)
    rw [ih, ab.add_assoc]

theorem abNSmul_mul_n {A : Type} (ab : AbGrp A) (m n : Nat) (a : A) :
    abNSmul ab (m * n) a = abNSmul ab m (abNSmul ab n a) := by
  induction m with
  | zero =>
    rw [Nat.zero_mul]
    rfl
  | succ k ih =>
    rw [Nat.succ_mul, abNSmul_add_n, ih]
    exact (ab.add_comm _ _)

theorem abNSmul_ccohomClass (K : CochainComplex) (n : Int) (m : Nat) (z : CCocycle K n) :
    abNSmul (ccohomAbGrp K n) m (ccohomClass K z) =
    ccohomClass K ⟨abNSmul (K.ab n) m z.val, by
      change (K.d n).toFun (abNSmul (K.ab n) m z.val) = (K.ab (n + 1)).zero
      rw [abNSmul_map, z.property, abNSmul_zero_a]⟩ := by
  induction m with
  | zero => rfl
  | succ k ih =>
    change (ccohomAbGrp K n).add (ccohomClass K z) (abNSmul (ccohomAbGrp K n) k (ccohomClass K z)) = _
    rw [ih]; rfl

/-- `x` is a `p`-multiple in `C^n(K)`. -/
def IsModPMult (K : CochainComplex) (n : Int) (p : Nat) (x : K.C n) : Prop :=
  ∃ u : K.C n, x = abNSmul (K.ab n) p u

/-- **Bockstein page-`r` cycle condition** `Z_r^n(K; p)`:
    `x ∈ C^n(K)` lifts modulo `p` to an integral cochain `xTilde` whose coboundary
    is divisible by `p^r` in `C^{n+1}(K)`. -/
def IsBocksteinZr (K : CochainComplex) (p r : Nat) (n : Int) (x : K.C n) : Prop :=
  ∃ (xTilde u : K.C n) (yTilde : K.C (n + 1)),
    xTilde = (K.ab n).add x (abNSmul (K.ab n) p u) ∧
    (K.d n).toFun xTilde = abNSmul (K.ab (n + 1)) (natPow p r) yTilde

/-- **Bockstein page-`r` boundary condition** `B_r^n(K; p)`:
    `y ∈ C^n(K)` is killed modulo `p` by some earlier Bockstein differential `d_s` (`s < r`). -/
def IsBocksteinBr (K : CochainComplex) (p r : Nat) (n : Int) (y : K.C n) : Prop :=
  ∃ (s : Nat), s < r ∧ ∃ (w : K.C (n - 1)) (yTilde v : K.C n),
    (K.dIn n).toFun w = abNSmul (K.ab n) (natPow p s) yTilde ∧
    yTilde = (K.ab n).add y (abNSmul (K.ab n) p v)

/-- **Bockstein page-`r` denominator** `D_r^n(K; p) = B_r^n(K; p) + p C^n(K)`. -/
def IsBocksteinDr (K : CochainComplex) (p r : Nat) (n : Int) (x : K.C n) : Prop :=
  ∃ (b u : K.C n),
    IsBocksteinBr K p r n b ∧
    x = (K.ab n).add b (abNSmul (K.ab n) p u)

/-- Page monotonicity for Bockstein cycles: `s ≤ r → Z_r^n ⊆ Z_s^n`. -/
theorem bockstein_Zr_mono (K : CochainComplex) (p : Nat) {s r : Nat} (hsr : s ≤ r)
    (n : Int) {x : K.C n} (hx : IsBocksteinZr K p r n x) :
    IsBocksteinZr K p s n x := by
  rcases hx with ⟨xTilde, u, yTilde, hlift, hd⟩
  refine ⟨xTilde, u, abNSmul (K.ab (n + 1)) (natPow p (r - s)) yTilde, hlift, ?_⟩
  rw [hd, natPow_dvd_of_le p hsr, abNSmul_mul_n]

/-- Page monotonicity for Bockstein boundaries: `s ≤ r → B_s^n ⊆ B_r^n`. -/
theorem bockstein_Br_mono (K : CochainComplex) (p : Nat) {s r : Nat} (hsr : s ≤ r)
    (n : Int) {y : K.C n} (hy : IsBocksteinBr K p s n y) :
    IsBocksteinBr K p r n y := by
  rcases hy with ⟨t, hts, w, yTilde, v, hd, hmod⟩
  exact ⟨t, by omega, w, yTilde, v, hd, hmod⟩

/-- **Exact `E_r` Page Criterion for Arbitrary `p^r`-Torsion:**
    If a cocycle `z ∈ Z^n(K)` satisfies `d_in(w) = p^r • z` (`p ≥ 2`, `r ≥ 1`), then:
    1. `p^r • [z] = 0` in `H^n(K)`,
    2. For every `s < r`, `w` lies in `Z_s^{n-1}` (survives through page `E_{r-1}`),
    3. For every `s < r`, the page-`s` image `p^{r-s} • z` is a `p`-multiple (so `d_s([w]) = 0`),
    4. `w` lies in `Z_r^{n-1}` (reaching page `E_r` with `d_r([w]) = [z]`), AND
    5. `z` lies in `B_{r+1}^n` (so `[z]` dies on page `E_{r+1}`)! -/
theorem bockstein_pr_torsion_page_r (K : CochainComplex) (n : Int) (p r : Nat)
    (z : CCocycle K n) (w : K.C (n - 1))
    (htor : (K.dIn n).toFun w = abNSmul (K.ab n) (natPow p r) z.val) :
    abNSmul (ccohomAbGrp K n) (natPow p r) (ccohomClass K z) = (ccohomAbGrp K n).zero ∧
    (∀ s : Nat, s < r → IsBocksteinZr K p s (n - 1) w) ∧
    (∀ s : Nat, s < r → ∃ y : K.C n,
      (K.dIn n).toFun w = abNSmul (K.ab n) (natPow p s) y ∧ IsModPMult K n p y) ∧
    IsBocksteinZr K p r (n - 1) w ∧
    IsBocksteinBr K p (r + 1) n z.val := by
  have hw_zr : IsBocksteinZr K p r (n - 1) w := by
    refine ⟨w, (K.ab (n - 1)).zero, castC K (by omega : n = (n - 1) + 1) z.val, ?_, ?_⟩
    · rw [abNSmul_zero_a, ab_add_zero_r30]
    · have hcast_dIn : castC K (by omega : n = (n - 1) + 1) ((K.dIn n).toFun w) = (K.d (n - 1)).toFun w := by
        dsimp only [CochainComplex.dIn]
        rw [castC_trans, castC_rfl]
      rw [← hcast_dIn, htor]
      clear hcast_dIn htor
      induction natPow p r with
      | zero => exact castC_zero K _
      | succ k ih =>
        change castC K _ ((K.ab n).add z.val (abNSmul (K.ab n) k z.val)) =
          (K.ab ((n - 1) + 1)).add (castC K _ z.val) (abNSmul (K.ab ((n - 1) + 1)) k (castC K _ z.val))
        rw [castC_add, ih]
  refine ⟨?_, ?_, ?_, hw_zr, ?_⟩
  · rw [abNSmul_ccohomClass]
    apply Quotient.sound
    refine ⟨w, ?_⟩
    change (K.dIn n).toFun w = (K.ab n).add (abNSmul (K.ab n) (natPow p r) z.val) ((K.ab n).neg (K.ab n).zero)
    rw [htor, ab_neg_zero_r30, ab_add_zero_r30]
  · intro s hsr
    exact bockstein_Zr_mono K p (by omega) (n - 1) hw_zr
  · intro s hsr
    refine ⟨abNSmul (K.ab n) (natPow p (r - s)) z.val, ?_, ?_⟩
    · rw [htor, natPow_dvd_of_le p (by omega : s ≤ r), abNSmul_mul_n]
    · have hrs : r - s = 1 + (r - s - 1) := by omega
      refine ⟨abNSmul (K.ab n) (natPow p (r - s - 1)) z.val, ?_⟩
      have hpow : natPow p (r - s) = p * natPow p (r - s - 1) := by
        conv => lhs; rw [hrs]
        rw [natPow_add, natPow, natPow, Nat.mul_one]
      rw [hpow, abNSmul_mul_n]
  · refine ⟨r, by omega, w, z.val, (K.ab n).zero, htor, ?_⟩
    rw [abNSmul_zero_a, ab_add_zero_r30]

/-- **Bockstein `E_∞` Survival Characterization:**
    A cochain `z` is killed on some finite page `E_{r+1}` iff it is homologous
    modulo `p` to a `p^s`-torsion boundary (`d_in(w) = p^s • yTilde`, `yTilde ≡ z mod p`). -/
theorem bockstein_killed_iff_p_primary (K : CochainComplex) (p : Nat) (n : Int) (z : K.C n) :
    (∃ r : Nat, IsBocksteinBr K p r n z) ↔
    (∃ (s : Nat) (w : K.C (n - 1)) (yTilde v : K.C n),
      (K.dIn n).toFun w = abNSmul (K.ab n) (natPow p s) yTilde ∧
      yTilde = (K.ab n).add z (abNSmul (K.ab n) p v)) := by
  constructor
  · rintro ⟨_, s, _, w, yTilde, v, hd, hmod⟩
    exact ⟨s, w, yTilde, v, hd, hmod⟩
  · rintro ⟨s, w, yTilde, v, hd, hmod⟩
    exact ⟨s + 1, s, by omega, w, yTilde, v, hd, hmod⟩

end NilplieCert.Homology
