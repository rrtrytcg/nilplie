import NilplieCert.Prelude
import NilplieCert.Homology
import NilplieCert.K3Char3Cert
import NilplieCert.K4Char3Cert
import NilplieCert.RefuteQ6ObsZ
import NilplieCert.RefuteQ6ObsF2
import NilplieCert.RefuteF23Char5H2

/-!
# HomologyBridge: Live Instantiation of `NilplieCert.Homology` on Extended SNF Certs

Dedicated top-level bridge module connecting `NilplieCert.Prelude`'s exact
`ExtendedSNFCert` matrix certificates to `NilplieCert.Homology`'s abstract
`CochainComplex`, `CCohom`, and `bockstein_p_torsion_criterion` — keeping all
existing leaf certs strictly isolated on `NilplieCert.Prelude`.

For any `ExtendedSNFCert m n r ds M U Uinv V Vinv` with diagonal entry
`ds.lookup 0 k = p` (`p ≥ 2`, `k < m`, `k < n`):
1. Build the 2-term integral cochain complex `0 → Z^n --M--> Z^m → 0`
   in degrees `1 → 2` (`twoTermComplex (toDense M)`).
2. Define `z = Uinv * e_k ∈ Z^m = C^2` and `w = V * e_k ∈ Z^n = C^1`.
3. Prove `M * w = p • z`, `w` is not `p`-divisible (via `bockstein_p_torsion_criterion`),
   `p • [z] = 0 ∈ H^2`, AND `[z] ≠ 0 ∈ H^2` (genuine nonzero `p`-torsion class!).
4. Instantiate live on `K3Char3Cert` (`k = 27`, `p = 3`) and `K4Char3Cert` (`k = 175`, `p = 3`).
-/

namespace NilplieCert.HomologyBridge

open NilplieCert
open NilplieCert.Homology

-- ============================================================================
-- Section 1: Basic `finSumInt` Linearity Helpers (Pure Kernel)
-- ============================================================================

private theorem finSumInt_zero {k : Nat} : finSumInt (k := k) (fun _ => 0) = 0 := by
  induction k with
  | zero => rfl
  | succ m ih =>
    simp only [finSumInt, Int.zero_add]
    exact ih

private theorem finSumInt_add {k : Nat} (f g : Fin k → Int) :
    finSumInt (fun i => f i + g i) = finSumInt f + finSumInt g := by
  induction k with
  | zero => rfl
  | succ m ih =>
    simp only [finSumInt]
    rw [ih (fun i => f i.succ) (fun i => g i.succ)]
    omega

private theorem finSumInt_neg {k : Nat} (f : Fin k → Int) :
    finSumInt (fun i => -f i) = -finSumInt f := by
  induction k with
  | zero => rfl
  | succ m ih =>
    simp only [finSumInt]
    rw [ih (fun i => f i.succ)]
    omega

private theorem finSumInt_mul_left {k : Nat} (c : Int) (f : Fin k → Int) :
    finSumInt (fun i => c * f i) = c * finSumInt f := by
  induction k with
  | zero => simp [finSumInt]
  | succ m ih =>
    simp only [finSumInt]
    rw [ih (fun i => f i.succ), Int.mul_add]

private theorem finSumInt_mul_right {k : Nat} (f : Fin k → Int) (c : Int) :
    finSumInt (fun i => f i * c) = finSumInt f * c := by
  induction k with
  | zero => simp [finSumInt]
  | succ m ih =>
    simp only [finSumInt]
    rw [ih (fun i => f i.succ), Int.add_mul]

private theorem finSumInt_swap {m n : Nat} (f : Fin m → Fin n → Int) :
    finSumInt (fun i => finSumInt (fun j => f i j)) =
    finSumInt (fun j => finSumInt (fun i => f i j)) := by
  induction m with
  | zero =>
    change 0 = finSumInt (fun _ => 0)
    exact finSumInt_zero.symm
  | succ k ih =>
    simp only [finSumInt]
    rw [ih (fun i j => f i.succ j), ← finSumInt_add]

private theorem finSumInt_ite_eq {k : Nat} (idx : Fin k) (f : Fin k → Int) :
    finSumInt (fun i => (if i = idx then (1 : Int) else 0) * f i) = f idx := by
  induction k with
  | zero => exact Fin.elim0 idx
  | succ m ih =>
    simp only [finSumInt]
    by_cases h0 : (0 : Fin (m + 1)) = idx
    · subst h0
      have hrest : finSumInt (fun i : Fin m =>
          (if i.succ = (0 : Fin (m + 1)) then (1 : Int) else 0) * f i.succ) = 0 := by
        have hcongr : (fun i : Fin m =>
            (if i.succ = (0 : Fin (m + 1)) then (1 : Int) else 0) * f i.succ) = fun _ => 0 := by
          funext i
          have hne : i.succ ≠ (0 : Fin (m + 1)) := fun h => by
            have := congrArg Fin.val h; exact Nat.succ_ne_zero i.val this
          simp [hne]
        rw [hcongr]
        exact finSumInt_zero
      rw [hrest]
      simp
    · have hpos : 0 < idx.val := by
        cases hidx : idx.val with
        | zero => exact absurd (Fin.ext hidx.symm) h0
        | succ _ => exact Nat.succ_pos _
      let idx' : Fin m := ⟨idx.val - 1, by have := idx.isLt; omega⟩
      have hsucc : idx'.succ = idx := Fin.ext (by dsimp [idx', Fin.succ]; omega)
      have hrest : finSumInt (fun i : Fin m =>
          (if i.succ = idx then (1 : Int) else 0) * f i.succ) = f idx := by
        have heq : (fun i : Fin m =>
            (if i.succ = idx then (1 : Int) else 0) * f i.succ) =
            fun i : Fin m => (if i = idx' then (1 : Int) else 0) * f i.succ := by
          funext i
          by_cases h : i = idx'
          · subst h; simp [hsucc]
          · have hne : i.succ ≠ idx := fun hc => h (Fin.ext (by
              have hv := congrArg Fin.val hc; dsimp [idx', Fin.succ] at hv ⊢; omega))
            simp [h, hne]
        rw [heq, ih idx' (fun i => f i.succ), hsucc]
      rw [hrest]
      simp [h0]

-- ============================================================================
-- Section 2: Dense Matrix-Vector Product & 2-Term Integral Cochain Complex
-- ============================================================================

def abIntVec (m : Nat) : AbGrp (Fin m → Int) where
  zero := fun _ => 0
  add v w := fun i => v i + w i
  neg v := fun i => -v i
  add_comm v w := funext fun i => Int.add_comm (v i) (w i)
  add_assoc u v w := funext fun i => Int.add_assoc (u i) (v i) (w i)
  zero_add v := funext fun i => Int.zero_add (v i)
  add_neg v := funext fun i => Int.add_right_neg (v i)

def abUnit : AbGrp PUnit where
  zero := PUnit.unit
  add _ _ := PUnit.unit
  neg _ := PUnit.unit
  add_comm _ _ := rfl
  add_assoc _ _ _ := rfl
  zero_add _ := rfl
  add_neg _ := rfl

def matVec {m n : Nat} (A : Fin m → Fin n → Int) (v : Fin n → Int) : Fin m → Int :=
  fun i => finSumInt (fun j => A i j * v j)

def matVecHom {m n : Nat} (A : Fin m → Fin n → Int) : AbHom (abIntVec n) (abIntVec m) where
  toFun := matVec A
  map_add v w := funext fun i => by
    change finSumInt (fun j => A i j * (v j + w j)) =
      finSumInt (fun j => A i j * v j) + finSumInt (fun j => A i j * w j)
    have : (fun j => A i j * (v j + w j)) = fun j => A i j * v j + A i j * w j :=
      funext fun j => Int.mul_add _ _ _
    rw [this]
    exact finSumInt_add _ _

private theorem matVec_mul {m n p : Nat} (A : Fin m → Fin n → Int) (B : Fin n → Fin p → Int)
    (v : Fin p → Int) : matVec A (matVec B v) = matVec (denseMul A B) v := by
  funext i
  change finSumInt (fun j => A i j * finSumInt (fun k => B j k * v k)) =
    finSumInt (fun k => finSumInt (fun j => A i j * B j k) * v k)
  have hL : (fun j => A i j * finSumInt (fun k => B j k * v k)) =
      fun j => finSumInt (fun k => A i j * B j k * v k) := by
    funext j
    rw [← finSumInt_mul_left]
    congr 1; funext k; exact (Int.mul_assoc _ _ _).symm
  have hR : (fun k => finSumInt (fun j => A i j * B j k) * v k) =
      fun k => finSumInt (fun j => A i j * B j k * v k) := by
    funext k
    rw [← finSumInt_mul_right]
  rw [hL, hR]
  exact finSumInt_swap _

private theorem matVec_id {m : Nat} (v : Fin m → Int) :
    matVec (fun i j : Fin m => if i = j then (1 : Int) else 0) v = v := by
  funext i
  change finSumInt (fun j => (if i = j then (1 : Int) else 0) * v j) = v i
  have heq : (fun j => (if i = j then (1 : Int) else 0) * v j) =
      fun j => (if j = i then (1 : Int) else 0) * v j := by
    funext j; by_cases h : j = i
    · subst h; simp
    · simp [h, Ne.symm h]
  rw [heq]
  exact finSumInt_ite_eq i v

private theorem matVec_smul {m n : Nat} (A : Fin m → Fin n → Int) (p : Nat) (v : Fin n → Int) :
    matVec A (abNSmul (abIntVec n) p v) = abNSmul (abIntVec m) p (matVec A v) :=
  abNSmul_map (matVecHom A) p v

private theorem abNSmul_intVec_apply {m : Nat} (p : Nat) (v : Fin m → Int) (i : Fin m) :
    abNSmul (abIntVec m) p v i = (p : Int) * v i := by
  induction p with
  | zero => simp [abNSmul, abIntVec]
  | succ k ih =>
    change v i + abNSmul (abIntVec m) k v i = ((k + 1 : Nat) : Int) * v i
    rw [ih]
    push_cast
    rw [Int.add_mul, Int.one_mul, Int.add_comm]

private def twoTermC (m n : Nat) : Int → Type
  | (1 : Int) => Fin n → Int
  | (2 : Int) => Fin m → Int
  | _ => PUnit

private def twoTermAb (m n : Nat) : (d : Int) → AbGrp (twoTermC m n d)
  | (1 : Int) => abIntVec n
  | (2 : Int) => abIntVec m
  | Int.ofNat 0 => abUnit
  | Int.ofNat (Nat.succ (Nat.succ (Nat.succ _))) => abUnit
  | Int.negSucc _ => abUnit

private def twoTermD {m n : Nat} (M : Fin m → Fin n → Int) :
    (d : Int) → AbHom (twoTermAb m n d) (twoTermAb m n (d + 1))
  | (1 : Int) => matVecHom M
  | (2 : Int) => { toFun := fun _ => PUnit.unit, map_add := fun _ _ => rfl }
  | Int.ofNat 0 => { toFun := fun _ => fun _ => 0, map_add := fun _ _ => funext fun _ => rfl }
  | Int.ofNat (Nat.succ (Nat.succ (Nat.succ _))) => { toFun := fun _ => PUnit.unit, map_add := fun _ _ => rfl }
  | Int.negSucc 0 => { toFun := fun _ => PUnit.unit, map_add := fun _ _ => rfl }
  | Int.negSucc (Nat.succ _) => { toFun := fun _ => PUnit.unit, map_add := fun _ _ => rfl }

/-- The 2-term integral cochain complex `0 → Z^n --M--> Z^m → 0`
    concentrated in degrees `1` and `2`. -/
def twoTermComplex {m n : Nat} (M : Fin m → Fin n → Int) : CochainComplex where
  C := twoTermC m n
  ab := twoTermAb m n
  d := twoTermD M
  zero_neg d x h := by
    cases d with
    | ofNat k => exact absurd h (by change ¬((k : Int) < 0); omega)
    | negSucc k => cases x; rfl
  d_comp_d_zero d x := by
    cases d with
    | ofNat k =>
      cases k with
      | zero =>
        change matVec M (fun _ => 0) = fun _ => 0
        exact (matVecHom M).map_zero
      | succ k =>
        cases k with
        | zero => rfl
        | succ k =>
          cases k with
          | zero => rfl
          | succ _ => rfl
    | negSucc k =>
      cases k with
      | zero => rfl
      | succ j =>
        cases j with
        | zero => rfl
        | succ _ => rfl

-- ============================================================================
-- Section 3: General `ExtendedSNFCert` -> Live `bockstein_p_torsion_criterion`
-- ============================================================================

/-- **Live `ExtendedSNFCert` → `bockstein_p_torsion_criterion` Bridge:**
    Given ANY verified `ExtendedSNFCert m n r ds M U Uinv V Vinv` with a diagonal
    entry `ds.lookup 0 k = (p : Int)` (`p ≥ 2`, `k < m`, `k < n`), the `k`-th column
    of `Uinv` represents a **nonzero integral `p`-torsion cohomology class**
    `[z] ∈ H^2(0 → Z^n --M--> Z^m → 0)` such that:
    1. `p • [z] = 0` in `H^2` (via `NilplieCert.Homology.bockstein_p_torsion_criterion`),
    2. `w = V * e_k` is NOT `p`-divisible in `C^1 = Z^n`, AND
    3. `[z] ≠ 0` in `H^2` (so `[z]` has genuine nontrivial `p`-torsion!). -/
theorem extendedSNF_bockstein_p_torsion
    {m n r p k : Nat} {ds : BTree Int} {M U Uinv V Vinv : SparseMat}
    (cert : ExtendedSNFCert m n r ds M U Uinv V Vinv)
    (hp : p ≥ 2) (hkm : k < m) (hkn : k < n)
    (hdiag : ds.lookup 0 k = (p : Int)) :
    let Md := toDense (m := m) (n := n) M
    let K := twoTermComplex Md
    let z : CCocycle K 2 := ⟨fun i => toDense (m := m) (n := m) Uinv i ⟨k, hkm⟩, rfl⟩
    let w : K.C (2 - 1) := fun j => toDense (m := n) (n := n) V j ⟨k, hkn⟩
    abNSmul (ccohomAbGrp K 2) p (ccohomClass K z) = (ccohomAbGrp K 2).zero ∧
    (∀ u : K.C (2 - 1), w ≠ abNSmul (K.ab (2 - 1)) p u) ∧
    ccohomClass K z ≠ (ccohomAbGrp K 2).zero := by
  rcases cert.dense_sound with ⟨hUUinv, hUinvU, hVVinv, _, hUMV⟩
  let Md := toDense (m := m) (n := n) M
  let Ud := toDense (m := m) (n := m) U
  let Uinvd := toDense (m := m) (n := m) Uinv
  let Vd := toDense (m := n) (n := n) V
  let Vinvd := toDense (m := n) (n := n) Vinv
  let K := twoTermComplex Md
  let zVec : Fin m → Int := fun i => Uinvd i ⟨k, hkm⟩
  let wVec : Fin n → Int := fun j => Vd j ⟨k, hkn⟩
  -- Key identity: Ud * (Md * wVec) = p • e_k
  have hUMw : ∀ i : Fin m, matVec Ud (matVec Md wVec) i = if i.val = k then (p : Int) else 0 := by
    intro i
    have h1 := congrFun (matVec_mul Ud Md wVec) i
    rw [h1]
    change finSumInt (fun j => denseMul Ud Md i j * Vd j ⟨k, hkn⟩) = _
    have h2 := hUMV i ⟨k, hkn⟩
    change finSumInt (fun j => denseMul Ud Md i j * Vd j ⟨k, hkn⟩) =
      if i.val = k then ds.lookup 0 i.val else 0 at h2
    rw [h2]
    by_cases hik : i.val = k
    · simp only [hik, ↓reduceIte, hdiag]
    · simp [hik]
  -- Key identity: Md * wVec = p • zVec
  have htor : matVec Md wVec = abNSmul (abIntVec m) p zVec := by
    funext i
    have hL : matVec Uinvd (matVec Ud (matVec Md wVec)) i = matVec Md wVec i := by
      have h1 := congrFun (matVec_mul Uinvd Ud (matVec Md wVec)) i
      rw [h1]
      have hId : denseMul Uinvd Ud = fun a b : Fin m => if a = b then (1 : Int) else 0 :=
        funext fun a => funext fun b => hUinvU a b
      rw [hId]
      exact congrFun (matVec_id (matVec Md wVec)) i
    have hR : matVec Uinvd (matVec Ud (matVec Md wVec)) i = (p : Int) * zVec i := by
      change finSumInt (fun t => Uinvd i t * matVec Ud (matVec Md wVec) t) = (p : Int) * Uinvd i ⟨k, hkm⟩
      have hsub : (fun t => Uinvd i t * matVec Ud (matVec Md wVec) t) =
          fun t => (if t = ⟨k, hkm⟩ then (1 : Int) else 0) * ((p : Int) * Uinvd i t) := by
        funext t
        rw [hUMw t]
        by_cases htk : t = ⟨k, hkm⟩
        · subst htk; simp [Int.mul_comm]
        · have hne : t.val ≠ k := fun h => htk (Fin.ext h)
          simp [htk, hne]
      rw [hsub, finSumInt_ite_eq ⟨k, hkm⟩ (fun t => (p : Int) * Uinvd i t)]
    rw [← hL, hR, abNSmul_intVec_apply]
  -- Key identity: (Ud * Md * u)_k = p * (Vinvd * u)_k
  have hUMu_k : ∀ u : Fin n → Int,
      matVec Ud (matVec Md u) ⟨k, hkm⟩ = (p : Int) * matVec Vinvd u ⟨k, hkn⟩ := by
    intro u
    have hVu : matVec Vd (matVec Vinvd u) = u := by
      rw [matVec_mul]
      have hId : denseMul Vd Vinvd = fun a b : Fin n => if a = b then (1 : Int) else 0 :=
        funext fun a => funext fun b => hVVinv a b
      rw [hId]
      exact matVec_id u
    have hstep : matVec Ud (matVec Md u) =
        matVec (denseMul (denseMul Ud Md) Vd) (matVec Vinvd u) := by
      rw [← hVu, matVec_mul Md Vd, matVec_mul Ud (denseMul Md Vd)]
      have hassoc : denseMul Ud (denseMul Md Vd) = denseMul (denseMul Ud Md) Vd := by
        funext a b
        change finSumInt (fun c => Ud a c * finSumInt (fun d => Md c d * Vd d b)) =
          finSumInt (fun d => finSumInt (fun c => Ud a c * Md c d) * Vd d b)
        have hL : (fun c => Ud a c * finSumInt (fun d => Md c d * Vd d b)) =
            fun c => finSumInt (fun d => Ud a c * Md c d * Vd d b) := by
          funext c; rw [← finSumInt_mul_left]; congr 1; funext d; exact (Int.mul_assoc _ _ _).symm
        have hR : (fun d => finSumInt (fun c => Ud a c * Md c d) * Vd d b) =
            fun d => finSumInt (fun c => Ud a c * Md c d * Vd d b) := by
          funext d; rw [← finSumInt_mul_right]
        rw [hL, hR]
        exact finSumInt_swap _
      rw [hassoc, hVu]
    rw [hstep]
    change finSumInt (fun j => denseMul (denseMul Ud Md) Vd ⟨k, hkm⟩ j * matVec Vinvd u j) = _
    have hsub : (fun j => denseMul (denseMul Ud Md) Vd ⟨k, hkm⟩ j * matVec Vinvd u j) =
        fun j => (if j = ⟨k, hkn⟩ then (1 : Int) else 0) * ((p : Int) * matVec Vinvd u j) := by
      funext j
      rw [hUMV ⟨k, hkm⟩ j]
      by_cases hjk : j = ⟨k, hkn⟩
      · subst hjk; simp [hdiag]
      · have hne : k ≠ j.val := fun h => hjk (Fin.ext h.symm)
        simp [hjk, hne]
    rw [hsub, finSumInt_ite_eq ⟨k, hkn⟩ (fun j => (p : Int) * matVec Vinvd u j)]
  -- Non-divisibility hypothesis for bockstein_p_torsion_criterion
  have hnondiv : ∀ u : K.C (2 - 1),
      (K.dIn 2).toFun wVec ≠ (K.dIn 2).toFun (abNSmul (K.ab (2 - 1)) p u) := by
    intro u heq
    have hval := congrFun (congrArg (matVec Ud) heq) ⟨k, hkm⟩
    change matVec Ud (matVec Md wVec) ⟨k, hkm⟩ =
      matVec Ud (matVec Md (abNSmul (abIntVec n) p u)) ⟨k, hkm⟩ at hval
    rw [hUMw ⟨k, hkm⟩, ite_eq_left rfl, matVec_smul Md p u, matVec_smul Ud p (matVec Md u),
        abNSmul_intVec_apply, hUMu_k u] at hval
    have h1 : (p : Int) * 1 = (p : Int) * ((p : Int) * matVec Vinvd u ⟨k, hkn⟩) := by
      simpa [Int.mul_one] using hval
    have hpos : (p : Int) ≠ 0 := by omega
    have h2 : (1 : Int) = (p : Int) * matVec Vinvd u ⟨k, hkn⟩ := Int.eq_of_mul_eq_mul_left hpos h1
    have hdvd : (p : Int) ∣ 1 := ⟨matVec Vinvd u ⟨k, hkn⟩, h2⟩
    have hle : (p : Int) ≤ 1 := Int.le_of_dvd (by decide) hdvd
    omega
  -- Fire NilplieCert.Homology.bockstein_p_torsion_criterion!
  let z : CCocycle K 2 := ⟨zVec, rfl⟩
  have hBock := bockstein_p_torsion_criterion K 2 p z wVec htor hnondiv
  -- Also prove [z] ≠ 0 in H^2(K)!
  have hnz : ccohomClass K z ≠ (ccohomAbGrp K 2).zero := by
    intro hzero
    rcases Quotient.exact hzero with ⟨u, hu⟩
    have hmu : matVec Md u = zVec := by
      funext i
      have hi := congrFun hu i
      change matVec Md u i = zVec i + -(0 : Int) at hi
      omega
    have hval := congrFun (congrArg (matVec Ud) hmu) ⟨k, hkm⟩
    have hUz : matVec Ud zVec ⟨k, hkm⟩ = 1 := by
      have h1 := hUUinv ⟨k, hkm⟩ ⟨k, hkm⟩
      simp only [ite_true] at h1
      exact h1
    rw [hUMu_k u, hUz] at hval
    have hdvd : (p : Int) ∣ 1 := ⟨matVec Vinvd u ⟨k, hkn⟩, hval.symm⟩
    have hle : (p : Int) ≤ 1 := Int.le_of_dvd (by decide) hdvd
    omega
  exact ⟨hBock.1, hBock.2, hnz⟩

-- ============================================================================
-- Section 4: Live `p = 3` Witnesses (`K3Char3Cert` and `K4Char3Cert`)
-- ============================================================================

/-- **Live `K3` (`p = 3`) Torsion Witness**:
    Applies `bockstein_p_torsion_criterion` directly to the verified `30 × 36`
    `K3Char3Cert.d2_neg2_extended_snf` matrix at diagonal entry `k = 27` (`D[27] = 3`). -/
theorem k3_char3_live_torsion :
    let K := twoTermComplex (toDense (m := 30) (n := 36) K3Char3Cert.d2_neg2_M)
    let z : CCocycle K 2 := ⟨fun i => toDense (m := 30) (n := 30) K3Char3Cert.d2_neg2_Uinv i ⟨27, by omega⟩, rfl⟩
    let w : K.C (2 - 1) := fun j => toDense (m := 36) (n := 36) K3Char3Cert.d2_neg2_V j ⟨27, by omega⟩
    abNSmul (ccohomAbGrp K 2) 3 (ccohomClass K z) = (ccohomAbGrp K 2).zero ∧
    (∀ u : K.C (2 - 1), w ≠ abNSmul (K.ab (2 - 1)) 3 u) ∧
    ccohomClass K z ≠ (ccohomAbGrp K 2).zero :=
  extendedSNF_bockstein_p_torsion
    K3Char3Cert.d2_neg2_extended_snf (p := 3) (k := 27)
    (by omega) (by omega) (by omega) (by decide)

/-- **Live `K4` (`p = 3`) Torsion Witness**:
    Applies `bockstein_p_torsion_criterion` directly to the verified `226 × 186`
    `K4Char3Cert.d2_neg2_extended_snf` matrix at diagonal entry `k = 175` (`D[175] = 3`). -/
theorem k4_char3_live_torsion :
    let K := twoTermComplex (toDense (m := 226) (n := 186) K4Char3Cert.d2_neg2_M)
    let z : CCocycle K 2 := ⟨fun i => toDense (m := 226) (n := 226) K4Char3Cert.d2_neg2_Uinv i ⟨175, by omega⟩, rfl⟩
    let w : K.C (2 - 1) := fun j => toDense (m := 186) (n := 186) K4Char3Cert.d2_neg2_V j ⟨175, by omega⟩
    abNSmul (ccohomAbGrp K 2) 3 (ccohomClass K z) = (ccohomAbGrp K 2).zero ∧
    (∀ u : K.C (2 - 1), w ≠ abNSmul (K.ab (2 - 1)) 3 u) ∧
    ccohomClass K z ≠ (ccohomAbGrp K 2).zero :=
  extendedSNF_bockstein_p_torsion
    K4Char3Cert.d2_neg2_extended_snf (p := 3) (k := 175)
    (by omega) (by omega) (by omega) (by decide)

-- ============================================================================
-- Section 5: Live Gerstenhaber Obstruction -> `[Sq(c)] ≠ 0 ∈ H^3` in `CCohom`
-- ============================================================================

def abInt : AbGrp Int where
  zero := 0
  add a b := a + b
  neg a := -a
  add_comm := Int.add_comm
  add_assoc := Int.add_assoc
  zero_add := Int.zero_add
  add_neg := Int.add_right_neg

/-- **Live `GerstenhaberObstructionCert` (over `ℤ`) → `cohomClass_ne_zero_of_pairing` Bridge:**
    Given ANY verified integral `GerstenhaberObstructionCert 0 d nrows3 ncols2 d2 cCol sqCol lamRow`,
    the exact primary Gerstenhaber square `Sq(c)` represents a **nonzero cohomology class**
    `[Sq(c)] ≠ 0 ∈ H^2(0 → Z^{ncols2} --d2--> Z^{nrows3} → 0)` (which models
    `[Sq(c)] ≠ 0 ∈ H^3_CE(g, g)` inside `NilplieCert.Homology.CCohom`)! -/
theorem gerstenhaber_cohom_ne_zero
    {d nrows3 ncols2 : Nat} {d2 cCol sqCol lamRow : SparseMat}
    (cert : GerstenhaberObstructionCert 0 d nrows3 ncols2 d2 cCol sqCol lamRow) :
    let K := twoTermComplex (toDense (m := nrows3) (n := ncols2) d2)
    let sq : CCocycle K 2 := ⟨fun i => toDense (m := nrows3) (n := 1) sqCol i ⟨0, by omega⟩, rfl⟩
    ccohomClass K sq ≠ (ccohomAbGrp K 2).zero := by
  let d2d := toDense (m := nrows3) (n := ncols2) d2
  let sqd := toDense (m := nrows3) (n := 1) sqCol
  let lamd := toDense (m := 1) (n := nrows3) lamRow
  let K := twoTermComplex d2d
  let lamRowVec : Fin nrows3 → Int := fun i => lamd ⟨0, by omega⟩ i
  let lam : AbHom (K.ab 2) abInt :=
    { toFun := fun v => finSumInt (fun i => lamRowVec i * v i)
      map_add := fun x y => by
        change finSumInt (fun i => lamRowVec i * (x i + y i)) =
          finSumInt (fun i => lamRowVec i * x i) + finSumInt (fun i => lamRowVec i * y i)
        have h : (fun i => lamRowVec i * (x i + y i)) =
            fun i => lamRowVec i * x i + lamRowVec i * y i :=
          funext fun i => Int.mul_add _ _ _
        rw [h]
        exact finSumInt_add _ _ }
  have hvanish : ∀ w : K.C (2 - 1), lam.toFun ((K.dIn 2).toFun w) = abInt.zero := by
    intro w
    let wVec : Fin ncols2 → Int := w
    change matVec lamd (matVec d2d wVec) ⟨0, by omega⟩ = 0
    rw [matVec_mul]
    have hzero : denseMul lamd d2d = fun _ _ => 0 := by
      funext a b
      have h1 := toDense_sparseMul lamRow d2 cert.validLam cert.validD2 a b
      rw [← h1]
      exact isZeroMat_toDense (sparseMul lamRow d2) cert.lam_annihilates_im a b
    rw [hzero]
    change finSumInt (fun j => (0 : Int) * wVec j) = 0
    have hz : (fun j => (0 : Int) * wVec j) = fun _ => 0 := funext fun j => Int.zero_mul _
    rw [hz]
    exact finSumInt_zero
  have hnonzero : lam.toFun (fun i => sqd i ⟨0, by omega⟩) ≠ abInt.zero := by
    have h1 := toDense_sparseMul lamRow sqCol cert.validLam cert.validSq ⟨0, by omega⟩ ⟨0, by omega⟩
    have hne : matGet (sparseMul lamRow sqCol) 0 0 ≠ 0 := cert.pairing_nonzero
    change denseMul lamd sqd ⟨0, by omega⟩ ⟨0, by omega⟩ ≠ 0
    rw [← h1]
    exact hne
  exact cohomClass_ne_zero_of_pairing K 2 ⟨fun i => sqd i ⟨0, by omega⟩, rfl⟩ abInt lam hvanish hnonzero

/-- **Live `q6` (over `ℤ`) Nonzero Gerstenhaber Obstruction Class `[Sq(c)] ≠ 0` in `CCohom`!** -/
theorem q6_obs_Z_live_cohom_ne_zero :
    let K := twoTermComplex (toDense (m := 120) (n := 90) RefuteQ6ObsZ.obs_d2)
    let sq : CCocycle K 2 := ⟨fun i => toDense (m := 120) (n := 1) RefuteQ6ObsZ.obs_sq i ⟨0, by omega⟩, rfl⟩
    ccohomClass K sq ≠ (ccohomAbGrp K 2).zero :=
  gerstenhaber_cohom_ne_zero RefuteQ6ObsZ.refutation_obstructed_deformation

private theorem q6_obs_F2_lam_d2_even :
    ∀ k : Fin 90,
      (toDense (m := 120) (n := 90) RefuteQ6ObsF2.obs_d2 ⟨0, by omega⟩ k +
       toDense (m := 120) (n := 90) RefuteQ6ObsF2.obs_d2 ⟨1, by omega⟩ k +
       toDense (m := 120) (n := 90) RefuteQ6ObsF2.obs_d2 ⟨8, by omega⟩ k +
       toDense (m := 120) (n := 90) RefuteQ6ObsF2.obs_d2 ⟨15, by omega⟩ k +
       toDense (m := 120) (n := 90) RefuteQ6ObsF2.obs_d2 ⟨27, by omega⟩ k +
       toDense (m := 120) (n := 90) RefuteQ6ObsF2.obs_d2 ⟨63, by omega⟩ k) % 2 = 0 := by
  decide

/-- **Live `q6` (mod `2`) Nonzero Gerstenhaber Obstruction Class `[Sq(c)] ≠ 0` via `cohomClass_ne_zero_of_modP_pairing`!** -/
theorem q6_obs_F2_live_cohom_ne_zero :
    let K := twoTermComplex (toDense (m := 120) (n := 90) RefuteQ6ObsF2.obs_d2)
    let sq : CCocycle K 2 := ⟨fun i => toDense (m := 120) (n := 1) RefuteQ6ObsF2.obs_sq i ⟨0, by omega⟩, rfl⟩
    ccohomClass K sq ≠ (ccohomAbGrp K 2).zero := by
  let d2d := toDense (m := 120) (n := 90) RefuteQ6ObsF2.obs_d2
  let sqd := toDense (m := 120) (n := 1) RefuteQ6ObsF2.obs_sq
  let K := twoTermComplex d2d
  -- Support of `RefuteQ6ObsF2.obs_lam` is exactly `{0, 1, 8, 15, 27, 63}` (all entries `1`).
  let lam : AbHom (K.ab 2) abInt :=
    { toFun := fun v =>
        v ⟨0, by omega⟩ + v ⟨1, by omega⟩ + v ⟨8, by omega⟩ +
        v ⟨15, by omega⟩ + v ⟨27, by omega⟩ + v ⟨63, by omega⟩
      map_add := fun x y => by
        change (x ⟨0, by omega⟩ + y ⟨0, by omega⟩) + (x ⟨1, by omega⟩ + y ⟨1, by omega⟩) +
               (x ⟨8, by omega⟩ + y ⟨8, by omega⟩) + (x ⟨15, by omega⟩ + y ⟨15, by omega⟩) +
               (x ⟨27, by omega⟩ + y ⟨27, by omega⟩) + (x ⟨63, by omega⟩ + y ⟨63, by omega⟩) =
               (x ⟨0, by omega⟩ + x ⟨1, by omega⟩ + x ⟨8, by omega⟩ +
                x ⟨15, by omega⟩ + x ⟨27, by omega⟩ + x ⟨63, by omega⟩) +
               (y ⟨0, by omega⟩ + y ⟨1, by omega⟩ + y ⟨8, by omega⟩ +
                y ⟨15, by omega⟩ + y ⟨27, by omega⟩ + y ⟨63, by omega⟩)
        omega }
  let inSub : Int → Prop := fun x => (2 : Int) ∣ x
  have hsum_dvd : ∀ {k : Nat} (f : Fin k → Int),
      (∀ i, (2 : Int) ∣ f i) → (2 : Int) ∣ finSumInt f := by
    intro k f hf
    induction k with
    | zero => exact ⟨0, rfl⟩
    | succ m ih =>
      simp only [finSumInt]
      exact Int.dvd_add (hf 0) (ih (fun i => f i.succ) (fun i => hf i.succ))
  have hvanish : ∀ w : K.C (2 - 1), inSub (lam.toFun ((K.dIn 2).toFun w)) := by
    intro w
    let wVec : Fin 90 → Int := w
    have hlin : lam.toFun ((K.dIn 2).toFun w) =
        finSumInt (fun j : Fin 90 =>
          (d2d ⟨0, by omega⟩ j + d2d ⟨1, by omega⟩ j + d2d ⟨8, by omega⟩ j +
           d2d ⟨15, by omega⟩ j + d2d ⟨27, by omega⟩ j + d2d ⟨63, by omega⟩ j) * wVec j) := by
      change finSumInt (fun j => d2d ⟨0, by omega⟩ j * wVec j) +
             finSumInt (fun j => d2d ⟨1, by omega⟩ j * wVec j) +
             finSumInt (fun j => d2d ⟨8, by omega⟩ j * wVec j) +
             finSumInt (fun j => d2d ⟨15, by omega⟩ j * wVec j) +
             finSumInt (fun j => d2d ⟨27, by omega⟩ j * wVec j) +
             finSumInt (fun j => d2d ⟨63, by omega⟩ j * wVec j) = _
      repeat rw [← finSumInt_add]
      congr 1; funext j
      repeat rw [Int.add_mul]
    rw [hlin]
    apply hsum_dvd
    intro j
    exact Int.dvd_mul_of_dvd_left (Int.dvd_of_emod_eq_zero (q6_obs_F2_lam_d2_even j))
  have hnonzero : ¬ inSub (lam.toFun (fun i => sqd i ⟨0, by omega⟩)) := by
    change ¬ (2 : Int) ∣
      (sqd ⟨0, by omega⟩ ⟨0, by omega⟩ + sqd ⟨1, by omega⟩ ⟨0, by omega⟩ +
       sqd ⟨8, by omega⟩ ⟨0, by omega⟩ + sqd ⟨15, by omega⟩ ⟨0, by omega⟩ +
       sqd ⟨27, by omega⟩ ⟨0, by omega⟩ + sqd ⟨63, by omega⟩ ⟨0, by omega⟩)
    have hval :
        sqd ⟨0, by omega⟩ ⟨0, by omega⟩ + sqd ⟨1, by omega⟩ ⟨0, by omega⟩ +
        sqd ⟨8, by omega⟩ ⟨0, by omega⟩ + sqd ⟨15, by omega⟩ ⟨0, by omega⟩ +
        sqd ⟨27, by omega⟩ ⟨0, by omega⟩ + sqd ⟨63, by omega⟩ ⟨0, by omega⟩ = 1 := by decide
    rw [hval]
    omega
  exact cohomClass_ne_zero_of_modP_pairing K 2
    ⟨fun i => sqd i ⟨0, by omega⟩, rfl⟩ abInt lam inSub hvanish hnonzero

-- ============================================================================
-- Section 6: Live `f_{2,3}` (mod `5`) Nonzero Cohomology Class in `CCohom`
-- ============================================================================

private theorem f23_char5_row0_d2_mod5 :
    ∀ k : Fin 50,
      (toDense (m := 37) (n := 50) RefuteF23Char5H2.d2_f23_M ⟨11, by omega⟩ k +
       toDense (m := 37) (n := 50) RefuteF23Char5H2.d2_f23_M ⟨20, by omega⟩ k +
       toDense (m := 37) (n := 50) RefuteF23Char5H2.d2_f23_M ⟨24, by omega⟩ k) % 5 = 0 := by
  decide

/-- **Live `f_{2,3}` (mod `5`) Nonzero Cohomology Class in `CCohom`**
    Using row `0` (`[(11, 1), (20, 1), (24, 1)]`) of the verified left-nullspace
    `RefuteF23Char5H2.d2_f23_K` and `cohomClass_ne_zero_of_modP_pairing` (zero `Classical.choice`). -/
theorem f23_char5_live_cohom_ne_zero :
    let K := twoTermComplex (toDense (m := 37) (n := 50) RefuteF23Char5H2.d2_f23_M)
    let z : CCocycle K 2 := ⟨fun i => if i.val = 11 then 1 else 0, rfl⟩
    ccohomClass K z ≠ (ccohomAbGrp K 2).zero := by
  let d2d := toDense (m := 37) (n := 50) RefuteF23Char5H2.d2_f23_M
  let K := twoTermComplex d2d
  let lam : AbHom (K.ab 2) abInt :=
    { toFun := fun v => v ⟨11, by omega⟩ + v ⟨20, by omega⟩ + v ⟨24, by omega⟩
      map_add := fun x y => by
        change (x ⟨11, by omega⟩ + y ⟨11, by omega⟩) +
               (x ⟨20, by omega⟩ + y ⟨20, by omega⟩) +
               (x ⟨24, by omega⟩ + y ⟨24, by omega⟩) =
               (x ⟨11, by omega⟩ + x ⟨20, by omega⟩ + x ⟨24, by omega⟩) +
               (y ⟨11, by omega⟩ + y ⟨20, by omega⟩ + y ⟨24, by omega⟩)
        omega }
  let inSub : Int → Prop := fun x => (5 : Int) ∣ x
  have hsum_dvd : ∀ {k : Nat} (f : Fin k → Int),
      (∀ i, (5 : Int) ∣ f i) → (5 : Int) ∣ finSumInt f := by
    intro k f hf
    induction k with
    | zero => exact ⟨0, rfl⟩
    | succ m ih =>
      simp only [finSumInt]
      exact Int.dvd_add (hf 0) (ih (fun i => f i.succ) (fun i => hf i.succ))
  have hvanish : ∀ w : K.C (2 - 1), inSub (lam.toFun ((K.dIn 2).toFun w)) := by
    intro w
    let wVec : Fin 50 → Int := w
    have hlin : lam.toFun ((K.dIn 2).toFun w) =
        finSumInt (fun j : Fin 50 =>
          (d2d ⟨11, by omega⟩ j + d2d ⟨20, by omega⟩ j + d2d ⟨24, by omega⟩ j) * wVec j) := by
      change finSumInt (fun j => d2d ⟨11, by omega⟩ j * wVec j) +
             finSumInt (fun j => d2d ⟨20, by omega⟩ j * wVec j) +
             finSumInt (fun j => d2d ⟨24, by omega⟩ j * wVec j) = _
      repeat rw [← finSumInt_add]
      congr 1; funext j
      repeat rw [Int.add_mul]
    rw [hlin]
    apply hsum_dvd
    intro j
    exact Int.dvd_mul_of_dvd_left (Int.dvd_of_emod_eq_zero (f23_char5_row0_d2_mod5 j))
  have hnonzero : ¬ inSub (lam.toFun (fun i => if i.val = 11 then 1 else 0)) := by
    change ¬ (5 : Int) ∣ ((1 : Int) + 0 + 0)
    omega
  exact cohomClass_ne_zero_of_modP_pairing K 2
    ⟨fun i => if i.val = 11 then 1 else 0, rfl⟩ abInt lam inSub hvanish hnonzero

-- ============================================================================
-- Section 7: Integral-to-mod-`p` Bockstein Connecting Map & Exactness
-- ============================================================================

/-- **Bockstein Cocycle Lemma**:
    For the short exact sequence `0 → C^* --·p--> C^* → C^* / p → 0` on any
    `CochainComplex` that is `p`-torsion-free in degree `n + 1`, whenever a
    mod-`p` cocycle `w ∈ C^{n-1}` satisfies `d(w) = p • z`, the lift `z ∈ C^n`
    is automatically an integral cocycle (`CIsCocycle K n z`), defining
    `β([w mod p]) := [z] ∈ H^n(K; ℤ)`. -/
theorem bockstein_lift_is_cocycle (K : CochainComplex) (n : Int) (p : Nat)
    (htf : ∀ x : K.C (n + 1), abNSmul (K.ab (n + 1)) p x = (K.ab (n + 1)).zero → x = (K.ab (n + 1)).zero)
    (w : K.C (n - 1)) (z : K.C n)
    (hd : (K.dIn n).toFun w = abNSmul (K.ab n) p z) :
    CIsCocycle K n z := by
  apply htf
  rw [← abNSmul_map (K.d n) p z, ← hd]
  exact K.d_dIn_zero n w

/-- **Bockstein Exactness at `H^{n-1}(K; 𝔽_p)`**:
    For `d(w) = p • z` on a `p`-torsion-free complex in degree `n`, the Bockstein
    image `β([w mod p]) = [z]` vanishes in `H^n(K; ℤ)` **if and only if** `w`
    decomposes as `w = p • u + w'` with `w'` an integral cocycle (`d(w') = 0`)
    — i.e., `[w mod p]` lies in the image of `H^{n-1}(K; ℤ) → H^{n-1}(K; 𝔽_p)`! -/
theorem bockstein_exact_at_modP (K : CochainComplex) (n : Int) (p : Nat)
    (htf : ∀ x : K.C n, abNSmul (K.ab n) p x = (K.ab n).zero → x = (K.ab n).zero)
    (w : K.C (n - 1)) (z : CCocycle K n)
    (hd : (K.dIn n).toFun w = abNSmul (K.ab n) p z.val) :
    ccohomClass K z = (ccohomAbGrp K n).zero ↔
      ∃ (u w' : K.C (n - 1)),
        w = (K.ab (n - 1)).add (abNSmul (K.ab (n - 1)) p u) w' ∧
        (K.dIn n).toFun w' = (K.ab n).zero := by
  constructor
  · intro hzero
    rcases Quotient.exact hzero with ⟨u, hu⟩
    have hdu : (K.dIn n).toFun u = z.val := by
      have hneg0 : (K.ab n).neg (K.ab n).zero = (K.ab n).zero := by
        have h := (K.ab n).add_neg (K.ab n).zero
        rwa [(K.ab n).zero_add] at h
      have hadd0 : (K.ab n).add z.val (K.ab n).zero = z.val := by
        rw [(K.ab n).add_comm]; exact (K.ab n).zero_add z.val
      change (K.dIn n).toFun u = (K.ab n).add z.val ((K.ab n).neg (K.ab n).zero) at hu
      rwa [hneg0, hadd0] at hu
    refine ⟨u, (K.ab (n - 1)).add w ((K.ab (n - 1)).neg (abNSmul (K.ab (n - 1)) p u)), ?_, ?_⟩
    · rw [(K.ab (n - 1)).add_comm (abNSmul _ _ _), (K.ab (n - 1)).add_assoc,
          (K.ab (n - 1)).add_comm ((K.ab (n - 1)).neg _), (K.ab (n - 1)).add_neg,
          (K.ab (n - 1)).add_comm, (K.ab (n - 1)).zero_add]
    · have hneg_map : ∀ (a : K.C (n - 1)),
          (K.dIn n).toFun ((K.ab (n - 1)).neg a) = (K.ab n).neg ((K.dIn n).toFun a) := fun a => by
        have h1 : (K.ab n).add ((K.dIn n).toFun a) ((K.dIn n).toFun ((K.ab (n - 1)).neg a)) = (K.ab n).zero := by
          rw [← (K.dIn n).map_add, (K.ab (n - 1)).add_neg, (K.dIn n).map_zero]
        calc (K.dIn n).toFun ((K.ab (n - 1)).neg a)
            = (K.ab n).add (K.ab n).zero ((K.dIn n).toFun ((K.ab (n - 1)).neg a)) := ((K.ab n).zero_add _).symm
          _ = (K.ab n).add ((K.ab n).add ((K.ab n).neg ((K.dIn n).toFun a)) ((K.dIn n).toFun a))
                ((K.dIn n).toFun ((K.ab (n - 1)).neg a)) := by
                rw [(K.ab n).add_comm ((K.ab n).neg _), (K.ab n).add_neg]
          _ = (K.ab n).add ((K.ab n).neg ((K.dIn n).toFun a))
                ((K.ab n).add ((K.dIn n).toFun a) ((K.dIn n).toFun ((K.ab (n - 1)).neg a))) :=
                (K.ab n).add_assoc _ _ _
          _ = (K.ab n).neg ((K.dIn n).toFun a) := by
                rw [h1, (K.ab n).add_comm, (K.ab n).zero_add]
      rw [(K.dIn n).map_add, hneg_map, hd, abNSmul_map, hdu, (K.ab n).add_neg]
  · rintro ⟨u, w', hw, hdw'⟩
    have hdiff : (K.dIn n).toFun u = z.val := by
      have h1 : abNSmul (K.ab n) p ((K.dIn n).toFun u) = abNSmul (K.ab n) p z.val := by
        rw [← hd, hw, (K.dIn n).map_add, hdw', (K.ab n).add_comm, (K.ab n).zero_add, abNSmul_map]
      have hadd0 : ∀ x : K.C n, (K.ab n).add x (K.ab n).zero = x := fun x => by
        rw [(K.ab n).add_comm]; exact (K.ab n).zero_add x
      have hneg_add : ∀ x y : K.C n,
          (K.ab n).neg ((K.ab n).add x y) = (K.ab n).add ((K.ab n).neg x) ((K.ab n).neg y) := fun x y => by
        have hinv : (K.ab n).add ((K.ab n).add x y) ((K.ab n).add ((K.ab n).neg x) ((K.ab n).neg y)) = (K.ab n).zero := by
          rw [(K.ab n).add_assoc, ← (K.ab n).add_assoc y, (K.ab n).add_comm y ((K.ab n).neg x),
              (K.ab n).add_assoc ((K.ab n).neg x), (K.ab n).add_neg, hadd0, (K.ab n).add_neg]
        calc (K.ab n).neg ((K.ab n).add x y)
            = (K.ab n).add ((K.ab n).neg ((K.ab n).add x y)) (K.ab n).zero := (hadd0 _).symm
          _ = (K.ab n).add ((K.ab n).neg ((K.ab n).add x y))
                ((K.ab n).add ((K.ab n).add x y) ((K.ab n).add ((K.ab n).neg x) ((K.ab n).neg y))) := by rw [hinv]
          _ = (K.ab n).add ((K.ab n).add ((K.ab n).neg ((K.ab n).add x y)) ((K.ab n).add x y))
                ((K.ab n).add ((K.ab n).neg x) ((K.ab n).neg y)) := ((K.ab n).add_assoc _ _ _).symm
          _ = (K.ab n).add ((K.ab n).neg x) ((K.ab n).neg y) := by
                rw [(K.ab n).add_comm ((K.ab n).neg _), (K.ab n).add_neg, (K.ab n).zero_add]
      have hneg_smul : ∀ (m : Nat) (a : K.C n),
          abNSmul (K.ab n) m ((K.ab n).neg a) = (K.ab n).neg (abNSmul (K.ab n) m a) := fun m a => by
        induction m with
        | zero =>
          have h := (K.ab n).add_neg (K.ab n).zero
          rw [(K.ab n).zero_add] at h
          exact h.symm
        | succ k ih =>
          change (K.ab n).add ((K.ab n).neg a) (abNSmul (K.ab n) k ((K.ab n).neg a)) =
                 (K.ab n).neg ((K.ab n).add a (abNSmul (K.ab n) k a))
          rw [ih, hneg_add]
      have hadd_smul : ∀ (m : Nat) (a b : K.C n),
          abNSmul (K.ab n) m ((K.ab n).add a b) =
          (K.ab n).add (abNSmul (K.ab n) m a) (abNSmul (K.ab n) m b) := fun m a b => by
        induction m with
        | zero => exact ((K.ab n).zero_add _).symm
        | succ k ih =>
          change (K.ab n).add ((K.ab n).add a b) (abNSmul (K.ab n) k ((K.ab n).add a b)) =
                 (K.ab n).add ((K.ab n).add a (abNSmul (K.ab n) k a)) ((K.ab n).add b (abNSmul (K.ab n) k b))
          rw [ih, (K.ab n).add_assoc, ← (K.ab n).add_assoc b, (K.ab n).add_comm b (abNSmul (K.ab n) k a),
              (K.ab n).add_assoc (abNSmul (K.ab n) k a), ← (K.ab n).add_assoc]
      have h0 : abNSmul (K.ab n) p ((K.ab n).add ((K.dIn n).toFun u) ((K.ab n).neg z.val)) = (K.ab n).zero := by
        rw [hadd_smul, hneg_smul, h1, (K.ab n).add_neg]
      have hsub0 := htf _ h0
      calc (K.dIn n).toFun u
          = (K.ab n).add ((K.dIn n).toFun u) (K.ab n).zero := by rw [(K.ab n).add_comm]; exact ((K.ab n).zero_add _).symm
        _ = (K.ab n).add ((K.dIn n).toFun u) ((K.ab n).add ((K.ab n).neg z.val) z.val) := by
              rw [(K.ab n).add_comm ((K.ab n).neg z.val), (K.ab n).add_neg]
        _ = (K.ab n).add ((K.ab n).add ((K.dIn n).toFun u) ((K.ab n).neg z.val)) z.val :=
              ((K.ab n).add_assoc _ _ _).symm
        _ = z.val := by rw [hsub0, (K.ab n).zero_add]
    apply Quotient.sound
    refine ⟨u, ?_⟩
    have hneg0 : (K.ab n).neg (K.ab n).zero = (K.ab n).zero := by
      have h := (K.ab n).add_neg (K.ab n).zero
      rwa [(K.ab n).zero_add] at h
    change (K.dIn n).toFun u = (K.ab n).add z.val ((K.ab n).neg (K.ab n).zero)
    rw [hneg0, (K.ab n).add_comm, (K.ab n).zero_add, hdiff]

/-- **Live Bockstein Non-Lifting Theorem for `K3` (`p = 3`)**:
    The mod-`3` cocycle `w mod 3` (`w = V * e_{27}`) does NOT lift to any integral cocycle
    `w' ∈ ker(d_2)` modulo `3` — the exact Bockstein obstruction behind `K3`'s mod-`3` nullity jump! -/
theorem k3_char3_bockstein_no_lift :
    let K := twoTermComplex (toDense (m := 30) (n := 36) K3Char3Cert.d2_neg2_M)
    let w : K.C (2 - 1) := fun j => toDense (m := 36) (n := 36) K3Char3Cert.d2_neg2_V j ⟨27, by omega⟩
    ¬ ∃ (u w' : K.C (2 - 1)),
        w = (K.ab (2 - 1)).add (abNSmul (K.ab (2 - 1)) 3 u) w' ∧
        (K.dIn 2).toFun w' = (K.ab 2).zero := by
  let K := twoTermComplex (toDense (m := 30) (n := 36) K3Char3Cert.d2_neg2_M)
  let z : CCocycle K 2 := ⟨fun i => toDense (m := 30) (n := 30) K3Char3Cert.d2_neg2_Uinv i ⟨27, by omega⟩, rfl⟩
  let w : K.C (2 - 1) := fun j => toDense (m := 36) (n := 36) K3Char3Cert.d2_neg2_V j ⟨27, by omega⟩
  have htf : ∀ x : K.C 2, abNSmul (K.ab 2) 3 x = (K.ab 2).zero → x = (K.ab 2).zero := by
    intro x hx; funext i
    let xVec : Fin 30 → Int := x
    have hi : abNSmul (abIntVec 30) 3 xVec i = 0 := congrFun hx i
    rw [abNSmul_intVec_apply] at hi
    change xVec i = 0
    omega
  have hd : (K.dIn 2).toFun w = abNSmul (K.ab 2) 3 z.val := by
    rcases K3Char3Cert.d2_neg2_extended_snf.dense_sound with ⟨_, hUinvU, _, _, hUMV⟩
    let Md := toDense (m := 30) (n := 36) K3Char3Cert.d2_neg2_M
    let Ud := toDense (m := 30) (n := 30) K3Char3Cert.d2_neg2_U
    let Uinvd := toDense (m := 30) (n := 30) K3Char3Cert.d2_neg2_Uinv
    let Vd := toDense (m := 36) (n := 36) K3Char3Cert.d2_neg2_V
    let wVec : Fin 36 → Int := w
    have hUMw : ∀ i : Fin 30, matVec Ud (matVec Md wVec) i = if i.val = 27 then (3 : Int) else 0 := by
      intro i
      rw [congrFun (matVec_mul Ud Md wVec) i]
      have h2 := hUMV i ⟨27, by omega⟩
      have h2' : matVec (denseMul Ud Md) wVec i =
          if i.val = 27 then K3Char3Cert.d2_neg2_diag.lookup 0 i.val else 0 := h2
      rw [h2']
      by_cases hik : i.val = 27
      · simp only [hik, ↓reduceIte]; decide
      · simp [hik]
    funext i
    have hL : matVec Uinvd (matVec Ud (matVec Md wVec)) i = matVec Md wVec i := by
      rw [congrFun (matVec_mul Uinvd Ud (matVec Md wVec)) i]
      have hId : denseMul Uinvd Ud = fun a b : Fin 30 => if a = b then (1 : Int) else 0 :=
        funext fun a => funext fun b => hUinvU a b
      rw [hId]; exact congrFun (matVec_id (matVec Md wVec)) i
    have hR : matVec Uinvd (matVec Ud (matVec Md wVec)) i = (3 : Int) * z.val i := by
      change finSumInt (fun t => Uinvd i t * matVec Ud (matVec Md wVec) t) = (3 : Int) * Uinvd i ⟨27, by omega⟩
      have hsub : (fun t => Uinvd i t * matVec Ud (matVec Md wVec) t) =
          fun t => (if t = ⟨27, by omega⟩ then (1 : Int) else 0) * ((3 : Int) * Uinvd i t) := by
        funext t; rw [hUMw t]
        by_cases htk : t = ⟨27, by omega⟩
        · subst htk; simp [Int.mul_comm]
        · have hne : t.val ≠ 27 := fun h => htk (Fin.ext h)
          rw [ite_eq_right hne, ite_eq_right htk, Int.mul_zero, Int.zero_mul]
      rw [hsub, finSumInt_ite_eq ⟨27, by omega⟩ (fun t => (3 : Int) * Uinvd i t)]
    change matVec Md wVec i = abNSmul (abIntVec 30) 3 z.val i
    rw [← hL, hR, abNSmul_intVec_apply]
    rfl
  dsimp only
  intro hex
  exact k3_char3_live_torsion.2.2 ((bockstein_exact_at_modP K 2 3 htf w z hd).mpr hex)

-- ============================================================================
-- Section 8: Lie-Algebra Hochschild–Serre (`filteredSS`) & Live Transgression
--            on the 3D Heisenberg Lie Algebra `h_3 = n_{K_2}` (`[x, y] = z`)!
-- ============================================================================

private def heisCNat : Nat → Type
  | 0 => Int
  | 1 => Int × Int × Int   -- (x*, y*, z*)
  | 2 => Int × Int × Int   -- (x*∧y*, x*∧z*, y*∧z*)
  | 3 => Int               -- (x*∧y*∧z*)
  | _ => PUnit

private def heisC : Int → Type
  | Int.ofNat k => heisCNat k
  | Int.negSucc _ => PUnit

private def abInt3 : AbGrp (Int × Int × Int) where
  zero := (0, 0, 0)
  add a b := (a.1 + b.1, a.2.1 + b.2.1, a.2.2 + b.2.2)
  neg a := (-a.1, -a.2.1, -a.2.2)
  add_comm a b := by
    cases a; cases b; dsimp; exact Prod.ext (Int.add_comm _ _) (Prod.ext (Int.add_comm _ _) (Int.add_comm _ _))
  add_assoc a b c := by
    cases a; cases b; cases c; dsimp; exact Prod.ext (Int.add_assoc _ _ _) (Prod.ext (Int.add_assoc _ _ _) (Int.add_assoc _ _ _))
  zero_add a := by
    cases a; dsimp; exact Prod.ext (Int.zero_add _) (Prod.ext (Int.zero_add _) (Int.zero_add _))
  add_neg a := by
    cases a; dsimp; exact Prod.ext (Int.add_right_neg _) (Prod.ext (Int.add_right_neg _) (Int.add_right_neg _))

private def heisAbNat : (k : Nat) → AbGrp (heisCNat k)
  | 0 => abInt
  | 1 => abInt3
  | 2 => abInt3
  | 3 => abInt
  | Nat.succ (Nat.succ (Nat.succ (Nat.succ _))) => abUnit

private def heisAb : (d : Int) → AbGrp (heisC d)
  | Int.ofNat k => heisAbNat k
  | Int.negSucc _ => abUnit

/-- Exact Chevalley–Eilenberg differential for `h_3`:
    `d_CE(x*) = 0`, `d_CE(y*) = 0`, `d_CE(z*) = x* ∧ y*` (`(a, b, c) ↦ (c, 0, 0)`). -/
private def heisDNat : (k : Nat) → AbHom (heisAbNat k) (heisAbNat (k + 1))
  | 0 => { toFun := fun _ => (0, 0, 0), map_add := fun _ _ => rfl }
  | 1 => { toFun := fun v => (v.2.2, 0, 0), map_add := fun _ _ => rfl }
  | 2 => { toFun := fun _ => (0 : Int), map_add := fun _ _ => rfl }
  | 3 => { toFun := fun _ => PUnit.unit, map_add := fun _ _ => rfl }
  | Nat.succ (Nat.succ (Nat.succ (Nat.succ _))) => { toFun := fun _ => PUnit.unit, map_add := fun _ _ => rfl }

private def heisD : (d : Int) → AbHom (heisAb d) (heisAb (d + 1))
  | Int.ofNat k => heisDNat k
  | Int.negSucc 0 => { toFun := fun _ => (0 : Int), map_add := fun _ _ => rfl }
  | Int.negSucc (Nat.succ _) => { toFun := fun _ => PUnit.unit, map_add := fun _ _ => rfl }

/-- The exact Chevalley–Eilenberg cochain complex `C^*_CE(h_3, ℤ)` of the
    3D Heisenberg Lie algebra `h_3 = n_{K_2}` (`0 → Z → h_3 → V → 0`). -/
def heisenbergCE : CochainComplex where
  C := heisC
  ab := heisAb
  d := heisD
  zero_neg d x h := by
    cases d with
    | ofNat k => exact absurd h (by change ¬((k : Int) < 0); omega)
    | negSucc _ => cases x; rfl
  d_comp_d_zero d x := by
    cases d with
    | ofNat k =>
      cases k with
      | zero => rfl
      | succ k => cases k with
        | zero => rfl
        | succ k => cases k with
          | zero => rfl
          | succ k => cases k with
            | zero => rfl
            | succ _ => rfl
    | negSucc k =>
      cases k with
      | zero => rfl
      | succ j => cases j with
        | zero => rfl
        | succ _ => rfl

/-- Koszul filtration `F^p C^n_CE(h_3, ℤ)` by number of base (`V* = ⟨x*, y*⟩`) factors. -/
private def heisInFNat (p : Int) : (k : Nat) → heisCNat k → Prop
  | 0, x => if p ≤ 0 then True else x = (0 : Int)
  | 1, x => if p ≤ 0 then True else if p ≤ 1 then x.2.2 = (0 : Int) else x = ((0 : Int), (0 : Int), (0 : Int))
  | 2, x => if p ≤ 1 then True else if p ≤ 2 then x.2.1 = (0 : Int) ∧ x.2.2 = (0 : Int) else x = ((0 : Int), (0 : Int), (0 : Int))
  | 3, x => if p ≤ 3 then True else x = (0 : Int)
  | Nat.succ (Nat.succ (Nat.succ (Nat.succ _))), _ => True

private def heisInF (p : Int) : (n : Int) → heisC n → Prop
  | Int.ofNat k, x => heisInFNat p k x
  | Int.negSucc _, _ => True

/-- **Lie-Algebra Hochschild–Serre Filtered Complex** for `0 → Z → h_3 → V → 0`. -/
def heisenbergFilteredCE : BoundedFilteredComplex where
  cc := heisenbergCE
  inF p n x := heisInF p n x
  inF_zero p n := by
    cases n with
    | ofNat k =>
      match k with
      | 0 => change (if p ≤ 0 then True else (0 : Int) = 0); by_cases h : p ≤ 0 <;> simp [h]
      | 1 => change (if p ≤ 0 then True else if p ≤ 1 then (0 : Int) = 0 else ((0 : Int), (0 : Int), (0 : Int)) = (0, 0, 0))
             by_cases h0 : p ≤ 0 <;> by_cases h1 : p ≤ 1 <;> simp [h0, h1]
      | 2 => change (if p ≤ 1 then True else if p ≤ 2 then (0 : Int) = 0 ∧ (0 : Int) = 0 else ((0 : Int), (0 : Int), (0 : Int)) = (0, 0, 0))
             by_cases h1 : p ≤ 1 <;> by_cases h2 : p ≤ 2 <;> simp [h1, h2]
      | 3 => change (if p ≤ 3 then True else (0 : Int) = 0); by_cases h3 : p ≤ 3 <;> simp [h3]
      | Nat.succ (Nat.succ (Nat.succ (Nat.succ _))) => trivial
    | negSucc _ => trivial
  inF_add p n x y hx hy := by
    cases n with
    | ofNat k =>
      match k with
      | 0 =>
        let x' : Int := x; let y' : Int := y
        change (if p ≤ 0 then True else x' = 0) at hx
        change (if p ≤ 0 then True else y' = 0) at hy
        change (if p ≤ 0 then True else x' + y' = 0)
        by_cases h : p ≤ 0 <;> simp [h] at hx hy ⊢; omega
      | 1 =>
        let x' : Int × Int × Int := x; let y' : Int × Int × Int := y
        change (if p ≤ 0 then True else if p ≤ 1 then x'.2.2 = 0 else x' = (0, 0, 0)) at hx
        change (if p ≤ 0 then True else if p ≤ 1 then y'.2.2 = 0 else y' = (0, 0, 0)) at hy
        change (if p ≤ 0 then True else if p ≤ 1 then x'.2.2 + y'.2.2 = 0 else (x'.1 + y'.1, x'.2.1 + y'.2.1, x'.2.2 + y'.2.2) = (0, 0, 0))
        by_cases h0 : p ≤ 0
        · simp [h0]
        · by_cases h1 : p ≤ 1
          · simp only [h0, h1, ↓reduceIte] at hx hy ⊢; omega
          · simp only [h0, h1, ↓reduceIte] at hx hy ⊢; rw [hx, hy]; rfl
      | 2 =>
        let x' : Int × Int × Int := x; let y' : Int × Int × Int := y
        change (if p ≤ 1 then True else if p ≤ 2 then x'.2.1 = 0 ∧ x'.2.2 = 0 else x' = (0, 0, 0)) at hx
        change (if p ≤ 1 then True else if p ≤ 2 then y'.2.1 = 0 ∧ y'.2.2 = 0 else y' = (0, 0, 0)) at hy
        change (if p ≤ 1 then True else if p ≤ 2 then x'.2.1 + y'.2.1 = 0 ∧ x'.2.2 + y'.2.2 = 0 else (x'.1 + y'.1, x'.2.1 + y'.2.1, x'.2.2 + y'.2.2) = (0, 0, 0))
        by_cases h1 : p ≤ 1
        · simp [h1]
        · by_cases h2 : p ≤ 2
          · simp only [h1, h2, ↓reduceIte] at hx hy ⊢; exact ⟨by omega, by omega⟩
          · simp only [h1, h2, ↓reduceIte] at hx hy ⊢; rw [hx, hy]; rfl
      | 3 =>
        let x' : Int := x; let y' : Int := y
        change (if p ≤ 3 then True else x' = 0) at hx
        change (if p ≤ 3 then True else y' = 0) at hy
        change (if p ≤ 3 then True else x' + y' = 0)
        by_cases h3 : p ≤ 3 <;> simp [h3] at hx hy ⊢; omega
      | Nat.succ (Nat.succ (Nat.succ (Nat.succ _))) => trivial
    | negSucc _ => trivial
  inF_neg p n x hx := by
    cases n with
    | ofNat k =>
      match k with
      | 0 =>
        let x' : Int := x
        change (if p ≤ 0 then True else x' = 0) at hx
        change (if p ≤ 0 then True else -x' = 0)
        by_cases h : p ≤ 0 <;> simp [h] at hx ⊢; omega
      | 1 =>
        let x' : Int × Int × Int := x
        change (if p ≤ 0 then True else if p ≤ 1 then x'.2.2 = 0 else x' = (0, 0, 0)) at hx
        change (if p ≤ 0 then True else if p ≤ 1 then -x'.2.2 = 0 else (-x'.1, -x'.2.1, -x'.2.2) = (0, 0, 0))
        by_cases h0 : p ≤ 0
        · simp [h0]
        · by_cases h1 : p ≤ 1
          · simp only [h0, h1, ↓reduceIte] at hx ⊢; omega
          · simp only [h0, h1, ↓reduceIte] at hx ⊢; rw [hx]; rfl
      | 2 =>
        let x' : Int × Int × Int := x
        change (if p ≤ 1 then True else if p ≤ 2 then x'.2.1 = 0 ∧ x'.2.2 = 0 else x' = (0, 0, 0)) at hx
        change (if p ≤ 1 then True else if p ≤ 2 then -x'.2.1 = 0 ∧ -x'.2.2 = 0 else (-x'.1, -x'.2.1, -x'.2.2) = (0, 0, 0))
        by_cases h1 : p ≤ 1
        · simp [h1]
        · by_cases h2 : p ≤ 2
          · simp only [h1, h2, ↓reduceIte] at hx ⊢; exact ⟨by omega, by omega⟩
          · simp only [h1, h2, ↓reduceIte] at hx ⊢; rw [hx]; rfl
      | 3 =>
        let x' : Int := x
        change (if p ≤ 3 then True else x' = 0) at hx
        change (if p ≤ 3 then True else -x' = 0)
        by_cases h3 : p ≤ 3 <;> simp [h3] at hx ⊢; omega
      | Nat.succ (Nat.succ (Nat.succ (Nat.succ _))) => trivial
    | negSucc _ => trivial
  inF_mono p n x hx := by
    cases n with
    | ofNat k =>
      match k with
      | 0 =>
        let x' : Int := x
        change (if p + 1 ≤ 0 then True else x' = 0) at hx
        change (if p ≤ 0 then True else x' = 0)
        by_cases h : p ≤ 0
        · simp [h]
        · simp only [h, ↓reduceIte]
          have hnp : ¬ (p + 1 ≤ 0) := by omega
          simp only [hnp, ↓reduceIte] at hx; exact hx
      | 1 =>
        let x' : Int × Int × Int := x
        change (if p + 1 ≤ 0 then True else if p + 1 ≤ 1 then x'.2.2 = 0 else x' = (0, 0, 0)) at hx
        change (if p ≤ 0 then True else if p ≤ 1 then x'.2.2 = 0 else x' = (0, 0, 0))
        by_cases h0 : p ≤ 0
        · simp [h0]
        · have hnp0 : ¬ (p + 1 ≤ 0) := by omega
          have hnp1 : ¬ (p + 1 ≤ 1) := by omega
          simp only [hnp0, hnp1, ↓reduceIte] at hx
          by_cases h1 : p ≤ 1
          · simp only [h0, h1, ↓reduceIte]; rw [hx]
          · simp only [h0, h1, ↓reduceIte]; exact hx
      | 2 =>
        let x' : Int × Int × Int := x
        change (if p + 1 ≤ 1 then True else if p + 1 ≤ 2 then x'.2.1 = 0 ∧ x'.2.2 = 0 else x' = (0, 0, 0)) at hx
        change (if p ≤ 1 then True else if p ≤ 2 then x'.2.1 = 0 ∧ x'.2.2 = 0 else x' = (0, 0, 0))
        by_cases h1 : p ≤ 1
        · simp [h1]
        · have hnp1 : ¬ (p + 1 ≤ 1) := by omega
          have hnp2 : ¬ (p + 1 ≤ 2) := by omega
          simp only [hnp1, hnp2, ↓reduceIte] at hx
          by_cases h2 : p ≤ 2
          · simp only [h1, h2, ↓reduceIte]; rw [hx]; exact ⟨rfl, rfl⟩
          · simp only [h1, h2, ↓reduceIte]; exact hx
      | 3 =>
        let x' : Int := x
        change (if p + 1 ≤ 3 then True else x' = 0) at hx
        change (if p ≤ 3 then True else x' = 0)
        by_cases h3 : p ≤ 3
        · simp [h3]
        · have hnp3 : ¬ (p + 1 ≤ 3) := by omega
          simp only [hnp3, ↓reduceIte] at hx
          simp only [h3, ↓reduceIte]; exact hx
      | Nat.succ (Nat.succ (Nat.succ (Nat.succ _))) => trivial
    | negSucc _ => trivial
  inF_d p n x hx := by
    cases n with
    | ofNat k =>
      match k with
      | 0 =>
        change (if p ≤ 0 then True else if p ≤ 1 then (0 : Int) = 0 else ((0 : Int), (0 : Int), (0 : Int)) = (0, 0, 0))
        by_cases h0 : p ≤ 0 <;> by_cases h1 : p ≤ 1 <;> simp [h0, h1]
      | 1 =>
        let x' : Int × Int × Int := x
        change (if p ≤ 0 then True else if p ≤ 1 then x'.2.2 = 0 else x' = (0, 0, 0)) at hx
        change (if p ≤ 1 then True else if p ≤ 2 then (0 : Int) = 0 ∧ (0 : Int) = 0 else (x'.2.2, (0 : Int), (0 : Int)) = (0, 0, 0))
        by_cases h1 : p ≤ 1
        · simp [h1]
        · by_cases h2 : p ≤ 2
          · simp [h1, h2]
          · have h0 : ¬ (p ≤ 0) := by omega
            simp only [h0, h1, ↓reduceIte] at hx
            simp only [h1, h2, ↓reduceIte]; rw [hx]
      | 2 =>
        change (if p ≤ 3 then True else (0 : Int) = 0)
        by_cases h3 : p ≤ 3 <;> simp [h3]
      | 3 => trivial
      | Nat.succ (Nat.succ (Nat.succ (Nat.succ _))) => trivial
    | negSucc j =>
      match j with
      | 0 => change (if p ≤ 0 then True else (0 : Int) = 0); by_cases h : p ≤ 0 <;> simp [h]
      | Nat.succ _ => trivial
  inF_bot p n x hp := by
    cases n with
    | ofNat k =>
      match k with
      | 0 => change (if p ≤ 0 then True else _); simp [hp]
      | 1 => change (if p ≤ 0 then True else _); simp [hp]
      | 2 => change (if p ≤ 1 then True else _); simp [show p ≤ 1 by omega]
      | 3 => change (if p ≤ 3 then True else _); simp [show p ≤ 3 by omega]
      | Nat.succ (Nat.succ (Nat.succ (Nat.succ _))) => trivial
    | negSucc _ => trivial
  inF_top p n x hlt := by
    cases n with
    | ofNat k =>
      match k with
      | 0 =>
        let x' : Int := x
        have h0 : ¬ (p ≤ 0) := by change (0 : Int) < p at hlt; omega
        change (if p ≤ 0 then True else x' = 0) ↔ x' = 0
        simp [h0]
      | 1 =>
        let x' : Int × Int × Int := x
        have h0 : ¬ (p ≤ 0) := by change (1 : Int) < p at hlt; omega
        have h1 : ¬ (p ≤ 1) := by change (1 : Int) < p at hlt; omega
        change (if p ≤ 0 then True else if p ≤ 1 then x'.2.2 = 0 else x' = (0, 0, 0)) ↔ x' = (0, 0, 0)
        simp [h0, h1]
      | 2 =>
        let x' : Int × Int × Int := x
        have h1 : ¬ (p ≤ 1) := by change (2 : Int) < p at hlt; omega
        have h2 : ¬ (p ≤ 2) := by change (2 : Int) < p at hlt; omega
        change (if p ≤ 1 then True else if p ≤ 2 then x'.2.1 = 0 ∧ x'.2.2 = 0 else x' = (0, 0, 0)) ↔ x' = (0, 0, 0)
        simp [h1, h2]
      | 3 =>
        let x' : Int := x
        have h3 : ¬ (p ≤ 3) := by change (3 : Int) < p at hlt; omega
        change (if p ≤ 3 then True else x' = 0) ↔ x' = 0
        simp [h3]
      | Nat.succ (Nat.succ (Nat.succ (Nat.succ _))) =>
        exact ⟨fun _ => rfl, fun _ => trivial⟩
    | negSucc _ =>
      exact ⟨fun _ => rfl, fun _ => trivial⟩

/-- **Constructed Lie-Algebra Hochschild–Serre Spectral Sequence** for `h_3`
    obtained by plugging `heisenbergFilteredCE` straight into `NilplieCert.Homology.filteredSS`! -/
noncomputable def heisenbergSS : FirstQuadSS := filteredSS heisenbergFilteredCE

/-- **Abutment of `heisenbergSS`** to `H^*_CE(h_3, ℤ)` via `NilplieCert.Homology.filteredAbutment`! -/
noncomputable def heisenbergAbutment : FilteredAbutment heisenbergSS :=
  filteredAbutment heisenbergFilteredCE

private def heisZStar : heisenbergFilteredCE.cc.C (0 + 1) := ((0 : Int), (0 : Int), (1 : Int))
private def heisXY : heisenbergFilteredCE.cc.C (2 + 0) := ((1 : Int), (0 : Int), (0 : Int))

/-- The fiber generator `z* = (0, 0, 1) ∈ C^1_CE(h_3, ℤ)` lies in `Z_2^{0,1}`. -/
theorem heis_zStar_isZ2 : isZr heisenbergFilteredCE 2 0 1 heisZStar :=
  ⟨by change (if (0 : Int) ≤ 0 then True else if (0 : Int) ≤ 1 then (1 : Int) = 0 else ((0 : Int), (0 : Int), (1 : Int)) = (0, 0, 0)); simp,
   by change (if (2 : Int) ≤ 1 then True else if (2 : Int) ≤ 2 then (0 : Int) = 0 ∧ (0 : Int) = 0 else ((1 : Int), (0 : Int), (0 : Int)) = (0, 0, 0)); simp⟩

/-- The base 2-form `x* ∧ y* = (1, 0, 0) ∈ C^2_CE(h_3, ℤ)` lies in `Z_2^{2,0}`. -/
theorem heis_xy_isZ2 : isZr heisenbergFilteredCE 2 2 0 heisXY :=
  ⟨by change (if (2 : Int) ≤ 1 then True else if (2 : Int) ≤ 2 then (0 : Int) = 0 ∧ (0 : Int) = 0 else ((1 : Int), (0 : Int), (0 : Int)) = (0, 0, 0)); simp,
   by change (if (4 : Int) ≤ 3 then True else (0 : Int) = 0); simp⟩

/-- `x* ∧ y* ∈ Z_3^{2,0}` as well. -/
theorem heis_xy_isZ3 : isZr heisenbergFilteredCE 3 2 0 heisXY :=
  ⟨by change (if (2 : Int) ≤ 1 then True else if (2 : Int) ≤ 2 then (0 : Int) = 0 ∧ (0 : Int) = 0 else ((1 : Int), (0 : Int), (0 : Int)) = (0, 0, 0)); simp,
   by change (if (5 : Int) ≤ 3 then True else (0 : Int) = 0); simp⟩

/-- **`[x* ∧ y*] ≠ 0 ∈ E_2^{2,0}`** on the constructed Lie-algebra HS spectral sequence `heisenbergSS`! -/
theorem heisenberg_E2_20_nonzero :
    eClass heisenbergFilteredCE 2 2 0 ⟨heisXY, heis_xy_isZ2⟩ ≠
      ((heisenbergSS.page 0).ab 2 0).zero := by
  intro hzero
  rcases Quotient.exact hzero with ⟨z, b, hz, _, ⟨_, y, hy, hdy⟩, heq⟩
  let z' : Int × Int × Int := z
  let b' : Int × Int × Int := b
  let y' : Int × Int × Int := y
  have hz0 : z' = (0, 0, 0) := by
    change (if (3 : Int) ≤ 1 then True else if (3 : Int) ≤ 2 then z'.2.1 = 0 ∧ z'.2.2 = 0 else z' = (0, 0, 0)) at hz
    simp at hz; exact hz
  have hy_c : y'.2.2 = 0 := by
    change (if (1 : Int) ≤ 0 then True else if (1 : Int) ≤ 1 then y'.2.2 = 0 else y' = (0, 0, 0)) at hy
    simp at hy; exact hy
  have hdy0 : b' = (0, 0, 0) := by
    have : (y'.2.2, (0 : Int), (0 : Int)) = b' := hdy
    rw [← this, hy_c]
  have h1 : ((1 : Int), (0 : Int), (0 : Int)) = (0, 0, 0) := by
    have h2 : ((1 : Int) + -(0 : Int), (0 : Int) + -(0 : Int), (0 : Int) + -(0 : Int)) =
        (z'.1 + b'.1, z'.2.1 + b'.2.1, z'.2.2 + b'.2.2) := heq
    rw [hz0, hdy0] at h2
    exact h2
  have := congrArg Prod.fst h1
  omega

/-- **Live Lie-Algebra Transgression Identity**: `d_2([z*]) = [x* ∧ y*]` in `E_2^{2,0}(heisenbergSS)`! -/
theorem heisenberg_d2_eq_xy :
    ((heisenbergSS.page 0).d 0 1).toFun
      (eClass heisenbergFilteredCE 2 0 1 ⟨heisZStar, heis_zStar_isZ2⟩) =
    eClass heisenbergFilteredCE 2 2 0 ⟨heisXY, heis_xy_isZ2⟩ := by
  change eClass heisenbergFilteredCE 2 2 0 ⟨heisXY, _⟩ =
         eClass heisenbergFilteredCE 2 2 0 ⟨heisXY, heis_xy_isZ2⟩
  rfl

/-- **LIVE NONZERO LIE-ALGEBRA TRANSGRESSION `d_2([z*]) ≠ 0`** on `heisenbergSS`!
    Mirrors `FriedlanderMilnorRound33.hs_Z4_d2_nonzero` for `0 → Z → h_3 → V → 0`! -/
theorem heisenberg_d2_nonzero :
    ((heisenbergSS.page 0).d 0 1).toFun
      (eClass heisenbergFilteredCE 2 0 1 ⟨heisZStar, heis_zStar_isZ2⟩) ≠
    ((heisenbergSS.page 0).ab 2 0).zero := by
  rw [heisenberg_d2_eq_xy]
  exact heisenberg_E2_20_nonzero

/-- **Page-to-Page Death on `E_3^{2,0}(heisenbergSS)`**: `[x* ∧ y*] = 0 ∈ E_3^{2,0}`! -/
theorem heisenberg_e3_xy_eq_zero :
    eClass heisenbergFilteredCE 3 2 0 ⟨heisXY, heis_xy_isZ3⟩ =
      ((heisenbergSS.page 1).ab 2 0).zero := by
  apply Quotient.sound
  refine ⟨((0 : Int), (0 : Int), (0 : Int)), heisXY, ?_, ?_, ?_, ?_⟩
  · change (if (3 : Int) ≤ 1 then True else if (3 : Int) ≤ 2 then (0 : Int) = 0 ∧ (0 : Int) = 0 else ((0 : Int), (0 : Int), (0 : Int)) = (0, 0, 0))
    simp
  · change (if (5 : Int) ≤ 3 then True else (0 : Int) = 0); simp
  · refine ⟨by change (if (2 : Int) ≤ 1 then True else if (2 : Int) ≤ 2 then (0 : Int) = 0 ∧ (0 : Int) = 0 else ((1 : Int), (0 : Int), (0 : Int)) = (0, 0, 0)); simp,
            heisZStar,
            by change (if (0 : Int) ≤ 0 then True else if (0 : Int) ≤ 1 then (1 : Int) = 0 else ((0 : Int), (0 : Int), (1 : Int)) = (0, 0, 0)); simp,
            rfl⟩
  · rfl

/-- **Live Bockstein Non-Lifting Theorem for `K4` (`p = 3`, `226 × 186`)**:
    The mod-`3` cocycle `w mod 3` (`w = V * e_{175}`) does NOT lift to any integral cocycle
    `w' ∈ ker(d_2)` modulo `3` — the exact Bockstein obstruction behind `K4`'s mod-`3` nullity jump! -/
theorem k4_char3_bockstein_no_lift :
    let K := twoTermComplex (toDense (m := 226) (n := 186) K4Char3Cert.d2_neg2_M)
    let w : K.C (2 - 1) := fun j => toDense (m := 186) (n := 186) K4Char3Cert.d2_neg2_V j ⟨175, by omega⟩
    ¬ ∃ (u w' : K.C (2 - 1)),
        w = (K.ab (2 - 1)).add (abNSmul (K.ab (2 - 1)) 3 u) w' ∧
        (K.dIn 2).toFun w' = (K.ab 2).zero := by
  let K := twoTermComplex (toDense (m := 226) (n := 186) K4Char3Cert.d2_neg2_M)
  let z : CCocycle K 2 := ⟨fun i => toDense (m := 226) (n := 226) K4Char3Cert.d2_neg2_Uinv i ⟨175, by omega⟩, rfl⟩
  let w : K.C (2 - 1) := fun j => toDense (m := 186) (n := 186) K4Char3Cert.d2_neg2_V j ⟨175, by omega⟩
  have htf : ∀ x : K.C 2, abNSmul (K.ab 2) 3 x = (K.ab 2).zero → x = (K.ab 2).zero := by
    intro x hx; funext i
    let xVec : Fin 226 → Int := x
    have hi : abNSmul (abIntVec 226) 3 xVec i = 0 := congrFun hx i
    rw [abNSmul_intVec_apply] at hi
    change xVec i = 0
    omega
  have hd : (K.dIn 2).toFun w = abNSmul (K.ab 2) 3 z.val := by
    rcases K4Char3Cert.d2_neg2_extended_snf.dense_sound with ⟨_, hUinvU, _, _, hUMV⟩
    let Md := toDense (m := 226) (n := 186) K4Char3Cert.d2_neg2_M
    let Ud := toDense (m := 226) (n := 226) K4Char3Cert.d2_neg2_U
    let Uinvd := toDense (m := 226) (n := 226) K4Char3Cert.d2_neg2_Uinv
    let Vd := toDense (m := 186) (n := 186) K4Char3Cert.d2_neg2_V
    let wVec : Fin 186 → Int := w
    have hUMw : ∀ i : Fin 226, matVec Ud (matVec Md wVec) i = if i.val = 175 then (3 : Int) else 0 := by
      intro i
      rw [congrFun (matVec_mul Ud Md wVec) i]
      have h2 := hUMV i ⟨175, by omega⟩
      have h2' : matVec (denseMul Ud Md) wVec i =
          if i.val = 175 then K4Char3Cert.d2_neg2_diag.lookup 0 i.val else 0 := h2
      rw [h2']
      by_cases hik : i.val = 175
      · simp only [hik, ↓reduceIte]; decide
      · simp [hik]
    funext i
    have hL : matVec Uinvd (matVec Ud (matVec Md wVec)) i = matVec Md wVec i := by
      rw [congrFun (matVec_mul Uinvd Ud (matVec Md wVec)) i]
      have hId : denseMul Uinvd Ud = fun a b : Fin 226 => if a = b then (1 : Int) else 0 :=
        funext fun a => funext fun b => hUinvU a b
      rw [hId]; exact congrFun (matVec_id (matVec Md wVec)) i
    have hR : matVec Uinvd (matVec Ud (matVec Md wVec)) i = (3 : Int) * z.val i := by
      change finSumInt (fun t => Uinvd i t * matVec Ud (matVec Md wVec) t) = (3 : Int) * Uinvd i ⟨175, by omega⟩
      have hsub : (fun t => Uinvd i t * matVec Ud (matVec Md wVec) t) =
          fun t => (if t = ⟨175, by omega⟩ then (1 : Int) else 0) * ((3 : Int) * Uinvd i t) := by
        funext t; rw [hUMw t]
        by_cases htk : t = ⟨175, by omega⟩
        · subst htk; simp [Int.mul_comm]
        · have hne : t.val ≠ 175 := fun h => htk (Fin.ext h)
          rw [ite_eq_right hne, ite_eq_right htk, Int.mul_zero, Int.zero_mul]
      rw [hsub, finSumInt_ite_eq ⟨175, by omega⟩ (fun t => (3 : Int) * Uinvd i t)]
    change matVec Md wVec i = abNSmul (abIntVec 226) 3 z.val i
    rw [← hL, hR, abNSmul_intVec_apply]
    rfl
  dsimp only
  intro hex
  exact k4_char3_live_torsion.2.2 ((bockstein_exact_at_modP K 2 3 htf w z hd).mpr hex)

/-- **Heisenberg Lie-Algebra `NilPlie` Master Summary Theorem** for `0 → Z → h_3 → V → 0`:
    1. `[x* ∧ y*] ≠ 0` on `E_2^{2,0}(heisenbergSS)`,
    2. `d_2([z*]) = [x* ∧ y*] ≠ 0` (live transgression), and
    3. `[x* ∧ y*] = 0` on `E_3^{2,0}(heisenbergSS)` (killed by `d_2`!). -/
theorem heisenberg_nilplie_summary :
    let e2 := eClass heisenbergFilteredCE 2 2 0 ⟨heisXY, heis_xy_isZ2⟩
    let e3 := eClass heisenbergFilteredCE 3 2 0 ⟨heisXY, heis_xy_isZ3⟩
    let zStar := eClass heisenbergFilteredCE 2 0 1 ⟨heisZStar, heis_zStar_isZ2⟩
    e2 ≠ ((heisenbergSS.page 0).ab 2 0).zero ∧
    ((heisenbergSS.page 0).d 0 1).toFun zStar = e2 ∧
    e3 = ((heisenbergSS.page 1).ab 2 0).zero :=
  ⟨heisenberg_E2_20_nonzero, heisenberg_d2_eq_xy, heisenberg_e3_xy_eq_zero⟩

-- ============================================================================
-- Section 5: Arbitrary p^r-Torsion Bockstein Spectral Sequence Bridge
-- ============================================================================

private theorem natPow_lt_of_lt {p s r : Nat} (hp : p ≥ 2) (hsr : s < r) :
    natPow p s < natPow p r := by
  have h1 : natPow p r = natPow p s * natPow p (r - s) := natPow_dvd_of_le p (by omega)
  rw [h1]
  have hpos : natPow p s ≥ 1 := natPow_pos (by omega) s
  have hgt : natPow p (r - s) ≥ 2 := by
    have hrs : r - s = 1 + (r - s - 1) := by omega
    rw [hrs, natPow_add, natPow, natPow, Nat.mul_one]
    have hpos' : natPow p (r - s - 1) ≥ 1 := natPow_pos (by omega) (r - s - 1)
    have : 2 * 1 ≤ p * natPow p (r - s - 1) := Nat.mul_le_mul hp hpos'
    omega
  have : natPow p s * 2 ≤ natPow p s * natPow p (r - s) := Nat.mul_le_mul_left _ hgt
  omega

/-- **General Arbitrary-`p^r` Bockstein Spectral Sequence Bridge on `ExtendedSNFCert`:**
    Given ANY verified `ExtendedSNFCert m n r_rank ds M U Uinv V Vinv` with diagonal entry
    `ds.lookup 0 k = (natPow p r : Int)` (`p ≥ 2`, `r ≥ 1`, `k < m`, `k < n`),
    the `k`-th column `z = Uinv * e_k ∈ Z^2(K)` and `w = V * e_k ∈ C^1(K)` satisfy:
    1. `p^r • [z] = 0` in `H^2(K)`,
    2. **Exact torsion order `p^r`:** `∀ s < r, p^s • [z] ≠ 0` in `H^2(K)`,
    3. **Survives `E_1, ..., E_{r-1}`:** `∀ s < r, IsBocksteinZr K p s 1 w` and `d_s([w]) = 0`,
    4. **Alive on `E_r`:** `IsBocksteinZr K p r 1 w` AND `¬ IsBocksteinBr K p r 2 z.val`,
    5. **Dies on `E_{r+1}`:** `IsBocksteinBr K p (r + 1) 2 z.val`. -/
theorem extendedSNF_bockstein_pr_torsion
    {m n r_rank p r k : Nat} {ds : BTree Int} {M U Uinv V Vinv : SparseMat}
    (cert : ExtendedSNFCert m n r_rank ds M U Uinv V Vinv)
    (hp : p ≥ 2) (_hr : r ≥ 1) (hkm : k < m) (hkn : k < n)
    (hdiag : ds.lookup 0 k = (natPow p r : Int)) :
    let Md := toDense (m := m) (n := n) M
    let K := twoTermComplex Md
    let z : CCocycle K 2 := ⟨fun i => toDense (m := m) (n := m) Uinv i ⟨k, hkm⟩, rfl⟩
    let w : K.C (2 - 1) := fun j => toDense (m := n) (n := n) V j ⟨k, hkn⟩
    abNSmul (ccohomAbGrp K 2) (natPow p r) (ccohomClass K z) = (ccohomAbGrp K 2).zero ∧
    (∀ s : Nat, s < r → abNSmul (ccohomAbGrp K 2) (natPow p s) (ccohomClass K z) ≠ (ccohomAbGrp K 2).zero) ∧
    (∀ s : Nat, s < r → IsBocksteinZr K p s (2 - 1) w) ∧
    (∀ s : Nat, s < r → ∃ y : K.C 2,
      (K.dIn 2).toFun w = abNSmul (K.ab 2) (natPow p s) y ∧ IsModPMult K 2 p y) ∧
    IsBocksteinZr K p r (2 - 1) w ∧
    ¬ IsBocksteinBr K p r 2 z.val ∧
    IsBocksteinBr K p (r + 1) 2 z.val := by
  rcases cert.dense_sound with ⟨hUUinv, hUinvU, hVVinv, _, hUMV⟩
  let Md := toDense (m := m) (n := n) M
  let Ud := toDense (m := m) (n := m) U
  let Uinvd := toDense (m := m) (n := m) Uinv
  let Vd := toDense (m := n) (n := n) V
  let Vinvd := toDense (m := n) (n := n) Vinv
  let K := twoTermComplex Md
  let zVec : Fin m → Int := fun i => Uinvd i ⟨k, hkm⟩
  let wVec : Fin n → Int := fun j => Vd j ⟨k, hkn⟩
  let z : CCocycle K 2 := ⟨zVec, rfl⟩
  have hUMw : ∀ i : Fin m, matVec Ud (matVec Md wVec) i = if i.val = k then (natPow p r : Int) else 0 := by
    intro i
    rw [congrFun (matVec_mul Ud Md wVec) i]
    change finSumInt (fun j => denseMul Ud Md i j * Vd j ⟨k, hkn⟩) = _
    have h2 := hUMV i ⟨k, hkn⟩
    change finSumInt (fun j => denseMul Ud Md i j * Vd j ⟨k, hkn⟩) =
      if i.val = k then ds.lookup 0 i.val else 0 at h2
    rw [h2]
    by_cases hik : i.val = k
    · simp only [hik, ↓reduceIte, hdiag]
    · simp [hik]
  have htor : (K.dIn 2).toFun wVec = abNSmul (K.ab 2) (natPow p r) z.val := by
    funext i
    have hL : matVec Uinvd (matVec Ud (matVec Md wVec)) i = matVec Md wVec i := by
      rw [congrFun (matVec_mul Uinvd Ud (matVec Md wVec)) i]
      have hId : denseMul Uinvd Ud = fun a b : Fin m => if a = b then (1 : Int) else 0 :=
        funext fun a => funext fun b => hUinvU a b
      rw [hId]; exact congrFun (matVec_id (matVec Md wVec)) i
    have hR : matVec Uinvd (matVec Ud (matVec Md wVec)) i = (natPow p r : Int) * zVec i := by
      change finSumInt (fun t => Uinvd i t * matVec Ud (matVec Md wVec) t) = (natPow p r : Int) * Uinvd i ⟨k, hkm⟩
      have hsub : (fun t => Uinvd i t * matVec Ud (matVec Md wVec) t) =
          fun t => (if t = ⟨k, hkm⟩ then (1 : Int) else 0) * ((natPow p r : Int) * Uinvd i t) := by
        funext t; rw [hUMw t]
        by_cases htk : t = ⟨k, hkm⟩
        · subst htk; simp [Int.mul_comm]
        · have hne : t.val ≠ k := fun h => htk (Fin.ext h)
          rw [ite_eq_right hne, ite_eq_right htk, Int.mul_zero, Int.zero_mul]
      rw [hsub, finSumInt_ite_eq ⟨k, hkm⟩ (fun t => (natPow p r : Int) * Uinvd i t)]
    change matVec Md wVec i = abNSmul (abIntVec m) (natPow p r) zVec i
    rw [← hL, hR, abNSmul_intVec_apply]
  have hUMu_k : ∀ u : Fin n → Int,
      matVec Ud (matVec Md u) ⟨k, hkm⟩ = (natPow p r : Int) * matVec Vinvd u ⟨k, hkn⟩ := by
    intro u
    have hV : matVec Vd (matVec Vinvd u) = u := by
      funext j
      rw [congrFun (matVec_mul Vd Vinvd u) j]
      have hId : denseMul Vd Vinvd = fun a b : Fin n => if a = b then (1 : Int) else 0 :=
        funext fun a => funext fun b => hVVinv a b
      rw [hId]; exact congrFun (matVec_id u) j
    calc matVec Ud (matVec Md u) ⟨k, hkm⟩
        = matVec Ud (matVec Md (matVec Vd (matVec Vinvd u))) ⟨k, hkm⟩ := by rw [hV]
      _ = matVec (denseMul Ud Md) (matVec Vd (matVec Vinvd u)) ⟨k, hkm⟩ :=
            congrFun (matVec_mul Ud Md _) ⟨k, hkm⟩
      _ = matVec (denseMul (denseMul Ud Md) Vd) (matVec Vinvd u) ⟨k, hkm⟩ :=
            congrFun (matVec_mul (denseMul Ud Md) Vd _) ⟨k, hkm⟩
      _ = finSumInt (fun t => (if t = ⟨k, hkn⟩ then (1 : Int) else 0) * ((natPow p r : Int) * matVec Vinvd u t)) := by
            change finSumInt (fun t => denseMul (denseMul Ud Md) Vd ⟨k, hkm⟩ t * matVec Vinvd u t) = _
            congr 1; funext t
            rw [hUMV ⟨k, hkm⟩ t]
            by_cases htk : t = ⟨k, hkn⟩
            · subst htk; simp [hdiag]
            · have hne : k ≠ t.val := fun h => htk (Fin.ext h.symm)
              simp [htk, hne]
      _ = (natPow p r : Int) * matVec Vinvd u ⟨k, hkn⟩ :=
            finSumInt_ite_eq ⟨k, hkn⟩ _
  have hUz : matVec Ud zVec ⟨k, hkm⟩ = 1 := by
    change denseMul Ud Uinvd ⟨k, hkm⟩ ⟨k, hkm⟩ = 1
    rw [hUUinv ⟨k, hkm⟩ ⟨k, hkm⟩]; simp
  have hlin : ∀ (t : Nat) (x : Fin m → Int),
      matVec Ud (abNSmul (abIntVec m) t x) ⟨k, hkm⟩ = (t : Int) * matVec Ud x ⟨k, hkm⟩ := by
    intro t x
    induction t with
    | zero =>
      rw [Int.ofNat_zero, Int.zero_mul]
      change finSumInt (fun j => Ud ⟨k, hkm⟩ j * 0) = 0
      have h0 : (fun j => Ud ⟨k, hkm⟩ j * 0) = fun _ => 0 := funext fun j => Int.mul_zero _
      rw [h0]; exact finSumInt_zero
    | succ t iht =>
      have hadd : matVec Ud (abNSmul (abIntVec m) (t + 1) x) ⟨k, hkm⟩ =
          matVec Ud x ⟨k, hkm⟩ + matVec Ud (abNSmul (abIntVec m) t x) ⟨k, hkm⟩ := by
        change finSumInt (fun j => Ud ⟨k, hkm⟩ j * (x j + abNSmul (abIntVec m) t x j)) =
          finSumInt (fun j => Ud ⟨k, hkm⟩ j * x j) +
          finSumInt (fun j => Ud ⟨k, hkm⟩ j * abNSmul (abIntVec m) t x j)
        have hdist : (fun j => Ud ⟨k, hkm⟩ j * (x j + abNSmul (abIntVec m) t x j)) =
            fun j => Ud ⟨k, hkm⟩ j * x j + Ud ⟨k, hkm⟩ j * abNSmul (abIntVec m) t x j :=
          funext fun j => Int.mul_add _ _ _
        rw [hdist, finSumInt_add]
      rw [hadd, iht]
      change matVec Ud x ⟨k, hkm⟩ + (t : Int) * matVec Ud x ⟨k, hkm⟩ =
        ((t : Int) + 1) * matVec Ud x ⟨k, hkm⟩
      rw [Int.add_mul, Int.one_mul, Int.add_comm]
  rcases bockstein_pr_torsion_page_r K 2 p r z wVec htor with ⟨hkill, hsurv, hdz, hwzr, hbr_succ⟩
  refine ⟨hkill, ?_, hsurv, hdz, hwzr, ?_, hbr_succ⟩
  · -- Exact order p^r: for all s < r, p^s • [z] ≠ 0
    intro s hsr hzero
    rw [abNSmul_ccohomClass] at hzero
    rcases Quotient.exact hzero with ⟨u, hu⟩
    have hu' : matVec Md u = abNSmul (abIntVec m) (natPow p s) zVec := by
      have := hu
      change matVec Md u = (abIntVec m).add (abNSmul (abIntVec m) (natPow p s) zVec)
        ((abIntVec m).neg (abIntVec m).zero) at this
      rwa [show (abIntVec m).neg (abIntVec m).zero = (abIntVec m).zero by funext i; rfl,
           show ∀ a, (abIntVec m).add a (abIntVec m).zero = a from fun a => funext fun i => Int.add_zero (a i)] at this
    have hL := hUMu_k u
    rw [hu', hlin, hUz, Int.mul_one] at hL
    have hpos_s : (natPow p s : Int) ≥ 1 := by
      have := natPow_pos (by omega : p ≥ 1) s; omega
    have hlt_sr : (natPow p s : Int) < (natPow p r : Int) := by
      have := natPow_lt_of_lt hp hsr; omega
    let q : Int := matVec Vinvd u ⟨k, hkn⟩
    change (natPow p s : Int) = (natPow p r : Int) * q at hL
    by_cases hq : q = 0
    · rw [hq, Int.mul_zero] at hL; omega
    · by_cases hq_pos : q ≥ 1
      · have hmul : (natPow p r : Int) * 1 ≤ (natPow p r : Int) * q :=
          Int.mul_le_mul_of_nonneg_left hq_pos (by omega)
        omega
      · have hq_neg : q ≤ -1 := by omega
        have hmul : (natPow p r : Int) * q ≤ (natPow p r : Int) * (-1) :=
          Int.mul_le_mul_of_nonneg_left hq_neg (by omega)
        omega
  · -- Alive on E_r: ¬ IsBocksteinBr K p r 2 z.val
    rintro ⟨s, hsr, u, yTilde, v, hd, hmod⟩
    let uVec : Fin n → Int := u
    let yVec : Fin m → Int := yTilde
    let vVec : Fin m → Int := v
    have hL := hUMu_k uVec
    have hd' : matVec Md uVec = abNSmul (abIntVec m) (natPow p s) yVec := hd
    rw [hd', hlin (natPow p s) yVec] at hL
    have hsplit : natPow p r = natPow p s * natPow p (r - s) := natPow_dvd_of_le p (by omega)
    have hps_pos : (natPow p s : Int) > 0 := by
      have := natPow_pos (by omega : p ≥ 1) s; omega
    have hcancel : matVec Ud yVec ⟨k, hkm⟩ = (natPow p (r - s) : Int) * matVec Vinvd uVec ⟨k, hkn⟩ := by
      have hL' : (natPow p s : Int) * matVec Ud yVec ⟨k, hkm⟩ =
          (natPow p s : Int) * ((natPow p (r - s) : Int) * matVec Vinvd uVec ⟨k, hkn⟩) := by
        rw [hL, hsplit]
        change ((natPow p s * natPow p (r - s) : Nat) : Int) * _ = _
        rw [Int.natCast_mul, Int.mul_assoc]
      exact Int.eq_of_mul_eq_mul_left (by omega : (natPow p s : Int) ≠ 0) hL'
    have hmod_val : matVec Ud yVec ⟨k, hkm⟩ = 1 + (p : Int) * matVec Ud vVec ⟨k, hkm⟩ := by
      have hmod' : yVec = (abIntVec m).add zVec (abNSmul (abIntVec m) p vVec) := hmod
      rw [hmod']
      have hadd : matVec Ud ((abIntVec m).add zVec (abNSmul (abIntVec m) p vVec)) ⟨k, hkm⟩ =
          matVec Ud zVec ⟨k, hkm⟩ + matVec Ud (abNSmul (abIntVec m) p vVec) ⟨k, hkm⟩ := by
        change finSumInt (fun j => Ud ⟨k, hkm⟩ j * (zVec j + abNSmul (abIntVec m) p vVec j)) =
          finSumInt (fun j => Ud ⟨k, hkm⟩ j * zVec j) +
          finSumInt (fun j => Ud ⟨k, hkm⟩ j * abNSmul (abIntVec m) p vVec j)
        have hdist : (fun j => Ud ⟨k, hkm⟩ j * (zVec j + abNSmul (abIntVec m) p vVec j)) =
            fun j => Ud ⟨k, hkm⟩ j * zVec j + Ud ⟨k, hkm⟩ j * abNSmul (abIntVec m) p vVec j :=
          funext fun j => Int.mul_add _ _ _
        rw [hdist, finSumInt_add]
      rw [hadd, hUz, hlin p vVec]
    rw [hmod_val] at hcancel
    have hprs : natPow p (r - s) = p * natPow p (r - s - 1) := by
      have hrs : r - s = 1 + (r - s - 1) := by omega
      conv => lhs; rw [hrs]
      rw [natPow_add, natPow, natPow, Nat.mul_one]
    rw [hprs, Int.natCast_mul, Int.mul_assoc] at hcancel
    have hdvd : (1 : Int) % (p : Int) = 0 := by
      have h1 : (1 : Int) = (p : Int) * ((natPow p (r - s - 1) : Int) * matVec Vinvd uVec ⟨k, hkn⟩ - matVec Ud vVec ⟨k, hkm⟩) := by
        rw [Int.mul_sub]; omega
      rw [h1, Int.mul_emod_right]
    have hp_mod : (1 : Int) % (p : Int) = 1 := Int.emod_eq_of_lt (by omega) (by omega)
    omega

-- ============================================================================
-- Section 6: Live [4, 8] (p=2), [9, 27] (p=3), K3 & K4 Bockstein Witnesses
-- ============================================================================

def eye2Mat : SparseMat :=
  .node 0 [(0, 1)] .empty (.node 1 [(1, 1)] .empty .empty)

def diag4_8_Mat : SparseMat :=
  .node 0 [(0, 4)] .empty (.node 1 [(1, 8)] .empty .empty)

def diag4_8_ds : BTree Int :=
  .node 0 4 .empty (.node 1 8 .empty .empty)

/-- Verified `2 × 2` `ExtendedSNFCert` for `diag(4, 8)` (`[2^2, 2^3]`). -/
theorem diag4_8_extended_snf :
    ExtendedSNFCert 2 2 2 diag4_8_ds diag4_8_Mat eye2Mat eye2Mat eye2Mat eye2Mat where
  validM := by decide
  validU := by decide
  validUinv := by decide
  validV := by decide
  validVinv := by decide
  snf_diag_valid := by decide
  u_right_inv := by decide
  u_left_inv := by decide
  v_right_inv := by decide
  v_left_inv := by decide
  umv_eq_diag := by decide

/-- Live `4 = 2^2` witness: survives `E_1`, exact order `4`, dies on `E_2`! -/
theorem h3_4_p2_live_bockstein_r2 :
    let K := twoTermComplex (toDense (m := 2) (n := 2) diag4_8_Mat)
    let z : CCocycle K 2 := ⟨fun i => toDense (m := 2) (n := 2) eye2Mat i ⟨0, by omega⟩, rfl⟩
    let w : K.C (2 - 1) := fun j => toDense (m := 2) (n := 2) eye2Mat j ⟨0, by omega⟩
    abNSmul (ccohomAbGrp K 2) (natPow 2 2) (ccohomClass K z) = (ccohomAbGrp K 2).zero ∧
    (∀ s : Nat, s < 2 → abNSmul (ccohomAbGrp K 2) (natPow 2 s) (ccohomClass K z) ≠ (ccohomAbGrp K 2).zero) ∧
    (∀ s : Nat, s < 2 → IsBocksteinZr K 2 s (2 - 1) w) ∧
    (∀ s : Nat, s < 2 → ∃ y : K.C 2,
      (K.dIn 2).toFun w = abNSmul (K.ab 2) (natPow 2 s) y ∧ IsModPMult K 2 2 y) ∧
    IsBocksteinZr K 2 2 (2 - 1) w ∧
    ¬ IsBocksteinBr K 2 2 2 z.val ∧
    IsBocksteinBr K 2 (2 + 1) 2 z.val :=
  extendedSNF_bockstein_pr_torsion diag4_8_extended_snf (p := 2) (r := 2) (k := 0)
    (by omega) (by omega) (by omega) (by omega) (by decide)

/-- Live `8 = 2^3` witness: survives `E_1, E_2`, exact order `8`, dies on `E_3`! -/
theorem h3_8_p2_live_bockstein_r3 :
    let K := twoTermComplex (toDense (m := 2) (n := 2) diag4_8_Mat)
    let z : CCocycle K 2 := ⟨fun i => toDense (m := 2) (n := 2) eye2Mat i ⟨1, by omega⟩, rfl⟩
    let w : K.C (2 - 1) := fun j => toDense (m := 2) (n := 2) eye2Mat j ⟨1, by omega⟩
    abNSmul (ccohomAbGrp K 2) (natPow 2 3) (ccohomClass K z) = (ccohomAbGrp K 2).zero ∧
    (∀ s : Nat, s < 3 → abNSmul (ccohomAbGrp K 2) (natPow 2 s) (ccohomClass K z) ≠ (ccohomAbGrp K 2).zero) ∧
    (∀ s : Nat, s < 3 → IsBocksteinZr K 2 s (2 - 1) w) ∧
    (∀ s : Nat, s < 3 → ∃ y : K.C 2,
      (K.dIn 2).toFun w = abNSmul (K.ab 2) (natPow 2 s) y ∧ IsModPMult K 2 2 y) ∧
    IsBocksteinZr K 2 3 (2 - 1) w ∧
    ¬ IsBocksteinBr K 2 3 2 z.val ∧
    IsBocksteinBr K 2 (3 + 1) 2 z.val :=
  extendedSNF_bockstein_pr_torsion diag4_8_extended_snf (p := 2) (r := 3) (k := 1)
    (by omega) (by omega) (by omega) (by omega) (by decide)

def diag9_27_Mat : SparseMat :=
  .node 0 [(0, 9)] .empty (.node 1 [(1, 27)] .empty .empty)

def diag9_27_ds : BTree Int :=
  .node 0 9 .empty (.node 1 27 .empty .empty)

/-- Verified `2 × 2` `ExtendedSNFCert` for `diag(9, 27)` (`[3^2, 3^3]`). -/
theorem diag9_27_extended_snf :
    ExtendedSNFCert 2 2 2 diag9_27_ds diag9_27_Mat eye2Mat eye2Mat eye2Mat eye2Mat where
  validM := by decide
  validU := by decide
  validUinv := by decide
  validV := by decide
  validVinv := by decide
  snf_diag_valid := by decide
  u_right_inv := by decide
  u_left_inv := by decide
  v_right_inv := by decide
  v_left_inv := by decide
  umv_eq_diag := by decide

/-- Live `9 = 3^2` witness: survives `E_1`, exact order `9`, dies on `E_2`! -/
theorem h4_9_p3_live_bockstein_r2 :
    let K := twoTermComplex (toDense (m := 2) (n := 2) diag9_27_Mat)
    let z : CCocycle K 2 := ⟨fun i => toDense (m := 2) (n := 2) eye2Mat i ⟨0, by omega⟩, rfl⟩
    let w : K.C (2 - 1) := fun j => toDense (m := 2) (n := 2) eye2Mat j ⟨0, by omega⟩
    abNSmul (ccohomAbGrp K 2) (natPow 3 2) (ccohomClass K z) = (ccohomAbGrp K 2).zero ∧
    (∀ s : Nat, s < 2 → abNSmul (ccohomAbGrp K 2) (natPow 3 s) (ccohomClass K z) ≠ (ccohomAbGrp K 2).zero) ∧
    (∀ s : Nat, s < 2 → IsBocksteinZr K 3 s (2 - 1) w) ∧
    (∀ s : Nat, s < 2 → ∃ y : K.C 2,
      (K.dIn 2).toFun w = abNSmul (K.ab 2) (natPow 3 s) y ∧ IsModPMult K 2 3 y) ∧
    IsBocksteinZr K 3 2 (2 - 1) w ∧
    ¬ IsBocksteinBr K 3 2 2 z.val ∧
    IsBocksteinBr K 3 (2 + 1) 2 z.val :=
  extendedSNF_bockstein_pr_torsion diag9_27_extended_snf (p := 3) (r := 2) (k := 0)
    (by omega) (by omega) (by omega) (by omega) (by decide)

/-- Live `27 = 3^3` witness: survives `E_1, E_2`, exact order `27`, dies on `E_3`! -/
theorem h4_27_p3_live_bockstein_r3 :
    let K := twoTermComplex (toDense (m := 2) (n := 2) diag9_27_Mat)
    let z : CCocycle K 2 := ⟨fun i => toDense (m := 2) (n := 2) eye2Mat i ⟨1, by omega⟩, rfl⟩
    let w : K.C (2 - 1) := fun j => toDense (m := 2) (n := 2) eye2Mat j ⟨1, by omega⟩
    abNSmul (ccohomAbGrp K 2) (natPow 3 3) (ccohomClass K z) = (ccohomAbGrp K 2).zero ∧
    (∀ s : Nat, s < 3 → abNSmul (ccohomAbGrp K 2) (natPow 3 s) (ccohomClass K z) ≠ (ccohomAbGrp K 2).zero) ∧
    (∀ s : Nat, s < 3 → IsBocksteinZr K 3 s (2 - 1) w) ∧
    (∀ s : Nat, s < 3 → ∃ y : K.C 2,
      (K.dIn 2).toFun w = abNSmul (K.ab 2) (natPow 3 s) y ∧ IsModPMult K 2 3 y) ∧
    IsBocksteinZr K 3 3 (2 - 1) w ∧
    ¬ IsBocksteinBr K 3 3 2 z.val ∧
    IsBocksteinBr K 3 (3 + 1) 2 z.val :=
  extendedSNF_bockstein_pr_torsion diag9_27_extended_snf (p := 3) (r := 3) (k := 1)
    (by omega) (by omega) (by omega) (by omega) (by decide)

/-- Live `K_3` (`30 × 36`) char-3 Bockstein page-1 witness (`3 = 3^1`, `k = 27`). -/
theorem k3_char3_live_bockstein_r1 :
    let K := twoTermComplex (toDense (m := 30) (n := 36) NilplieCert.K3Char3Cert.d2_neg2_M)
    let z : CCocycle K 2 := ⟨fun i => toDense (m := 30) (n := 30) NilplieCert.K3Char3Cert.d2_neg2_Uinv i ⟨27, by omega⟩, rfl⟩
    let w : K.C (2 - 1) := fun j => toDense (m := 36) (n := 36) NilplieCert.K3Char3Cert.d2_neg2_V j ⟨27, by omega⟩
    abNSmul (ccohomAbGrp K 2) (natPow 3 1) (ccohomClass K z) = (ccohomAbGrp K 2).zero ∧
    (∀ s : Nat, s < 1 → abNSmul (ccohomAbGrp K 2) (natPow 3 s) (ccohomClass K z) ≠ (ccohomAbGrp K 2).zero) ∧
    (∀ s : Nat, s < 1 → IsBocksteinZr K 3 s (2 - 1) w) ∧
    (∀ s : Nat, s < 1 → ∃ y : K.C 2,
      (K.dIn 2).toFun w = abNSmul (K.ab 2) (natPow 3 s) y ∧ IsModPMult K 2 3 y) ∧
    IsBocksteinZr K 3 1 (2 - 1) w ∧
    ¬ IsBocksteinBr K 3 1 2 z.val ∧
    IsBocksteinBr K 3 (1 + 1) 2 z.val :=
  extendedSNF_bockstein_pr_torsion NilplieCert.K3Char3Cert.d2_neg2_extended_snf
    (p := 3) (r := 1) (k := 27) (by omega) (by omega) (by omega) (by omega) (by decide)

/-- Live `K_4` (`226 × 186`) char-3 Bockstein page-1 witness (`3 = 3^1`, `k = 175`). -/
theorem k4_char3_live_bockstein_r1 :
    let K := twoTermComplex (toDense (m := 226) (n := 186) NilplieCert.K4Char3Cert.d2_neg2_M)
    let z : CCocycle K 2 := ⟨fun i => toDense (m := 226) (n := 226) NilplieCert.K4Char3Cert.d2_neg2_Uinv i ⟨175, by omega⟩, rfl⟩
    let w : K.C (2 - 1) := fun j => toDense (m := 186) (n := 186) NilplieCert.K4Char3Cert.d2_neg2_V j ⟨175, by omega⟩
    abNSmul (ccohomAbGrp K 2) (natPow 3 1) (ccohomClass K z) = (ccohomAbGrp K 2).zero ∧
    (∀ s : Nat, s < 1 → abNSmul (ccohomAbGrp K 2) (natPow 3 s) (ccohomClass K z) ≠ (ccohomAbGrp K 2).zero) ∧
    (∀ s : Nat, s < 1 → IsBocksteinZr K 3 s (2 - 1) w) ∧
    (∀ s : Nat, s < 1 → ∃ y : K.C 2,
      (K.dIn 2).toFun w = abNSmul (K.ab 2) (natPow 3 s) y ∧ IsModPMult K 2 3 y) ∧
    IsBocksteinZr K 3 1 (2 - 1) w ∧
    ¬ IsBocksteinBr K 3 1 2 z.val ∧
    IsBocksteinBr K 3 (1 + 1) 2 z.val :=
  extendedSNF_bockstein_pr_torsion NilplieCert.K4Char3Cert.d2_neg2_extended_snf
    (p := 3) (r := 1) (k := 175) (by omega) (by omega) (by omega) (by omega) (by decide)

end NilplieCert.HomologyBridge
