import NilplieCert.Prelude
import NilplieCert.Homology
import NilplieCert.K3Char3Cert
import NilplieCert.K4Char3Cert
import NilplieCert.RefuteQ6ObsZ
import NilplieCert.RefuteQ6ObsF2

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

end NilplieCert.HomologyBridge
