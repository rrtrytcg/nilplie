import NilplieCert.Prelude

/-!
# NilplieCert.K13DvrBlindA4Cert — Universal `Z[1/2]` Certificate for `K_{1,3}` (`dim = 7`)

Zero-dependency pure-kernel Lean 4.36.0 certificate (imports ONLY `NilplieCert.Prelude`)
for the star-graph nilpotent Lie algebra `g = n_{K_{1,3}}` (`dim = 7`, `[0,3]=4`,
`[1,3]=5`, `[2,3]=6`) and the signed 2-cocycle pair:
  * `c1 = -(0,1->1) - (0,2->2) + (0,2->4) + (0,3->3)`
  * `c2 = -(0,1->6) + (0,4->5) + (1,3->1)`

Main theorems (valid over EVERY commutative ring `R` with `(2 : R) ≠ 0`, and with `A_3` /
`t^4` lifts scaled by `2` and `8 = 2^3` so they descend directly to `Z[1/2]` and every
field of characteristic `!= 2`):
  1. `k13_c1_c2_are_cocycles` : `d^2(c1) = 0` and `d^2(c2) = 0` over `Z` (and hence `R`).
  2. `k13_a3_lift_exists`     : exact `A_3 = R[e1,e2]/m^3` lift `(phi20, phi11, phi02)`
                                cleared by `2` (`d^2(2*phi_k) = -2*obs_k`).
  3. `k13_all_lines_t4_lift`  : exact degree-3 polynomial `Z(t)` and degree-4 `Psi(t)`
                                (cleared by `8 = 2^3`) proving EVERY 1-parameter line
                                `c1 + alpha*c2` lifts to `R[t]/(t^4)` uniformly, plus
                                the `c2` line at infinity `(0, 1)` (lifts over `Z`).
  4. `k13_a4_farkas_obstructed` : exact 4-tuple integer Farkas dual `(lam0, lam1, lam2, lam3)`
                                (`nnz = 7`, pairing `M = -2`) with exact integral preimages
                                `(mu0, mu1, mu2)` (`mu_s^T * d^2 = (L^T lam)_s`, `nnz = 11`)
                                proving NO simultaneous `A_4 = R[e1,e2]/m^4` lift exists
                                over ANY commutative ring `R` with `(2 : R) ≠ 0`.

Zero Mathlib, zero forbidden tokens, zero `Classical.choice`.
-/

namespace NilplieCert.K13DvrBlindA4Cert

open NilplieCert

/-! ## Section 1: Minimal Commutative Ring & Linear-Algebra Helpers (Zero Mathlib) -/

/-- Minimal commutative ring signature (zero Mathlib, zero `Classical.choice`). -/
structure CommRingR (R : Type) where
  zero : R
  one  : R
  add  : R → R → R
  neg  : R → R
  mul  : R → R → R
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  add_comm  : ∀ a b, add a b = add b a
  zero_add  : ∀ a, add zero a = a
  add_neg   : ∀ a, add a (neg a) = zero
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  mul_comm  : ∀ a b, mul a b = mul b a
  one_mul   : ∀ a, mul one a = a
  left_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)

private theorem r_add_zero {R : Type} (cr : CommRingR R) (a : R) : cr.add a cr.zero = a := by
  rw [cr.add_comm]; exact cr.zero_add a

private theorem r_neg_zero {R : Type} (cr : CommRingR R) : cr.neg cr.zero = cr.zero := by
  have h := cr.add_neg cr.zero; rw [cr.zero_add] at h; exact h

private theorem r_neg_add {R : Type} (cr : CommRingR R) (a b : R) :
    cr.neg (cr.add a b) = cr.add (cr.neg a) (cr.neg b) := by
  have h : cr.add (cr.add a b) (cr.add (cr.neg a) (cr.neg b)) = cr.zero := by
    rw [cr.add_assoc, ← cr.add_assoc b (cr.neg a), cr.add_comm b (cr.neg a),
        cr.add_assoc (cr.neg a) b, cr.add_neg, r_add_zero cr, cr.add_neg]
  calc cr.neg (cr.add a b)
      = cr.add (cr.neg (cr.add a b)) cr.zero := (r_add_zero cr _).symm
    _ = cr.add (cr.neg (cr.add a b)) (cr.add (cr.add a b) (cr.add (cr.neg a) (cr.neg b))) := by rw [h]
    _ = cr.add (cr.add (cr.neg (cr.add a b)) (cr.add a b)) (cr.add (cr.neg a) (cr.neg b)) :=
        (cr.add_assoc _ _ _).symm
    _ = cr.add cr.zero (cr.add (cr.neg a) (cr.neg b)) := by
        rw [cr.add_comm (cr.neg (cr.add a b)), cr.add_neg]
    _ = cr.add (cr.neg a) (cr.neg b) := cr.zero_add _

private theorem r_neg_neg {R : Type} (cr : CommRingR R) (a : R) : cr.neg (cr.neg a) = a := by
  calc cr.neg (cr.neg a)
      = cr.add (cr.neg (cr.neg a)) cr.zero := (r_add_zero cr _).symm
    _ = cr.add (cr.neg (cr.neg a)) (cr.add (cr.neg a) a) := by rw [cr.add_comm (cr.neg a), cr.add_neg]
    _ = cr.add (cr.add (cr.neg (cr.neg a)) (cr.neg a)) a := (cr.add_assoc _ _ _).symm
    _ = cr.add cr.zero a := by rw [cr.add_comm (cr.neg (cr.neg a)), cr.add_neg]
    _ = a := cr.zero_add _

private theorem r_mul_zero {R : Type} (cr : CommRingR R) (a : R) : cr.mul a cr.zero = cr.zero := by
  have h := cr.left_distrib a cr.zero cr.zero
  rw [cr.zero_add] at h
  have h2 := congrArg (fun x => cr.add (cr.neg (cr.mul a cr.zero)) x) h
  rw [cr.add_comm (cr.neg _) _, cr.add_neg, ← cr.add_assoc,
      cr.add_comm (cr.neg _) _, cr.add_neg, cr.zero_add] at h2
  exact h2.symm

private theorem r_zero_mul {R : Type} (cr : CommRingR R) (a : R) : cr.mul cr.zero a = cr.zero := by
  rw [cr.mul_comm]; exact r_mul_zero cr a

private theorem r_mul_neg {R : Type} (cr : CommRingR R) (a b : R) :
    cr.mul a (cr.neg b) = cr.neg (cr.mul a b) := by
  have h : cr.add (cr.mul a b) (cr.mul a (cr.neg b)) = cr.zero := by
    rw [← cr.left_distrib, cr.add_neg, r_mul_zero cr]
  calc cr.mul a (cr.neg b)
      = cr.add cr.zero (cr.mul a (cr.neg b)) := (cr.zero_add _).symm
    _ = cr.add (cr.add (cr.neg (cr.mul a b)) (cr.mul a b)) (cr.mul a (cr.neg b)) := by
        rw [cr.add_comm (cr.neg _), cr.add_neg]
    _ = cr.add (cr.neg (cr.mul a b)) (cr.add (cr.mul a b) (cr.mul a (cr.neg b))) :=
        cr.add_assoc _ _ _
    _ = cr.neg (cr.mul a b) := by rw [h, r_add_zero cr]

private theorem r_neg_mul {R : Type} (cr : CommRingR R) (a b : R) :
    cr.mul (cr.neg a) b = cr.neg (cr.mul a b) := by
  rw [cr.mul_comm, r_mul_neg cr, cr.mul_comm]

private theorem r_right_distrib {R : Type} (cr : CommRingR R) (a b c : R) :
    cr.mul (cr.add a b) c = cr.add (cr.mul a c) (cr.mul b c) := by
  rw [cr.mul_comm, cr.left_distrib, cr.mul_comm c a, cr.mul_comm c b]

private theorem r_add_swap4 {R : Type} (cr : CommRingR R) (a b c d : R) :
    cr.add (cr.add a b) (cr.add c d) = cr.add (cr.add a c) (cr.add b d) := by
  rw [cr.add_assoc, ← cr.add_assoc b c d, cr.add_comm b c, cr.add_assoc c b d, ← cr.add_assoc]

/-- Canonical ring map `Nat → R`. -/
def evalNatR {R : Type} (cr : CommRingR R) : Nat → R
  | 0 => cr.zero
  | k + 1 => cr.add (evalNatR cr k) cr.one

/-- Canonical ring map `Int → R`. -/
def evalIntR {R : Type} (cr : CommRingR R) : Int → R
  | Int.ofNat n => evalNatR cr n
  | Int.negSucc n => cr.neg (evalNatR cr (n + 1))

private theorem evalNatR_add {R : Type} (cr : CommRingR R) (a b : Nat) :
    evalNatR cr (a + b) = cr.add (evalNatR cr a) (evalNatR cr b) := by
  induction b with
  | zero => exact (r_add_zero cr _).symm
  | succ k ih =>
    change cr.add (evalNatR cr (a + k)) cr.one = cr.add (evalNatR cr a) (cr.add (evalNatR cr k) cr.one)
    rw [ih, cr.add_assoc]

private theorem evalNatR_sub {R : Type} (cr : CommRingR R) (a b : Nat) :
    evalIntR cr (Int.subNatNat a b) = cr.add (evalNatR cr a) (cr.neg (evalNatR cr b)) := by
  dsimp only [Int.subNatNat]
  cases h : b - a with
  | zero =>
    have hle : b ≤ a := Nat.le_of_sub_eq_zero h
    have ha : a = (a - b) + b := (Nat.sub_add_cancel hle).symm
    change evalNatR cr (a - b) = cr.add (evalNatR cr a) (cr.neg (evalNatR cr b))
    calc evalNatR cr (a - b)
        = cr.add (evalNatR cr (a - b)) cr.zero := (r_add_zero cr _).symm
      _ = cr.add (evalNatR cr (a - b)) (cr.add (evalNatR cr b) (cr.neg (evalNatR cr b))) := by rw [cr.add_neg]
      _ = cr.add (cr.add (evalNatR cr (a - b)) (evalNatR cr b)) (cr.neg (evalNatR cr b)) := (cr.add_assoc _ _ _).symm
      _ = cr.add (evalNatR cr ((a - b) + b)) (cr.neg (evalNatR cr b)) := by rw [evalNatR_add cr]
      _ = cr.add (evalNatR cr a) (cr.neg (evalNatR cr b)) := by rw [← ha]
  | succ k =>
    have hlt : a < b := Nat.lt_of_sub_eq_succ h
    have hb : b = (k + 1) + a := by rw [← h]; exact (Nat.sub_add_cancel (Nat.le_of_lt hlt)).symm
    change cr.neg (evalNatR cr (k + 1)) = cr.add (evalNatR cr a) (cr.neg (evalNatR cr b))
    rw [hb, evalNatR_add cr (k + 1) a, r_neg_add cr,
        cr.add_comm (cr.neg (evalNatR cr (k + 1))), ← cr.add_assoc, cr.add_neg, cr.zero_add]

theorem evalIntR_zero {R : Type} (cr : CommRingR R) : evalIntR cr 0 = cr.zero := rfl

theorem evalIntR_neg {R : Type} (cr : CommRingR R) (a : Int) :
    evalIntR cr (-a) = cr.neg (evalIntR cr a) := by
  cases a with
  | ofNat n =>
    cases n with
    | zero => exact (r_neg_zero cr).symm
    | succ k => rfl
  | negSucc k => exact (r_neg_neg cr _).symm

theorem evalIntR_add {R : Type} (cr : CommRingR R) (a b : Int) :
    evalIntR cr (a + b) = cr.add (evalIntR cr a) (evalIntR cr b) := by
  cases a with
  | ofNat m =>
    cases b with
    | ofNat n => exact evalNatR_add cr m n
    | negSucc n => exact evalNatR_sub cr m (n + 1)
  | negSucc m =>
    cases b with
    | ofNat n =>
      rw [cr.add_comm]; exact evalNatR_sub cr n (m + 1)
    | negSucc n =>
      have heq : Int.negSucc m + Int.negSucc n = Int.negSucc (m + n + 1) := rfl
      rw [heq]
      change cr.neg (evalNatR cr ((m + n + 1) + 1)) =
        cr.add (cr.neg (evalNatR cr (m + 1))) (cr.neg (evalNatR cr (n + 1)))
      have hmn : (m + n + 1) + 1 = (m + 1) + (n + 1) := by
        rw [Nat.add_assoc m n 1, Nat.add_comm n 1, ← Nat.add_assoc m 1 n, Nat.add_assoc (m + 1) n 1, Nat.add_comm n 1]
      rw [hmn, evalNatR_add cr, r_neg_add cr]

theorem evalIntR_mul {R : Type} (cr : CommRingR R) (a b : Int) :
    evalIntR cr (a * b) = cr.mul (evalIntR cr a) (evalIntR cr b) := by
  have hnn : ∀ m n : Nat, evalNatR cr (m * n) = cr.mul (evalNatR cr m) (evalNatR cr n) := by
    intro m n; induction n with
    | zero => exact (r_mul_zero cr _).symm
    | succ k ih =>
      rw [Nat.mul_succ, evalNatR_add cr, ih]
      dsimp only [evalNatR]
      rw [cr.left_distrib, cr.mul_comm (evalNatR cr m) cr.one, cr.one_mul]
  cases a with
  | ofNat m =>
    cases b with
    | ofNat n => exact hnn m n
    | negSucc n =>
      change evalIntR cr (-(Int.ofNat (m * (n + 1)))) = cr.mul (evalNatR cr m) (cr.neg (evalNatR cr (n + 1)))
      rw [evalIntR_neg cr, r_mul_neg cr]; exact congrArg cr.neg (hnn m (n + 1))
  | negSucc m =>
    cases b with
    | ofNat n =>
      change evalIntR cr (-(Int.ofNat ((m + 1) * n))) = cr.mul (cr.neg (evalNatR cr (m + 1))) (evalNatR cr n)
      rw [evalIntR_neg cr, r_neg_mul cr]; exact congrArg cr.neg (hnn (m + 1) n)
    | negSucc n =>
      change evalNatR cr ((m + 1) * (n + 1)) = cr.mul (cr.neg (evalNatR cr (m + 1))) (cr.neg (evalNatR cr (n + 1)))
      rw [r_neg_mul cr, r_mul_neg cr, r_neg_neg cr]; exact hnn (m + 1) (n + 1)

theorem evalIntR_neg_two {R : Type} (cr : CommRingR R) :
    evalIntR cr (-2) = cr.neg (cr.add cr.one cr.one) := by
  change cr.neg (cr.add (cr.add cr.zero cr.one) cr.one) = cr.neg (cr.add cr.one cr.one)
  rw [cr.zero_add]

/-- Evaluate a sparse integer row against a dense vector `v : Nat → R`. -/
def pairR {R : Type} (cr : CommRingR R) (row : SparseRow) (v : Nat → R) : R :=
  match row with
  | [] => cr.zero
  | (i, c) :: xs => cr.add (cr.mul (evalIntR cr c) (v i)) (pairR cr xs v)

private theorem pairR_add_vec {R : Type} (cr : CommRingR R) (row : SparseRow) (u v : Nat → R) :
    pairR cr row (fun i => cr.add (u i) (v i)) = cr.add (pairR cr row u) (pairR cr row v) := by
  induction row with
  | nil => exact (cr.zero_add _).symm
  | cons hd tl ih =>
    dsimp only [pairR]; rw [cr.left_distrib, ih, r_add_swap4 cr]

private theorem pairR_neg_vec {R : Type} (cr : CommRingR R) (row : SparseRow) (v : Nat → R) :
    pairR cr row (fun i => cr.neg (v i)) = cr.neg (pairR cr row v) := by
  induction row with
  | nil => exact (r_neg_zero cr).symm
  | cons hd tl ih =>
    dsimp only [pairR]; rw [r_mul_neg cr, ih, r_neg_add cr]

private theorem pairR_scale_vec {R : Type} (cr : CommRingR R) (row : SparseRow) (s : R) (v : Nat → R) :
    pairR cr row (fun i => cr.mul s (v i)) = cr.mul s (pairR cr row v) := by
  induction row with
  | nil => exact (r_mul_zero cr _).symm
  | cons hd tl ih =>
    dsimp only [pairR]
    rw [cr.left_distrib, ih, ← cr.mul_assoc, cr.mul_comm (evalIntR cr hd.2) s, cr.mul_assoc]

private theorem pairR_insertEntry {R : Type} (cr : CommRingR R)
    (j : Nat) (c : Int) (row : SparseRow) (v : Nat → R) :
    pairR cr (insertEntry j c row) v =
    cr.add (cr.mul (evalIntR cr c) (v j)) (pairR cr row v) := by
  induction row with
  | nil =>
    dsimp only [insertEntry]
    cases hc : (c == 0) with
    | true =>
      have h0 : c = 0 := eq_of_beq hc
      subst h0; simp only [↓reduceIte, pairR]; rw [evalIntR_zero, r_zero_mul cr, cr.zero_add]
    | false => simp only [Bool.false_eq_true, ↓reduceIte, pairR]
  | cons hd tl ih =>
    rcases hd with ⟨j2, c2⟩
    dsimp only [insertEntry]
    cases heq : (j == j2) with
    | true =>
      have hj : j = j2 := eq_of_beq heq
      subst hj
      change pairR cr (if (c + c2 == 0) = true then tl else (j, c + c2) :: tl) v = _
      cases hs : (c + c2 == 0) with
      | true =>
        have h0 : c + c2 = 0 := eq_of_beq hs
        simp only [↓reduceIte, pairR]
        have he : cr.add (evalIntR cr c) (evalIntR cr c2) = cr.zero := by
          rw [← evalIntR_add cr, h0, evalIntR_zero]
        rw [← cr.add_assoc, ← r_right_distrib cr, he, r_zero_mul cr, cr.zero_add]
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, pairR]
        rw [evalIntR_add cr, r_right_distrib cr, cr.add_assoc]
    | false =>
      change pairR cr (if j < j2 then (if (c == 0) = true then (j2, c2) :: tl else (j, c) :: (j2, c2) :: tl)
                       else (j2, c2) :: insertEntry j c tl) v = _
      by_cases hlt : j < j2
      · simp only [hlt, ↓reduceIte]
        cases hc : (c == 0) with
        | true =>
          have h0 : c = 0 := eq_of_beq hc
          subst h0; simp only [↓reduceIte, pairR]; rw [evalIntR_zero, r_zero_mul cr, cr.zero_add]
        | false => simp only [Bool.false_eq_true, ↓reduceIte, pairR]
      · simp only [hlt, ↓reduceIte]
        dsimp only [pairR]
        rw [ih, ← cr.add_assoc,
            cr.add_comm (cr.mul (evalIntR cr c2) (v j2)) (cr.mul (evalIntR cr c) (v j)),
            cr.add_assoc]

private theorem pairR_addScaledRow {R : Type} (cr : CommRingR R)
    (a : Int) (src acc : SparseRow) (v : Nat → R) :
    pairR cr (addScaledRow a src acc) v =
    cr.add (cr.mul (evalIntR cr a) (pairR cr src v)) (pairR cr acc v) := by
  induction src generalizing acc with
  | nil => dsimp only [addScaledRow, pairR]; rw [r_mul_zero cr, cr.zero_add]
  | cons hd tl ih =>
    rcases hd with ⟨j, c⟩
    dsimp only [addScaledRow]
    rw [ih, pairR_insertEntry cr, evalIntR_mul cr, cr.mul_assoc]
    dsimp only [pairR]; rw [cr.left_distrib, ← cr.add_assoc,
                          cr.add_comm (pairR cr tl v |> cr.mul (evalIntR cr a)), cr.add_assoc]

/-- Exact row-linear-combination `lam^T * M` over `Z` as a sparse row. -/
def vecMatMulZ (lam : SparseRow) (M : SparseMat) : SparseRow :=
  match lam with
  | [] => []
  | (i, c) :: xs => addScaledRow c (M.lookup [] i) (vecMatMulZ xs M)

/-- Fundamental linearity identity: `<lam, M v> = <lam^T M, v>` over every commutative ring `R`. -/
theorem pairR_matMul {R : Type} (cr : CommRingR R)
    (lam : SparseRow) (M : SparseMat) (v : Nat → R) :
    pairR cr lam (fun r => pairR cr (M.lookup [] r) v) =
    pairR cr (vecMatMulZ lam M) v := by
  induction lam with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨i, c⟩
    dsimp only [pairR, vecMatMulZ]
    rw [pairR_addScaledRow cr, ih]

/-- Lift an integer `SparseRow` to a dense vector `Nat → R`. -/
def rowToVecR {R : Type} (cr : CommRingR R) (row : SparseRow) (i : Nat) : R :=
  evalIntR cr (rowGet row i)

private theorem pairR_rowToVecR {R : Type} (cr : CommRingR R) (a b : SparseRow) :
    pairR cr a (rowToVecR cr b) = evalIntR cr (a.foldr (fun (i, c) acc => c * rowGet b i + acc) 0) := by
  induction a with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨i, c⟩
    dsimp only [pairR, List.foldr_cons, rowToVecR]
    rw [evalIntR_add cr, evalIntR_mul cr, ih]

private def dotZ (a b : SparseRow) : Int :=
  a.foldr (fun (i, c) acc => c * rowGet b i + acc) 0

private def addRowZ (a b : SparseRow) : SparseRow :=
  addScaledRow 1 a b

private def subRowZ (a b : SparseRow) : SparseRow :=
  addScaledRow (-1) b a

private def scaleRowZ (s : Int) (a : SparseRow) : SparseRow :=
  addScaledRow s a []

/-- Balanced `O(d)`-depth range check on `[lo, lo + 2^d)`. -/
private def allPow2 (f : Nat → Bool) : Nat → Nat → Bool
  | 0, lo => f lo
  | d + 1, lo => allPow2 f d lo && allPow2 f d (lo + Nat.pow 2 d)

private theorem allPow2_sound (f : Nat → Bool) :
    ∀ (d lo : Nat), allPow2 f d lo = true →
    ∀ r, lo ≤ r → r < lo + Nat.pow 2 d → f r = true
  | 0, lo, h, r, hlo, hhi => by
    have hr : r = lo := by
      change r < lo + 1 at hhi
      exact Nat.le_antisymm (Nat.lt_succ_iff.mp hhi) hlo
    subst hr; exact h
  | d + 1, lo, h, r, hlo, hhi => by
    dsimp only [allPow2] at h
    have h1 : allPow2 f d lo = true := by
      cases hb : allPow2 f d lo <;> simp_all
    have h2 : allPow2 f d (lo + Nat.pow 2 d) = true := by
      cases hb : allPow2 f d (lo + Nat.pow 2 d) <;> simp_all
    have hpow : Nat.pow 2 (d + 1) = Nat.pow 2 d + Nat.pow 2 d := by
      change Nat.pow 2 d * 2 = Nat.pow 2 d + Nat.pow 2 d
      exact Nat.mul_two (Nat.pow 2 d)
    by_cases hm : r < lo + Nat.pow 2 d
    · exact allPow2_sound f d lo h1 r hlo hm
    · exact allPow2_sound f d (lo + Nat.pow 2 d) h2 r (Nat.le_of_not_lt hm)
        (by rwa [hpow, ← Nat.add_assoc] at hhi)

/-- Balanced check over `0..244` (inside `0..255`, depth 8). -/
private def all245 (f : Nat → Bool) : Bool :=
  allPow2 (fun r => if r < 245 then f r else true) 8 0

private theorem all245_sound (f : Nat → Bool) (h : all245 f = true) :
    ∀ r, r < 245 → f r = true := fun r hr => by
  have hs := allPow2_sound (fun k => if k < 245 then f k else true) 8 0 h r
    (Nat.zero_le r) (Nat.lt_trans hr (by decide : 245 < 0 + Nat.pow 2 8))
  rw [ite_eq_left hr] at hs
  exact hs

/-- Verify `∀ r < 245, (M * v)[r] = target[r]` with `O(log 256) = 8` kernel recursion depth. -/
private def matVecEqZ (M : SparseMat) (v target : SparseRow) : Bool :=
  all245 (fun r => dotZ (M.lookup [] r) v == rowGet target r)

/-- Pair `row` with `fun r => evalIntR cr (f r)` equals `evalIntR cr (dotZ row f_row)`. -/
private theorem pairR_eq_of_eq_fn {R : Type} (cr : CommRingR R) (row : SparseRow)
    {u v : Nat → R} (h : ∀ i, u i = v i) : pairR cr row u = pairR cr row v := by
  induction row with
  | nil => rfl
  | cons hd tl ih => dsimp only [pairR]; rw [h hd.1, ih]

private theorem matVecEqZ_sound {R : Type} (cr : CommRingR R)
    (M : SparseMat) (v target : SparseRow)
    (h : matVecEqZ M v target = true) :
    ∀ r, r < 245 → pairR cr (M.lookup [] r) (rowToVecR cr v) = rowToVecR cr target r := fun r hr => by
  rw [pairR_rowToVecR cr, show rowToVecR cr target r = evalIntR cr (rowGet target r) from rfl]
  exact congrArg (evalIntR cr) (eq_of_beq (all245_sound _ h r hr))

/-! ## Section 2: Concrete `K_{1,3}` (`dim = 7`) Operators & Sparse Matrices -/

/-- Exact CE adjoint coboundary `d^2 : C^2(n_{K_{1,3}}, n_{K_{1,3}}) → C^3(...)` (`245 × 147`). -/
def k13_d2 : SparseMat :=
  (.node 122 [] (.node 61 [] (.node 30 [] (.node 15 [] (.node 7 [(28, 1), (56, (-1))] (.node 3 [] (.node 1 [] (.node 0 [] .empty .empty) (.node 2 [] .empty .empty)) (.node 5 [(10, (-1))] (.node 4 [(45, 1)] .empty .empty) (.node 6 [(3, 1)] .empty .empty))) (.node 11 [(0, (-1)), (32, 1), (52, 1), (60, (-1))] (.node 9 [(30, 1), (58, (-1))] (.node 8 [(29, 1), (57, (-1))] .empty .empty) (.node 10 [(31, 1), (59, (-1))] .empty .empty)) (.node 13 [(2, (-1)), (34, 1), (62, (-1))] (.node 12 [(1, (-1)), (17, (-1)), (33, 1), (61, (-1))] .empty .empty) (.node 14 [] .empty .empty)))) (.node 23 [] (.node 19 [(24, (-1))] (.node 17 [] (.node 16 [] .empty .empty) (.node 18 [(59, 1)] .empty .empty)) (.node 21 [] (.node 20 [] .empty .empty) (.node 22 [] .empty .empty))) (.node 27 [] (.node 25 [(66, 1)] (.node 24 [] .empty .empty) (.node 26 [(31, (-1))] .empty .empty)) (.node 29 [] (.node 28 [] .empty .empty) .empty)))) (.node 46 [(87, 1)] (.node 38 [(38, 1), (87, (-1))] (.node 34 [] (.node 32 [(73, 1)] (.node 31 [] .empty .empty) (.node 33 [(38, (-1))] .empty .empty)) (.node 36 [(36, 1), (85, (-1))] (.node 35 [(35, 1), (84, (-1))] .empty .empty) (.node 37 [(37, 1), (86, (-1))] .empty .empty))) (.node 42 [] (.node 40 [(8, (-1)), (40, 1), (89, (-1))] (.node 39 [(7, (-1)), (39, 1), (80, 1), (88, (-1))] .empty .empty) (.node 41 [(9, (-1)), (17, (-1)), (41, 1), (90, (-1))] .empty .empty)) (.node 44 [] (.node 43 [] .empty .empty) (.node 45 [] .empty .empty)))) (.node 54 [] (.node 50 [] (.node 48 [(24, (-1))] (.node 47 [] .empty .empty) (.node 49 [] .empty .empty)) (.node 52 [] (.node 51 [] .empty .empty) (.node 53 [(94, 1)] .empty .empty))) (.node 58 [] (.node 56 [] (.node 55 [(31, (-1))] .empty .empty) (.node 57 [] .empty .empty)) (.node 60 [(101, 1)] (.node 59 [] .empty .empty) .empty))))) (.node 92 [] (.node 77 [(133, (-1))] (.node 69 [(23, 1)] (.node 65 [] (.node 63 [] (.node 62 [(38, (-1))] .empty .empty) (.node 64 [] .empty .empty)) (.node 67 [(21, 1), (108, 1)] (.node 66 [] .empty .empty) (.node 68 [(22, 1)] .empty .empty))) (.node 73 [(129, (-1))] (.node 71 [(127, (-1))] (.node 70 [(126, (-1))] .empty .empty) (.node 72 [(128, (-1))] .empty .empty)) (.node 75 [(29, 1), (131, (-1))] (.node 74 [(28, 1), (115, 1), (130, (-1))] .empty .empty) (.node 76 [(30, 1), (132, (-1))] .empty .empty)))) (.node 85 [] (.node 81 [(35, 1), (122, 1), (137, (-1))] (.node 79 [(135, (-1))] (.node 78 [(134, (-1))] .empty .empty) (.node 80 [(136, (-1))] .empty .empty)) (.node 83 [(37, 1), (139, (-1))] (.node 82 [(36, 1), (138, (-1))] .empty .empty) (.node 84 [] .empty .empty))) (.node 89 [] (.node 87 [] (.node 86 [] .empty .empty) (.node 88 [(129, 1)] .empty .empty)) (.node 91 [] (.node 90 [] .empty .empty) .empty)))) (.node 107 [(72, 1), (93, (-1))] (.node 100 [] (.node 96 [] (.node 94 [] (.node 93 [] .empty .empty) (.node 95 [(136, 1)] .empty .empty)) (.node 98 [] (.node 97 [] .empty .empty) (.node 99 [] .empty .empty))) (.node 104 [] (.node 102 [(143, 1)] (.node 101 [] .empty .empty) (.node 103 [] .empty .empty)) (.node 106 [(71, 1), (92, (-1))] (.node 105 [(70, 1), (91, (-1))] .empty .empty) .empty))) (.node 115 [] (.node 111 [(44, (-1)), (52, (-1)), (76, 1), (97, (-1))] (.node 109 [(42, (-1)), (74, 1), (95, (-1))] (.node 108 [(73, 1), (94, (-1))] .empty .empty) (.node 110 [(43, (-1)), (75, 1), (80, 1), (96, (-1))] .empty .empty)) (.node 113 [] (.node 112 [] .empty .empty) (.node 114 [] .empty .empty))) (.node 119 [] (.node 117 [(87, 1)] (.node 116 [] .empty .empty) (.node 118 [(59, (-1))] .empty .empty)) (.node 121 [] (.node 120 [] .empty .empty) .empty)))))) (.node 184 [(142, 1)] (.node 153 [(72, 1), (146, (-1))] (.node 138 [(57, 1), (108, 1), (131, 1)] (.node 130 [] (.node 126 [] (.node 124 [(94, 1)] (.node 123 [] .empty .empty) (.node 125 [(66, (-1))] .empty .empty)) (.node 128 [] (.node 127 [] .empty .empty) (.node 129 [] .empty .empty))) (.node 134 [(127, 1)] (.node 132 [(73, (-1))] (.node 131 [(101, 1)] .empty .empty) (.node 133 [(126, 1)] .empty .empty)) (.node 136 [(129, 1)] (.node 135 [(128, 1)] .empty .empty) (.node 137 [(56, 1), (130, 1)] .empty .empty)))) (.node 146 [(65, 1)] (.node 142 [] (.node 140 [] (.node 139 [(58, 1), (132, 1)] .empty .empty) (.node 141 [] .empty .empty)) (.node 144 [(63, 1)] (.node 143 [] .empty .empty) (.node 145 [(64, 1), (115, 1)] .empty .empty))) (.node 150 [(143, (-1))] (.node 148 [(141, (-1))] (.node 147 [(140, (-1))] .empty .empty) (.node 149 [(142, (-1))] .empty .empty)) (.node 152 [(71, 1), (122, 1), (145, (-1))] (.node 151 [(70, 1), (144, (-1))] .empty .empty) .empty)))) (.node 169 [] (.node 161 [] (.node 157 [] (.node 155 [] (.node 154 [] .empty .empty) (.node 156 [] .empty .empty)) (.node 159 [(129, 1)] (.node 158 [] .empty .empty) (.node 160 [] .empty .empty))) (.node 165 [] (.node 163 [] (.node 162 [] .empty .empty) (.node 164 [] .empty .empty)) (.node 167 [] (.node 166 [(136, 1)] .empty .empty) (.node 168 [] .empty .empty)))) (.node 177 [(135, 1)] (.node 173 [(143, 1)] (.node 171 [] (.node 170 [] .empty .empty) (.node 172 [] .empty .empty)) (.node 175 [(133, 1)] (.node 174 [] .empty .empty) (.node 176 [(134, 1)] .empty .empty))) (.node 181 [(86, 1), (108, 1), (139, 1)] (.node 179 [(84, 1), (137, 1)] (.node 178 [(136, 1)] .empty .empty) (.node 180 [(85, 1), (138, 1)] .empty .empty)) (.node 183 [(141, 1)] (.node 182 [(140, 1)] .empty .empty) .empty))))) (.node 215 [] (.node 200 [] (.node 192 [] (.node 188 [(93, 1), (115, 1), (146, 1)] (.node 186 [(91, 1), (144, 1)] (.node 185 [(143, 1)] .empty .empty) (.node 187 [(92, 1), (145, 1)] .empty .empty)) (.node 190 [] (.node 189 [] .empty .empty) (.node 191 [] .empty .empty))) (.node 196 [] (.node 194 [(99, 1)] (.node 193 [(98, 1)] .empty .empty) (.node 195 [(100, 1), (122, 1)] .empty .empty)) (.node 198 [] (.node 197 [] .empty .empty) (.node 199 [] .empty .empty)))) (.node 208 [] (.node 204 [] (.node 202 [(129, 1)] (.node 201 [] .empty .empty) (.node 203 [] .empty .empty)) (.node 206 [] (.node 205 [] .empty .empty) (.node 207 [] .empty .empty))) (.node 212 [] (.node 210 [] (.node 209 [(136, 1)] .empty .empty) (.node 211 [] .empty .empty)) (.node 214 [] (.node 213 [] .empty .empty) .empty)))) (.node 230 [(135, (-1))] (.node 223 [(128, (-1))] (.node 219 [] (.node 217 [] (.node 216 [(143, 1)] .empty .empty) (.node 218 [] .empty .empty)) (.node 221 [(126, (-1))] (.node 220 [] .empty .empty) (.node 222 [(127, (-1))] .empty .empty))) (.node 227 [] (.node 225 [] (.node 224 [] .empty .empty) (.node 226 [] .empty .empty)) (.node 229 [(134, (-1))] (.node 228 [(133, (-1))] .empty .empty) .empty))) (.node 238 [] (.node 234 [] (.node 232 [] (.node 231 [] .empty .empty) (.node 233 [] .empty .empty)) (.node 236 [(141, (-1))] (.node 235 [(140, (-1))] .empty .empty) (.node 237 [(142, (-1))] .empty .empty))) (.node 242 [] (.node 240 [] (.node 239 [] .empty .empty) (.node 241 [] .empty .empty)) (.node 244 [] (.node 243 [] .empty .empty) .empty)))))))

/-- Exact Nijenhuis–Richardson operator `v ↦ [c1, v]_NR` (`245 × 147`). -/
def k13_nr1 : SparseMat :=
  (.node 122 [] (.node 61 [(103, (-1)), (138, 1)] (.node 30 [] (.node 15 [(21, 1)] (.node 7 [] (.node 3 [(45, (-3)), (59, 1)] (.node 1 [(7, 1), (43, (-1)), (57, 1)] (.node 0 [(42, (-2)), (56, 1)] .empty .empty) (.node 2 [(0, (-1)), (44, (-1)), (58, 1)] .empty .empty)) (.node 5 [(47, (-2)), (61, 1)] (.node 4 [(0, 1), (44, (-1)), (46, (-2)), (60, 1)] .empty .empty) (.node 6 [(48, (-2)), (62, 1)] .empty .empty))) (.node 11 [(51, (-1))] (.node 9 [(51, 1)] (.node 8 [(14, 1), (50, 1)] .empty .empty) (.node 10 [(0, 1), (52, (-1))] .empty .empty)) (.node 13 [] (.node 12 [] .empty .empty) (.node 14 [(56, (-1))] .empty .empty)))) (.node 23 [] (.node 19 [(61, (-1))] (.node 17 [(59, (-2))] (.node 16 [] .empty .empty) (.node 18 [(58, (-1)), (60, (-1))] .empty .empty)) (.node 21 [(63, (-1))] (.node 20 [(62, (-1))] .empty .empty) (.node 22 [(28, 1)] .empty .empty))) (.node 27 [(69, (-1))] (.node 25 [(65, (-1)), (67, (-1))] (.node 24 [(66, (-2))] .empty .empty) (.node 26 [(68, (-1))] .empty .empty)) (.node 29 [(35, 1)] (.node 28 [(70, (-1))] .empty .empty) .empty)))) (.node 46 [(21, (-1)), (86, (-1)), (88, (-1))] (.node 38 [(7, 1), (80, (-1)), (108, (-1))] (.node 34 [(76, (-1))] (.node 32 [(72, (-1)), (74, (-1))] (.node 31 [(73, (-2))] .empty .empty) (.node 33 [(75, (-1))] .empty .empty)) (.node 36 [(78, 1), (106, (-1))] (.node 35 [(105, (-1))] .empty .empty) (.node 37 [(14, 1), (79, 1), (107, (-1))] .empty .empty))) (.node 42 [(84, (-1))] (.node 40 [(110, (-1))] (.node 39 [(14, (-1)), (79, (-1)), (109, (-1))] .empty .empty) (.node 41 [(111, (-1))] .empty .empty)) (.node 44 [(21, 1)] (.node 43 [] .empty .empty) (.node 45 [(87, (-2))] .empty .empty)))) (.node 54 [(96, (-1)), (131, 1)] (.node 50 [(127, 1)] (.node 48 [(90, (-1))] (.node 47 [(89, (-1))] .empty .empty) (.node 49 [(91, (-1)), (126, 1)] .empty .empty)) (.node 52 [(94, (-2)), (129, 1)] (.node 51 [(28, 1), (128, 1)] .empty .empty) (.node 53 [(28, (-1)), (93, (-1)), (95, (-1)), (130, 1)] .empty .empty))) (.node 58 [(35, 1), (135, 1)] (.node 56 [(98, (-1)), (133, 1)] (.node 55 [(97, (-1)), (132, 1)] .empty .empty) (.node 57 [(134, 1)] .empty .empty)) (.node 60 [(35, (-1)), (100, (-1)), (102, (-1)), (137, 1)] (.node 59 [(101, (-2)), (136, 1)] .empty .empty) .empty))))) (.node 92 [(134, 1)] (.node 77 [(119, 1)] (.node 69 [(111, 1)] (.node 65 [(107, 2)] (.node 63 [(105, 1)] (.node 62 [(104, (-1)), (139, 1)] .empty .empty) (.node 64 [(106, 2)] .empty .empty)) (.node 67 [(107, (-1)), (109, 1)] (.node 66 [(21, (-1))] .empty .empty) (.node 68 [(110, 1)] .empty .empty))) (.node 73 [(28, (-1))] (.node 71 [(113, 2)] (.node 70 [(112, 1)] .empty .empty) (.node 72 [(114, 2)] .empty .empty)) (.node 75 [(117, 1)] (.node 74 [(114, (-1)), (116, 1)] .empty .empty) (.node 76 [(118, 1)] .empty .empty)))) (.node 85 [(127, 1)] (.node 81 [(121, (-1)), (123, 1)] (.node 79 [(121, 2)] (.node 78 [(120, 2)] .empty .empty) (.node 80 [(35, (-1))] .empty .empty)) (.node 83 [(125, 1)] (.node 82 [(124, 1)] .empty .empty) (.node 84 [] .empty .empty))) (.node 89 [] (.node 87 [(129, (-1))] (.node 86 [(128, 1)] .empty .empty) (.node 88 [(128, (-1))] .empty .empty)) (.node 91 [] (.node 90 [] .empty .empty) .empty)))) (.node 107 [(49, 1)] (.node 100 [(142, 1)] (.node 96 [] (.node 94 [(136, (-1))] (.node 93 [(135, 1)] .empty .empty) (.node 95 [(135, (-1))] .empty .empty)) (.node 98 [] (.node 97 [] .empty .empty) (.node 99 [(141, 1)] .empty .empty))) (.node 104 [] (.node 102 [(142, (-1))] (.node 101 [(143, (-1))] .empty .empty) (.node 103 [] .empty .empty)) (.node 106 [(77, (-1))] (.node 105 [] .empty .empty) .empty))) (.node 115 [] (.node 111 [] (.node 109 [(49, (-1))] (.node 108 [(42, 1)] .empty .empty) (.node 110 [] .empty .empty)) (.node 113 [(84, (-1))] (.node 112 [] .empty .empty) (.node 114 [(56, 1)] .empty .empty))) (.node 119 [] (.node 117 [] (.node 116 [(56, (-1))] .empty .empty) (.node 118 [] .empty .empty)) (.node 121 [(63, 1)] (.node 120 [(91, (-1))] .empty .empty) .empty)))))) (.node 184 [(112, (-1))] (.node 153 [] (.node 138 [] (.node 130 [(70, (-1))] (.node 126 [] (.node 124 [] (.node 123 [(63, (-1))] .empty .empty) (.node 125 [] .empty .empty)) (.node 128 [(70, 1)] (.node 127 [(98, (-1))] .empty .empty) (.node 129 [] .empty .empty))) (.node 134 [(105, (-1))] (.node 132 [] (.node 131 [] .empty .empty) (.node 133 [] .empty .empty)) (.node 136 [(56, (-1))] (.node 135 [] .empty .empty) (.node 137 [] .empty .empty)))) (.node 146 [] (.node 142 [] (.node 140 [] (.node 139 [] .empty .empty) (.node 141 [(112, (-1))] .empty .empty)) (.node 144 [] (.node 143 [(63, (-1))] .empty .empty) (.node 145 [] .empty .empty))) (.node 150 [(70, (-1))] (.node 148 [(119, (-1))] (.node 147 [] .empty .empty) (.node 149 [] .empty .empty)) (.node 152 [] (.node 151 [] .empty .empty) .empty)))) (.node 169 [(140, (-1))] (.node 161 [] (.node 157 [] (.node 155 [(126, (-1))] (.node 154 [] .empty .empty) (.node 156 [] .empty .empty)) (.node 159 [] (.node 158 [] .empty .empty) (.node 160 [] .empty .empty))) (.node 165 [] (.node 163 [] (.node 162 [(133, (-1))] .empty .empty) (.node 164 [] .empty .empty)) (.node 167 [] (.node 166 [] .empty .empty) (.node 168 [] .empty .empty)))) (.node 177 [(105, (-1))] (.node 173 [] (.node 171 [] (.node 170 [] .empty .empty) (.node 172 [] .empty .empty)) (.node 175 [] (.node 174 [] .empty .empty) (.node 176 [] .empty .empty))) (.node 181 [] (.node 179 [(105, 1)] (.node 178 [(84, (-1))] .empty .empty) (.node 180 [] .empty .empty)) (.node 183 [] (.node 182 [] .empty .empty) .empty))))) (.node 215 [] (.node 200 [(126, 1)] (.node 192 [(98, (-1))] (.node 188 [] (.node 186 [(112, 1)] (.node 185 [(91, (-1))] .empty .empty) (.node 187 [] .empty .empty)) (.node 190 [] (.node 189 [] .empty .empty) (.node 191 [(119, (-1))] .empty .empty))) (.node 196 [] (.node 194 [] (.node 193 [(119, 1)] .empty .empty) (.node 195 [] .empty .empty)) (.node 198 [(126, (-1))] (.node 197 [] .empty .empty) (.node 199 [] .empty .empty)))) (.node 208 [] (.node 204 [] (.node 202 [] (.node 201 [] .empty .empty) (.node 203 [] .empty .empty)) (.node 206 [] (.node 205 [(133, (-1))] .empty .empty) (.node 207 [(133, 1)] .empty .empty))) (.node 212 [(140, (-1))] (.node 210 [] (.node 209 [] .empty .empty) (.node 211 [] .empty .empty)) (.node 214 [(140, 1)] (.node 213 [] .empty .empty) .empty)))) (.node 230 [] (.node 223 [] (.node 219 [] (.node 217 [] (.node 216 [] .empty .empty) (.node 218 [] .empty .empty)) (.node 221 [] (.node 220 [(126, 1)] .empty .empty) (.node 222 [] .empty .empty))) (.node 227 [(133, 1)] (.node 225 [] (.node 224 [] .empty .empty) (.node 226 [] .empty .empty)) (.node 229 [] (.node 228 [] .empty .empty) .empty))) (.node 238 [] (.node 234 [(140, 1)] (.node 232 [] (.node 231 [] .empty .empty) (.node 233 [] .empty .empty)) (.node 236 [] (.node 235 [] .empty .empty) (.node 237 [] .empty .empty))) (.node 242 [] (.node 240 [] (.node 239 [] .empty .empty) (.node 241 [] .empty .empty)) (.node 244 [] (.node 243 [] .empty .empty) .empty)))))))

/-- Exact Nijenhuis–Richardson operator `v ↦ [c2, v]_NR` (`245 × 147`). -/
def k13_nr2 : SparseMat :=
  (.node 122 [] (.node 61 [(102, (-1))] (.node 30 [] (.node 15 [(24, 1), (64, 1), (134, 1)] (.node 7 [(0, (-1)), (119, 1)] (.node 3 [(101, 1)] (.node 1 [(10, 1), (99, 1)] (.node 0 [(98, 1)] .empty .empty) (.node 2 [(100, 1)] .empty .empty)) (.node 5 [(46, (-1)), (103, 1)] (.node 4 [(102, 1)] .empty .empty) (.node 6 [(7, 1), (43, 1), (104, 1)] .empty .empty))) (.node 11 [(4, (-1)), (123, 1)] (.node 9 [(2, (-1)), (121, 1)] (.node 8 [(17, 1), (120, 1)] .empty .empty) (.node 10 [(3, (-1)), (122, 1)] .empty .empty)) (.node 13 [(6, (-1)), (14, 1), (50, 1), (125, 1)] (.node 12 [(5, (-1)), (53, (-1)), (124, 1)] .empty .empty) (.node 14 [(63, 1), (133, 1)] .empty .empty)))) (.node 23 [(142, 1)] (.node 19 [(0, 1), (60, (-1)), (68, 1), (138, 1)] (.node 17 [(66, 1), (136, 1)] (.node 16 [(65, 1), (135, 1)] .empty .empty) (.node 18 [(67, 1), (137, 1)] .empty .empty)) (.node 21 [(140, 1)] (.node 20 [(21, 1), (57, 1), (69, 1), (139, 1)] .empty .empty) (.node 22 [(31, 1), (141, 1)] .empty .empty))) (.node 27 [(28, 1), (64, 1), (146, 1)] (.node 25 [(144, 1)] (.node 24 [(143, 1)] .empty .empty) (.node 26 [(67, (-1)), (145, 1)] .empty .empty)) (.node 29 [(38, 1)] (.node 28 [] .empty .empty) .empty)))) (.node 46 [(95, 1)] (.node 38 [] (.node 34 [(35, 1), (71, 1)] (.node 32 [] (.node 31 [] .empty .empty) (.node 33 [(74, (-1))] .empty .empty)) (.node 36 [(8, 1)] (.node 35 [] .empty .empty) (.node 37 [] .empty .empty))) (.node 42 [(91, 1)] (.node 40 [(81, (-1))] (.node 39 [] .empty .empty) (.node 41 [(78, 1)] .empty .empty)) (.node 44 [(93, 1)] (.node 43 [(92, 1)] .empty .empty) (.node 45 [(94, 1)] .empty .empty)))) (.node 54 [(95, (-1))] (.node 50 [] (.node 48 [(85, 1), (97, 1)] (.node 47 [(7, 1), (88, (-1)), (96, 1)] .empty .empty) (.node 49 [] .empty .empty)) (.node 52 [] (.node 51 [] .empty .empty) (.node 53 [] .empty .empty))) (.node 58 [] (.node 56 [] (.node 55 [(92, 1)] .empty .empty) (.node 57 [] .empty .empty)) (.node 60 [] (.node 59 [] .empty .empty) .empty))))) (.node 92 [(141, 1)] (.node 77 [] (.node 69 [(106, 1), (118, 1)] (.node 65 [(114, 1)] (.node 63 [(112, 1)] (.node 62 [(99, 1)] .empty .empty) (.node 64 [(22, (-1)), (113, 1)] .empty .empty)) (.node 67 [(116, 1)] (.node 66 [(115, 1)] .empty .empty) (.node 68 [(14, 1), (109, (-1)), (117, 1)] .empty .empty))) (.node 73 [] (.node 71 [(29, (-1))] (.node 70 [] .empty .empty) (.node 72 [] .empty .empty)) (.node 75 [(116, (-1))] (.node 74 [] .empty .empty) (.node 76 [(113, 1)] .empty .empty)))) (.node 85 [] (.node 81 [] (.node 79 [] (.node 78 [(36, (-1))] .empty .empty) (.node 80 [] .empty .empty)) (.node 83 [(120, 1)] (.node 82 [(123, (-1))] .empty .empty) (.node 84 [] .empty .empty))) (.node 89 [(28, (-1)), (130, (-1))] (.node 87 [] (.node 86 [] .empty .empty) (.node 88 [] .empty .empty)) (.node 91 [(140, 1)] (.node 90 [(127, 1)] .empty .empty) .empty)))) (.node 107 [(44, (-1))] (.node 100 [] (.node 96 [(35, (-1)), (137, (-1)), (145, 1)] (.node 94 [(143, 1)] (.node 93 [(142, 1)] .empty .empty) (.node 95 [(144, 1)] .empty .empty)) (.node 98 [] (.node 97 [(134, 1), (146, 1)] .empty .empty) (.node 99 [] .empty .empty))) (.node 104 [(141, 1)] (.node 102 [] (.node 101 [] .empty .empty) (.node 103 [(144, (-1))] .empty .empty)) (.node 106 [(80, (-1))] (.node 105 [(42, (-1))] .empty .empty) .empty))) (.node 115 [] (.node 111 [(48, (-1)), (77, (-1))] (.node 109 [(46, (-1))] (.node 108 [(45, (-1))] .empty .empty) (.node 110 [(47, (-1))] .empty .empty)) (.node 113 [(87, (-1))] (.node 112 [] .empty .empty) (.node 114 [] .empty .empty))) (.node 119 [] (.node 117 [(42, 1)] (.node 116 [] .empty .empty) (.node 118 [(84, (-1))] .empty .empty)) (.node 121 [] (.node 120 [(94, (-1))] .empty .empty) .empty)))))) (.node 184 [] (.node 153 [(76, 1), (119, (-1))] (.node 138 [(49, 1), (61, 1)] (.node 130 [] (.node 126 [] (.node 124 [] (.node 123 [] .empty .empty) (.node 125 [(91, (-1))] .empty .empty)) (.node 128 [] (.node 127 [(101, (-1))] .empty .empty) (.node 129 [] .empty .empty))) (.node 134 [(108, (-1))] (.node 132 [(98, (-1))] (.node 131 [] .empty .empty) (.node 133 [(56, 1)] .empty .empty)) (.node 136 [(59, 1)] (.node 135 [(58, 1)] .empty .empty) (.node 137 [(60, 1)] .empty .empty)))) (.node 146 [(69, 1), (112, (-1))] (.node 142 [(65, 1)] (.node 140 [(63, 1)] (.node 139 [(62, 1), (105, (-1))] .empty .empty) (.node 141 [(115, (-1))] .empty .empty)) (.node 144 [(67, 1)] (.node 143 [(66, 1)] .empty .empty) (.node 145 [(68, 1)] .empty .empty))) (.node 150 [(73, 1)] (.node 148 [(122, (-1))] (.node 147 [(70, 1)] .empty .empty) (.node 149 [(72, 1)] .empty .empty)) (.node 152 [(75, 1)] (.node 151 [(74, 1)] .empty .empty) .empty)))) (.node 169 [(143, (-1))] (.node 161 [] (.node 157 [] (.node 155 [(129, (-1))] (.node 154 [] .empty .empty) (.node 156 [] .empty .empty)) (.node 159 [(63, (-1))] (.node 158 [] .empty .empty) (.node 160 [(126, (-1))] .empty .empty))) (.node 165 [] (.node 163 [] (.node 162 [(136, (-1))] .empty .empty) (.node 164 [] .empty .empty)) (.node 167 [(133, (-1))] (.node 166 [(70, (-1))] .empty .empty) (.node 168 [] .empty .empty)))) (.node 177 [] (.node 173 [] (.node 171 [] (.node 170 [] .empty .empty) (.node 172 [] .empty .empty)) (.node 175 [] (.node 174 [(140, (-1))] .empty .empty) (.node 176 [(85, (-1))] .empty .empty))) (.node 181 [] (.node 179 [] (.node 178 [] .empty .empty) (.node 180 [(77, 1)] .empty .empty)) (.node 183 [(92, (-1))] (.node 182 [] .empty .empty) .empty))))) (.node 215 [] (.node 200 [] (.node 192 [] (.node 188 [] (.node 186 [] (.node 185 [] .empty .empty) (.node 187 [] .empty .empty)) (.node 190 [(99, (-1))] (.node 189 [] .empty .empty) (.node 191 [] .empty .empty))) (.node 196 [] (.node 194 [] (.node 193 [] .empty .empty) (.node 195 [] .empty .empty)) (.node 198 [] (.node 197 [] .empty .empty) (.node 199 [] .empty .empty)))) (.node 208 [(98, (-1))] (.node 204 [] (.node 202 [] (.node 201 [(91, (-1))] .empty .empty) (.node 203 [] .empty .empty)) (.node 206 [] (.node 205 [] .empty .empty) (.node 207 [] .empty .empty))) (.node 212 [] (.node 210 [] (.node 209 [] .empty .empty) (.node 211 [] .empty .empty)) (.node 214 [] (.node 213 [] .empty .empty) .empty)))) (.node 230 [] (.node 223 [] (.node 219 [] (.node 217 [] (.node 216 [] .empty .empty) (.node 218 [(127, 1)] .empty .empty)) (.node 221 [] (.node 220 [] .empty .empty) (.node 222 [(112, (-1))] .empty .empty))) (.node 227 [] (.node 225 [(134, 1)] (.node 224 [] .empty .empty) (.node 226 [] .empty .empty)) (.node 229 [(119, (-1))] (.node 228 [] .empty .empty) .empty))) (.node 238 [] (.node 234 [] (.node 232 [(141, 1)] (.node 231 [] .empty .empty) (.node 233 [] .empty .empty)) (.node 236 [] (.node 235 [] .empty .empty) (.node 237 [] .empty .empty))) (.node 242 [] (.node 240 [] (.node 239 [] .empty .empty) (.node 241 [] .empty .empty)) (.node 244 [] (.node 243 [(140, 1)] .empty .empty) .empty)))))))

/-! ## Section 3: Exact `K_{1,3}` Cocycles, `A_3` Lifts, Polynomial `t^4` Lift & Farkas Dual -/

/-- Signed 2-cocycle `c1 = -(0,1->1) - (0,2->2) + (0,2->4) + (0,3->3)`. -/
def k13_c1 : SparseRow := [(1, (-1)), (9, (-1)), (11, 1), (17, 1)]

/-- Signed 2-cocycle `c2 = -(0,1->6) + (0,4->5) + (1,3->1)`. -/
def k13_c2 : SparseRow := [(6, (-1)), (26, 1), (50, 1)]

/-- Exact `2 * Sq(c1)` (= 0 identically), `2 * [c1, c2]_NR`, and `2 * Sq(c2)`. -/
def k13_sq1 : SparseRow := []
def k13_nr12 : SparseRow := [(8, 1)]
def k13_sq2 : SparseRow := [(13, 1)]

/-- Exact `2`-cleared `A_3` lift `(2*phi20, 2*phi11, 2*phi02)`. -/
def k13_phi20_2 : SparseRow := []
def k13_phi11_2 : SparseRow := [(29, (-1)), (57, 1), (131, (-1))]
def k13_phi02_2 : SparseRow := [(2, 2)]

/-- Exact cubic obstructions `Obs_k(2*phi)` (`k ∈ {30, 21, 12, 03}`). -/
def k13_obs30 : SparseRow := []
def k13_obs21 : SparseRow := [(1, 1), (54, (-1))]
def k13_obs12 : SparseRow := [(20, 1), (71, 1)]
def k13_obs03 : SparseRow := [(9, (-2))]

/-- Exact degree-3 polynomial 2-cocycle correction `Z(t) = z0 + z1*t + z2*t^2 + z3*t^3` (cleared by `S = 8`). -/
def k13_z0 : SparseRow := []
def k13_z1 : SparseRow := [(43, 4), (96, (-4))]
def k13_z2 : SparseRow := [(2, (-1)), (8, 1), (34, 3), (40, (-3)), (62, 4), (89, (-4)), (113, (-2))]
def k13_z3 : SparseRow := [(106, 1), (118, (-1))]

/-- Exact degree-4 polynomial `C^2` coboundary witness `Psi(t) = sum_{d=0}^4 psi_d * t^d`. -/
def k13_psi0 : SparseRow := []
def k13_psi1 : SparseRow := []
def k13_psi2 : SparseRow := [(3, (-8))]
def k13_psi3 : SparseRow := [(30, 3), (58, (-4))]
def k13_psi4 : SparseRow := []

/-- Exact `c2`-line-at-infinity `(0, 1)` lift correction (even valid over `Z`!). -/
def k13_z_inf : SparseRow := [(2, (-2)), (34, (-2))]

/-- Exact 4-tuple integer Farkas dual `(lam30, lam21, lam12, lam03)` (`nnz = 7`, `M = -2`). -/
def k13_lam30 : SparseRow := [(14, (-2))]
def k13_lam21 : SparseRow := [(15, (-1)), (70, 2), (221, (-2))]
def k13_lam12 : SparseRow := [(71, (-2)), (222, 2)]
def k13_lam03 : SparseRow := [(64, 4)]

/-- Exact integer `(d^2)^T` preimages `(mu0, mu1, mu2)` (`lcm_den = 1`, `nnz = 11`). -/
def k13_mu0 : SparseRow := [(7, (-1)), (19, 1), (74, 1), (78, 1), (137, 1), (145, (-1))]
def k13_mu1 : SparseRow := [(8, 1), (67, (-1)), (75, 1), (138, 1)]
def k13_mu2 : SparseRow := [(68, (-4))]

/-! ## Section 4: Pure-Kernel `Z`-Identities (All Checked by `rfl` / `decide`) -/

theorem k13_matrices_valid :
    isValidMat 245 147 k13_d2 = true ∧
    isValidMat 245 147 k13_nr1 = true ∧
    isValidMat 245 147 k13_nr2 = true := by
  exact ⟨by rfl, by rfl, by rfl⟩

/-- `c1` and `c2` are exact adjoint Chevalley–Eilenberg 2-cocycles over `Z`. -/
theorem k13_c1_c2_are_cocycles :
    matVecEqZ k13_d2 k13_c1 [] = true ∧
    matVecEqZ k13_d2 k13_c2 [] = true := by
  exact ⟨by rfl, by rfl⟩

/-- Consistency of `k13_sq1`, `k13_nr12`, `k13_sq2` with the true `k13_nr1`, `k13_nr2` operators:
    `2 * Sq(c1) = [c1, c1]_NR`, `2 * Sq(c2) = [c2, c2]_NR`, and `nr12 = [c1, c2]_NR`. -/
theorem k13_brackets_consistent :
    matVecEqZ k13_nr1 k13_c1 (scaleRowZ 2 k13_sq1) = true ∧
    matVecEqZ k13_nr2 k13_c2 (scaleRowZ 2 k13_sq2) = true ∧
    matVecEqZ k13_nr1 k13_c2 k13_nr12 = true ∧
    matVecEqZ k13_nr2 k13_c1 k13_nr12 = true := by
  exact ⟨by rfl, by rfl, by rfl, by rfl⟩

/-- Exact `2`-cleared `A_3 = R[e1, e2]/m^3` lift identities over `Z` (valid over `Z[1/2]`). -/
theorem k13_a3_lift_exists :
    matVecEqZ k13_d2 k13_phi20_2 (scaleRowZ (-2) k13_sq1) = true ∧
    matVecEqZ k13_d2 k13_phi11_2 (scaleRowZ (-2) k13_nr12) = true ∧
    matVecEqZ k13_d2 k13_phi02_2 (scaleRowZ (-2) k13_sq2) = true := by
  exact ⟨by rfl, by rfl, by rfl⟩

/-- Consistency of the 4 cubic obstructions `Obs_k(2*phi)` with `k13_nr1`, `k13_nr2`. -/
theorem k13_obs_consistent :
    matVecEqZ k13_nr1 k13_phi20_2 k13_obs30 = true ∧
    (∀ r, r < 245 →
      dotZ (k13_nr1.lookup [] r) k13_phi11_2 + dotZ (k13_nr2.lookup [] r) k13_phi20_2 = rowGet k13_obs21 r) ∧
    (∀ r, r < 245 →
      dotZ (k13_nr1.lookup [] r) k13_phi02_2 + dotZ (k13_nr2.lookup [] r) k13_phi11_2 = rowGet k13_obs12 r) ∧
    matVecEqZ k13_nr2 k13_phi02_2 k13_obs03 = true := by
  have h21 : all245 (fun r => dotZ (k13_nr1.lookup [] r) k13_phi11_2 + dotZ (k13_nr2.lookup [] r) k13_phi20_2 == rowGet k13_obs21 r) = true := by rfl
  have h12 : all245 (fun r => dotZ (k13_nr1.lookup [] r) k13_phi02_2 + dotZ (k13_nr2.lookup [] r) k13_phi11_2 == rowGet k13_obs12 r) = true := by rfl
  exact ⟨by rfl,
         fun r hr => eq_of_beq (all245_sound _ h21 r hr),
         fun r hr => eq_of_beq (all245_sound _ h12 r hr),
         by rfl⟩

/-- Exact degree-3 polynomial directional lift (cleared by `S = 8 = 2^3`) plus `c2` at infinity:
    for EVERY `t`, `[c1 + t*c2, 4*Phi_2(t) + Z(t)]_NR + d^2(Psi(t)) = 0` identically in `C^3[t]`. -/
def checkLineDeg (o1 o2 zA zB psi : SparseRow) : Bool :=
  all245 (fun r =>
    4 * dotZ (k13_nr1.lookup [] r) o1 +
    4 * dotZ (k13_nr2.lookup [] r) o2 +
    dotZ (k13_nr1.lookup [] r) zA +
    dotZ (k13_nr2.lookup [] r) zB +
    dotZ (k13_d2.lookup [] r) psi == 0)

theorem k13_all_lines_t4_lift :
    matVecEqZ k13_d2 k13_z0 [] = true ∧
    matVecEqZ k13_d2 k13_z1 [] = true ∧
    matVecEqZ k13_d2 k13_z2 [] = true ∧
    matVecEqZ k13_d2 k13_z3 [] = true ∧
    checkLineDeg k13_phi20_2 []          k13_z0 []     k13_psi0 = true ∧
    checkLineDeg k13_phi11_2 k13_phi20_2 k13_z1 k13_z0 k13_psi1 = true ∧
    checkLineDeg k13_phi02_2 k13_phi11_2 k13_z2 k13_z1 k13_psi2 = true ∧
    checkLineDeg []          k13_phi02_2 k13_z3 k13_z2 k13_psi3 = true ∧
    checkLineDeg []          []          []     k13_z3 k13_psi4 = true ∧
    matVecEqZ k13_d2 k13_z_inf [] = true ∧
    matVecEqZ k13_nr2 (addRowZ k13_phi02_2 k13_z_inf) [] = true := by
  exact ⟨by rfl, by rfl, by rfl, by rfl, by rfl, by rfl,
         by rfl, by rfl, by rfl, by rfl, by rfl⟩

/-- Exact `Z`-identities for the 4-tuple Farkas dual (`nnz = 7`, `M = -2`) and exact
    integral `(d^2)^T` preimages `(mu0, mu1, mu2)` (`nnz = 11`). -/
theorem k13_farkas_z_identities :
    vecMatMulZ k13_lam30 k13_d2 = [] ∧
    vecMatMulZ k13_lam21 k13_d2 = [] ∧
    vecMatMulZ k13_lam12 k13_d2 = [] ∧
    vecMatMulZ k13_lam03 k13_d2 = [] ∧
    addRowZ (vecMatMulZ k13_lam30 k13_nr1) (vecMatMulZ k13_lam21 k13_nr2) = vecMatMulZ k13_mu0 k13_d2 ∧
    addRowZ (vecMatMulZ k13_lam21 k13_nr1) (vecMatMulZ k13_lam12 k13_nr2) = vecMatMulZ k13_mu1 k13_d2 ∧
    addRowZ (vecMatMulZ k13_lam12 k13_nr1) (vecMatMulZ k13_lam03 k13_nr2) = vecMatMulZ k13_mu2 k13_d2 ∧
    dotZ k13_lam30 k13_obs30 + dotZ k13_lam21 k13_obs21 +
      dotZ k13_lam12 k13_obs12 + dotZ k13_lam03 k13_obs03 = (-2) := by
  exact ⟨by rfl, by rfl, by rfl, by rfl, by rfl, by rfl, by rfl, by decide⟩

/-! ## Section 5: Universal Commutative-Ring `A_4` Non-Liftability Theorem -/

private theorem pairR_d2_zero {R : Type} (cr : CommRingR R)
    (lam : SparseRow) (h : vecMatMulZ lam k13_d2 = []) (v : Nat → R) :
    pairR cr lam (fun r => pairR cr (k13_d2.lookup [] r) v) = cr.zero := by
  rw [pairR_matMul cr, h]; rfl

private theorem pairR_dual_slot {R : Type} (cr : CommRingR R)
    (la lb mu : SparseRow)
    (h : addRowZ (vecMatMulZ la k13_nr1) (vecMatMulZ lb k13_nr2) = vecMatMulZ mu k13_d2)
    (v : Nat → R) :
    cr.add
      (pairR cr la (fun r => pairR cr (k13_nr1.lookup [] r) v))
      (pairR cr lb (fun r => pairR cr (k13_nr2.lookup [] r) v)) =
    pairR cr mu (fun r => pairR cr (k13_d2.lookup [] r) v) := by
  rw [pairR_matMul cr la k13_nr1 v, pairR_matMul cr lb k13_nr2 v, pairR_matMul cr mu k13_d2 v]
  rw [← h]; dsimp only [addRowZ]
  rw [pairR_addScaledRow cr 1, show evalIntR cr 1 = cr.add cr.zero cr.one from rfl,
      cr.zero_add, cr.one_mul]

private theorem pairR_congr_lt {R : Type} (cr : CommRingR R)
    (row : SparseRow) (n : Nat) (hbd : isSortedRow n row = true)
    {u v : Nat → R} (h : ∀ r, r < n → u r = v r) :
    pairR cr row u = pairR cr row v := by
  have hmem : ∀ (prev : Option Nat) (r : SparseRow), isSortedRowAux n prev r = true →
      pairR cr r u = pairR cr r v := by
    intro prev r
    induction r generalizing prev with
    | nil => intro _; rfl
    | cons hd tl ih =>
      rcases hd with ⟨i, c⟩
      intro hs
      cases prev with
      | none =>
        dsimp only [isSortedRowAux] at hs
        have hlt : i < n := by
          cases hb : decide (i < n)
          · simp [hb] at hs
          · exact of_decide_eq_true hb
        have hrest : isSortedRowAux n (some i) tl = true := by
          simp [hlt] at hs; exact hs.2
        dsimp only [pairR]; rw [h i hlt, ih (some i) hrest]
      | some p =>
        dsimp only [isSortedRowAux] at hs
        have hlt : i < n := by
          cases hb : decide (i < n)
          · simp [hb] at hs
          · exact of_decide_eq_true hb
        have hrest : isSortedRowAux n (some i) tl = true := by
          simp [hlt] at hs; exact hs.2
        dsimp only [pairR]; rw [h i hlt, ih (some i) hrest]
  exact hmem none row hbd

private theorem pairR_zero_on_lt {R : Type} (cr : CommRingR R)
    (row : SparseRow) (n : Nat) (hbd : isSortedRow n row = true)
    {v : Nat → R} (h : ∀ r, r < n → v r = cr.zero) :
    pairR cr row v = cr.zero := by
  have h0 : ∀ r, r < n → v r = (fun _ => cr.zero) r := h
  rw [pairR_congr_lt cr row n hbd h0]
  clear hbd h0 h
  induction row with
  | nil => rfl
  | cons hd tl ih => dsimp only [pairR]; rw [r_mul_zero cr, ih, cr.zero_add]

/-- Verify `rowGet target r = s * rowGet src r` for all `r < 245`. -/
private def rowScaleEqZ (s : Int) (src target : SparseRow) : Bool :=
  all245 (fun r => rowGet target r == s * rowGet src r)

private theorem rowScaleEqZ_sound {R : Type} (cr : CommRingR R)
    (s : Int) (src target : SparseRow)
    (h : rowScaleEqZ s src target = true) :
    ∀ r, r < 245 → rowToVecR cr target r = cr.mul (evalIntR cr s) (rowToVecR cr src r) := fun r hr => by
  change evalIntR cr (rowGet target r) = cr.mul (evalIntR cr s) (evalIntR cr (rowGet src r))
  rw [eq_of_beq (all245_sound _ h r hr), evalIntR_mul cr]

private theorem add_swap_mid {R : Type} (cr : CommRingR R) (a b c : R) :
    cr.add a (cr.add b c) = cr.add b (cr.add a c) := by
  rw [← cr.add_assoc, cr.add_comm a b, cr.add_assoc]

private theorem rearr12 {R : Type} (cr : CommRingR R)
    (o0 z0_1 o1_1 z1_1 o1_2 z0_2 o2_1 z2_1 o2_2 z1_2 o3 z2_2 : R) :
    cr.add (cr.add (cr.add o0 z0_1) (cr.add (cr.add o1_1 z1_1) (cr.add o1_2 z0_2)))
           (cr.add (cr.add (cr.add o2_1 z2_1) (cr.add o2_2 z1_2)) (cr.add o3 z2_2)) =
    cr.add (cr.add (cr.add o0 (cr.add o1_1 o1_2)) (cr.add (cr.add o2_1 o2_2) o3))
           (cr.add (cr.add z0_1 z0_2) (cr.add (cr.add z1_1 z1_2) (cr.add z2_1 z2_2))) := by
  have g1 : ∀ a b c d : R, cr.add (cr.add a b) (cr.add c d) = cr.add (cr.add a c) (cr.add b d) :=
    r_add_swap4 cr
  have l1 : cr.add (cr.add o1_1 z1_1) (cr.add o1_2 z0_2) = cr.add (cr.add o1_1 o1_2) (cr.add z1_1 z0_2) :=
    g1 _ _ _ _
  have l2 : cr.add (cr.add o0 z0_1) (cr.add (cr.add o1_1 o1_2) (cr.add z1_1 z0_2)) =
      cr.add (cr.add o0 (cr.add o1_1 o1_2)) (cr.add z0_1 (cr.add z1_1 z0_2)) :=
    g1 _ _ _ _
  have r1 : cr.add (cr.add o2_1 z2_1) (cr.add o2_2 z1_2) = cr.add (cr.add o2_1 o2_2) (cr.add z2_1 z1_2) :=
    g1 _ _ _ _
  have r2 : cr.add (cr.add (cr.add o2_1 o2_2) (cr.add z2_1 z1_2)) (cr.add o3 z2_2) =
      cr.add (cr.add (cr.add o2_1 o2_2) o3) (cr.add (cr.add z2_1 z1_2) z2_2) :=
    g1 _ _ _ _
  rw [l1, l2, r1, r2, g1]
  congr 1
  calc cr.add (cr.add z0_1 (cr.add z1_1 z0_2)) (cr.add (cr.add z2_1 z1_2) z2_2)
      = cr.add (cr.add z0_1 (cr.add z0_2 z1_1)) (cr.add (cr.add z1_2 z2_1) z2_2) := by
          rw [cr.add_comm z1_1 z0_2, cr.add_comm z2_1 z1_2]
    _ = cr.add (cr.add (cr.add z0_1 z0_2) z1_1) (cr.add z1_2 (cr.add z2_1 z2_2)) := by
          rw [← cr.add_assoc z0_1 z0_2 z1_1, cr.add_assoc z1_2 z2_1 z2_2]
    _ = cr.add (cr.add z0_1 z0_2) (cr.add z1_1 (cr.add z1_2 (cr.add z2_1 z2_2))) :=
          cr.add_assoc _ _ _
    _ = cr.add (cr.add z0_1 z0_2) (cr.add (cr.add z1_1 z1_2) (cr.add z2_1 z2_2)) := by
          rw [← cr.add_assoc z1_1 z1_2]

/-- **Universal `A_4` Obstruction Theorem (valid over `Z`, `Z[1/2]`, `Q`, `C`, `F_p` for ALL odd `p`):**
    over ANY commutative ring `R` with `(2 : R) ≠ 0`, NO simultaneous `A_4 = R[e1, e2]/m^4`
    lift of `(k13_c1, k13_c2)` exists on `n_{K_{1,3}}`. -/
theorem k13_a4_farkas_obstructed {R : Type} (cr : CommRingR R)
    (h2ne : cr.add cr.one cr.one ≠ cr.zero)
    (a20 a11 a02 a30 a21 a12 a03 : Nat → R)
    (h20 : ∀ r, r < 245 → pairR cr (k13_d2.lookup [] r) a20 = cr.neg (rowToVecR cr k13_sq1 r))
    (h11 : ∀ r, r < 245 → pairR cr (k13_d2.lookup [] r) a11 = cr.neg (rowToVecR cr k13_nr12 r))
    (h02 : ∀ r, r < 245 → pairR cr (k13_d2.lookup [] r) a02 = cr.neg (rowToVecR cr k13_sq2 r))
    (h30 : ∀ r, r < 245 →
      cr.add (pairR cr (k13_nr1.lookup [] r) a20) (pairR cr (k13_d2.lookup [] r) a30) = cr.zero)
    (h21 : ∀ r, r < 245 →
      cr.add (cr.add (pairR cr (k13_nr1.lookup [] r) a11) (pairR cr (k13_nr2.lookup [] r) a20))
             (pairR cr (k13_d2.lookup [] r) a21) = cr.zero)
    (h12 : ∀ r, r < 245 →
      cr.add (cr.add (pairR cr (k13_nr1.lookup [] r) a02) (pairR cr (k13_nr2.lookup [] r) a11))
             (pairR cr (k13_d2.lookup [] r) a12) = cr.zero)
    (h03 : ∀ r, r < 245 →
      cr.add (pairR cr (k13_nr2.lookup [] r) a02) (pairR cr (k13_d2.lookup [] r) a03) = cr.zero) :
    False := by
  let two : R := cr.add cr.one cr.one
  let z20 : Nat → R := fun i => cr.add (cr.mul two (a20 i)) (cr.neg (rowToVecR cr k13_phi20_2 i))
  let z11 : Nat → R := fun i => cr.add (cr.mul two (a11 i)) (cr.neg (rowToVecR cr k13_phi11_2 i))
  let z02 : Nat → R := fun i => cr.add (cr.mul two (a02 i)) (cr.neg (rowToVecR cr k13_phi02_2 i))
  have htwo_eq : evalIntR cr (-2) = cr.neg two := evalIntR_neg_two cr
  have hsc20 : rowScaleEqZ (-2) k13_sq1 (scaleRowZ (-2) k13_sq1) = true := by rfl
  have hsc11 : rowScaleEqZ (-2) k13_nr12 (scaleRowZ (-2) k13_nr12) = true := by rfl
  have hsc02 : rowScaleEqZ (-2) k13_sq2 (scaleRowZ (-2) k13_sq2) = true := by rfl
  have hz20 : ∀ r, r < 245 → pairR cr (k13_d2.lookup [] r) z20 = cr.zero := fun r hr => by
    have hp := matVecEqZ_sound cr k13_d2 k13_phi20_2 (scaleRowZ (-2) k13_sq1) k13_a3_lift_exists.1 r hr
    dsimp only [z20]; rw [pairR_add_vec cr, pairR_scale_vec cr, pairR_neg_vec cr, h20 r hr, hp,
      rowScaleEqZ_sound cr (-2) k13_sq1 _ hsc20 r hr, htwo_eq,
      r_mul_neg cr, r_neg_mul cr, r_neg_neg cr, cr.add_comm (cr.neg _), cr.add_neg]
  have hz11 : ∀ r, r < 245 → pairR cr (k13_d2.lookup [] r) z11 = cr.zero := fun r hr => by
    have hp := matVecEqZ_sound cr k13_d2 k13_phi11_2 (scaleRowZ (-2) k13_nr12) k13_a3_lift_exists.2.1 r hr
    dsimp only [z11]; rw [pairR_add_vec cr, pairR_scale_vec cr, pairR_neg_vec cr, h11 r hr, hp,
      rowScaleEqZ_sound cr (-2) k13_nr12 _ hsc11 r hr, htwo_eq,
      r_mul_neg cr, r_neg_mul cr, r_neg_neg cr, cr.add_comm (cr.neg _), cr.add_neg]
  have hz02 : ∀ r, r < 245 → pairR cr (k13_d2.lookup [] r) z02 = cr.zero := fun r hr => by
    have hp := matVecEqZ_sound cr k13_d2 k13_phi02_2 (scaleRowZ (-2) k13_sq2) k13_a3_lift_exists.2.2 r hr
    dsimp only [z02]; rw [pairR_add_vec cr, pairR_scale_vec cr, pairR_neg_vec cr, h02 r hr, hp,
      rowScaleEqZ_sound cr (-2) k13_sq2 _ hsc02 r hr, htwo_eq,
      r_mul_neg cr, r_neg_mul cr, r_neg_neg cr, cr.add_comm (cr.neg _), cr.add_neg]
  -- Valid bounds on the 7 sparse Farkas and 11 sparse mu entries
  have hl30 : isSortedRow 245 k13_lam30 = true := by rfl
  have hl21 : isSortedRow 245 k13_lam21 = true := by rfl
  have hl12 : isSortedRow 245 k13_lam12 = true := by rfl
  have hl03 : isSortedRow 245 k13_lam03 = true := by rfl
  have hm0 : isSortedRow 245 k13_mu0 = true := by rfl
  have hm1 : isSortedRow 245 k13_mu1 = true := by rfl
  have hm2 : isSortedRow 245 k13_mu2 = true := by rfl
  -- Dual orthogonality kills the three z-correction pairs
  have hd_z20 : cr.add (pairR cr k13_lam30 (fun r => pairR cr (k13_nr1.lookup [] r) z20))
                       (pairR cr k13_lam21 (fun r => pairR cr (k13_nr2.lookup [] r) z20)) = cr.zero := by
    rw [pairR_dual_slot cr k13_lam30 k13_lam21 k13_mu0 k13_farkas_z_identities.2.2.2.2.1 z20]
    exact pairR_zero_on_lt cr k13_mu0 245 hm0 hz20
  have hd_z11 : cr.add (pairR cr k13_lam21 (fun r => pairR cr (k13_nr1.lookup [] r) z11))
                       (pairR cr k13_lam12 (fun r => pairR cr (k13_nr2.lookup [] r) z11)) = cr.zero := by
    rw [pairR_dual_slot cr k13_lam21 k13_lam12 k13_mu1 k13_farkas_z_identities.2.2.2.2.2.1 z11]
    exact pairR_zero_on_lt cr k13_mu1 245 hm1 hz11
  have hd_z02 : cr.add (pairR cr k13_lam12 (fun r => pairR cr (k13_nr1.lookup [] r) z02))
                       (pairR cr k13_lam03 (fun r => pairR cr (k13_nr2.lookup [] r) z02)) = cr.zero := by
    rw [pairR_dual_slot cr k13_lam12 k13_lam03 k13_mu2 k13_farkas_z_identities.2.2.2.2.2.2.1 z02]
    exact pairR_zero_on_lt cr k13_mu2 245 hm2 hz02
  -- Pair the 4 cubic equations with (lam30, lam21, lam12, lam03)
  have he30 : pairR cr k13_lam30 (fun r => pairR cr (k13_nr1.lookup [] r) a20) = cr.zero := by
    have hp := pairR_zero_on_lt cr k13_lam30 245 hl30 h30
    rw [pairR_add_vec cr, pairR_d2_zero cr k13_lam30 k13_farkas_z_identities.1 a30, r_add_zero cr] at hp
    exact hp
  have he21 : cr.add (pairR cr k13_lam21 (fun r => pairR cr (k13_nr1.lookup [] r) a11))
                     (pairR cr k13_lam21 (fun r => pairR cr (k13_nr2.lookup [] r) a20)) = cr.zero := by
    have hp := pairR_zero_on_lt cr k13_lam21 245 hl21 h21
    rw [pairR_add_vec cr, pairR_add_vec cr, pairR_d2_zero cr k13_lam21 k13_farkas_z_identities.2.1 a21, r_add_zero cr] at hp
    exact hp
  have he12 : cr.add (pairR cr k13_lam12 (fun r => pairR cr (k13_nr1.lookup [] r) a02))
                     (pairR cr k13_lam12 (fun r => pairR cr (k13_nr2.lookup [] r) a11)) = cr.zero := by
    have hp := pairR_zero_on_lt cr k13_lam12 245 hl12 h12
    rw [pairR_add_vec cr, pairR_add_vec cr, pairR_d2_zero cr k13_lam12 k13_farkas_z_identities.2.2.1 a12, r_add_zero cr] at hp
    exact hp
  have he03 : pairR cr k13_lam03 (fun r => pairR cr (k13_nr2.lookup [] r) a02) = cr.zero := by
    have hp := pairR_zero_on_lt cr k13_lam03 245 hl03 h03
    rw [pairR_add_vec cr, pairR_d2_zero cr k13_lam03 k13_farkas_z_identities.2.2.2.1 a03, r_add_zero cr] at hp
    exact hp
  -- Decompose 2*a_k = phi_k_2 + z_k
  have ha20 : ∀ i, cr.mul two (a20 i) = cr.add (rowToVecR cr k13_phi20_2 i) (z20 i) := fun i => by
    dsimp only [z20]; rw [cr.add_comm (cr.mul two (a20 i)), ← cr.add_assoc, cr.add_neg, cr.zero_add]
  have ha11 : ∀ i, cr.mul two (a11 i) = cr.add (rowToVecR cr k13_phi11_2 i) (z11 i) := fun i => by
    dsimp only [z11]; rw [cr.add_comm (cr.mul two (a11 i)), ← cr.add_assoc, cr.add_neg, cr.zero_add]
  have ha02 : ∀ i, cr.mul two (a02 i) = cr.add (rowToVecR cr k13_phi02_2 i) (z02 i) := fun i => by
    dsimp only [z02]; rw [cr.add_comm (cr.mul two (a02 i)), ← cr.add_assoc, cr.add_neg, cr.zero_add]
  have hsplit : ∀ (lam : SparseRow) (M : SparseMat) (a p_v z : Nat → R),
      (∀ i, cr.mul two (a i) = cr.add (p_v i) (z i)) →
      cr.mul two (pairR cr lam (fun r => pairR cr (M.lookup [] r) a)) =
      cr.add (pairR cr lam (fun r => pairR cr (M.lookup [] r) p_v))
             (pairR cr lam (fun r => pairR cr (M.lookup [] r) z)) := fun lam M a p_v z hdec => by
    rw [← pairR_scale_vec cr,
        pairR_eq_of_eq_fn cr lam (fun r => by
          rw [← pairR_scale_vec cr, pairR_eq_of_eq_fn cr (M.lookup [] r) hdec, pairR_add_vec cr]),
        pairR_add_vec cr]
  -- Sum all 4 scaled equations: LHS = 0, RHS = evalIntR (-2) + 0 = -2
  have hLHS :
      cr.add (cr.add (cr.mul two (pairR cr k13_lam30 (fun r => pairR cr (k13_nr1.lookup [] r) a20)))
                     (cr.mul two (cr.add (pairR cr k13_lam21 (fun r => pairR cr (k13_nr1.lookup [] r) a11))
                                         (pairR cr k13_lam21 (fun r => pairR cr (k13_nr2.lookup [] r) a20)))))
             (cr.add (cr.mul two (cr.add (pairR cr k13_lam12 (fun r => pairR cr (k13_nr1.lookup [] r) a02))
                                         (pairR cr k13_lam12 (fun r => pairR cr (k13_nr2.lookup [] r) a11))))
                     (cr.mul two (pairR cr k13_lam03 (fun r => pairR cr (k13_nr2.lookup [] r) a02)))) = cr.zero := by
    rw [he30, he21, he12, he03, r_mul_zero cr, cr.zero_add, cr.zero_add]
  rw [cr.left_distrib, cr.left_distrib,
      hsplit k13_lam30 k13_nr1 a20 _ z20 ha20,
      hsplit k13_lam21 k13_nr1 a11 _ z11 ha11,
      hsplit k13_lam21 k13_nr2 a20 _ z20 ha20,
      hsplit k13_lam12 k13_nr1 a02 _ z02 ha02,
      hsplit k13_lam12 k13_nr2 a11 _ z11 ha11,
      hsplit k13_lam03 k13_nr2 a02 _ z02 ha02] at hLHS
  have hobs30 : pairR cr k13_lam30 (fun r => pairR cr (k13_nr1.lookup [] r) (rowToVecR cr k13_phi20_2)) =
      pairR cr k13_lam30 (rowToVecR cr k13_obs30) :=
    pairR_congr_lt cr k13_lam30 245 hl30 (matVecEqZ_sound cr k13_nr1 k13_phi20_2 k13_obs30 k13_obs_consistent.1)
  have hobs21 : cr.add (pairR cr k13_lam21 (fun r => pairR cr (k13_nr1.lookup [] r) (rowToVecR cr k13_phi11_2)))
                       (pairR cr k13_lam21 (fun r => pairR cr (k13_nr2.lookup [] r) (rowToVecR cr k13_phi20_2))) =
      pairR cr k13_lam21 (rowToVecR cr k13_obs21) := by
    rw [← pairR_add_vec cr]
    refine pairR_congr_lt cr k13_lam21 245 hl21 (fun r hr => ?_)
    rw [pairR_rowToVecR cr, pairR_rowToVecR cr, ← evalIntR_add cr]
    exact congrArg (evalIntR cr) (k13_obs_consistent.2.1 r hr)
  have hobs12 : cr.add (pairR cr k13_lam12 (fun r => pairR cr (k13_nr1.lookup [] r) (rowToVecR cr k13_phi02_2)))
                       (pairR cr k13_lam12 (fun r => pairR cr (k13_nr2.lookup [] r) (rowToVecR cr k13_phi11_2))) =
      pairR cr k13_lam12 (rowToVecR cr k13_obs12) := by
    rw [← pairR_add_vec cr]
    refine pairR_congr_lt cr k13_lam12 245 hl12 (fun r hr => ?_)
    rw [pairR_rowToVecR cr, pairR_rowToVecR cr, ← evalIntR_add cr]
    exact congrArg (evalIntR cr) (k13_obs_consistent.2.2.1 r hr)
  have hobs03 : pairR cr k13_lam03 (fun r => pairR cr (k13_nr2.lookup [] r) (rowToVecR cr k13_phi02_2)) =
      pairR cr k13_lam03 (rowToVecR cr k13_obs03) :=
    pairR_congr_lt cr k13_lam03 245 hl03 (matVecEqZ_sound cr k13_nr2 k13_phi02_2 k13_obs03 k13_obs_consistent.2.2.2)
  have hsum_z :
      cr.add (cr.add (pairR cr k13_lam30 (rowToVecR cr k13_obs30))
                     (pairR cr k13_lam21 (rowToVecR cr k13_obs21)))
             (cr.add (pairR cr k13_lam12 (rowToVecR cr k13_obs12))
                     (pairR cr k13_lam03 (rowToVecR cr k13_obs03))) = cr.neg two := by
    rw [pairR_rowToVecR cr, pairR_rowToVecR cr, pairR_rowToVecR cr, pairR_rowToVecR cr,
        ← evalIntR_add cr, ← evalIntR_add cr, ← evalIntR_add cr]
    have hm : dotZ k13_lam30 k13_obs30 + dotZ k13_lam21 k13_obs21 +
              (dotZ k13_lam12 k13_obs12 + dotZ k13_lam03 k13_obs03) = -2 := by
      have := k13_farkas_z_identities.2.2.2.2.2.2.2
      exact (Int.add_assoc _ _ _).symm.trans this
    change evalIntR cr (dotZ k13_lam30 k13_obs30 + dotZ k13_lam21 k13_obs21 +
                        (dotZ k13_lam12 k13_obs12 + dotZ k13_lam03 k13_obs03)) = cr.neg two
    rw [hm]; exact evalIntR_neg_two cr
  rw [rearr12 cr, hd_z20, hd_z11, hd_z02, cr.zero_add, cr.zero_add, r_add_zero cr,
      hobs30, hobs21, hobs12, hobs03] at hLHS
  have hneg2 : cr.neg two = cr.zero := by
    rw [r_add_swap4 cr] at hLHS
    rw [r_add_swap4 cr] at hLHS
    exact hsum_z.symm.trans hLHS
  exact h2ne (by have := congrArg cr.neg hneg2; rwa [r_neg_neg cr, r_neg_zero cr] at this)

end NilplieCert.K13DvrBlindA4Cert
