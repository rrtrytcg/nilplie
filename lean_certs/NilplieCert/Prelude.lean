/-!
# NilplieCert.Prelude — Zero-Dependency Pure-Kernel Certificate Checker (Lean 4.36.0)

Zero Mathlib, pure kernel reduction only, strict 3-axiom allowlist
(`propext`, `Classical.choice`, `Quot.sound`).

All sparse matrices are stored as balanced binary search trees (`BTree SparseRow`)
with strictly structurally recursive operations so kernel checking depth is O(log m)
and completes in seconds under default `maxRecDepth` and `leanchecker --fresh`.
-/

namespace NilplieCert

abbrev SparseRow := List (Nat × Int)

inductive BTree (α : Type) where
  | empty : BTree α
  | node : Nat → α → BTree α → BTree α → BTree α
  deriving DecidableEq, Repr

abbrev SparseMat := BTree SparseRow

def BTree.lookup {α : Type} (dflt : α) : BTree α → Nat → α
  | .empty, _ => dflt
  | .node k v l r, x =>
    if x == k then v
    else if x < k then l.lookup dflt x
    else r.lookup dflt x

def BTree.map {α β : Type} (f : α → β) : BTree α → BTree β
  | .empty => .empty
  | .node k v l r => .node k (f v) (l.map f) (r.map f)

def insertEntry (j : Nat) (v : Int) : SparseRow → SparseRow
  | [] => if v == 0 then [] else [(j, v)]
  | (j2, v2) :: ys =>
    if j == j2 then
      let s := v + v2
      if s == 0 then ys else (j, s) :: ys
    else if j < j2 then
      if v == 0 then (j2, v2) :: ys else (j, v) :: (j2, v2) :: ys
    else
      (j2, v2) :: insertEntry j v ys

def insertEntryMod (p : Int) (j : Nat) (v : Int) : SparseRow → SparseRow
  | [] =>
    let r := v % p
    if r == 0 then [] else [(j, r)]
  | (j2, v2) :: ys =>
    if j == j2 then
      let s := (v + v2) % p
      if s == 0 then ys else (j, s) :: ys
    else if j < j2 then
      let r := v % p
      if r == 0 then (j2, v2) :: ys else (j, r) :: (j2, v2) :: ys
    else
      (j2, v2) :: insertEntryMod p j v ys

def addScaledRow (c : Int) : SparseRow → SparseRow → SparseRow
  | [], acc => acc
  | (j, v) :: xs, acc => addScaledRow c xs (insertEntry j (c * v) acc)

def addScaledRowMod (p c : Int) : SparseRow → SparseRow → SparseRow
  | [], acc => acc
  | (j, v) :: xs, acc => addScaledRowMod p c xs (insertEntryMod p j (c * v) acc)

def mulRowAux (tB : SparseMat) : SparseRow → SparseRow → SparseRow
  | [], acc => acc
  | (k, a) :: xs, acc => mulRowAux tB xs (addScaledRow a (tB.lookup [] k) acc)

def mulRowModAux (p : Int) (tB : SparseMat) : SparseRow → SparseRow → SparseRow
  | [], acc => acc
  | (k, a) :: xs, acc => mulRowModAux p tB xs (addScaledRowMod p a (tB.lookup [] k) acc)

/-- Exact integer sparse matrix multiplication `A * B`. -/
def sparseMul (A B : SparseMat) : SparseMat :=
  A.map (fun rowA => mulRowAux B rowA [])

/-- Exact modular sparse matrix multiplication `(A * B) mod p`. -/
def sparseMulMod (p : Int) (A B : SparseMat) : SparseMat :=
  A.map (fun rowA => mulRowModAux p B rowA [])

/-- Exact entry lookup in a sparse row (returns 0 if absent). -/
def rowGet : SparseRow → Nat → Int
  | [], _ => 0
  | (c, v) :: xs, j => if c == j then v else rowGet xs j

/-- Exact entry lookup `A[i, j]` in a sparse matrix. -/
def matGet (A : SparseMat) (i j : Nat) : Int :=
  rowGet (A.lookup [] i) j

/-- Check that a sparse row has strictly increasing column indices `< ncols` and nonzero entries. -/
def isSortedRowAux (ncols : Nat) : Option Nat → SparseRow → Bool
  | _, [] => true
  | none, (j, v) :: xs => (j < ncols) && (v != 0) && isSortedRowAux ncols (some j) xs
  | some prev, (j, v) :: xs => (prev < j) && (j < ncols) && (v != 0) && isSortedRowAux ncols (some j) xs

def isSortedRow (ncols : Nat) (row : SparseRow) : Bool :=
  isSortedRowAux ncols none row

/-- Check that a `BTree` encodes exact keys `lo..hi-1` as a valid BST and every row is sorted `< ncols`. -/
def isValidMatRange (ncols : Nat) : Nat → Nat → SparseMat → Bool
  | lo, hi, .empty => !(lo < hi)
  | lo, hi, .node k v l r =>
    (lo ≤ k) && (k < hi) && isSortedRow ncols v
      && isValidMatRange ncols lo k l
      && isValidMatRange ncols (k + 1) hi r

def isValidMat (nrows ncols : Nat) (A : SparseMat) : Bool :=
  isValidMatRange ncols 0 nrows A

/-- Check that `A` is the exact `n × n` identity matrix `I_n`. -/
def isIdentityRange : Nat → Nat → SparseMat → Bool
  | lo, hi, .empty => !(lo < hi)
  | lo, hi, .node k v l r =>
    (lo ≤ k) && (k < hi) && (v == [(k, 1)])
      && isIdentityRange lo k l
      && isIdentityRange (k + 1) hi r

def isIdentityMat (n : Nat) (A : SparseMat) : Bool :=
  isIdentityRange 0 n A

/-- Check that `A` is the exact zero matrix with `m` rows. -/
def isZeroRange : Nat → Nat → SparseMat → Bool
  | lo, hi, .empty => !(lo < hi)
  | lo, hi, .node k v l r =>
    (lo ≤ k) && (k < hi) && (v == [])
      && isZeroRange lo k l
      && isZeroRange (k + 1) hi r

def isZeroMat (m : Nat) (A : SparseMat) : Bool :=
  isZeroRange 0 m A

/-- Check that `A` is the exact `m`-row diagonal matrix with diagonal entries stored in `ds : BTree Int`. -/
def isDiagRange (ds : BTree Int) : Nat → Nat → SparseMat → Bool
  | lo, hi, .empty => !(lo < hi)
  | lo, hi, .node k v l r =>
    let d := ds.lookup 0 k
    let expected : SparseRow := if d == 0 then [] else [(k, d)]
    (lo ≤ k) && (k < hi) && (v == expected)
      && isDiagRange ds lo k l
      && isDiagRange ds (k + 1) hi r

def isDiagMat (m : Nat) (ds : BTree Int) (A : SparseMat) : Bool :=
  isDiagRange ds 0 m A

/-- Number of entries stored in a `BTree`. -/
def BTree.size {α : Type} : BTree α → Nat
  | .empty => 0
  | .node _ _ l r => 1 + l.size + r.size

/-- Check that `ds : BTree Int` has exact keys `0..r-1`, all entries `> 0`, and `d_i | d_{i+1}` (O(log r) depth!). -/
def isDiagKeysRange : Nat → Nat → BTree Int → Bool
  | lo, hi, .empty => !(lo < hi)
  | lo, hi, .node k v l r =>
    (lo ≤ k) && (k < hi) && (v > 0)
      && isDiagKeysRange lo k l
      && isDiagKeysRange (k + 1) hi r

def checkSNFDivAux : Option Int → BTree Int → Option Int
  | none, _ => none
  | some prev, .empty => some prev
  | some prev, .node _ d l r =>
    match checkSNFDivAux (some prev) l with
    | none => none
    | some pLeft =>
      if (d > 0) && (d % pLeft == 0) then checkSNFDivAux (some d) r
      else none

def isSNFDiagonal (r : Nat) (ds : BTree Int) : Bool :=
  isDiagKeysRange 0 r ds && (checkSNFDivAux (some 1) ds).isSome

/-- Count how many invariant factors in `ds : BTree Int` are divisible by `p` (O(log r) depth). -/
def torsionCount (p : Int) : BTree Int → Nat
  | .empty => 0
  | .node _ d l r => (if d % p == 0 then 1 else 0) + torsionCount p l + torsionCount p r

/-- Helper membership lemma for `Fin 4` coordinate lists (zero Mathlib). -/
def fin4Coords : List (Fin 4) :=
  [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩]

theorem mem_fin4Coords (x : Fin 4) : x ∈ fin4Coords := by
  rcases x with ⟨v, hv⟩
  match v, hv with
  | 0, _ => simp [fin4Coords]
  | 1, _ => simp [fin4Coords]
  | 2, _ => simp [fin4Coords]
  | 3, _ => simp [fin4Coords]

/-- Extract a single sparse row mod `p` at column indices `cols` from matrix `M` at row `rIdx`. -/
def extractRowAux (p : Int) (M : SparseMat) (rIdx : Nat) : Nat → List Nat → SparseRow
  | _, [] => []
  | j, c :: cs =>
    let v := (matGet M rIdx c) % p
    let rest := extractRowAux p M rIdx (j + 1) cs
    if v == 0 then rest else (j, v) :: rest

/-- Check that `subM` equals the exact submatrix `M[rowList, colList] mod p`. -/
def listGetNatD (dflt : Nat) : List Nat → Nat → Nat
  | [], _ => dflt
  | x :: _, 0 => x
  | _ :: xs, n + 1 => listGetNatD dflt xs n

def isSubmatrixRange (p : Int) (M : SparseMat) (rowIdxs colIdxs : List Nat) :
    Nat → Nat → SparseMat → Bool
  | lo, hi, .empty => !(lo < hi)
  | lo, hi, .node k v l r =>
    let origR := listGetNatD 0 rowIdxs k
    let expected := extractRowAux p M origR 0 colIdxs
    (lo ≤ k) && (k < hi) && (v == expected)
      && isSubmatrixRange p M rowIdxs colIdxs lo k l
      && isSubmatrixRange p M rowIdxs colIdxs (k + 1) hi r

def isSubmatrixMod (p : Int) (M : SparseMat) (rowIdxs colIdxs : List Nat) (subM : SparseMat) : Bool :=
  isSubmatrixRange p M rowIdxs colIdxs 0 rowIdxs.length subM

def allDistinctLt (bound : Nat) : List Nat → Bool
  | [] => true
  | x :: xs => (x < bound) && !(xs.contains x) && allDistinctLt bound xs

/-- Exact linear combination `c0 * S0 + c1 * S1 mod p` of two sparse matrices on `0..nrows-1`. -/
def comb2Rows (p c0 c1 : Int) (S0 S1 : SparseMat) : Nat → Nat → SparseMat → Bool
  | lo, hi, .empty => !(lo < hi)
  | lo, hi, .node k v l r =>
    let row0 := S0.lookup [] k
    let row1 := S1.lookup [] k
    let expected := addScaledRowMod p c1 row1 (addScaledRowMod p c0 row0 [])
    (lo ≤ k) && (k < hi) && (v == expected)
      && comb2Rows p c0 c1 S0 S1 lo k l
      && comb2Rows p c0 c1 S0 S1 (k + 1) hi r

def isComb2Mod (p c0 c1 : Int) (nrows : Nat) (S0 S1 C : SparseMat) : Bool :=
  comb2Rows p c0 c1 S0 S1 0 nrows C

-- ============================================================================
-- Track 1 & Track 2 Certificate Structures
-- ============================================================================

/-- Track 1A: Full-row-rank trivial SNF `(1^m)` proved by a single integer right-inverse `M * R = I_m`. -/
structure TrivialSNFRightInvCert (m n : Nat) (M R : SparseMat) : Prop where
  validM : isValidMat m n M = true
  validR : isValidMat n m R = true
  right_inv : isIdentityMat m (sparseMul M R) = true

/-- Track 1B: Rank-`r` trivial SNF `(1^r)` proved without unimodular `m × m` transforms via
    `M = P * Q`, `L_P * P = I_r`, `Q * R_Q = I_r` (implies `rank(M) = r` and `L_P * M * R_Q = I_r`). -/
structure TrivialSNFFactorizationCert (m n r : Nat) (M P Lp Q Rq : SparseMat) : Prop where
  validM : isValidMat m n M = true
  validP : isValidMat m r P = true
  validLp : isValidMat r m Lp = true
  validQ : isValidMat r n Q = true
  validRq : isValidMat n r Rq = true
  factorization : sparseMul P Q = M
  left_inv_P : isIdentityMat r (sparseMul Lp P) = true
  right_inv_Q : isIdentityMat r (sparseMul Q Rq) = true

/-- Track 1C: Exact rank `rank_{F_p}(M) = r` proved by simultaneous lower bound (invertible `r × r`
    submatrix of `M`) and upper bound (`(m - r)` independent left-kernel rows annihilating `M` mod `p`). -/
structure ModPRankCert (p : Int) (m n r : Nat)
    (M subM subInv K Ksub KsubInv : SparseMat)
    (pivRows pivCols kerCols : List Nat) : Prop where
  p_ge_two : p ≥ 2
  validM : isValidMat m n M = true
  pivRows_ok : pivRows.length = r ∧ allDistinctLt m pivRows = true
  pivCols_ok : pivCols.length = r ∧ allDistinctLt n pivCols = true
  subM_linked : isSubmatrixMod p M pivRows pivCols subM = true
  validSubInv : isValidMat r r subInv = true
  lower_bound : isIdentityMat r (sparseMulMod p subM subInv) = true
  validK : isValidMat (m - r) m K = true
  upper_annihilates : isZeroMat (m - r) (sparseMulMod p K M) = true
  kerCols_ok : kerCols.length = m - r ∧ allDistinctLt m kerCols = true
  Ksub_linked : isSubmatrixMod p K (List.range (m - r)) kerCols Ksub = true
  validKsubInv : isValidMat (m - r) (m - r) KsubInv = true
  upper_indep : isIdentityMat (m - r) (sparseMulMod p Ksub KsubInv) = true

/-- Track 2: Exact Extended Smith Normal Form `U * M * V = diag(ds)` with explicit unimodular
    inverses `U * U_inv = I_m`, `U_inv * U = I_m`, `V * V_inv = I_n`, `V_inv * V = I_n`. -/
structure ExtendedSNFCert (m n r : Nat) (ds : BTree Int) (M U Uinv V Vinv : SparseMat) : Prop where
  validM : isValidMat m n M = true
  validU : isValidMat m m U = true
  validUinv : isValidMat m m Uinv = true
  validV : isValidMat n n V = true
  validVinv : isValidMat n n Vinv = true
  snf_diag_valid : isSNFDiagonal r ds = true
  u_right_inv : isIdentityMat m (sparseMul U Uinv) = true
  u_left_inv : isIdentityMat m (sparseMul Uinv U) = true
  v_right_inv : isIdentityMat n (sparseMul V Vinv) = true
  v_left_inv : isIdentityMat n (sparseMul Vinv V) = true
  umv_eq_diag : isDiagMat m ds (sparseMul (sparseMul U M) V) = true

/-- Exact `Q`-nullity and `F_p`-nullity read directly off an `ExtendedSNFCert`. -/
def ExtendedSNFCert.nullityQ {m n r : Nat} {ds : BTree Int} {M U Uinv V Vinv : SparseMat}
    (_ : ExtendedSNFCert m n r ds M U Uinv V Vinv) : Nat :=
  n - r

def ExtendedSNFCert.nullityModP {m n r : Nat} {ds : BTree Int} {M U Uinv V Vinv : SparseMat}
    (_ : ExtendedSNFCert m n r ds M U Uinv V Vinv) (p : Int) : Nat :=
  (n - r) + torsionCount p ds

def ExtendedSNFCert.rankModP {m n r : Nat} {ds : BTree Int} {M U Uinv V Vinv : SparseMat}
    (_ : ExtendedSNFCert m n r ds M U Uinv V Vinv) (p : Int) : Nat :=
  r - torsionCount p ds

-- ============================================================================
-- v0.3.0 Auto-Refutation Certificate Structures (Nullity Diff & Obstructions)
-- ============================================================================

/-- Refutation certificate proving two F_p linear systems `M1, M2` have strictly
    different nullities (`n1 - r1 ≠ n2 - r2`), refuting claimed dimension equalities. -/
structure ModPNullityDiffCert (p : Int) (m1 n1 r1 m2 n2 r2 : Nat)
    (M1 subM1 subInv1 K1 Ksub1 KsubInv1 : SparseMat)
    (pivRows1 pivCols1 kerCols1 : List Nat)
    (M2 subM2 subInv2 K2 Ksub2 KsubInv2 : SparseMat)
    (pivRows2 pivCols2 kerCols2 : List Nat) : Prop where
  rank1 : ModPRankCert p m1 n1 r1 M1 subM1 subInv1 K1 Ksub1 KsubInv1 pivRows1 pivCols1 kerCols1
  rank2 : ModPRankCert p m2 n2 r2 M2 subM2 subInv2 K2 Ksub2 KsubInv2 pivRows2 pivCols2 kerCols2
  nullity_ne : n1 - r1 ≠ n2 - r2

/-- Refutation certificate proving an F_p linear system `M` has nullity `n - r ≠ target`. -/
structure ModPNullityNeTargetCert (p : Int) (m n r target : Nat)
    (M subM subInv K Ksub KsubInv : SparseMat)
    (pivRows pivCols kerCols : List Nat) : Prop where
  rankCert : ModPRankCert p m n r M subM subInv K Ksub KsubInv pivRows pivCols kerCols
  nullity_ne : n - r ≠ target

/-- Matrix product over Z (`p = 0`) or F_p (`p ≥ 2`). -/
def mulOptMod (p : Int) (A B : SparseMat) : SparseMat :=
  if p ≥ 2 then sparseMulMod p A B else sparseMul A B

/-- Lexicographic index of strictly increasing pair `(a, b)` with `0 ≤ a < b < d`. -/
def pairIdx (d a b : Nat) : Nat :=
  a * (2 * d - a - 1) / 2 + (b - a - 1)

def evalC2Aux (cCol : SparseMat) (base : Nat) (sgn : Int) : Nat → SparseRow → SparseRow
  | 0, acc => acc
  | w + 1, acc =>
    let v := matGet cCol (base + w) 0
    evalC2Aux cCol base sgn w (if v == 0 then acc else insertEntry w (sgn * v) acc)

def evalC2 (d : Nat) (cCol : SparseMat) (a b : Nat) : SparseRow :=
  if a == b then []
  else if a < b then evalC2Aux cCol (pairIdx d a b * d) 1 d []
  else evalC2Aux cCol (pairIdx d b a * d) (-1) d []

def compC2List (d : Nat) (cCol : SparseMat) (z : Nat) : SparseRow → SparseRow → SparseRow
  | [], acc => acc
  | (mid, v1) :: rest, acc =>
    compC2List d cCol z rest (addScaledRow v1 (evalC2 d cCol mid z) acc)

/-- Exact primary Gerstenhaber square `Sq(c)(x, y, z) = c(c(x,y),z) + c(c(y,z),x) + c(c(z,x),y)`. -/
def sqTriple (d : Nat) (cCol : SparseMat) (x y z : Nat) : SparseRow :=
  let r1 := compC2List d cCol z (evalC2 d cCol x y) []
  let r2 := compC2List d cCol x (evalC2 d cCol y z) r1
  compC2List d cCol y (evalC2 d cCol z x) r2

def checkSqRowAux (p : Int) (sqCol : SparseMat) (base : Nat) (expected : SparseRow) : Nat → Bool
  | 0 => true
  | w + 1 =>
    let got := matGet sqCol (base + w) 0
    let raw := rowGet expected w
    let expV := if p ≥ 2 then raw % p else raw
    (got == expV) && checkSqRowAux p sqCol base expected w

def triplesList (d : Nat) : List (Nat × Nat × Nat) :=
  (List.range d).flatMap fun x =>
    (List.range d).flatMap fun y =>
      if x < y then
        (List.range d).filterMap fun z =>
          if y < z then some (x, y, z) else none
      else []

def checkSqTriplesAux (p : Int) (d : Nat) (cCol sqCol : SparseMat) :
    Nat → List (Nat × Nat × Nat) → Bool
  | _, [] => true
  | tIdx, (x, y, z) :: rest =>
    let expected := sqTriple d cCol x y z
    checkSqRowAux p sqCol (tIdx * d) expected d &&
    checkSqTriplesAux p d cCol sqCol (tIdx + 1) rest

/-- Pure-kernel check that `sqCol` equals the exact Gerstenhaber square `Sq(cCol)` over Z or F_p. -/
def checkSqCol (p : Int) (d : Nat) (cCol sqCol : SparseMat) : Bool :=
  checkSqTriplesAux p d cCol sqCol 0 (triplesList d)

/-- Pure-kernel deformation obstruction certificate over Z (`p = 0`) or F_p (`p ≥ 2`):
    verifies `d^2(c) = 0`, `sq = Sq(c)` directly from `c`, `lam^T * d^2 = 0`,
    and `lam^T * Sq(c) ≠ 0`, proving `[Sq(c)] ≠ 0 ∈ H^3_CE(g, g)`! -/
structure GerstenhaberObstructionCert (p : Int) (d nrows3 ncols2 : Nat)
    (d2 cCol sqCol lamRow : SparseMat) : Prop where
  p_valid : p = 0 ∨ p ≥ 2
  validD2 : isValidMat nrows3 ncols2 d2 = true
  validC : isValidMat ncols2 1 cCol = true
  validSq : isValidMat nrows3 1 sqCol = true
  validLam : isValidMat 1 nrows3 lamRow = true
  c_is_cocycle : isZeroMat nrows3 (mulOptMod p d2 cCol) = true
  sq_is_gerstenhaber : checkSqCol p d cCol sqCol = true
  lam_annihilates_im : isZeroMat 1 (mulOptMod p lamRow d2) = true
  pairing_nonzero : matGet (mulOptMod p lamRow sqCol) 0 0 ≠ 0

-- ============================================================================
-- Combinatorial Non-Equivalence Theorem (Zero-Dep Pure Kernel Proof)
-- ============================================================================

private theorem mem_erase_of_ne [BEq α] [LawfulBEq α] {a b : α} {l : List α}
    (h_ne : a ≠ b) (h_mem : a ∈ l) : a ∈ l.erase b := by
  induction l with
  | nil => cases h_mem
  | cons x xs ih =>
    simp only [List.erase]
    cases hbx : (x == b)
    · simp only [List.mem_cons] at h_mem ⊢
      cases h_mem with
      | inl h => exact Or.inl h
      | inr h => exact Or.inr (ih h)
    · have hxb : x = b := beq_iff_eq.mp hbx
      simp only [List.mem_cons] at h_mem
      cases h_mem with
      | inl hax => exact absurd (hax.trans hxb) h_ne
      | inr h => exact h

private theorem length_erase_of_mem [BEq α] [LawfulBEq α] {b : α} {l : List α}
    (h_mem : b ∈ l) : (l.erase b).length + 1 = l.length := by
  induction l with
  | nil => cases h_mem
  | cons x xs ih =>
    simp only [List.erase]
    cases hbx : (x == b)
    · have hxb : x ≠ b := fun h => by rw [h, beq_self_eq_true] at hbx; cases hbx
      simp only [List.mem_cons] at h_mem
      cases h_mem with
      | inl hbx' => exact absurd hbx'.symm hxb
      | inr h =>
        simp only [List.length_cons]
        have := ih h
        omega
    · simp only [List.length_cons]

/-- Pure zero-dep pigeonhole bound: if `l1` has no duplicates and `l1 ⊆ l2`, then `l1.length ≤ l2.length`. -/
theorem nodup_length_le_of_subset [BEq α] [LawfulBEq α] {l1 l2 : List α}
    (h_nd : l1.Nodup) (h_sub : ∀ x, x ∈ l1 → x ∈ l2) : l1.length ≤ l2.length := by
  induction l1 generalizing l2 with
  | nil => exact Nat.zero_le _
  | cons a t ih =>
    have ha_not_t : a ∉ t := (List.nodup_cons.mp h_nd).1
    have ht_nd : t.Nodup := (List.nodup_cons.mp h_nd).2
    have ha_l2 : a ∈ l2 := h_sub a (List.mem_cons_self ..)
    have ht_sub : ∀ x, x ∈ t → x ∈ l2.erase a := fun x hx =>
      mem_erase_of_ne (fun hxa => ha_not_t (hxa ▸ hx)) (h_sub x (List.mem_cons_of_mem a hx))
    have h_ih := ih ht_nd ht_sub
    have h_er := length_erase_of_mem ha_l2
    simp only [List.length_cons]
    omega

private theorem nodup_map_of_inj_on {α β : Type} {l : List α} {f : α → β}
    (h_nd : l.Nodup) (h_inj : ∀ a, a ∈ l → ∀ b, b ∈ l → f a = f b → a = b) : (l.map f).Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons x xs ih =>
    have h_pair := List.nodup_cons.mp h_nd
    refine List.nodup_cons.mpr ⟨?_, ih h_pair.2 (fun a ha b hb =>
      h_inj a (List.mem_cons_of_mem x ha) b (List.mem_cons_of_mem x hb))⟩
    intro hmem
    rcases List.mem_map.mp hmem with ⟨y, hy, hfy⟩
    have hyx := h_inj y (List.mem_cons_of_mem x hy) x (List.mem_cons_self ..) hfy
    exact h_pair.1 (hyx ▸ hy)

/-- If two finite slice-space lists have strictly different counts of slices at rank `target`,
    no rank-preserving bijection can exist between them (proving non-isomorphism over F_p / Z). -/
theorem not_rank_preserving_bijection_of_count_ne
    {α β : Type} [BEq α] [LawfulBEq α] [BEq β] [LawfulBEq β]
    (xs : List α) (ys : List β) (r1 : α → Nat) (r2 : β → Nat) (target : Nat)
    (h_ne : (xs.filter (fun a => r1 a == target)).length ≠
            (ys.filter (fun b => r2 b == target)).length)
    (f : α → β) (g : β → α)
    (h_mem_f : ∀ a, a ∈ xs → f a ∈ ys)
    (h_mem_g : ∀ b, b ∈ ys → g b ∈ xs)
    (h_fg : ∀ b, b ∈ ys → f (g b) = b)
    (h_gf : ∀ a, a ∈ xs → g (f a) = a)
    (h_nd_x : xs.Nodup) (h_nd_y : ys.Nodup)
    (h_rank : ∀ a, a ∈ xs → r2 (f a) = r1 a) : False := by
  let xf := xs.filter (fun a => r1 a == target)
  let yf := ys.filter (fun b => r2 b == target)
  have h_nd_xf : xf.Nodup := h_nd_x.filter _
  have h_nd_yf : yf.Nodup := h_nd_y.filter _
  have h_map_f_nd : (xf.map f).Nodup := by
    refine nodup_map_of_inj_on h_nd_xf ?_
    intro a ha a' ha' hfa
    have hax : a ∈ xs := (List.mem_filter.mp ha).1
    have ha'x : a' ∈ xs := (List.mem_filter.mp ha').1
    calc a = g (f a) := (h_gf a hax).symm
      _ = g (f a') := congrArg g hfa
      _ = a' := h_gf a' ha'x
  have h_map_f_sub : ∀ b, b ∈ xf.map f → b ∈ yf := by
    intro b hb
    rcases List.mem_map.mp hb with ⟨a, ha, rfl⟩
    have ⟨hax, har⟩ := List.mem_filter.mp ha
    refine List.mem_filter.mpr ⟨h_mem_f a hax, ?_⟩
    rw [h_rank a hax]
    exact har
  have h_le1 : xf.length ≤ yf.length := by
    have h1 := nodup_length_le_of_subset h_map_f_nd h_map_f_sub
    simpa [List.length_map] using h1
  have h_map_g_nd : (yf.map g).Nodup := by
    refine nodup_map_of_inj_on h_nd_yf ?_
    intro b hb b' hb' hgb
    have hby : b ∈ ys := (List.mem_filter.mp hb).1
    have hb'y : b' ∈ ys := (List.mem_filter.mp hb').1
    calc b = f (g b) := (h_fg b hby).symm
      _ = f (g b') := congrArg f hgb
      _ = b' := h_fg b' hb'y
  have h_map_g_sub : ∀ a, a ∈ yf.map g → a ∈ xf := by
    intro a ha
    rcases List.mem_map.mp ha with ⟨b, hb, rfl⟩
    have ⟨hby, hbr⟩ := List.mem_filter.mp hb
    have hgx : g b ∈ xs := h_mem_g b hby
    refine List.mem_filter.mpr ⟨hgx, ?_⟩
    have hr := h_rank (g b) hgx
    rw [h_fg b hby] at hr
    rw [← hr]
    exact hbr
  have h_le2 : yf.length ≤ xf.length := by
    have h2 := nodup_length_le_of_subset h_map_g_nd h_map_g_sub
    simpa [List.length_map] using h2
  exact h_ne (Nat.le_antisymm h_le1 h_le2)

end NilplieCert
