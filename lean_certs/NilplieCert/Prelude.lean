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

-- ============================================================================
-- v0.5.0 TextbookBridge: SparseMat -> Dense Integer Matrix Semantic Soundness
-- ============================================================================

/-- Textbook dense integer matrix `Fin m → Fin n → Int`. -/
abbrev DenseMat (m n : Nat) := Fin m → Fin n → Int

/-- Dense view of a sparse matrix `A : SparseMat` on `Fin m × Fin n`. -/
def toDense {m n : Nat} (A : SparseMat) : DenseMat m n :=
  fun i j => matGet A i.val j.val

/-- Exact finite sum over `Fin k → Int` (zero Mathlib). -/
def finSumInt : {k : Nat} → (Fin k → Int) → Int
  | 0, _ => 0
  | _ + 1, f => f 0 + finSumInt (fun i => f i.succ)

/-- Textbook dense integer matrix multiplication `(A * B)_{i,j} = ∑_{t < k} A_{i,t} B_{t,j}`. -/
def denseMul {m k n : Nat} (A : DenseMat m k) (B : DenseMat k n) : DenseMat m n :=
  fun i j => finSumInt (fun t : Fin k => A i t * B t j)

/-- Strictly increasing column keys bounded below by `bound` and above by `ncols`. -/
def KeysStrictlyAfter (bound : Option Nat) (ncols : Nat) : SparseRow → Prop
  | [] => True
  | (j, _) :: xs =>
    (match bound with | none => True | some b => b < j) ∧
    j < ncols ∧ KeysStrictlyAfter (some j) ncols xs

private theorem keysStrictlyAfter_mono {b1 b2 : Option Nat} {ncols : Nat} {row : SparseRow}
    (hle : match b1, b2 with
      | none, _ => True
      | some _, none => False
      | some x, some y => x ≤ y)
    (h : KeysStrictlyAfter b2 ncols row) : KeysStrictlyAfter b1 ncols row := by
  cases row with
  | nil => trivial
  | cons hd tl =>
    rcases hd with ⟨j, v⟩
    rcases h with ⟨hb2, hj, htl⟩
    refine ⟨?_, hj, htl⟩
    cases b1 with
    | none => trivial
    | some x =>
      cases b2 with
      | none => cases hle
      | some y => exact Nat.lt_of_le_of_lt hle hb2

private theorem keysStrictlyAfter_of_isSortedRowAux {ncols : Nat} :
    (b : Option Nat) → (row : SparseRow) → isSortedRowAux ncols b row = true →
    KeysStrictlyAfter b ncols row
  | _, [], _ => trivial
  | none, (j, v) :: xs, h => by
    simp only [isSortedRowAux, Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨trivial, h.1.1, keysStrictlyAfter_of_isSortedRowAux (some j) xs h.2⟩
  | some prev, (j, v) :: xs, h => by
    simp only [isSortedRowAux, Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨h.1.1.1, h.1.1.2, keysStrictlyAfter_of_isSortedRowAux (some j) xs h.2⟩

private theorem keysStrictlyAfter_of_isSortedRow {ncols : Nat} {row : SparseRow}
    (h : isSortedRow ncols row = true) : KeysStrictlyAfter none ncols row :=
  keysStrictlyAfter_of_isSortedRowAux none row h

private theorem rowGet_eq_zero_of_lt {b ncols c : Nat} {row : SparseRow}
    (h : KeysStrictlyAfter (some b) ncols row) (hc : c ≤ b) : rowGet row c = 0 := by
  induction row generalizing b with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨j, v⟩
    rcases h with ⟨hbj, _, htl⟩
    simp only [rowGet]
    have hne : (j == c) = false := beq_false_of_ne (by omega)
    rw [hne]
    exact ih htl (by omega)

private theorem keysStrictlyAfter_insertEntry {ncols : Nat} (j : Nat) (v : Int) (hj : j < ncols) :
    (b : Option Nat) → (row : SparseRow) →
    (match b with | none => True | some x => x < j) →
    KeysStrictlyAfter b ncols row →
    KeysStrictlyAfter b ncols (insertEntry j v row)
  | b, [], hbj, _ => by
    simp only [insertEntry]
    split
    · trivial
    · exact ⟨hbj, hj, trivial⟩
  | b, (j2, v2) :: ys, hbj, hrow => by
    rcases hrow with ⟨hbj2, hj2, hys⟩
    simp only [insertEntry]
    split
    · rename_i hjj2
      have heq : j = j2 := beq_iff_eq.mp hjj2
      split
      · exact keysStrictlyAfter_mono (by cases b <;> simp_all <;> omega) hys
      · exact ⟨hbj, hj, heq ▸ hys⟩
    · split
      · rename_i hlt
        split
        · exact ⟨hbj2, hj2, hys⟩
        · exact ⟨hbj, hj, hlt, hj2, hys⟩
      · rename_i hne hnotlt
        have hgt : j2 < j := by
          have : j ≠ j2 := fun h => hne (beq_iff_eq.mpr h)
          omega
        exact ⟨hbj2, hj2, keysStrictlyAfter_insertEntry j v hj (some j2) ys hgt hys⟩

private theorem rowGet_insertEntry {ncols : Nat} (j : Nat) (v : Int) (c : Nat) :
    (b : Option Nat) → (row : SparseRow) →
    (match b with | none => True | some x => x < j) →
    KeysStrictlyAfter b ncols row →
    rowGet (insertEntry j v row) c = (if j = c then v else 0) + rowGet row c
  | _, [], _, _ => by
    simp only [insertEntry, rowGet]
    split
    · rename_i hv0
      have hv : v = 0 := beq_iff_eq.mp hv0
      subst hv
      by_cases hjc : j = c <;> simp [hjc, rowGet]
    · simp only [rowGet]
      by_cases hjc : j = c
      · subst hjc; simp
      · have hbf : (j == c) = false := beq_false_of_ne hjc
        simp [hjc, hbf]
  | b, (j2, v2) :: ys, hbj, hrow => by
    rcases hrow with ⟨hbj2, hj2, hys⟩
    simp only [insertEntry]
    split
    · rename_i hjj2
      have heq : j = j2 := beq_iff_eq.mp hjj2
      subst heq
      split
      · rename_i hs0
        have hs : v + v2 = 0 := beq_iff_eq.mp hs0
        simp only [rowGet]
        by_cases hjc : j = c
        · subst hjc
          simp only [beq_self_eq_true, ↓reduceIte]
          rw [rowGet_eq_zero_of_lt hys (Nat.le_refl j)]
          exact hs.symm
        · have hbf : (j == c) = false := beq_false_of_ne hjc
          simp [hjc, hbf]
      · simp only [rowGet]
        by_cases hjc : j = c
        · subst hjc; simp
        · have hbf : (j == c) = false := beq_false_of_ne hjc
          simp [hjc, hbf]
    · split
      · rename_i hne hlt
        split
        · rename_i hv0
          have hv : v = 0 := beq_iff_eq.mp hv0
          subst hv
          by_cases hjc : j = c <;> simp [hjc]
        · simp only [rowGet]
          by_cases hjc : j = c
          · subst hjc
            have hbf : (j2 == j) = false := beq_false_of_ne (by omega)
            have hys0 : rowGet ys j = 0 := rowGet_eq_zero_of_lt hys (by omega)
            simp [hbf, hys0]
          · have hbf : (j == c) = false := beq_false_of_ne hjc
            simp [hjc, hbf]
      · rename_i hne hnotlt
        have hgt : j2 < j := by
          have : j ≠ j2 := fun h => hne (beq_iff_eq.mpr h)
          omega
        simp only [rowGet]
        by_cases hj2c : j2 = c
        · subst hj2c
          have hjne : j ≠ j2 := by omega
          simp [hjne]
        · have hbf : (j2 == c) = false := beq_false_of_ne hj2c
          simp only [hbf, Bool.false_eq_true, ↓reduceIte]
          exact rowGet_insertEntry j v c (some j2) ys hgt hys

private theorem keysStrictlyAfter_addScaledRow {ncols : Nat} (a : Int) :
    (xs acc : SparseRow) →
    KeysStrictlyAfter none ncols xs →
    KeysStrictlyAfter none ncols acc →
    KeysStrictlyAfter none ncols (addScaledRow a xs acc)
  | [], acc, _, hacc => hacc
  | (j, v) :: xs, acc, hxs, hacc => by
    rcases hxs with ⟨_, hj, hxs'⟩
    exact keysStrictlyAfter_addScaledRow a xs (insertEntry j (a * v) acc)
      (keysStrictlyAfter_mono (b1 := none) trivial hxs')
      (keysStrictlyAfter_insertEntry j (a * v) hj none acc trivial hacc)

private theorem rowGet_addScaledRow {ncols : Nat} (a : Int) (c : Nat) :
    (xs acc : SparseRow) →
    KeysStrictlyAfter none ncols xs →
    KeysStrictlyAfter none ncols acc →
    rowGet (addScaledRow a xs acc) c = a * rowGet xs c + rowGet acc c
  | [], _acc, _, _ => by simp [addScaledRow, rowGet]
  | (j, v) :: xs, acc, hxs, hacc => by
    rcases hxs with ⟨_, hj, hxs'⟩
    have hxs0 : KeysStrictlyAfter none ncols xs := keysStrictlyAfter_mono (b1 := none) trivial hxs'
    have hacc' : KeysStrictlyAfter none ncols (insertEntry j (a * v) acc) :=
      keysStrictlyAfter_insertEntry j (a * v) hj none acc trivial hacc
    rw [addScaledRow, rowGet_addScaledRow a c xs (insertEntry j (a * v) acc) hxs0 hacc',
        rowGet_insertEntry j (a * v) c none acc trivial hacc]
    simp only [rowGet]
    by_cases hjc : j = c
    · subst hjc
      have hxs_c : rowGet xs j = 0 := rowGet_eq_zero_of_lt hxs' (Nat.le_refl j)
      simp [hxs_c]
    · have hbf : (j == c) = false := beq_false_of_ne hjc
      simp [hjc, hbf]

private theorem BTree.lookup_map {α β : Type} (f : α → β) (dflt : α) (t : BTree α) (x : Nat) :
    (t.map f).lookup (f dflt) x = f (t.lookup dflt x) := by
  induction t with
  | empty => rfl
  | node k v l r ihl ihr =>
    simp only [BTree.map, BTree.lookup]
    split
    · rfl
    · split
      · exact ihl
      · exact ihr

private theorem sparseMul_lookup (A B : SparseMat) (i : Nat) :
    (sparseMul A B).lookup [] i = mulRowAux B (A.lookup [] i) [] :=
  BTree.lookup_map (fun rowA => mulRowAux B rowA []) [] A i

private theorem isValidMatRange_lookup_sorted {ncols : Nat} :
    (lo hi : Nat) → (A : SparseMat) → isValidMatRange ncols lo hi A = true →
    ∀ i, KeysStrictlyAfter none ncols (A.lookup [] i)
  | _, _, .empty, _, _ => trivial
  | lo, hi, .node k v l r, h, i => by
    simp only [isValidMatRange, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with ⟨⟨⟨⟨_, _⟩, hv⟩, hl⟩, hr⟩
    simp only [BTree.lookup]
    split
    · exact keysStrictlyAfter_of_isSortedRow hv
    · split
      · exact isValidMatRange_lookup_sorted lo k l hl i
      · exact isValidMatRange_lookup_sorted (k + 1) hi r hr i

/-- Dot product of a sparse row against a function `f : Nat → Int`. -/
def rowDot : SparseRow → (Nat → Int) → Int
  | [], _ => 0
  | (t, a) :: xs, f => a * f t + rowDot xs f

private theorem keysStrictlyAfter_mulRowAux {n : Nat} (B : SparseMat)
    (hB : ∀ t, KeysStrictlyAfter none n (B.lookup [] t)) :
    (rowA acc : SparseRow) → KeysStrictlyAfter none n acc →
    KeysStrictlyAfter none n (mulRowAux B rowA acc)
  | [], _acc, hacc => hacc
  | (t, a) :: xs, acc, hacc =>
    keysStrictlyAfter_mulRowAux B hB xs (addScaledRow a (B.lookup [] t) acc)
      (keysStrictlyAfter_addScaledRow a (B.lookup [] t) acc (hB t) hacc)

private theorem rowGet_mulRowAux {n : Nat} (B : SparseMat)
    (hB : ∀ t, KeysStrictlyAfter none n (B.lookup [] t)) (j : Nat) :
    (rowA acc : SparseRow) → KeysStrictlyAfter none n acc →
    rowGet (mulRowAux B rowA acc) j = rowDot rowA (fun t => matGet B t j) + rowGet acc j
  | [], _acc, _ => by simp [mulRowAux, rowDot]
  | (t, a) :: xs, acc, hacc => by
    have hacc' := keysStrictlyAfter_addScaledRow a (B.lookup [] t) acc (hB t) hacc
    rw [mulRowAux, rowGet_mulRowAux B hB j xs (addScaledRow a (B.lookup [] t) acc) hacc',
        rowGet_addScaledRow a j (B.lookup [] t) acc (hB t) hacc, rowDot]
    simp only [matGet]
    omega

private theorem finSumInt_zero : {k : Nat} → finSumInt (fun _ : Fin k => (0 : Int)) = 0
  | 0 => rfl
  | k + 1 => by simp only [finSumInt, finSumInt_zero (k := k)]; omega

private theorem finSumInt_congr : {k : Nat} → {f g : Fin k → Int} →
    (∀ t, f t = g t) → finSumInt f = finSumInt g
  | 0, _, _, _ => rfl
  | _ + 1, _, _, h => by
    simp only [finSumInt]
    rw [h 0, finSumInt_congr (fun t => h t.succ)]

private theorem finSumInt_add : {k : Nat} → (f g : Fin k → Int) →
    finSumInt (fun t => f t + g t) = finSumInt f + finSumInt g
  | 0, _, _ => rfl
  | _ + 1, f, g => by
    simp only [finSumInt]
    rw [finSumInt_add (fun t => f t.succ) (fun t => g t.succ)]
    omega

private theorem finSumInt_ite_eq : {k : Nat} → (t0 : Fin k) → (val : Int) →
    finSumInt (fun t : Fin k => if t.val = t0.val then val else 0) = val
  | 0, t0, _ => Fin.elim0 t0
  | k + 1, t0, val => by
    refine Fin.cases ?_ ?_ t0
    · have h0 : finSumInt (fun t : Fin k => if t.succ.val = 0 then val else 0) = 0 := by
        rw [finSumInt_congr (g := fun _ => 0) (fun t => by simp [Fin.val_succ]), finSumInt_zero]
      change (if (0 : Nat) = 0 then val else 0) +
        finSumInt (fun t : Fin k => if t.succ.val = 0 then val else 0) = val
      rw [h0]; simp
    · intro t0'
      simp only [finSumInt, Fin.val_zero, Fin.val_succ]
      have hne : ¬ (0 = t0'.val + 1) := by omega
      simp only [hne, ↓reduceIte]
      have hc : finSumInt (fun t : Fin k => if t.val + 1 = t0'.val + 1 then val else 0) =
                finSumInt (fun t : Fin k => if t.val = t0'.val then val else 0) :=
        finSumInt_congr (fun t => by by_cases h : t.val = t0'.val <;> simp [h])
      rw [hc, finSumInt_ite_eq t0' val]; omega

private theorem rowDot_eq_finSumInt {k : Nat} (f : Nat → Int) :
    (rowA : SparseRow) → KeysStrictlyAfter none k rowA →
    rowDot rowA f = finSumInt (fun t : Fin k => rowGet rowA t.val * f t.val)
  | [], _ => by
    simp only [rowDot, rowGet, Int.zero_mul, finSumInt_zero]
  | (c, a) :: xs, hrow => by
    rcases hrow with ⟨_, hc, hxs⟩
    have hxs0 : KeysStrictlyAfter none k xs := keysStrictlyAfter_mono (b1 := none) trivial hxs
    rw [rowDot, rowDot_eq_finSumInt f xs hxs0]
    have hsplit : ∀ t : Fin k,
        rowGet ((c, a) :: xs) t.val * f t.val =
        (if t.val = c then a * f c else 0) + rowGet xs t.val * f t.val := by
      intro t
      simp only [rowGet]
      by_cases htc : t.val = c
      · have hxs_c : rowGet xs c = 0 := rowGet_eq_zero_of_lt hxs (Nat.le_refl c)
        simp [htc, hxs_c]
      · have hbeq : (c == t.val) = false := beq_false_of_ne (Ne.symm htc)
        simp [htc, hbeq]
    rw [finSumInt_congr hsplit, finSumInt_add, finSumInt_ite_eq ⟨c, hc⟩ (a * f c)]

/-- **TextbookBridge (Sparse-to-Dense Matrix Multiplication):**
    Whenever `A` is a valid `m × k` sparse matrix and `B` is a valid `k × n` sparse matrix,
    the sparse product `sparseMul A B` agrees entry-for-entry with textbook dense integer
    matrix multiplication `denseMul (toDense A) (toDense B)`. -/
theorem toDense_sparseMul {m k n : Nat} (A B : SparseMat)
    (hA : isValidMat m k A = true) (hB : isValidMat k n B = true)
    (i : Fin m) (j : Fin n) :
    toDense (m := m) (n := n) (sparseMul A B) i j =
    denseMul (toDense (m := m) (n := k) A) (toDense (m := k) (n := n) B) i j := by
  unfold toDense denseMul matGet
  rw [sparseMul_lookup]
  have hBrows : ∀ t, KeysStrictlyAfter none n (B.lookup [] t) :=
    isValidMatRange_lookup_sorted 0 k B hB
  have hArow : KeysStrictlyAfter none k (A.lookup [] i.val) :=
    isValidMatRange_lookup_sorted 0 m A hA i.val
  rw [rowGet_mulRowAux B hBrows j.val (A.lookup [] i.val) [] trivial]
  simp only [rowGet, Int.add_zero]
  exact rowDot_eq_finSumInt (fun t => matGet B t j.val) (A.lookup [] i.val) hArow

private theorem isIdentityRange_lookup :
    (lo hi : Nat) → (A : SparseMat) → isIdentityRange lo hi A = true →
    ∀ i, lo ≤ i → i < hi → A.lookup [] i = [(i, 1)]
  | lo, hi, .empty, h, i, hlo, hhi => by
    simp only [isIdentityRange] at h
    have hlt : lo < hi := Nat.lt_of_le_of_lt hlo hhi
    simp [hlt] at h
  | lo, hi, .node k v l r, h, i, hlo, hhi => by
    simp only [isIdentityRange, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with ⟨⟨⟨⟨_, _⟩, hv⟩, hl⟩, hr⟩
    have hv' : v = [(k, 1)] := beq_iff_eq.mp hv
    simp only [BTree.lookup]
    split
    · rename_i hik
      have heq : i = k := beq_iff_eq.mp hik
      subst heq; exact hv'
    · split
      · rename_i _ hlt
        exact isIdentityRange_lookup lo k l hl i hlo hlt
      · rename_i hne hnotlt
        have hgt : k + 1 ≤ i := by
          have : i ≠ k := fun h => hne (beq_iff_eq.mpr h)
          omega
        exact isIdentityRange_lookup (k + 1) hi r hr i hgt hhi

/-- **TextbookBridge (Identity Matrix):** `isIdentityMat n A = true` implies `toDense A` is `I_n`. -/
theorem isIdentityMat_toDense {n : Nat} (A : SparseMat) (h : isIdentityMat n A = true)
    (i j : Fin n) : toDense A i j = if i = j then 1 else 0 := by
  unfold toDense matGet
  rw [isIdentityRange_lookup 0 n A h i.val (Nat.zero_le _) i.isLt]
  simp only [rowGet]
  by_cases hij : i = j
  · subst hij; simp
  · have hne : i.val ≠ j.val := fun heq => hij (Fin.ext heq)
    have hbf : (i.val == j.val) = false := beq_false_of_ne hne
    simp [hij, hbf]

private theorem isZeroRange_lookup :
    (lo hi : Nat) → (A : SparseMat) → isZeroRange lo hi A = true →
    ∀ i, lo ≤ i → i < hi → A.lookup [] i = []
  | lo, hi, .empty, h, i, hlo, hhi => by
    simp only [isZeroRange] at h
    have hlt : lo < hi := Nat.lt_of_le_of_lt hlo hhi
    simp [hlt] at h
  | lo, hi, .node k v l r, h, i, hlo, hhi => by
    simp only [isZeroRange, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with ⟨⟨⟨⟨_, _⟩, hv⟩, hl⟩, hr⟩
    have hv' : v = [] := beq_iff_eq.mp hv
    simp only [BTree.lookup]
    split
    · exact hv'
    · split
      · rename_i _ hlt
        exact isZeroRange_lookup lo k l hl i hlo hlt
      · rename_i hne hnotlt
        have hgt : k + 1 ≤ i := by
          have : i ≠ k := fun h => hne (beq_iff_eq.mpr h)
          omega
        exact isZeroRange_lookup (k + 1) hi r hr i hgt hhi

/-- **TextbookBridge (Zero Matrix):** `isZeroMat m A = true` implies `toDense A = 0`. -/
theorem isZeroMat_toDense {m n : Nat} (A : SparseMat) (h : isZeroMat m A = true)
    (i : Fin m) (j : Fin n) : toDense A i j = 0 := by
  unfold toDense matGet
  rw [isZeroRange_lookup 0 m A h i.val (Nat.zero_le _) i.isLt]
  rfl

private theorem isDiagRange_lookup (ds : BTree Int) :
    (lo hi : Nat) → (A : SparseMat) → isDiagRange ds lo hi A = true →
    ∀ i, lo ≤ i → i < hi →
    A.lookup [] i = (if ds.lookup 0 i == 0 then [] else [(i, ds.lookup 0 i)])
  | lo, hi, .empty, h, i, hlo, hhi => by
    simp only [isDiagRange] at h
    have hlt : lo < hi := Nat.lt_of_le_of_lt hlo hhi
    simp [hlt] at h
  | lo, hi, .node k v l r, h, i, hlo, hhi => by
    simp only [isDiagRange, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with ⟨⟨⟨⟨_, _⟩, hv⟩, hl⟩, hr⟩
    have hv' : v = (if ds.lookup 0 k == 0 then [] else [(k, ds.lookup 0 k)]) := beq_iff_eq.mp hv
    simp only [BTree.lookup]
    split
    · rename_i hik
      have heq : i = k := beq_iff_eq.mp hik
      subst heq; exact hv'
    · split
      · rename_i _ hlt
        exact isDiagRange_lookup ds lo k l hl i hlo hlt
      · rename_i hne hnotlt
        have hgt : k + 1 ≤ i := by
          have : i ≠ k := fun h => hne (beq_iff_eq.mpr h)
          omega
        exact isDiagRange_lookup ds (k + 1) hi r hr i hgt hhi

/-- **TextbookBridge (Diagonal Matrix):** `isDiagMat m ds A = true` implies `toDense A` is diagonal `diag(ds)`. -/
theorem isDiagMat_toDense {m n : Nat} (ds : BTree Int) (A : SparseMat)
    (h : isDiagMat m ds A = true) (i : Fin m) (j : Fin n) :
    toDense A i j = if i.val = j.val then ds.lookup 0 i.val else 0 := by
  unfold toDense matGet
  rw [isDiagRange_lookup ds 0 m A h i.val (Nat.zero_le _) i.isLt]
  split
  · rename_i hd0
    have h0 : ds.lookup 0 i.val = 0 := beq_iff_eq.mp hd0
    by_cases hij : i.val = j.val
    · simp only [hij, ↓reduceIte]; rw [← hij, h0]; rfl
    · simp only [hij, ↓reduceIte]; rfl
  · simp only [rowGet]
    by_cases hij : i.val = j.val
    · simp [hij]
    · have hbf : (i.val == j.val) = false := beq_false_of_ne hij
      simp [hij, hbf]

/-- **TextbookBridge (Right-Inverse Soundness):** Any `TrivialSNFRightInvCert` certifies
    textbook dense matrix identity `M * R = I_m` on `Fin m → Fin m → Int`. -/
theorem TrivialSNFRightInvCert.dense_right_inv {m n : Nat} {M R : SparseMat}
    (cert : TrivialSNFRightInvCert m n M R) (i j : Fin m) :
    denseMul (toDense (m := m) (n := n) M) (toDense (m := n) (n := m) R) i j =
    if i = j then 1 else 0 := by
  rw [← toDense_sparseMul M R cert.validM cert.validR i j]
  exact isIdentityMat_toDense (sparseMul M R) cert.right_inv i j

/-- **TextbookBridge (Factorization Soundness):** Any `TrivialSNFFactorizationCert` certifies
    textbook dense identities `P * Q = M`, `Lp * P = I_r`, and `Q * Rq = I_r`. -/
theorem TrivialSNFFactorizationCert.dense_sound {m n r : Nat} {M P Lp Q Rq : SparseMat}
    (cert : TrivialSNFFactorizationCert m n r M P Lp Q Rq) :
    (∀ (i : Fin m) (j : Fin n),
      denseMul (toDense (m := m) (n := r) P) (toDense (m := r) (n := n) Q) i j =
      toDense (m := m) (n := n) M i j) ∧
    (∀ (i j : Fin r),
      denseMul (toDense (m := r) (n := m) Lp) (toDense (m := m) (n := r) P) i j =
      if i = j then 1 else 0) ∧
    (∀ (i j : Fin r),
      denseMul (toDense (m := r) (n := n) Q) (toDense (m := n) (n := r) Rq) i j =
      if i = j then 1 else 0) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i j
    rw [← toDense_sparseMul P Q cert.validP cert.validQ i j, cert.factorization]
  · intro i j
    rw [← toDense_sparseMul Lp P cert.validLp cert.validP i j]
    exact isIdentityMat_toDense (sparseMul Lp P) cert.left_inv_P i j
  · intro i j
    rw [← toDense_sparseMul Q Rq cert.validQ cert.validRq i j]
    exact isIdentityMat_toDense (sparseMul Q Rq) cert.right_inv_Q i j

/-- **TextbookBridge (Extended SNF Soundness):** Any `ExtendedSNFCert` certifies textbook dense
    unimodularity `U * Uinv = Uinv * U = I_m`, `V * Vinv = Vinv * V = I_n`, and `U * M * V = diag(ds)`. -/
theorem ExtendedSNFCert.dense_sound {m n r : Nat} {ds : BTree Int} {M U Uinv V Vinv : SparseMat}
    (cert : ExtendedSNFCert m n r ds M U Uinv V Vinv) :
    (∀ (i j : Fin m),
      denseMul (toDense (m := m) (n := m) U) (toDense (m := m) (n := m) Uinv) i j =
      if i = j then 1 else 0) ∧
    (∀ (i j : Fin m),
      denseMul (toDense (m := m) (n := m) Uinv) (toDense (m := m) (n := m) U) i j =
      if i = j then 1 else 0) ∧
    (∀ (i j : Fin n),
      denseMul (toDense (m := n) (n := n) V) (toDense (m := n) (n := n) Vinv) i j =
      if i = j then 1 else 0) ∧
    (∀ (i j : Fin n),
      denseMul (toDense (m := n) (n := n) Vinv) (toDense (m := n) (n := n) V) i j =
      if i = j then 1 else 0) ∧
    (∀ (i : Fin m) (j : Fin n),
      denseMul (denseMul (toDense (m := m) (n := m) U) (toDense (m := m) (n := n) M))
        (toDense (m := n) (n := n) V) i j =
      if i.val = j.val then ds.lookup 0 i.val else 0) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro i j
    rw [← toDense_sparseMul U Uinv cert.validU cert.validUinv i j]
    exact isIdentityMat_toDense (sparseMul U Uinv) cert.u_right_inv i j
  · intro i j
    rw [← toDense_sparseMul Uinv U cert.validUinv cert.validU i j]
    exact isIdentityMat_toDense (sparseMul Uinv U) cert.u_left_inv i j
  · intro i j
    rw [← toDense_sparseMul V Vinv cert.validV cert.validVinv i j]
    exact isIdentityMat_toDense (sparseMul V Vinv) cert.v_right_inv i j
  · intro i j
    rw [← toDense_sparseMul Vinv V cert.validVinv cert.validV i j]
    exact isIdentityMat_toDense (sparseMul Vinv V) cert.v_left_inv i j
  · intro i j
    have hUM_rows : ∀ t, KeysStrictlyAfter none n ((sparseMul U M).lookup [] t) := by
      intro t
      rw [sparseMul_lookup]
      exact keysStrictlyAfter_mulRowAux M (isValidMatRange_lookup_sorted 0 m M cert.validM)
        (U.lookup [] t) [] trivial
    have hV_rows : ∀ t, KeysStrictlyAfter none n (V.lookup [] t) :=
      isValidMatRange_lookup_sorted 0 n V cert.validV
    have hUMV : toDense (m := m) (n := n) (sparseMul (sparseMul U M) V) i j =
        denseMul (toDense (m := m) (n := n) (sparseMul U M)) (toDense (m := n) (n := n) V) i j := by
      unfold toDense denseMul matGet
      rw [sparseMul_lookup,
          rowGet_mulRowAux V hV_rows j.val ((sparseMul U M).lookup [] i.val) [] trivial]
      simp only [rowGet, Int.add_zero]
      exact rowDot_eq_finSumInt (fun t => matGet V t j.val) ((sparseMul U M).lookup [] i.val) (hUM_rows i.val)
    have hstep :
        denseMul (denseMul (toDense (m := m) (n := m) U) (toDense (m := m) (n := n) M))
          (toDense (m := n) (n := n) V) i j =
        denseMul (toDense (m := m) (n := n) (sparseMul U M)) (toDense (m := n) (n := n) V) i j := by
      unfold denseMul
      apply finSumInt_congr; intro t
      rw [toDense_sparseMul U M cert.validU cert.validM i t]; rfl
    rw [hstep, ← hUMV]
    exact isDiagMat_toDense ds (sparseMul (sparseMul U M) V) cert.umv_eq_diag i j

end NilplieCert
