"""Phase 3: Pure-Kernel Zero-Dependency Lean 4 Certificate Emitter.

Splits matrix verification cleanly into two tracks so Lean 4.36.0's pure kernel
checks every certificate rapidly with ZERO `native_decide` and strict 3-axiom
compliance (`propext`, `Classical.choice`, `Quot.sound` under `leanchecker --fresh`):

  - Track 1 (Trivial-SNF fast path):
      * Full row rank (`r = m`): emits a single exact integer right-inverse `R`
        verifying `M * R = I_m` (computed via FLINT `hnf(transform=True)`).
      * Rank-deficient trivial SNF (`r < min(m, n)`, e.g. balanced 2|2 cuts on
        k = 3 hypergraphs): emits a compact factorization `(P, L_P, Q, R_Q)`
        verifying `P * Q = M`, `L_P * P = I_r`, `Q * R_Q = I_r`.
      * Exact mod-p slice rank: emits lower-bound pivot submatrix inverse +
        upper-bound left-kernel basis & submatrix inverse, linked explicitly to `M`
        via `extractSubmat`, plus a zero-dep bijection non-existence proof.

  - Track 2 (Extended-SNF unimodular path, invoked only when torsion appears):
      * Emits explicit sparse unimodular `(U, U_inv, V, V_inv)` (Markowitz-pivoted)
        verifying `U * U_inv = I_m`, `U_inv * U = I_m`, `V * V_inv = I_n`,
        `V_inv * V = I_n`, and `U * M * V = diag(d_1, ..., d_r)` with `d_i | d_{i+1}`.

All matrices are encoded as balanced binary row trees (`BTree SparseRow`) so kernel
recursion depth is O(log m) even on 226 x 186 coboundary matrices (`K_4` char-3).
"""

from __future__ import annotations

import itertools
import re
import subprocess
import tempfile
import time
from collections.abc import Sequence
from pathlib import Path

from nilplie.cohomology import ce_h2_adjoint_weight_neg2_matrix
from nilplie.constructors import (
    GraphLieModel,
    HypergraphLieModel,
    complete_graph,
    from_graph6,
    from_hypergraph,
    hypergraph_disjoint_triple_twist,
    hypergraph_link_quad_twist,
    paper4_twisted_zform,
)
from nilplie.deformations import (
    ce_adjoint_coboundary_matrix,
    ce_adjoint_cohomology,
    check_obstruction_witness,
    find_obstructed_cocycle,
)
from nilplie.enumeration import decode_hypergraph_canon
from nilplie.flattenings import BALANCED_2V2_CUTS
from nilplie.flint_linalg import (
    extended_snf_z,
    mod_p_rank_certificate,
    right_inverse_z,
    snf_invariants,
    trivial_snf_factorization_z,
)
from nilplie.ingestion import free_nilpotent_2_3, vergne_filiform
from nilplie.operators import operator_linear_system
from nilplie.tensor import IntegralStructureTensor

ALLOWED_LEAN_AXIOMS: frozenset[str] = frozenset({"propext", "Classical.choice", "Quot.sound"})

LEAN_TOOLCHAIN = "leanprover/lean4:v4.36.0\n"

PRELUDE_LEAN = r'''/-!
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
'''


def _sanitize_lean_ident(raw: str) -> str:
    s = re.sub(r"[^A-Za-z0-9_]", "_", raw)
    if not s or not (s[0].isalpha() or s[0] == "_"):
        s = f"C_{s}"
    return s


def _fmt_int_lean(v: int) -> str:
    return f"({v})" if v < 0 else str(v)


def _fmt_sparse_row(row: Sequence[int]) -> str:
    items = [f"({j}, {_fmt_int_lean(int(v))})" for j, v in enumerate(row) if int(v) != 0]
    return "[" + ", ".join(items) + "]"


def _fmt_btree(mat_rows: Sequence[Sequence[int]], lo: int = 0, hi: int | None = None) -> str:
    """Format an integer matrix directly as a balanced Lean `BTree SparseRow` literal."""
    if hi is None:
        hi = len(mat_rows)
    if lo >= hi:
        return ".empty"
    mid = (lo + hi) // 2
    left = _fmt_btree(mat_rows, lo, mid)
    right = _fmt_btree(mat_rows, mid + 1, hi)
    return f"(.node {mid} {_fmt_sparse_row(mat_rows[mid])} {left} {right})"


def _fmt_nat_list(xs: Sequence[int]) -> str:
    return "[" + ", ".join(str(int(x)) for x in xs) + "]"


def _fmt_int_btree(xs: Sequence[int], lo: int = 0, hi: int | None = None) -> str:
    """Format an integer list as a balanced Lean `BTree Int` literal (O(log r) depth)."""
    if hi is None:
        hi = len(xs)
    if lo >= hi:
        return ".empty"
    mid = (lo + hi) // 2
    left = _fmt_int_btree(xs, lo, mid)
    right = _fmt_int_btree(xs, mid + 1, hi)
    return f"(.node {mid} {_fmt_int_lean(int(xs[mid]))} {left} {right})"


def _emit_matrix_cert_block(
    prefix: str,
    mat: Sequence[Sequence[int]],
    *,
    force_extended: bool = False,
) -> tuple[str, list[str]]:
    """Emit either Track 1 (right-inverse or factorization) or Track 2 (extended SNF)
    Lean 4 definitions and theorem for integer matrix `mat`.
    """
    m = len(mat)
    n = len(mat[0]) if m > 0 else 0
    invs = snf_invariants(mat)
    r = len(invs)
    trivial = all(d == 1 for d in invs)

    lines: list[str] = [f"def {prefix}_M : SparseMat := {_fmt_btree(mat)}"]
    theorems: list[str] = []

    if trivial and not force_extended and r == m:
        # Track 1A: single right-inverse M * R = I_m
        R = right_inverse_z(mat)
        lines.append(f"def {prefix}_R : SparseMat := {_fmt_btree(R)}")
        thm = f"{prefix}_snf_trivial"
        lines.extend(
            [
                f"theorem {thm} : TrivialSNFRightInvCert {m} {n} {prefix}_M {prefix}_R where",
                "  validM := by rfl",
                "  validR := by rfl",
                "  right_inv := by rfl",
            ]
        )
        theorems.append(thm)
    elif trivial and not force_extended:
        # Track 1B: rank-r factorization M = P * Q, L_P * P = I_r, Q * R_Q = I_r
        P, Lp, Q, Rq = trivial_snf_factorization_z(mat)
        lines.append(f"def {prefix}_P : SparseMat := {_fmt_btree(P)}")
        lines.append(f"def {prefix}_Lp : SparseMat := {_fmt_btree(Lp)}")
        lines.append(f"def {prefix}_Q : SparseMat := {_fmt_btree(Q)}")
        lines.append(f"def {prefix}_Rq : SparseMat := {_fmt_btree(Rq)}")
        thm = f"{prefix}_snf_trivial"
        lines.extend(
            [
                f"theorem {thm} : TrivialSNFFactorizationCert {m} {n} {r} {prefix}_M {prefix}_P {prefix}_Lp {prefix}_Q {prefix}_Rq where",
                "  validM := by rfl",
                "  validP := by rfl",
                "  validLp := by rfl",
                "  validQ := by rfl",
                "  validRq := by rfl",
                "  factorization := by rfl",
                "  left_inv_P := by rfl",
                "  right_inv_Q := by rfl",
            ]
        )
        theorems.append(thm)
    else:
        # Track 2: exact Extended SNF unimodular certificate
        U, U_inv, diag, V, V_inv = extended_snf_z(mat)
        rk = len(diag)
        lines.append(f"def {prefix}_diag : BTree Int := {_fmt_int_btree(diag)}")
        lines.append(f"def {prefix}_U : SparseMat := {_fmt_btree(U)}")
        lines.append(f"def {prefix}_Uinv : SparseMat := {_fmt_btree(U_inv)}")
        lines.append(f"def {prefix}_V : SparseMat := {_fmt_btree(V)}")
        lines.append(f"def {prefix}_Vinv : SparseMat := {_fmt_btree(V_inv)}")
        thm = f"{prefix}_extended_snf"
        lines.extend(
            [
                f"theorem {thm} : ExtendedSNFCert {m} {n} {rk} {prefix}_diag {prefix}_M {prefix}_U {prefix}_Uinv {prefix}_V {prefix}_Vinv where",
                "  validM := by rfl",
                "  validU := by rfl",
                "  validUinv := by rfl",
                "  validV := by rfl",
                "  validVinv := by rfl",
                "  snf_diag_valid := by rfl",
                "  u_right_inv := by rfl",
                "  u_left_inv := by rfl",
                "  v_right_inv := by rfl",
                "  v_left_inv := by rfl",
                "  umv_eq_diag := by rfl",
            ]
        )
        theorems.append(thm)
    return "\n".join(lines), theorems


def _mode4_flat_slices(tensor: IntegralStructureTensor, n: int, m: int) -> list[list[list[int]]]:
    """Return the `m` mode-4 slices of an order-4 tensor, each flattened as an `n × n^2` integer matrix."""
    slices = [[[0] * (n * n) for _ in range(n)] for _ in range(m)]
    for (i, j, l_idx, e_id), val in tensor.entries.items():
        if 0 <= i < n and 0 <= j < n and 0 <= l_idx < n <= e_id < n + m:
            slices[e_id - n][i][j * n + l_idx] += val
    return slices


def _emit_mod2_slice_separation_block(
    prefix: str,
    std_tensor: IntegralStructureTensor,
    tw_tensor: IntegralStructureTensor,
    n: int,
    m: int,
    target_rank: int,
) -> tuple[str, list[str]]:
    """Emit exact mod-2 mode-4 slice-rank certificates for all `2^m` combinations (for `m = 2`)
    of `std_tensor` and `tw_tensor`, plus a pure-kernel non-equivalence theorem.
    """
    if m != 2:
        raise ValueError("Exact 2-slice mod-2 separation emitter currently expects m = 2.")
    std_sl = _mode4_flat_slices(std_tensor, n, m)
    tw_sl = _mode4_flat_slices(tw_tensor, n, m)
    ncols = n * n
    lines: list[str] = []
    theorems: list[str] = []

    def emit_family(tag: str, sl: list[list[list[int]]]) -> list[int]:
        lines.append(f"def {prefix}_{tag}_S0 : SparseMat := {_fmt_btree(sl[0])}")
        lines.append(f"def {prefix}_{tag}_S1 : SparseMat := {_fmt_btree(sl[1])}")
        ranks: list[int] = []
        for idx, (c0, c1) in enumerate(((0, 0), (1, 0), (0, 1), (1, 1))):
            comb = [
                [(c0 * sl[0][i][j] + c1 * sl[1][i][j]) % 2 for j in range(ncols)]
                for i in range(n)
            ]
            cert = mod_p_rank_certificate(comb, 2)
            r = int(cert["rank"])
            ranks.append(r)
            piv_r = list(cert["pivot_rows"])
            piv_c = list(cert["pivot_cols"])
            piv_inv = list(cert["pivot_inv"])
            ker = list(cert["left_kernel"])
            ker_c = list(cert["kernel_cols"])
            ker_inv = list(cert["kernel_sub_inv"])
            sub_m = [[comb[i][j] % 2 for j in piv_c] for i in piv_r]
            k_sub = [[ker[i][j] % 2 for j in ker_c] for i in range(n - r)]

            cid = f"{prefix}_{tag}_C{idx}"
            lines.append(f"def {cid} : SparseMat := {_fmt_btree(comb)}")
            lines.append(f"def {cid}_sub : SparseMat := {_fmt_btree(sub_m)}")
            lines.append(f"def {cid}_subInv : SparseMat := {_fmt_btree(piv_inv)}")
            lines.append(f"def {cid}_K : SparseMat := {_fmt_btree(ker)}")
            lines.append(f"def {cid}_Ksub : SparseMat := {_fmt_btree(k_sub)}")
            lines.append(f"def {cid}_KsubInv : SparseMat := {_fmt_btree(ker_inv)}")
            lines.append(
                f"theorem {cid}_comb : isComb2Mod 2 {c0} {c1} {n} {prefix}_{tag}_S0 {prefix}_{tag}_S1 {cid} = true := by rfl"
            )
            thm_r = f"{cid}_rank"
            lines.extend(
                [
                    f"theorem {thm_r} : ModPRankCert 2 {n} {ncols} {r} {cid} {cid}_sub {cid}_subInv {cid}_K {cid}_Ksub {cid}_KsubInv {_fmt_nat_list(piv_r)} {_fmt_nat_list(piv_c)} {_fmt_nat_list(ker_c)} where",
                    "  p_ge_two := by decide",
                    "  validM := by rfl",
                    "  pivRows_ok := ⟨by rfl, by rfl⟩",
                    "  pivCols_ok := ⟨by rfl, by rfl⟩",
                    "  subM_linked := by rfl",
                    "  validSubInv := by rfl",
                    "  lower_bound := by rfl",
                    "  validK := by rfl",
                    "  upper_annihilates := by rfl",
                    "  kerCols_ok := ⟨by rfl, by rfl⟩",
                    "  Ksub_linked := by rfl",
                    "  validKsubInv := by rfl",
                    "  upper_indep := by rfl",
                ]
            )
            theorems.extend([f"{cid}_comb", thm_r])
        return ranks

    std_ranks = emit_family("std", std_sl)
    tw_ranks = emit_family("tw", tw_sl)
    assert std_ranks.count(target_rank) != tw_ranks.count(target_rank)

    lines.extend(
        [
            f"def {prefix}_stdRank : Fin 4 → Nat",
            f"  | ⟨0, _⟩ => {std_ranks[0]}",
            f"  | ⟨1, _⟩ => {std_ranks[1]}",
            f"  | ⟨2, _⟩ => {std_ranks[2]}",
            f"  | ⟨3, _⟩ => {std_ranks[3]}",
            f"def {prefix}_twRank : Fin 4 → Nat",
            f"  | ⟨0, _⟩ => {tw_ranks[0]}",
            f"  | ⟨1, _⟩ => {tw_ranks[1]}",
            f"  | ⟨2, _⟩ => {tw_ranks[2]}",
            f"  | ⟨3, _⟩ => {tw_ranks[3]}",
            f"theorem {prefix}_rank_count_ne :",
            f"    (fin4Coords.filter (fun a => {prefix}_stdRank a == {target_rank})).length ≠",
            f"    (fin4Coords.filter (fun b => {prefix}_twRank b == {target_rank})).length := by decide",
            f"theorem {prefix}_no_mod2_rank_preserving_equiv",
            "    (f g : Fin 4 → Fin 4)",
            "    (h_fg : ∀ b, b ∈ fin4Coords → f (g b) = b)",
            "    (h_gf : ∀ a, a ∈ fin4Coords → g (f a) = a)",
            f"    (h_rank : ∀ a, a ∈ fin4Coords → {prefix}_twRank (f a) = {prefix}_stdRank a) : False := by",
            "  exact not_rank_preserving_bijection_of_count_ne fin4Coords fin4Coords",
            f"    {prefix}_stdRank {prefix}_twRank {target_rank} {prefix}_rank_count_ne f g",
            "    (fun a _ => mem_fin4Coords (f a))",
            "    (fun b _ => mem_fin4Coords (g b))",
            "    h_fg h_gf (by decide) (by decide) h_rank",
        ]
    )
    theorems.extend([f"{prefix}_rank_count_ne", f"{prefix}_no_mod2_rank_preserving_equiv"])
    return "\n".join(lines), theorems


def emit_k3_seven_flattening_blind_cert(
    hmodel: HypergraphLieModel,
    twisted: IntegralStructureTensor,
    *,
    module_name: str,
    target_rank: int,
    standalone: bool = False,
) -> tuple[str, list[str]]:
    """Track 1 Showcase Emitter: certifies that BOTH `hmodel` and `twisted` are SNF-trivial across
    ALL 7 matricizations (four 1|3 right-inverses + three 2|2 factorizations) AND proves exact
    mod-2 slice-rank separation (zero `native_decide`).
    """
    axes = [hmodel.v_indices, hmodel.v_indices, hmodel.v_indices, hmodel.e_indices]
    ns = _sanitize_lean_ident(module_name)
    header = (
        PRELUDE_LEAN + f"\nnamespace NilplieCert.{ns}\nopen NilplieCert\n"
        if standalone
        else f"import NilplieCert.Prelude\n\nnamespace NilplieCert.{ns}\nopen NilplieCert\n"
    )
    blocks: list[str] = [header]
    all_theorems: list[str] = []

    for tag, tens in (("std", hmodel.tensor), ("tw", twisted)):
        for mode in (1, 2, 3, 4):
            mat = tens.mode_flattening(mode, axis_indices=axes)
            blk, thms = _emit_matrix_cert_block(f"{tag}_m{mode}", mat)
            blocks.append(blk)
            all_theorems.extend(f"NilplieCert.{ns}.{t}" for t in thms)
        for cut_i, (rm, cm) in enumerate(BALANCED_2V2_CUTS, start=1):
            mat = tens.matricization(rm, cm, axis_indices=axes)
            blk, thms = _emit_matrix_cert_block(f"{tag}_cut2v2_{cut_i}", mat)
            blocks.append(blk)
            all_theorems.extend(f"NilplieCert.{ns}.{t}" for t in thms)

    if hmodel.m == 2:
        sep_blk, sep_thms = _emit_mod2_slice_separation_block(
            "sep", hmodel.tensor, twisted, hmodel.n, hmodel.m, target_rank=target_rank
        )
        blocks.append(sep_blk)
        all_theorems.extend(f"NilplieCert.{ns}.{t}" for t in sep_thms)

    blocks.append(f"\nend NilplieCert.{ns}\n")
    return "\n\n".join(blocks), all_theorems


def emit_k3_2v2_torsion_cert(
    hmodel: HypergraphLieModel,
    twisted: IntegralStructureTensor,
    *,
    module_name: str,
    standalone: bool = False,
) -> tuple[str, list[str]]:
    """Track 2A Showcase Emitter (e.g. `H3:5:0-1-2;0-1-3;0-1-4;2-3-4`):
    proves that standard `hmodel` is trivial on all 7 cuts (Track 1), while `twisted` has
    all four 1|3 flattenings trivial (Track 1 right-inverses) yet exposes exact 2-torsion
    `diag(1^9, 2)` on all three balanced 2|2 cuts via Track 2 `ExtendedSNFCert`!
    """
    axes = [hmodel.v_indices, hmodel.v_indices, hmodel.v_indices, hmodel.e_indices]
    ns = _sanitize_lean_ident(module_name)
    header = (
        PRELUDE_LEAN + f"\nnamespace NilplieCert.{ns}\nopen NilplieCert\n"
        if standalone
        else f"import NilplieCert.Prelude\n\nnamespace NilplieCert.{ns}\nopen NilplieCert\n"
    )
    blocks: list[str] = [header]
    all_theorems: list[str] = []

    # Standard hypergraph: all 7 cuts trivial via Track 1
    for mode in (1, 2, 3, 4):
        blk, thms = _emit_matrix_cert_block(f"std_m{mode}", hmodel.tensor.mode_flattening(mode, axis_indices=axes))
        blocks.append(blk)
        all_theorems.extend(f"NilplieCert.{ns}.{t}" for t in thms)
    for cut_i, (rm, cm) in enumerate(BALANCED_2V2_CUTS, start=1):
        blk, thms = _emit_matrix_cert_block(
            f"std_cut2v2_{cut_i}", hmodel.tensor.matricization(rm, cm, axis_indices=axes)
        )
        blocks.append(blk)
        all_theorems.extend(f"NilplieCert.{ns}.{t}" for t in thms)

    # Twisted hypergraph: four 1|3 cuts trivial (Track 1 right-inverses), balanced 2|2 cuts via Track 2 ExtendedSNF!
    for mode in (1, 2, 3, 4):
        blk, thms = _emit_matrix_cert_block(f"tw_m{mode}", twisted.mode_flattening(mode, axis_indices=axes))
        blocks.append(blk)
        all_theorems.extend(f"NilplieCert.{ns}.{t}" for t in thms)
    for cut_i, (rm, cm) in enumerate(BALANCED_2V2_CUTS, start=1):
        mat = twisted.matricization(rm, cm, axis_indices=axes)
        blk, thms = _emit_matrix_cert_block(f"tw_cut2v2_{cut_i}", mat, force_extended=True)
        blocks.append(blk)
        all_theorems.extend(f"NilplieCert.{ns}.{t}" for t in thms)
        # Explicit torsion-count and mod-2 rank-drop corollaries
        cor_t = f"tw_cut2v2_{cut_i}_has_2_torsion"
        cor_r = f"tw_cut2v2_{cut_i}_mod2_rank_drop"
        blocks.append(
            "\n".join(
                [
                    f"theorem {cor_t} : torsionCount 2 tw_cut2v2_{cut_i}_diag = 1 := by rfl",
                    f"theorem {cor_r} : tw_cut2v2_{cut_i}_extended_snf.rankModP 2 = 9 ∧ tw_cut2v2_{cut_i}_diag.size = 10 := ⟨by rfl, by rfl⟩",
                ]
            )
        )
        all_theorems.extend([f"NilplieCert.{ns}.{cor_t}", f"NilplieCert.{ns}.{cor_r}"])

    blocks.append(f"\nend NilplieCert.{ns}\n")
    return "\n\n".join(blocks), all_theorems


def emit_graph_h2_neg2_torsion_cert(
    model: GraphLieModel,
    *,
    module_name: str,
    prime: int = 3,
    standalone: bool = False,
) -> tuple[str, list[str]]:
    """Track 2B Showcase Emitter (e.g. `K_3` and `K_4` char-3 torsion in `H^2_CE_{-2}`):
    emits a complete unimodular `ExtendedSNFCert` for `d^2_{-2}` proving exact `Q`-nullity,
    exact `F_p`-nullity, and exact `p`-torsion multiplicity inside the pure Lean 4 kernel.
    """
    rows, ncols = ce_h2_adjoint_weight_neg2_matrix(model)
    mat = [[0] * ncols for _ in range(len(rows))]
    for r_idx, rd in enumerate(rows):
        for c_idx, v in rd.items():
            mat[r_idx][c_idx] = v

    invs = snf_invariants(mat)
    t_cnt = sum(1 for d in invs if d % prime == 0)
    null_q = ncols - len(invs)
    null_p = null_q + t_cnt

    ns = _sanitize_lean_ident(module_name)
    header = (
        PRELUDE_LEAN + f"\nnamespace NilplieCert.{ns}\nopen NilplieCert\n"
        if standalone
        else f"import NilplieCert.Prelude\n\nnamespace NilplieCert.{ns}\nopen NilplieCert\n"
    )
    blk, thms = _emit_matrix_cert_block("d2_neg2", mat, force_extended=True)
    cors = "\n".join(
        [
            f"theorem h2_neg2_nullity_Q : d2_neg2_extended_snf.nullityQ = {null_q} := by rfl",
            f"theorem h2_neg2_torsion_count_p{prime} : torsionCount {prime} d2_neg2_diag = {t_cnt} := by rfl",
            f"theorem h2_neg2_nullity_F{prime} : d2_neg2_extended_snf.nullityModP {prime} = {null_p} := by rfl",
        ]
    )
    all_theorems = [
        *(f"NilplieCert.{ns}.{t}" for t in thms),
        f"NilplieCert.{ns}.h2_neg2_nullity_Q",
        f"NilplieCert.{ns}.h2_neg2_torsion_count_p{prime}",
        f"NilplieCert.{ns}.h2_neg2_nullity_F{prime}",
    ]
    code = f"{header}\n{blk}\n\n{cors}\n\nend NilplieCert.{ns}\n"
    return code, all_theorems


def emit_graph_cert_standalone(
    g6: str,
    *,
    twist_quad: tuple[int, int, int, int] | None = None,
    twist_d: int = 2,
    include_h2_neg2: bool = False,
    prime: int = 3,
    module_name: str = "GraphCert",
) -> tuple[str, list[str]]:
    """Emit a single standalone zero-dep Lean 4 certificate file for any graph `g6`
    (universal flattening SNFs via Track 1, optional Paper 4 twist, optional Track 2 H^2_CE_{-2}).
    """
    model = from_graph6(g6)
    axes = [model.v_indices, model.v_indices, model.e_indices]
    ns = _sanitize_lean_ident(module_name)
    blocks: list[str] = [PRELUDE_LEAN + f"\nnamespace NilplieCert.{ns}\nopen NilplieCert\n"]
    all_theorems: list[str] = []

    for mode in (1, 2, 3):
        mat = model.tensor.mode_flattening(mode, axis_indices=axes)
        if mat and mat[0]:
            blk, thms = _emit_matrix_cert_block(f"std_m{mode}", mat)
            blocks.append(blk)
            all_theorems.extend(f"NilplieCert.{ns}.{t}" for t in thms)

    if twist_quad is not None:
        tw = paper4_twisted_zform(model, twist_quad, d=twist_d)
        for mode in (1, 2, 3):
            mat = tw.mode_flattening(mode, axis_indices=axes)
            blk, thms = _emit_matrix_cert_block(f"tw_m{mode}", mat)
            blocks.append(blk)
            all_theorems.extend(f"NilplieCert.{ns}.{t}" for t in thms)

    if include_h2_neg2:
        rows, ncols = ce_h2_adjoint_weight_neg2_matrix(model)
        mat = [[0] * ncols for _ in range(len(rows))]
        for r_idx, rd in enumerate(rows):
            for c_idx, v in rd.items():
                mat[r_idx][c_idx] = v
        blk, thms = _emit_matrix_cert_block("d2_neg2", mat, force_extended=True)
        blocks.append(blk)
        all_theorems.extend(f"NilplieCert.{ns}.{t}" for t in thms)
        invs = snf_invariants(mat)
        t_cnt = sum(1 for d in invs if d % prime == 0)
        null_q = ncols - len(invs)
        blocks.append(
            "\n".join(
                [
                    f"theorem h2_neg2_nullity_Q : d2_neg2_extended_snf.nullityQ = {null_q} := by rfl",
                    f"theorem h2_neg2_nullity_F{prime} : d2_neg2_extended_snf.nullityModP {prime} = {null_q + t_cnt} := by rfl",
                ]
            )
        )
        all_theorems.extend(
            [f"NilplieCert.{ns}.h2_neg2_nullity_Q", f"NilplieCert.{ns}.h2_neg2_nullity_F{prime}"]
        )

    blocks.append(f"\nend NilplieCert.{ns}\n")
    return "\n\n".join(blocks), all_theorems


def emit_hypergraph_cert_standalone(
    canon_spec: str,
    *,
    twist_quad: tuple[int, int, int, int] | None = None,
    twist_sextuple: tuple[int, int, int, int, int, int] | None = None,
    twist_d: int = 2,
    module_name: str = "HypergraphCert",
) -> tuple[str, list[str]]:
    """Emit a single standalone zero-dep Lean 4 certificate file for any 3-uniform hypergraph."""
    k, n, he = decode_hypergraph_canon(canon_spec)
    hm = from_hypergraph(n, he, k=k, name=canon_spec)
    if twist_quad is not None:
        tw = hypergraph_link_quad_twist(hm, twist_quad, d=twist_d)
    elif twist_sextuple is not None:
        tw = hypergraph_disjoint_triple_twist(hm, twist_sextuple, d=twist_d)
    else:
        tw = None

    axes = [hm.v_indices, hm.v_indices, hm.v_indices, hm.e_indices]
    if tw is not None:
        # Check whether balanced 2|2 has nontrivial torsion -> Track 2 vs Track 1
        m22 = tw.matricization((1, 2), (3, 4), axis_indices=axes)
        if any(d > 1 for d in snf_invariants(m22)):
            return emit_k3_2v2_torsion_cert(hm, tw, module_name=module_name, standalone=True)
        return emit_k3_seven_flattening_blind_cert(
            hm, tw, module_name=module_name, target_rank=n, standalone=True
        )

    ns = _sanitize_lean_ident(module_name)
    blocks: list[str] = [PRELUDE_LEAN + f"\nnamespace NilplieCert.{ns}\nopen NilplieCert\n"]
    all_theorems: list[str] = []
    for mode in (1, 2, 3, 4):
        mat = hm.tensor.mode_flattening(mode, axis_indices=axes)
        if mat and mat[0]:
            blk, thms = _emit_matrix_cert_block(f"std_m{mode}", mat)
            blocks.append(blk)
            all_theorems.extend(f"NilplieCert.{ns}.{t}" for t in thms)
    for cut_i, (rm, cm) in enumerate(BALANCED_2V2_CUTS, start=1):
        mat = hm.tensor.matricization(rm, cm, axis_indices=axes)
        if mat and mat[0]:
            blk, thms = _emit_matrix_cert_block(f"std_cut2v2_{cut_i}", mat)
            blocks.append(blk)
            all_theorems.extend(f"NilplieCert.{ns}.{t}" for t in thms)
    blocks.append(f"\nend NilplieCert.{ns}\n")
    return "\n\n".join(blocks), all_theorems


def _find_h3_5_4_torsion_quad(hm: HypergraphLieModel) -> tuple[int, int, int, int]:
    axes = [hm.v_indices, hm.v_indices, hm.v_indices, hm.e_indices]
    std_1v3 = [snf_invariants(hm.tensor.mode_flattening(m, axis_indices=axes)) for m in (1, 2, 3, 4)]
    for quad in itertools.permutations(range(hm.n), 4):
        tw = hypergraph_link_quad_twist(hm, quad, d=2)
        tw_1v3 = [snf_invariants(tw.mode_flattening(m, axis_indices=axes)) for m in (1, 2, 3, 4)]
        if tw_1v3 != std_1v3:
            continue
        m22 = tw.matricization((1, 2), (3, 4), axis_indices=axes)
        if snf_invariants(m22) == [1] * 9 + [2]:
            return quad
    raise RuntimeError("Could not locate 2-torsion balanced 2|2 quad for H3:5:0-1-2;0-1-3;0-1-4;2-3-4.")


def generate_phase3_showcase_project(project_dir: Path) -> dict[str, object]:
    """Generate the complete zero-dependency Lean 4.36.0 Phase 3 showcase Lake project:
      - `NilplieCert/Prelude.lean`
      - Track 1: `Sunflower5Cert.lean` (all 7 cuts trivial + mod-2 rank-5 separation 1 vs 2)
      - Track 1: `TwoK3Cert.lean` (non-cone 2K3^(3): all 7 cuts trivial + mod-2 rank-6 separation 1 vs 2)
      - Track 2A: `H3_5_4_Torsion2v2Cert.lean` (all four 1|3 right-inverses + balanced 2|2 ExtendedSNF `diag(1^9, 2)`)
      - Track 2B: `K3Char3Cert.lean` (`K_3` weight -2 ExtendedSNF `diag(1^27, 3^3)`, dim 6 -> 9)
      - Track 2C: `K4Char3Cert.lean` (`K_4` weight -2 ExtendedSNF `diag(1^166, 3^10)`, dim 10 -> 20)
      - `NilplieCert.lean` + `VerifyAxioms.lean` (`#print axioms` on every single theorem!)
    """
    lib_dir = project_dir / "NilplieCert"
    lib_dir.mkdir(parents=True, exist_ok=True)

    (project_dir / "lean-toolchain").write_text(LEAN_TOOLCHAIN, encoding="utf-8", newline="\n")
    (project_dir / "lakefile.toml").write_text(
        'name = "NilplieCert"\n'
        'version = "0.1.0"\n'
        'defaultTargets = ["NilplieCert"]\n\n'
        "[[lean_lib]]\n"
        'name = "NilplieCert"\n',
        encoding="utf-8",
        newline="\n",
    )
    (lib_dir / "Prelude.lean").write_text(PRELUDE_LEAN, encoding="utf-8", newline="\n")

    all_theorems: list[str] = []
    modules: list[str] = []

    # Track 1A: Sunflower_5
    sf = from_hypergraph(5, [(0, 1, 2), (0, 3, 4)], k=3, name="Sunflower_5")
    sf_tw = hypergraph_link_quad_twist(sf, (1, 2, 3, 4), d=2)
    sf_code, sf_thms = emit_k3_seven_flattening_blind_cert(
        sf, sf_tw, module_name="Sunflower5Cert", target_rank=5
    )
    (lib_dir / "Sunflower5Cert.lean").write_text(sf_code, encoding="utf-8", newline="\n")
    all_theorems.extend(sf_thms)
    modules.append("Sunflower5Cert")

    # Track 1B: 2K3^(3)
    h2k3 = from_hypergraph(6, [(0, 1, 2), (3, 4, 5)], k=3, name="2K3_3")
    h2k3_tw = hypergraph_disjoint_triple_twist(h2k3, (0, 1, 2, 3, 4, 5), d=2)
    h2k3_code, h2k3_thms = emit_k3_seven_flattening_blind_cert(
        h2k3, h2k3_tw, module_name="TwoK3Cert", target_rank=6
    )
    (lib_dir / "TwoK3Cert.lean").write_text(h2k3_code, encoding="utf-8", newline="\n")
    all_theorems.extend(h2k3_thms)
    modules.append("TwoK3Cert")

    # Track 2A: H3:5:0-1-2;0-1-3;0-1-4;2-3-4 (1|3 trivial, balanced 2|2 has 2-torsion [1^9, 2])
    h54 = from_hypergraph(5, [(0, 1, 2), (0, 1, 3), (0, 1, 4), (2, 3, 4)], k=3, name="H3_5_4")
    quad54 = _find_h3_5_4_torsion_quad(h54)
    h54_tw = hypergraph_link_quad_twist(h54, quad54, d=2)
    h54_code, h54_thms = emit_k3_2v2_torsion_cert(
        h54, h54_tw, module_name="H3_5_4_Torsion2v2Cert"
    )
    (lib_dir / "H3_5_4_Torsion2v2Cert.lean").write_text(h54_code, encoding="utf-8", newline="\n")
    all_theorems.extend(h54_thms)
    modules.append("H3_5_4_Torsion2v2Cert")

    # Track 2B: K_3 char-3 torsion in H^2_CE_{-2}
    k3_code, k3_thms = emit_graph_h2_neg2_torsion_cert(
        complete_graph(3), module_name="K3Char3Cert", prime=3
    )
    (lib_dir / "K3Char3Cert.lean").write_text(k3_code, encoding="utf-8", newline="\n")
    all_theorems.extend(k3_thms)
    modules.append("K3Char3Cert")

    # Track 2C: K_4 char-3 torsion in H^2_CE_{-2}
    k4_code, k4_thms = emit_graph_h2_neg2_torsion_cert(
        complete_graph(4), module_name="K4Char3Cert", prime=3
    )
    (lib_dir / "K4Char3Cert.lean").write_text(k4_code, encoding="utf-8", newline="\n")
    all_theorems.extend(k4_thms)
    modules.append("K4Char3Cert")

    # v0.3.0 Auto-Refutation 1: K_2 QCent != Comm over F_2 (6 != 4)
    k2_t = complete_graph(2).tensor
    q_nc, q_rows = operator_linear_system(k2_t, "QCent")
    c_nc, c_rows = operator_linear_system(k2_t, "Comm")
    r1_code, r1_thms = emit_mod_p_nullity_diff_cert(
        q_rows, q_nc, c_rows, c_nc, 2,
        label1="qcent", label2="comm", module_name="RefuteK2QCentNeComm", standalone=False,
    )
    (lib_dir / "RefuteK2QCentNeComm.lean").write_text(r1_code, encoding="utf-8", newline="\n")
    all_theorems.extend(r1_thms)
    modules.append("RefuteK2QCentNeComm")

    # v0.3.0 Auto-Refutation 2: Vergne filiform Q_6 obstructed deformation over Z
    q6 = vergne_filiform(6)
    obs_z = find_obstructed_cocycle(q6, p=None)
    assert obs_z["obstructed"]
    r2_code, r2_thms = emit_gerstenhaber_obstruction_cert(
        q6, obs_z["c_vec"], p=None, module_name="RefuteQ6ObsZ", standalone=False  # type: ignore[arg-type]
    )
    (lib_dir / "RefuteQ6ObsZ.lean").write_text(r2_code, encoding="utf-8", newline="\n")
    all_theorems.extend(r2_thms)
    modules.append("RefuteQ6ObsZ")

    # v0.3.0 Auto-Refutation 3: Vergne filiform Q_6 obstructed deformation over F_2
    obs_f2 = find_obstructed_cocycle(q6, p=2)
    assert obs_f2["obstructed"]
    r3_code, r3_thms = emit_gerstenhaber_obstruction_cert(
        q6, obs_f2["c_vec"], p=2, module_name="RefuteQ6ObsF2", standalone=False  # type: ignore[arg-type]
    )
    (lib_dir / "RefuteQ6ObsF2.lean").write_text(r3_code, encoding="utf-8", newline="\n")
    all_theorems.extend(r3_thms)
    modules.append("RefuteQ6ObsF2")

    # v0.3.0 Auto-Refutation 4: 3-step free nilpotent F_{2,3} exact char-5 H^2 torsion (dim 9 -> 11)
    f23 = free_nilpotent_2_3()
    h2_f23 = ce_adjoint_cohomology(f23, 2, with_snf=True)
    d2_f23_rows, _, d2_f23_ncols = ce_adjoint_coboundary_matrix(f23, 2)
    f23_null_q = d2_f23_ncols - len(h2_f23["snf_d_cur"])  # type: ignore[arg-type]
    r4_code, r4_thms = emit_mod_p_nullity_ne_target_cert(
        d2_f23_rows, d2_f23_ncols, 5, f23_null_q,
        label="d2_f23", module_name="RefuteF23Char5H2", standalone=False,
    )
    (lib_dir / "RefuteF23Char5H2.lean").write_text(r4_code, encoding="utf-8", newline="\n")
    all_theorems.extend(r4_thms)
    modules.append("RefuteF23Char5H2")

    # Root module + axiom-audit script
    root_imports = "\n".join(
        ["import NilplieCert.Prelude", *(f"import NilplieCert.{m}" for m in modules)]
    )
    (project_dir / "NilplieCert.lean").write_text(root_imports + "\n", encoding="utf-8", newline="\n")

    axiom_lines = [
        "import NilplieCert",
        "",
        "-- Strict 3-axiom audit: only propext, Classical.choice, Quot.sound allowed.",
        "#print axioms NilplieCert.not_rank_preserving_bijection_of_count_ne",
        *(f"#print axioms {t}" for t in all_theorems),
    ]
    (project_dir / "VerifyAxioms.lean").write_text(
        "\n".join(axiom_lines) + "\n", encoding="utf-8", newline="\n"
    )

    scope_audit = f"""# Formalization Scope Audit — `NilplieCert` (Zero-Dependency Lean 4.36.0)

This document states the exact verification boundary of `NilplieCert` ({len(all_theorems) + 1} kernel-checked
theorems across {len(modules) + 1} modules, zero external dependencies, zero `sorry`, zero `native_decide`,
strictly within Lean 4's 3-axiom allowlist `propext`, `Classical.choice`, `Quot.sound`,
replayed via `leanchecker --fresh NilplieCert`).

## 1. Formally Verified Inside the Lean 4.36.0 Kernel

| Layer | Lean Construct | Exact Kernel Guarantee |
| :--- | :--- | :--- |
| **Sparse Matrix Well-Formedness** | `isValidMat m n A` | `BTree SparseRow` has exact BST keys `0..m-1` and strictly increasing column indices `< n` with nonzero entries. |
| **Track 1A (Full-Row-Rank Trivial SNF)** | `TrivialSNFRightInvCert m n M R` | Exact integer matrix identity `sparseMul M R = I_m` over Z on the exported matrix `M`. |
| **Track 1B (Rank-r Trivial SNF Factorization)** | `TrivialSNFFactorizationCert m n r M P Lp Q Rq` | Exact integer matrix identities `P * Q = M`, `L_P * P = I_r`, and `Q * R_Q = I_r` over Z. |
| **Track 1C (Exact Mod-p Matrix Rank)** | `ModPRankCert` | Exact submatrix extraction (`isSubmatrixMod`) with strictly distinct in-bounds index lists (`allDistinctLt`), invertible `r x r` submatrix mod `p` (`subM * subInv = I_r`, `isValidMat r r subInv`), and `(m - r)` independent left-kernel rows annihilating `M` mod `p` (`K * M = 0`, `Ksub * KsubInv = I_{{m-r}}`, `isValidMat (m-r) (m-r) KsubInv`). |
| **Mod-2 Slice Linear Combinations & Non-Equivalence** | `isComb2Mod`, `not_rank_preserving_bijection_of_count_ne` | Verifies every slice combination `c0*S0 + c1*S1 mod 2` matches the exported slice matrix `C` and proves (via zero-dep `List.Nodup` pigeonhole) that unequal counts at target rank (`1 != 2`) rule out any rank-preserving bijection of `Fin 4`. |
| **Track 2 (Extended SNF Unimodular Certificate)** | `ExtendedSNFCert m n r ds M U Uinv V Vinv` | Verifies `U * Uinv = I_m`, `Uinv * U = I_m`, `V * Vinv = I_n`, `Vinv * V = I_n`, `isSNFDiagonal r ds` (`d_i > 0` and `d_i | d_{{i+1}}`), and `U * M * V = diag(ds)` over Z, plus exact `torsionCount p ds`, `nullityQ`, `nullityModP`, and `rankModP`. |
| **Auto-Refutation: Nullity Separation** | `ModPNullityDiffCert`, `ModPNullityNeTargetCert` | Certifies exact mod-p nullities of exported operator/coboundary linear systems via `ModPRankCert` and proves `n1 - r1 != n2 - r2` (or `n - r != target`). |
| **Auto-Refutation: Gerstenhaber Obstruction** | `GerstenhaberObstructionCert` | Over Z (`p = 0`) or F_p (`p >= 2`), verifies `d^2 * c = 0`, **computes and verifies `sq = Sq(c)` directly from `c` inside the Lean 4 kernel** (`checkSqCol`), checks `lam^T * d^2 = 0`, and proves `lam^T * Sq(c) != 0`. |

## 2. Explicit Scope Boundary (Outside the Lean Kernel)

Consistent with Paper 4's formalization boundary table, the following two bridge layers sit
**outside** `NilplieCert` and are verified by exact Python/FLINT computation and independent
pure-Python replay (`nilplie` pytest suite + Necropotence dual-binary verifier):

1. **Matrix Assembly Bridge:** Linking the exported `BTree SparseRow` matrices `M` / `d^2` back to
   the abstract algebraic definitions of the 3-Lie hypergraph bracket tensor, its Lambda^3 Z-saturation
   twist `L_H(d)`, operator systems (`QCent`, `Comm`), and the Chevalley-Eilenberg coboundaries `d^2`.
2. **Abstract Module / SNF Classification Bridge:** Proving abstractly in Lean (e.g., via Mathlib
   PID structure theory in Phase 4 `MathlibBridge`) that `sparseMul` agrees with dense matrix
   multiplication on `Fin m -> Fin n -> Int`, that `TrivialSNFFactorizationCert` /
   `ExtendedSNFCert` uniquely determines the module-theoretic Smith Normal Form, and that
   `GL_n(F_2)` equivalence induces a rank-preserving bijection of slice spaces.

## 3. Verification Commands

```bash
lake build
lake env lean VerifyAxioms.lean
lake env leanchecker --fresh NilplieCert
```
"""
    (project_dir / "SCOPE_AUDIT.md").write_text(scope_audit, encoding="utf-8", newline="\n")

    return {
        "project_dir": str(project_dir),
        "modules": modules,
        "theorem_count": len(all_theorems) + 1,
        "h54_torsion_quad": list(quad54),
    }


# ============================================================================
# v0.3.0 Auto-Refutation Certificate Emitters & Live Lean 4 Verifier
# ============================================================================


def _fmt_sparse_row_dict(row: dict[int, int]) -> str:
    items = [f"({j}, {_fmt_int_lean(int(v))})" for j, v in sorted(row.items()) if int(v) != 0]
    return "[" + ", ".join(items) + "]"


def _fmt_btree_sparse_dicts(
    rows: Sequence[dict[int, int]], lo: int = 0, hi: int | None = None
) -> str:
    if hi is None:
        hi = len(rows)
    if lo >= hi:
        return ".empty"
    mid = (lo + hi) // 2
    left = _fmt_btree_sparse_dicts(rows, lo, mid)
    right = _fmt_btree_sparse_dicts(rows, mid + 1, hi)
    return f"(.node {mid} {_fmt_sparse_row_dict(rows[mid])} {left} {right})"


def _sparse_rows_to_dense(rows: Sequence[dict[int, int]], ncols: int, p: int | None = None) -> list[list[int]]:
    out: list[list[int]] = []
    for rd in rows:
        dense = [0] * ncols
        for c, v in rd.items():
            iv = int(v) % p if p is not None else int(v)
            if iv:
                dense[c] = iv
        if any(dense):
            out.append(dense)
    return out


def _emit_mod_p_rank_block(
    prefix: str,
    mat: Sequence[Sequence[int]],
    ncols: int,
    p: int,
) -> tuple[str, str, int, int, int, str]:
    """Emit definitions and a `ModPRankCert` theorem for `mat` (m x ncols) over F_p.

    Returns `(lean_code, thm_name, m, ncols, rank, cert_args_str)`.
    """
    m = len(mat)
    cert = mod_p_rank_certificate(mat, p)
    r = int(cert["rank"])
    piv_r = list(cert["pivot_rows"])
    piv_c = list(cert["pivot_cols"])
    piv_inv = list(cert["pivot_inv"])
    ker = list(cert["left_kernel"])
    ker_c = list(cert["kernel_cols"])
    ker_inv = list(cert["kernel_sub_inv"])
    sub_m = [[int(mat[i][j]) % p for j in piv_c] for i in piv_r]
    k_sub = [[int(ker[i][j]) % p for j in ker_c] for i in range(m - r)]

    args_str = (
        f"{prefix}_M {prefix}_sub {prefix}_subInv "
        f"{prefix}_K {prefix}_Ksub {prefix}_KsubInv "
        f"{_fmt_nat_list(piv_r)} {_fmt_nat_list(piv_c)} {_fmt_nat_list(ker_c)}"
    )
    thm = f"{prefix}_rank_cert"
    lines = [
        f"def {prefix}_M : SparseMat := {_fmt_btree(mat)}",
        f"def {prefix}_sub : SparseMat := {_fmt_btree(sub_m)}",
        f"def {prefix}_subInv : SparseMat := {_fmt_btree(piv_inv)}",
        f"def {prefix}_K : SparseMat := {_fmt_btree(ker)}",
        f"def {prefix}_Ksub : SparseMat := {_fmt_btree(k_sub)}",
        f"def {prefix}_KsubInv : SparseMat := {_fmt_btree(ker_inv)}",
        f"theorem {thm} : ModPRankCert {p} {m} {ncols} {r} {args_str} where",
        "  p_ge_two := by decide",
        "  validM := by rfl",
        "  pivRows_ok := ⟨by rfl, by rfl⟩",
        "  pivCols_ok := ⟨by rfl, by rfl⟩",
        "  subM_linked := by rfl",
        "  validSubInv := by rfl",
        "  lower_bound := by rfl",
        "  validK := by rfl",
        "  upper_annihilates := by rfl",
        "  kerCols_ok := ⟨by rfl, by rfl⟩",
        "  Ksub_linked := by rfl",
        "  validKsubInv := by rfl",
        "  upper_indep := by rfl",
    ]
    return "\n".join(lines), thm, m, ncols, r, args_str


def emit_mod_p_nullity_diff_cert(
    rows1: Sequence[dict[int, int]],
    ncols1: int,
    rows2: Sequence[dict[int, int]],
    ncols2: int,
    p: int,
    *,
    label1: str = "lhs",
    label2: str = "rhs",
    module_name: str = "NullityDiffRefutation",
    standalone: bool = True,
) -> tuple[str, list[str]]:
    """Emit a pure-kernel Lean 4 `ModPNullityDiffCert` refuting `nullity(M1) = nullity(M2)` over F_p."""
    mat1 = _sparse_rows_to_dense(rows1, ncols1, p=p)
    mat2 = _sparse_rows_to_dense(rows2, ncols2, p=p)
    p1 = _sanitize_lean_ident(label1)
    p2 = _sanitize_lean_ident(label2)
    b1, t1, m1, n1, r1, args1 = _emit_mod_p_rank_block(p1, mat1, ncols1, p)
    b2, t2, m2, n2, r2, args2 = _emit_mod_p_rank_block(p2, mat2, ncols2, p)
    if (n1 - r1) == (n2 - r2):
        raise ValueError(
            f"Cannot emit refutation: both nullities equal {n1 - r1} over F_{p}."
        )

    ns = _sanitize_lean_ident(module_name)
    header = (
        PRELUDE_LEAN + f"\nnamespace NilplieCert.{ns}\nopen NilplieCert\n"
        if standalone
        else f"import NilplieCert.Prelude\n\nnamespace NilplieCert.{ns}\nopen NilplieCert\n"
    )
    main_thm = "refutation_nullity_diff"
    main_blk = "\n".join(
        [
            f"theorem {main_thm} : ModPNullityDiffCert {p} {m1} {n1} {r1} {m2} {n2} {r2} {args1} {args2} where",
            f"  rank1 := {t1}",
            f"  rank2 := {t2}",
            "  nullity_ne := by decide",
        ]
    )
    code = f"{header}\n{b1}\n\n{b2}\n\n{main_blk}\n\nend NilplieCert.{ns}\n"
    theorems = [f"NilplieCert.{ns}.{t1}", f"NilplieCert.{ns}.{t2}", f"NilplieCert.{ns}.{main_thm}"]
    return code, theorems


def emit_mod_p_nullity_ne_target_cert(
    rows: Sequence[dict[int, int]],
    ncols: int,
    p: int,
    target_nullity: int,
    *,
    label: str = "sys",
    module_name: str = "NullityRefutation",
    standalone: bool = True,
) -> tuple[str, list[str]]:
    """Emit a pure-kernel Lean 4 `ModPNullityNeTargetCert` refuting `nullity(M) = target_nullity` over F_p."""
    mat = _sparse_rows_to_dense(rows, ncols, p=p)
    pref = _sanitize_lean_ident(label)
    b1, t1, m, n, r, args1 = _emit_mod_p_rank_block(pref, mat, ncols, p)
    if (n - r) == target_nullity:
        raise ValueError(
            f"Cannot emit refutation: nullity equals claimed target {target_nullity} over F_{p}."
        )

    ns = _sanitize_lean_ident(module_name)
    header = (
        PRELUDE_LEAN + f"\nnamespace NilplieCert.{ns}\nopen NilplieCert\n"
        if standalone
        else f"import NilplieCert.Prelude\n\nnamespace NilplieCert.{ns}\nopen NilplieCert\n"
    )
    main_thm = "refutation_nullity_ne_target"
    main_blk = "\n".join(
        [
            f"theorem {main_thm} : ModPNullityNeTargetCert {p} {m} {n} {r} {target_nullity} {args1} where",
            f"  rankCert := {t1}",
            "  nullity_ne := by decide",
        ]
    )
    code = f"{header}\n{b1}\n\n{main_blk}\n\nend NilplieCert.{ns}\n"
    theorems = [f"NilplieCert.{ns}.{t1}", f"NilplieCert.{ns}.{main_thm}"]
    return code, theorems


def emit_gerstenhaber_obstruction_cert(
    tensor: IntegralStructureTensor,
    c_vec: Sequence[int],
    *,
    p: int | None = None,
    module_name: str = "ObstructionRefutation",
    standalone: bool = True,
) -> tuple[str, list[str]]:
    """Emit a pure-kernel Lean 4 `GerstenhaberObstructionCert` proving `[Sq(c)] != 0` in H^3_CE(g, g)
    over Z (`p=None`, encoded as `p = 0`) or F_p (`p >= 2`), verifying:
      1. `d^2(c) = 0` (c is a 2-cocycle),
      2. `sq = Sq(c)` computed directly from `c` inside the Lean 4 kernel,
      3. `lam^T * d^2 = 0` (lam annihilates all 3-coboundaries),
      4. `lam^T * Sq(c) != 0`.
    """
    w = check_obstruction_witness(tensor, c_vec, p=p)
    if not w["obstructed"]:
        raise ValueError("Provided 2-cocycle c_vec is NOT obstructed (cannot emit obstruction cert).")
    d2_rows_raw, nrows3, ncols2 = ce_adjoint_coboundary_matrix(tensor, 2)
    p_lean = 0 if p is None else int(p)

    # Normalize entries mod p when working over F_p so sparse rows match Lean's Euclidean mod
    if p is not None:
        d2_rows = [{col: val % p for col, val in rd.items() if val % p != 0} for rd in d2_rows_raw]
        c_norm = [int(x) % p for x in c_vec]
        sq_norm = [int(x) % p for x in w["sq_vec"]]  # type: ignore[union-attr]
        lam_norm = [int(x) % p for x in w["dual_lambda"]]  # type: ignore[union-attr]
    else:
        d2_rows = [{col: int(val) for col, val in rd.items() if int(val) != 0} for rd in d2_rows_raw]
        c_norm = [int(x) for x in c_vec]
        sq_norm = [int(x) for x in w["sq_vec"]]  # type: ignore[union-attr]
        lam_norm = [int(x) for x in w["dual_lambda"]]  # type: ignore[union-attr]

    c_col_dicts = [{0: v} if v != 0 else {} for v in c_norm]
    sq_col_dicts = [{0: v} if v != 0 else {} for v in sq_norm]
    lam_row_dicts = [{j: v for j, v in enumerate(lam_norm) if v != 0}]

    ns = _sanitize_lean_ident(module_name)
    header = (
        PRELUDE_LEAN + f"\nnamespace NilplieCert.{ns}\nopen NilplieCert\n"
        if standalone
        else f"import NilplieCert.Prelude\n\nnamespace NilplieCert.{ns}\nopen NilplieCert\n"
    )
    main_thm = "refutation_obstructed_deformation"
    p_proof = "Or.inl rfl" if p_lean == 0 else "Or.inr (by decide)"
    body = "\n".join(
        [
            f"def obs_d2 : SparseMat := {_fmt_btree_sparse_dicts(d2_rows)}",
            f"def obs_c : SparseMat := {_fmt_btree_sparse_dicts(c_col_dicts)}",
            f"def obs_sq : SparseMat := {_fmt_btree_sparse_dicts(sq_col_dicts)}",
            f"def obs_lam : SparseMat := {_fmt_btree_sparse_dicts(lam_row_dicts)}",
            f"theorem {main_thm} : GerstenhaberObstructionCert {p_lean} {tensor.dim} {nrows3} {ncols2} obs_d2 obs_c obs_sq obs_lam where",
            f"  p_valid := {p_proof}",
            "  validD2 := by rfl",
            "  validC := by rfl",
            "  validSq := by rfl",
            "  validLam := by rfl",
            "  c_is_cocycle := by rfl",
            "  sq_is_gerstenhaber := by rfl",
            "  lam_annihilates_im := by rfl",
            "  pairing_nonzero := by decide",
        ]
    )
    code = f"{header}\n{body}\n\nend NilplieCert.{ns}\n"
    return code, [f"NilplieCert.{ns}.{main_thm}"]


def verify_lean_cert_code(
    lean_code: str,
    theorems: Sequence[str],
    *,
    work_dir: Path | None = None,
    module_name: str = "RefutationCert",
) -> dict[str, object]:
    """Build and independently verify a standalone Lean 4 certificate via:
      1. Static guard: zero occurrences of `native_decide` or `sorry`.
      2. `lake build` (zero-dependency Lake project, Lean 4.36.0).
      3. `lake env lean VerifyAxioms.lean` (strict 3-axiom allowlist check).
      4. `lake env leanchecker --fresh <module_name>` (independent kernel replay).
    """
    t0 = time.perf_counter_ns()
    if "native_decide" in lean_code:
        raise ValueError("Forbidden token `native_decide` detected in generated Lean certificate.")
    if "sorry" in lean_code:
        raise ValueError("Forbidden token `sorry` detected in generated Lean certificate.")

    mod = _sanitize_lean_ident(module_name)
    tmp_ctx = tempfile.TemporaryDirectory(prefix="nilplie_lean_") if work_dir is None else None
    proj_dir = Path(tmp_ctx.name) if tmp_ctx is not None else Path(work_dir)  # type: ignore[arg-type]
    proj_dir.mkdir(parents=True, exist_ok=True)
    try:
        (proj_dir / "lean-toolchain").write_text(LEAN_TOOLCHAIN, encoding="utf-8", newline="\n")
        (proj_dir / "lakefile.toml").write_text(
            f'name = "{mod}"\n'
            'version = "0.1.0"\n'
            f'defaultTargets = ["{mod}"]\n\n'
            "[[lean_lib]]\n"
            f'name = "{mod}"\n',
            encoding="utf-8",
            newline="\n",
        )
        (proj_dir / f"{mod}.lean").write_text(lean_code, encoding="utf-8", newline="\n")
        ax_lines = [f"import {mod}", "", *(f"#print axioms {t}" for t in theorems)]
        (proj_dir / "VerifyAxioms.lean").write_text(
            "\n".join(ax_lines) + "\n", encoding="utf-8", newline="\n"
        )

        r_build = subprocess.run(
            ["lake", "build"],
            cwd=proj_dir,
            capture_output=True,
            text=True,
            check=False,
        )
        if r_build.returncode != 0:
            raise RuntimeError(
                f"`lake build` failed (rc={r_build.returncode}):\n{r_build.stdout}\n{r_build.stderr}"
            )

        r_ax = subprocess.run(
            ["lake", "env", "lean", "VerifyAxioms.lean"],
            cwd=proj_dir,
            capture_output=True,
            text=True,
            check=False,
        )
        if r_ax.returncode != 0:
            raise RuntimeError(
                f"`VerifyAxioms.lean` failed (rc={r_ax.returncode}):\n{r_ax.stdout}\n{r_ax.stderr}"
            )

        axioms_found: set[str] = set()
        for line in r_ax.stdout.splitlines():
            m = re.search(r"depends on axioms:\s*\[([^\]]*)\]", line)
            if m:
                for tok in m.group(1).split(","):
                    ax = tok.strip()
                    if ax:
                        axioms_found.add(ax)
        disallowed = sorted(axioms_found - ALLOWED_LEAN_AXIOMS)
        if disallowed:
            raise RuntimeError(f"Disallowed axioms detected: {disallowed} (all: {sorted(axioms_found)})")

        r_chk = subprocess.run(
            ["lake", "env", "leanchecker", "--fresh", mod],
            cwd=proj_dir,
            capture_output=True,
            text=True,
            check=False,
        )
        if r_chk.returncode != 0:
            raise RuntimeError(
                f"`leanchecker --fresh {mod}` failed (rc={r_chk.returncode}):\n{r_chk.stdout}\n{r_chk.stderr}"
            )

        elapsed_ms = int((time.perf_counter_ns() - t0) // 1_000_000)
        return {
            "ok": True,
            "module_name": mod,
            "theorems_verified": list(theorems),
            "axioms_used": sorted(axioms_found),
            "leanchecker_fresh_ok": True,
            "elapsed_ms": elapsed_ms,
            "project_dir": str(proj_dir) if work_dir is not None else None,
        }
    finally:
        if tmp_ctx is not None:
            tmp_ctx.cleanup()
