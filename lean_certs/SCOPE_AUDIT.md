# Formalization Scope Audit — `NilplieCert` (Zero-Dependency Lean 4.36.0)

This document states the exact verification boundary of `NilplieCert` (100 kernel-checked
theorems across 10 modules, zero external dependencies, zero `sorry`, zero `native_decide`,
strictly within Lean 4's 3-axiom allowlist `propext`, `Classical.choice`, `Quot.sound`,
replayed via `leanchecker --fresh NilplieCert`).

## 1. Formally Verified Inside the Lean 4.36.0 Kernel

| Layer | Lean Construct | Exact Kernel Guarantee |
| :--- | :--- | :--- |
| **Sparse Matrix Well-Formedness** | `isValidMat m n A` | `BTree SparseRow` has exact BST keys `0..m-1` and strictly increasing column indices `< n` with nonzero entries. |
| **Track 1A (Full-Row-Rank Trivial SNF)** | `TrivialSNFRightInvCert m n M R` | Exact integer matrix identity `sparseMul M R = I_m` over Z on the exported matrix `M`. |
| **Track 1B (Rank-r Trivial SNF Factorization)** | `TrivialSNFFactorizationCert m n r M P Lp Q Rq` | Exact integer matrix identities `P * Q = M`, `L_P * P = I_r`, and `Q * R_Q = I_r` over Z. |
| **Track 1C (Exact Mod-p Matrix Rank)** | `ModPRankCert` | Exact submatrix extraction (`isSubmatrixMod`) with strictly distinct in-bounds index lists (`allDistinctLt`), invertible `r x r` submatrix mod `p` (`subM * subInv = I_r`, `isValidMat r r subInv`), and `(m - r)` independent left-kernel rows annihilating `M` mod `p` (`K * M = 0`, `Ksub * KsubInv = I_{m-r}`, `isValidMat (m-r) (m-r) KsubInv`). |
| **Mod-2 Slice Linear Combinations & Non-Equivalence** | `isComb2Mod`, `not_rank_preserving_bijection_of_count_ne` | Verifies every slice combination `c0*S0 + c1*S1 mod 2` matches the exported slice matrix `C` and proves (via zero-dep `List.Nodup` pigeonhole) that unequal counts at target rank (`1 != 2`) rule out any rank-preserving bijection of `Fin 4`. |
| **Track 2 (Extended SNF Unimodular Certificate)** | `ExtendedSNFCert m n r ds M U Uinv V Vinv` | Verifies `U * Uinv = I_m`, `Uinv * U = I_m`, `V * Vinv = I_n`, `Vinv * V = I_n`, `isSNFDiagonal r ds` (`d_i > 0` and `d_i | d_{i+1}`), and `U * M * V = diag(ds)` over Z, plus exact `torsionCount p ds`, `nullityQ`, `nullityModP`, and `rankModP`. |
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
