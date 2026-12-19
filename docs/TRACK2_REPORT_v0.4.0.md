# nilplie v0.4.0 — Track 2 ("The Engine Room") Verification Report

## 1. Track 2.1: Exact Structural Classifier for $k = 3$ Hypergraph Twists ($n \le 6$)

### Exact Algebraic Theorem (2-Shadow Defect Criterion)
For any 3-uniform hypergraph $H$ and any rational twist $L_H(d) = \operatorname{Sat}_{\mathbb{Z}}(\Lambda^3(G) S_H)$ with $p \mid \det(G)$:
1. All four $1 \mid 3$ flattening SNFs match $T_H$ (all $1$s) at $p$ **if and only if** the mod-$p$ 1-shadow defect vanishes:
   $$\delta_1^{(p)}(L_H(d)) := |\partial_1(H)| - \dim_{\mathbb{F}_p}\operatorname{span}_{\mathbb{F}_p}\{\iota_{u,v}(\omega) : \omega \in S_{\mathrm{tw}} \bmod p\} = 0.$$
2. All three balanced $2 \mid 2$ flattening SNFs match $T_H$ (`1^{|\partial_2(H)|}`) at $p$ **if and only if** the mod-$p$ 2-shadow defect vanishes:
   $$\delta_2^{(p)}(L_H(d)) := |\partial_2(H)| - \dim_{\mathbb{F}_p}\operatorname{span}_{\mathbb{F}_p}\{\iota_{v}(\omega) : \omega \in S_{\mathrm{tw}} \bmod p\} = 0.$$

### Complete Census Verification (`2,177` 3-Uniform Hypergraphs on $n \le 6$)
- **100% v0.3.0 Parity (Zero SNF Computations):** `2,177 / 2,177` exact matches (`0` mismatches), reproducing all **`48`** balanced-$2|2$-caught hypergraphs and all **`159`** seven-flattening-blind hypergraphs in `1.24 s`.
- **Full Uncapped Structural Hierarchy ($n \in \{5, 6\}$, $2 \le m \le 6$, `192` hypergraphs, `2,641` twists):**
  - `22` link-threshold & intersecting hypergraphs (no bad link-quads $\{2K_2, P_4, C_4\}$ and no disjoint triples $2K_3$).
  - `10` **purely balanced-$2|2$-caught** hypergraphs (every twist has $\delta_2^{(2)} > 0$).
  - `69` purely Tier-2 (7-flattening-blind, separated by mod-2 mode-4 slice-rank profile).
  - `83` mixed ($2|2$-caught on some twists, Tier-2 7-flattening-blind on others).
  - **`8` hypergraphs admitting `22` Tier-3 twists** (and `60` on $m \le 8$) that are simultaneously:
    1. **7-flattening-blind** ($\delta_1^{(2)} = \delta_2^{(2)} = 0$, all 7 bipartition SNFs identical to $T_H$),
    2. **mod-2 mode-4 slice-rank-blind** (`mode4_slice_rank_profile_mod_p` identical to $T_H$), and
    3. for **`14` of the `22` witnesses**, even **mod-2 analytic-rank-blind** (`Z(T_tw) == Z(T_H)`),
    yet are **100% separated (`22/22` and `60/60`, `0` escapes)** by the **unconstrained $\mathrm{GL}_{n_1}(\mathbb{F}_2) \times \mathrm{GL}_{n_2}(\mathbb{F}_2) \times \mathrm{GL}_{n_3}(\mathbb{F}_2) \times \mathrm{GL}_{n_4}(\mathbb{F}_2)$-invariant** $4$-partite contraction profile `four_partite_contraction_profile_mod_p` — proving they are **non-isomorphic even as unconstrained order-4 integral tensors** (forgetting skew-symmetry completely)!
  - Minimal Tier-3 witness ($n = 5, m = 4$): `H3:5:0-1-2;0-1-3;0-2-4;1-3-4` with `link_2K2` quad `(2, 0, 1, 3)` — a **6-layer blindness witness**:
    - Identical over $\mathbb{Q}$, across all 7 bipartition $\mathbb{Z}$-SNFs, mod-2 mode-4 slice profile, AND mod-2 analytic rank ($Z_{\mathrm{std}} = Z_{\mathrm{tw}} = 9920 / 32768$).
    - **Exact CaDiCaL $\mathbb{F}_2$ Partition & Slice Rank (0 timeouts, all 23 $S_3$-orbits checked):**
      $$\operatorname{prank}_{\mathbb{F}_2}(T_{\mathrm{std}}) = \operatorname{srank}_{\mathbb{F}_2}(T_{\mathrm{std}}) = 4 = \operatorname{prank}_{\mathbb{F}_2}(T_{\mathrm{tw}}) = \operatorname{srank}_{\mathbb{F}_2}(T_{\mathrm{tw}}).$$
      Even exact $\mathbb{F}_2$ partition rank and slice rank fail to separate $T_{\mathrm{std}}$ and $T_{\mathrm{tw}}$; ONLY the unconstrained $\mathrm{GL}_5(\mathbb{F}_2)^3 \times \mathrm{GL}_4(\mathbb{F}_2)$ 4-partite contraction profile separates them!

### Paper 5 Rigidity Discovery — Shifted (Borel-Iwasawa) Rigidity vs. Link-Threshold & Intersecting
- Exhaustive 1-step 2-adic Hecke-neighbor search across ALL `372` ($n=5$) and `2,823` ($n=6$) Grassmannian subspaces $\bigcup_{r=1}^{n-1} \operatorname{Gr}(r, \mathbb{F}_2^n)$ (plus `300` random 2-step/3-step exponent-$4$/$8$ twists per hypergraph) found **`0` twists** across all `22` link-threshold & intersecting hypergraphs ($m \le 6$) and **`0` torsion twists** across all `48` link-threshold & intersecting hypergraphs on $n \in \{5, 6\}$ across ALL $m \le 20$ (`101,190` 1-step checks).
- **Exact Structural Explanation (Borel-Iwasawa / HNF Theorem):**
  - Across all `2,177` 3-uniform hypergraphs on $n \le 6$, **every** link-threshold & intersecting hypergraph (`48 / 48`) is **shifted** (closed downward under a total vertex order, i.e., **Borel-fixed**).
  - By row-HNF $\mathrm{GL}_n(\mathbb{Q}) = \mathrm{GL}_n(\mathbb{Z}) \cdot B_n^+(\mathbb{Q})$ for the slice-subspace twist $\Lambda^k(G)(S_H)$ (equivalently transposed column-HNF $B_n^-(\mathbb{Q}) \cdot \mathrm{GL}_n(\mathbb{Z})$ in the dual lattice picture $L_1 = G(\mathbb{Z}^n)$), every shifted $k$-uniform hypergraph is **unconditionally graded commutator-saturated $\mathbb{Z}$-form rigid** under EVERY rational twist $G \in \mathrm{GL}_n(\mathbb{Q})$ of arbitrary determinant and exponent!
  - Crucially, at $n = 6, m \ge 11$, **shifted** strictly extends **link-threshold & intersecting**: `30` non-intersecting shifted hypergraphs exist (starting at `H3:6:0-1-2;...;0-4-5;1-2-3`, $m = 11$), and their disjoint-$2K_3$ twists collapse back to $g_H(\mathbb{Z})$ (`(delta_1, delta_2) = (0, 0)`).
  - On $n = 5$ (`34` hypergraphs), $\mathbb{Z}$-form rigidity holds **if and only if** $H$ is shifted (`16` shifted rigid, `18` non-shifted non-rigid). Meanwhile, `Cone(C_4)` (`H3:5:0-1-2;0-1-3;0-2-4;0-3-4`) separates **1-step 2-adic torsion-freeness** (`0 / 372` torsion twists) from $\mathbb{Z}$-form rigidity (it admits 7-flattening-blind twists, so it is neither $\mathbb{Z}$-form rigid nor 7-flattening-SNF rigid).
  - **Exhaustive 1-Step 2-Adic Probe on the `10` Purely $2\mid 2$-Caught Non-Shifted Hypergraphs:**
    - `1 / 10` (`H3:6:0-1-2;0-1-3;0-1-4;0-2-5;2-3-4;2-3-5`) broke via **`56` genuinely ternary** (non-link-quad, non-disjoint-triple) 1-step 2-adic twists that evade all 7 bipartition SNFs (`{'2v2': 2449, '1v3': 105, '7blind_m4': 56}`).
    - `9 / 10` (including `H_3 = H3:5:0-1-2;0-1-3;0-1-4;2-3-4` and the octahedral 3-pair `H3:6:0-1-2;0-1-3;0-4-5;1-4-5;2-3-4;2-3-5`) had **`0` 7-flattening-blind twists** across all `372` / `2,823` 1-step 2-adic neighbors.

### Complete $\mathbb{Z}$-Form Classification of $H_r$ ($r \ge 3$) by Balanced $2\mid 2$ SNF
For every $r \ge 3$ ($n = r + 2$, $N_r := \binom{r+2}{2}$, $S_{H_r} = (\Lambda^2 A \wedge B) \oplus \Lambda^3 B$ with $\dim A = 2, \dim B = r$):
- **Exact Stabilizer:** $\operatorname{Stab}_{\mathrm{GL}_{r+2}(\mathbb{Q})}(S_{H_r}) = \mathrm{GL}(A) \times \mathrm{GL}(B)$ (since $\{v \in V : \dim\ker(v \wedge \cdot|_{S_{H_r}}) \ge 2\} = A \cup B$, with dims $r \ge 3$ on $A\setminus\{0\}$, $1+\binom{r-1}{2} \ge 2$ on $B\setminus\{0\}$, and $1$ when $a, b \ne 0$).
- **Sign-Exact Saturated Generators (for $1 \le k_{r-1} \le k_r$):**
  $$b_i \wedge b_{r-1} \wedge b_r = u_1 \wedge u_2 \wedge w_i + p^{k_{r-1}}(u_2 \wedge w_i \wedge w_{r-1}) - p^{k_r}(u_1 \wedge w_i \wedge w_r) + p^{k_{r-1}+k_r}(w_i \wedge w_{r-1} \wedge w_r),$$
  $$\tilde{\omega}_i = u_2 \wedge w_i \wedge w_{r-1} - p^{k_r - k_{r-1}}(u_1 \wedge w_i \wedge w_r) + p^{k_r}(w_i \wedge w_{r-1} \wedge w_r) \qquad (1 \le i \le r-2).$$
- **Exact Local Balanced $2\mid 2$ SNF (FLINT-verified `32/32` across $H_3, H_4$ and $p \in \{2, 3\}$):**
  - $(k_{r-1}, k_r) = (0, 0)$: $\bigl(1^{N_r}\bigr)$
  - $0 = k_{r-1} < k_r$: $\bigl(1^{N_r - (r-1)},\; (p^{k_r})^{r-1}\bigr)$
  - $1 \le k_{r-1} < k_r$: $\bigl(1^{N_r - (r-1)},\; (p^{k_r - k_{r-1}})^{r-2},\; p^{k_r}\bigr)$
  - $1 \le k_{r-1} = k_r$: $\bigl(1^{N_r - 1},\; p^{k_r}\bigr)$
  All four $1\mid 3$ SNFs remain unimodular (`0` torsion) for every twist, while the balanced $2\mid 2$ SNF **injectively recovers $(d_{r-1}, d_r)$ ($d_{r-1} \mid d_r$) and is a complete $\mathbb{Z}$-isomorphism invariant** for every graded commutator-saturated $\mathbb{Z}$-form of $\mathfrak{g}_{H_r}(\mathbb{Q})$!

### Native CaDiCaL $\mathbb{F}_2$ SAT Oracle
- Uses Lean 4.36.0's bundled native `cadical.exe` via exact Tseitin AND/XOR DIMACS CNF encoding with independent pure-Python $\mathbb{F}_2$ verification of every returned witness:
  - Order-3 diagonal tensor $I_3 \in \mathbb{F}_2^{3 \times 3 \times 3}$: exact $\mathrm{srank}_{\mathbb{F}_2} = 3$.
  - Order-4 balanced tensor $I_2 \otimes I_2 \in \mathbb{F}_2^{2 \times 2 \times 2 \times 2}$: exact $\mathrm{prank}_{\mathbb{F}_2} = 1 < \mathrm{srank}_{\mathbb{F}_2} = 2$.

---

## 2. Track 2.2: Symbolic Dimension-Family Sweeping (`nilplie snipe --family`)
- Added `src/nilplie/families.py` supporting lexicographic `(n, k, p)` sweeps across:
  - `plucker_bk2` ($B_{k+2}$, centerless $k$-Lie), `plucker_ak5` ($A_{k+5}$, 2-step nilpotent $k$-Lie),
  - `right_leibniz` (non-Lie cyclic right Leibniz $\mathcal{L}_n^{\mathrm{Leib}}$),
  - `omega_lie` (indecomposable non-Lie $\omega$-Lie $\mathcal{W}_n$),
  - `super_lie` ($\mathbb{Z}_2$-graded Heisenberg Lie superalgebras $\mathfrak{sh}(1, n-3)$ with char-2 center jump).
- Extended `independent_verifier.py` (strict Python stdlib isolation, zero `nilplie`/`flint`) with `verify_family_witness_standalone`.
- Live `nilplie snipe --family plucker_bk2 --claim qder_eq_pure --min-n 4 --max-n 6 --arities 2,3,4 --primes 3,5 --all-arities --verify-lean` reproduced the exact $(k+2, 3)$ Plücker separation threshold across **`B_4, B_5, B_6`** (`im_mu_dim = 3`, `gap = 3`, `E_{0,0} in P \ QDer`), emitted a self-contained `REFUTATION_BUNDLE/` (`witness.json`, `reproduce_standalone.py`, 3 `.lean` certificates, `VERIFY.log`), and passed live Lean 4.36.0 `lake build` + `leanchecker --fresh` with strict 3-axiom allowlist (`propext`, `Classical.choice`, `Quot.sound`).
