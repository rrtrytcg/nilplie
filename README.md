# `nilplie` — Exact Integral Tensor, Partition-Rank & Deformation Engine, Complete Censuses, and Zero-Dep Lean 4 Auto-Refutation Compiler

[![CI](https://github.com/rrtrytcg/nilplie/actions/workflows/ci.yml/badge.svg)](https://github.com/rrtrytcg/nilplie/actions/workflows/ci.yml)
[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25403231.svg)](https://doi.org/10.5281/zenodo.25403231)
![Version](https://img.shields.io/badge/version-v0.4.0-1B365D)
![Lean 4.36.0](https://img.shields.io/badge/Lean-4.36.0_(zero--dependency)-1E6B7B)
![License](https://img.shields.io/badge/License-MIT-4A607A)

Exact-arithmetic ($\mathbb{Z}$ and $\mathbb{F}_p$, zero floating-point) Python library backed by `python-flint` for arbitrary Lie, right Leibniz, $\omega$-Lie, Lie superalgebra, and $k$-Lie / $k$-uniform hypergraph algebras, paired with an automated conjecture-sniping compiler (`nilplie snipe`) that turns counterexamples directly into standalone, zero-dependency, pure-kernel Lean 4.36.0 proofs and `REFUTATION_BUNDLE/` packages.

## What Is New in `v0.4.0`

1. **Order-4 Partition Rank, Shadow-Defect Classifier & Unconstrained $\mathrm{GL}^4$ Contraction Probes (`partition_rank.py`):**
   - **Exact 2-shadow defect classifier** (`shadow_defects_mod_p`, `classify_k3_hypergraph_census`): reproduces all **2,177 / 2,177** $3$-uniform hypergraphs on $n \le 6$ (`48` balanced-$2|2$-caught vs. `159` seven-flattening-blind) in **1.24 s** with zero SNF computations, and resolves the full uncapped 4-tier hierarchy across `2,641` twists ($m \le 6$).
   - **Unconstrained $\mathrm{GL}_{n_1}(\mathbb{F}_p) \times \mathrm{GL}_{n_2}(\mathbb{F}_p) \times \mathrm{GL}_{n_3}(\mathbb{F}_p) \times \mathrm{GL}_{n_4}(\mathbb{F}_p)$ 4-partite contraction invariant** (`four_partite_contraction_profile_mod_p`): separates all **22 / 22** ($m \le 6$) and **60 / 60** ($m \le 8$) Tier-3 twists even as unconstrained order-4 integral tensors (forgetting skew-symmetry completely).
   - **Exact integer Lovett analytic-rank lower bounds** (`exact_analytic_rank_data_mod_p`, `order4_partition_rank_bounds_mod_p`) and a **native CaDiCaL $\mathbb{F}_2$ SAT oracle** (`exact_order3_slice_rank_f2_sat`, `exact_order4_partition_rank_f2_sat` with $S_3$-orbit symmetry reduction and independent pure-Python witness verification): proves the minimal Tier-3 witness `H3:5:0-1-2;0-1-3;0-2-4;1-3-4` (`Q = (2,0,1,3)`) is a **6-layer blindness witness** (identical over $\mathbb{Q}$, all 7 $\mathbb{Z}$-SNFs, mod-2 mode-4 slice ranks, exact $\mathrm{arank}_{\mathbb{F}_2}$, exact $\mathrm{srank}_{\mathbb{F}_2} = 4$, and exact $\mathrm{prank}_{\mathbb{F}_2} = 4$).
   - **Shifted (Borel–Iwasawa) & $H_r$ Rigidity** (`is_shifted_hypergraph`, [`docs/TRACK2_REPORT_v0.4.0.md`](docs/TRACK2_REPORT_v0.4.0.md)): certifies unconditional graded commutator-saturated $\mathbb{Z}$-form rigidity for all shifted $k$-uniform hypergraphs via $\mathrm{GL}_n(\mathbb{Q}) = \mathrm{GL}_n(\mathbb{Z}) \cdot B_n^+(\mathbb{Q})$, documents the exact balanced-$2|2$ SNF complete classification on the non-shifted infinite family $H_r$ ($r \ge 3$), and records `56` genuinely ternary 7-flattening-blind 1-step 2-adic twists at $n = 6, m = 6$.
2. **Symbolic Dimension-Family Sweeping & Standalone `REFUTATION_BUNDLE/` Compiler (`families.py`, `sniper.py`, `nilplie snipe --family`):**
   - Lexicographic `(n, k, p)` parametric sweeps across Plücker $k$-Lie families (`plucker_bk2` $B_{k+2}$, `plucker_ak5` $A_{k+5}$), non-Lie cyclic right Leibniz (`right_leibniz`), indecomposable non-Lie $\omega$-Lie (`omega_lie`), and $\mathbb{Z}_2$-graded Heisenberg Lie superalgebras (`super_lie`).
   - Every counterexample is cross-checked by the zero-FLINT pure-stdlib `independent_verifier.py` before emitting a self-contained `REFUTATION_BUNDLE/` (`witness.json`, `reproduce_standalone.py`, pure-kernel zero-dep `.lean` certificates, `VERIFY.log`).
   - Automatically reproduces the $(k+2, 3)$ Plücker separation threshold across $B_4, B_5, B_6$ with a compiling, 3-axiom-clean Lean 4.36.0 receipt.

## Core Capabilities (`v0.1.0` – `v0.4.0`)

1. **Exact FLINT Core + Sparse ±1 Markowitz SNF Pre-Reducer (`src/nilplie/`):**
   - Arbitrary-arity structure tensors (`IntegralStructureTensor`, `SuperStructureTensor`), exact SNF/HNF/saturation, derivation/biderivation/Leger–Luks operators, weight-graded adjoint $`H^2_{\mathrm{CE}}(\mathfrak{n}_G, \mathfrak{n}_G)_w`$, all $1$-vs-$(r-1)$ and balanced $2$-vs-$2$ flattening SNFs, and exact mod-$p$ slice-rank / invertibility-radical invariants.
   - `snf_invariants_sparse` cuts $K_4$ (`226 x 186`) to **0.83 ms**, $K_6$ (`3405 x 2115`) to **13.5 ms**, and $K_7$ (`9296 x 5439`) to **200 ms**.
2. **Universal Structure-Constant Ingestion & Exact Gerstenhaber Obstructions (`ingestion.py`, `deformations.py`):**
   - Native readers for **GAP** (`EmptySCTable`/`SetEntrySCTable` and raw `LieAlgDB` lists), **Magma** (`LieAlgebra<R, d | ...>`), and universal **JSON**, plus exact general adjoint cohomology $`H^k_{\mathrm{CE}}(\mathfrak{g}, \mathfrak{g})`$ ($k = 1, 2, 3$) and char-universal Gerstenhaber / Nijenhuis–Richardson obstructions $`\mathrm{Sq}(c)`$.
3. **Frozen Censuses & Specialist CAS Bundle (`census/`):**
   - Unconditional **100% exact integral $\mathbb{Z}$-SNF** of $`d^2_{-2}`$ across all **208** graphs $`|V| \le 6`$ and all **1,044** graphs $`|V| = 7`$, the **12,346**-graph $`|V| = 8`$ dataset, the **complete OEIS A000665** census (all **2,177** $3$-uniform simple hypergraphs on $3 \le n \le 6$), and **42** GAP/Magma/Sage witness files in [`census/cas_bundle/`](census/cas_bundle/).
4. **Pure-Kernel Zero-Dependency Lean 4.36.0 Certificates (`lean_certs/`):**
   - **100 kernel-checked theorems across 10 zero-dependency modules** verified via `lake build`, `VerifyAxioms.lean`, and `leanchecker --fresh NilplieCert` (zero `sorry`, zero `native_decide`, strict 3-axiom allowlist `propext`, `Classical.choice`, `Quot.sound`). See [`lean_certs/SCOPE_AUDIT.md`](lean_certs/SCOPE_AUDIT.md).
5. **Necropotence Dual-Binary Falsification Engine (`src/nilplie/necropotence/`, `meshugah/`):**
   - Primary `python-flint` CLI (`engine_cli.py`) paired with a zero-dependency pure-Python stdlib verifier (`independent_verifier.py`), validated against the bundled Meshugah v0.1.5 schema & replay validator (`51/51` mutant checks).

---

## Quick Reproduction

```bash
# 1. Install package (exact-arithmetic core + census & dev tools)
pip install -e ".[dev]"

# 2. Lint & full test suite (40 tests across v0.1.0-v0.4.0)
ruff check src tests
pytest -v

# 3. Parametric family auto-refutation: reproduce the (k+2, 3) Plucker threshold (B_4, B_5, B_6)
nilplie snipe --family plucker_bk2 --claim qder_eq_pure --min-n 4 --max-n 6 \
  --arities 2,3,4 --primes 3,5 --all-arities --bundle-dir ./REFUTATION_BUNDLE_BK2 --verify-lean

# 4. Auto-refute graph, hypergraph, and algebra conjectures straight into verified Lean 4.36.0 proofs
nilplie snipe --domain graphs --expr "dim_QCent == dim_Comm" --primes 2,3 --out RefuteQCent.lean --verify-lean
nilplie snipe --domain hypergraphs --claim k3_1v3_implies_2v2_trivial --min-n 5 --max-n 5 --verify-lean
nilplie snipe --domain algebras --claim all_h2_unobstructed --primes 0,2,3 --verify-lean

# 5. Build, clean-room replay & axiom-audit all 100 zero-dep Lean 4.36.0 theorems
(cd lean_certs && lake build && lake env lean VerifyAxioms.lean && lake env leanchecker --fresh NilplieCert)
```

---

## Citation

Permanent Zenodo Concept DOI (resolves to the latest version): **[`10.5281/zenodo.25403231`](https://doi.org/10.5281/zenodo.25403231)** (previous snapshots: `v0.3.0` at [`10.5281/zenodo.25403934`](https://doi.org/10.5281/zenodo.25403934), `v0.2.0` at [`10.5281/zenodo.25403232`](https://doi.org/10.5281/zenodo.25403232)).

```bibtex
@software{menet2026nilplie,
  author       = {Menet, Julien},
  title        = {{nilplie v0.4.0: Exact Order-4 Partition Rank, Borel-Iwasawa \& H\_r Rigidity, Parametric Family Auto-Refutation Bundles, and Zero-Dep Lean 4 Certificates}},
  month        = dec,
  year         = 2026,
  publisher    = {Zenodo},
  version      = {0.4.0},
  doi          = {10.5281/zenodo.25403231},
  url          = {https://doi.org/10.5281/zenodo.25403231}
}
```

See [`CITATION.cff`](CITATION.cff) and [`.zenodo.json`](.zenodo.json). Companion papers and Lean 4 formalizations are hosted at [rrtrytcg/dani-mainkar-graph-lie-algebras](https://github.com/rrtrytcg/dani-mainkar-graph-lie-algebras).
