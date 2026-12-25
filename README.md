# `nilplie` — Exact Integral Tensor, Partition-Rank & Deformation Engine, Complete Censuses, and Zero-Dep Lean 4 Auto-Refutation Compiler

[![CI](https://github.com/rrtrytcg/nilplie/actions/workflows/ci.yml/badge.svg)](https://github.com/rrtrytcg/nilplie/actions/workflows/ci.yml)
[![DOI](https://img.shields.io/badge/DOI-10.5281%2Fzenodo.25403231-007ec6)](https://doi.org/10.5281/zenodo.25403231)
![Version](https://img.shields.io/badge/version-v0.8.0-1B365D)
![Lean 4.36.0](https://img.shields.io/badge/Lean-4.36.0_(zero--dependency)-1E6B7B)
![License](https://img.shields.io/badge/License-MIT-4A607A)

Exact-arithmetic ($\mathbb{Z}$ and $\mathbb{F}_p$, zero floating-point) Python library backed by `python-flint` for arbitrary Lie, right Leibniz, $\omega$-Lie, Lie superalgebra, and $k$-Lie / $k$-uniform hypergraph algebras, paired with an automated conjecture-sniping compiler (`nilplie snipe`) that turns counterexamples directly into standalone, zero-dependency, pure-kernel Lean 4.36.0 proofs and `REFUTATION_BUNDLE/` packages.

$$
0 \longrightarrow N \xrightarrow{i} \mathfrak{l} \twoheadrightarrow P \longrightarrow 0 \quad \Longrightarrow \quad \ell \cdot i^*(e) = 0 \qquad \bigl(e \in H^2(\mathfrak{l}; A),\ \text{spells }\mathbf{NilPlie}\bigr)
$$

## What Is New in `v0.8.0`

1. **Universal `Z[1/2]` `K_{1,3}` (`dim = 7`) `DVR_BLIND_A4_OBSTRUCTED` Lean 4 Certificate (`NilplieCert.K13DvrBlindA4Cert`):**
   - Zero-dependency pure-kernel Lean 4.36.0 certificate (imports only `NilplieCert.Prelude`, zero Mathlib, zero `sorry`, zero `axiom`, zero `native_decide`) sealing the star-graph Lie algebra $\mathfrak{n}_{K_{1,3}}$ (`dim = 7`, `[0,3]=4, [1,3]=5, [2,3]=6`) and signed cocycle pair `c1 = -(0,1->1)-(0,2->2)+(0,2->4)+(0,3->3)`, `c2 = -(0,1->6)+(0,4->5)+(1,3->1)`:
     - `k13_c1_c2_are_cocycles` (`d^2(c1) = d^2(c2) = 0`), `k13_a3_lift_exists` (2-cleared `A_3` lifts `(2*phi20, 2*phi11, 2*phi02)`), `k13_all_lines_t4_lift` (exact degree-3 polynomial `Z(t)` and degree-4 `Psi(t)` cleared by `8 = 2^3` proving every 1-parameter line `c1 + alpha*c2` lifts to `R[t]/(t^4)`, plus the `c2` line at infinity over `Z`), and `k13_a4_farkas_obstructed` (7-nonzero 4-tuple Farkas dual with pairing `M = -2` and 11-nonzero integral `(d^2)^T` preimages `(mu0, mu1, mu2)`, proving NO simultaneous `A_4 = R[e1, e2]/m^4` lift exists over ANY commutative ring `R` with `(2 : R) != 0`).
     - Verified **5/5 paranoid kernels PASS** in `75.25 s` (`leanchecker --fresh` `54.24 s`, `nanoda_bin` `55.39 s`, `con-leche` `28.43 s`, `con-ron` `29.39 s`, `leanchecker-paranoid --fresh` `63.30 s`).
2. **Three New Exact-Arithmetic Modules (`slice_basechange.py`, `artin_obstruction_probe.py`, `lattice_inclusion.py`):**
   - `slice_basechange.py`: exact `g_1(B)` / `F_p -> F_{p^d}` base-change gap analyzer and symbolic determinant/Pfaffian degeneracy loci.
   - `artin_obstruction_probe.py`: exact 2-parameter local Artin `A_3`/`A_4` deformation obstruction oracle with sparse active-block solver (**17,501x speedup** over dense reduction) and independent `verify_a4_farkas_certificate` verifier (detecting `DVR_BLIND_A4_OBSTRUCTED` at all odd primes).
   - `lattice_inclusion.py`: exact `p`-adic elementary-exponent lattice-inclusion valuations and bracket integrality diagnostics.
   - Depot gates: **`115/115` pytest tests passing**, **`156/156` `VerifyAxioms.lean` theorems**, **`2,383/2,383` `project-axioms.tsv` declarations**, **`50` raw `example` checks** in `CheckStatements.lean`, and **`9/9` `check_source.py` gates** (`38` zero-float Python source files).

## What Is New in `v0.7.0`

1. **Zero-Axiom (`[]`), 5/5 Paranoid-Kernel `SatUNSATCert` (`NilplieCert.SatRUP`, `sat_cert.py`, `nilplie certify-sat`):**
   - Pure `prelude` + `import Init.Core` RUP-only Lean 4.36.0 UNSAT certificate track (zero `Nat`/`Int`/`Mathlib`, zero `Classical.choice`, zero `Quot.sound`), CaDiCaL `rup_only=True` LRAT emission, backward trimming/renumbering, and independent pure-Python verifier. Verified **5/5 paranoid kernels** with **`axioms_used = []`** on `I_3^(3)` slice rank `r = 2` and Crossing Partition Rank `S_3` `(1, 2, lex)`.
2. **Zero-Axiom (`[]`), 5/5 Paranoid-Kernel `NullstellensatzCert` (`NilplieCert.Nullstellensatz`, `nullstellensatz.py`, `nilplie certify-poly`):**
   - Pure `prelude` + `import Init.Core` binary `Pos`/`ZInt` sparse multivariate polynomial normalizer and universal Hilbert Nullstellensatz / scaled ideal membership proofs over any `CommRing α`, paired with a degree-bounded FLINT Macaulay cofactor solver (`fmpz_mat` / `nmod_mat`) and independent verifier. Verified **5/5 paranoid kernels** with **`axioms_used = []`** on `SealNS_Z_CircleLine` (`c=296`, deg `4`), `SealNS_Mod3_Only` (`p=3`, deg `2`), and `SealNS_IdealMembership` (`c=1`, deg `3`).
3. **Sub-4 s 5-Kernel Seals, Palomar v0.4 Exporter & `CVE-2026-72844` Firewall (`palomar_export.py`, `supply_chain_guard.py`, `blood_bridge.py`, `exact_enclosures.py`):**
   - Targeted `leanexport`, `Init.Data.Option.Basic` swap, stock `closure_hash.py`, opt-in `slean` frontend (`--slean-bin`), Palomar v0.4 bundle exporter (`nilplie export-palomar`), Lean `v4.36.0` supply-chain firewall (`nilplie audit-supply-chain`), zero-TCB `nilplie-blood` screener bridge (`--backend blood`), and zero-float `exact_enclosures.py`. (`105/105` pytest tests passing; `9/9` `check_source.py` gates; `148/148` `VerifyAxioms.lean` theorems; `2,245/2,245` `project-axioms.tsv` declarations.)

## What Is New in `v0.6.0`

1. **14× Faster 5-Kernel Verification (`src/nilplie/certificates.py`):**
   - **Parallel 5-kernel replay:** Runs `leanchecker --fresh` concurrently with `leanchecker-paranoid`, `leanexport`, `nanoda_bin`, `con-leche`, and `con-ron` (~30% faster wall time, zero soundness change).
   - **Track-sliced `prelude` + minimal `Init.Data.*` standalone profiles:** Replaced the monolithic 1,064-line inline prelude in standalone auto-refutation and showcase emitters with compact track-specific profiles (`STANDALONE_MODP_PRELUDE`, `STANDALONE_EXTSNF_PRELUDE`, `STANDALONE_TRIVIAL_EXTSNF_PRELUDE`, `STANDALONE_GERSTENHABER_PRELUDE`), while keeping `NilplieCert/Prelude.lean` at `0` imports (`5/5` `check_source.py` gates passing). Cuts standalone cert LOC by **80–85%**, exported `.export` NDJSON by **8.7×** (`333.4 MB → 38.3 MB`), Lean heartbeats by **58–80%**, and end-to-end 5-kernel TTCR by **~13–14×** (`96–101 s → 6.7–9.0 s`).
2. **Exact SAT Symmetry Breaking & Native CaDiCaL LRAT/DRAT Proofs (`src/nilplie/partition_rank.py`):**
   - Added `_CNFBuilder.add_lex_le`, `_CNFBuilder.add_rref_symmetry_breaking` ($\mathrm{GL}_r(\mathbb{F}_2)$ quotient), and `exact_crossing_prank_f2_sat` with `"full"` symmetry breaking (simultaneous RREF + $r = s$ block-swap lex-ordering + $\mathrm{Sym}(n)$ diagonal-orbit canonical pinning), turning $S_4$ over $\mathbb{F}_2$ `(1, 5)` from a >25 s timeout into **UNSAT in 274 ms** (>83× faster) and proving `(2, 4)` **UNSAT in 11.95 s**.
   - Added optional `proof_path` / `proof_format="lrat" | "drat"` to `solve_dimacs_cnf` and `exact_crossing_prank_f2_sat` for independently checkable UNSAT proof artifacts with SHA-256 digests.
3. **Warm-Worker Batch CLI & Stratified Velocity Benchmarks (`cli.py`, `telemetry.py`, `env_tools.py`, `scripts/run_bench.py`):**
   - **`nilplie snipe --batch <FILE|->`:** Imports `nilplie` + `python-flint` once and streams JSONL refutations over stdin/stdout (**101.7 ms/conjecture** on a 10-conjecture mixed sweep, removing the ~730 ms cold-start tax).
   - **`nilplie doctor` & `nilplie bench`:** Stratified T0–T3 benchmark suite (`benchmarks/nilplie_suite/manifest.json`), warm-worker mode, deterministic Lean compile heartbeat capture (`-Dtrace.profiler.output`), real Windows/POSIX `PEAK RSS (MB)` telemetry, CI regression gating (`nilplie bench diff`), and static Markdown/HTML trend reports (`nilplie bench trend`).

## What Is New in `v0.5.1`

1. **Exact-Rational Dual-Cone Certificates (`src/nilplie/dual_cone.py`):**
   - Zero-float `flint.fmpq_mat` + `fractions.Fraction` minimal signed basis (`compute_signed_basis`, `express_in_generators`), Bland's-rule exact Phase-I Farkas simplex (`solve_dual_cone_exact`), `s4_holden_system()` preset (Holden's 14-term signed basis, 48 branch functionals, Drury's $u$, and Asiryan's Section 5 counterexample), and standalone zero-import pure-kernel Lean 4.36.0 membership/refutation emitters (`emit_dual_cone_membership_lean`, `emit_dual_cone_refutation_lean`).
2. **Exact-Rational `partition_rank` $\leftrightarrow$ `dual_cone` Bridge (`src/nilplie/partition_rank.py`):**
   - Adds `certify_slice_combination_in_cone` and `certify_2v2_slice_profile_convex_hull_mod_p`, turning mod-$p$ balanced $2\mid 2$ slice-rank profiles and nonnegative-cone constraints into verified `DualConeMembership` / `DualConeRefutation` certificates with automatic standalone Lean 4.36.0 emission.
3. **Permanent Lean 4 Contract, Layer-Isolation & Project-Axiom CI Gates (`lean_certs/`):**
   - Adds `CheckStatements.lean` (`20` raw `example` checks, `0` custom wrappers), `CheckAllProjectAxioms.lean` + sorted `project-axioms.tsv` (`815/815` accessible declarations strictly inside `{propext, Classical.choice, Quot.sound}`), and `check_source.py` (source hygiene, reachability, import-layer isolation, zero-wrapper check, zero-float AST audit across all `24` Python source files, and emitted cert isolation), all enforced in GitHub Actions CI (`60/60` pytest passing).

## What Is New in `v0.5.0`

1. **Zero-Lake Standalone `lean -o` + `--paranoid` Multi-Kernel Verification (`certificates.py`, `sniper.py`, `cli.py`):**
   - `verify_lean_cert_code` now compiles standalone generated certificates directly via `lean -o <Module>.olean <Module>.lean` and `LEAN_PATH` (avoiding Lake project scaffolding overhead), followed by strict 3-axiom allowlist auditing and `leanchecker --fresh`.
   - Passing `--paranoid` (`paranoid=True`) automatically invokes all available independent external kernels (`leanchecker-paranoid`, `leanexport` + `nanoda_bin`, `con-leche --verified`, `con-ron --verified`) in parallel.
2. **Pure-Kernel Dense-Matrix `TextbookBridge` in `NilplieCert.Prelude` (`certificates.py`, `lean_certs/`):**
   - Formally proves inside zero-dependency Lean 4.36.0 (zero Mathlib, strict 3-axiom allowlist) that `sparseMul` agrees entry-for-entry with textbook dense integer matrix multiplication on `Fin m -> Fin n -> Int` (`toDense_sparseMul`, `isIdentityMat_toDense`, `isZeroMat_toDense`, `isDiagMat_toDense`), lifting `TrivialSNFRightInvCert`, `TrivialSNFFactorizationCert`, and `ExtendedSNFCert` directly to dense integer matrix identities (`107` kernel-checked theorems across `10` modules).
3. **Balanced $2\mid 2$ Cut-Channel Obstructions & Simultaneous Two-Cut Coupling (`partition_rank.py`, `test_2v2_cut_obstruction.py`):**
   - Adds four exact zero-float balanced $2\mid 2$ cut-channel invariants: product-input bond-dimension profiles (`balanced_2v2_product_bond_profile_mod_p`), merged-leg cut-subspace rank distributions (`balanced_2v2_cut_subspace_profile_mod_p`), max-rank translation radicals (`balanced_2v2_cut_radical_mod_p`), and square compression-algebra dichotomies (`balanced_2v2_cut_compression_algebra_mod_p`), together with simultaneous two-cut coupling (`balanced_2v2_two_cut_coupling_mod_p`) and CaDiCaL $\mathbb{F}_2$ two-cut Pareto frontiers (`balanced_2v2_two_cut_pareto_f2_sat`).

## Core Capabilities (`v0.1.0` – `v0.5.0`)

1. **Exact FLINT Core + Sparse ±1 Markowitz SNF Pre-Reducer (`src/nilplie/`):**
   - Arbitrary-arity structure tensors (`IntegralStructureTensor`, `SuperStructureTensor`), exact SNF/HNF/saturation, derivation/biderivation/Leger–Luks operators, weight-graded adjoint $`H^2_{\mathrm{CE}}(\mathfrak{n}_G, \mathfrak{n}_G)_w`$, all $1$-vs-$(r-1)$ and balanced $2$-vs-$2$ flattening SNFs, and exact mod-$p$ slice-rank / invertibility-radical invariants.
   - `snf_invariants_sparse` cuts $K_4$ (`226 x 186`) to **0.83 ms**, $K_6$ (`3405 x 2115`) to **13.5 ms**, and $K_7$ (`9296 x 5439`) to **200 ms**.
2. **Order-4 Partition Rank, Shadow-Defect Classifier & Parametric Family Sniping (`partition_rank.py`, `families.py`, `sniper.py`):**
   - Exact 2-shadow defect classifier reproducing **2,177 / 2,177** $3$-uniform hypergraphs on $n \le 6$ (`48` balanced-$2\mid 2$-caught vs. `159` seven-flattening-blind), unconstrained $\mathrm{GL}^4$ 4-partite contraction invariants, exact integer Lovett analytic-rank lower bounds, native CaDiCaL $\mathbb{F}_2$ SAT oracle, shifted (Borel–Iwasawa) & $H_r$ rigidity, and lexicographic `(n, k, p)` parametric family sweeps emitting standalone `REFUTATION_BUNDLE/` packages.
3. **Universal Structure-Constant Ingestion & Exact Gerstenhaber Obstructions (`ingestion.py`, `deformations.py`):**
   - Native readers for **GAP** (`EmptySCTable`/`SetEntrySCTable` and raw `LieAlgDB` lists), **Magma** (`LieAlgebra<R, d | ...>`), and universal **JSON**, plus exact general adjoint cohomology $`H^k_{\mathrm{CE}}(\mathfrak{g}, \mathfrak{g})`$ ($k = 1, 2, 3$) and characteristic-free Gerstenhaber / Nijenhuis–Richardson obstructions $`\mathrm{Sq}(c)`$.
4. **Frozen Censuses & Specialist CAS Bundle (`census/`):**
   - Unconditional **100% exact integral $\mathbb{Z}$-SNF** of $`d^2_{-2}`$ across all **208** graphs $`|V| \le 6`$ and all **1,044** graphs $`|V| = 7`$ (**980 / 980** non-threshold $\delta \ge 1$ graphs on $|V| \le 7$ separated: `124/124` on $|V| \le 6$ plus `856/856` on $|V| = 7$), the **12,346**-graph $`|V| = 8`$ dataset (**191 / 191** non-threshold $\delta \ge 1$ graphs with $m \le 8$ separated), the **complete OEIS A000665** census (all **2,177** $3$-uniform simple hypergraphs on $3 \le n \le 6$), and **42** GAP/Magma/Sage witness files in [`census/cas_bundle/`](census/cas_bundle/).
5. **Pure-Kernel Zero-Dependency Lean 4.36.0 Certificates (`lean_certs/`):**
   - **156 audited theorems across 16 zero-dependency Lean files** (`2,383/2,383` project declarations verified via `CheckAllProjectAxioms.lean` / `project-axioms.tsv`, including `TextbookBridge`, zero-axiom `SatRUP`, zero-axiom `Nullstellensatz`, and universal `Z[1/2]` `K13DvrBlindA4Cert`), verified via `lake build`, `VerifyAxioms.lean`, and `leanchecker --fresh NilplieCert` (zero `sorry`, zero `native_decide`, strict 3-axiom allowlist `propext`, `Classical.choice`, `Quot.sound`). See [`lean_certs/SCOPE_AUDIT.md`](lean_certs/SCOPE_AUDIT.md).
6. **Necropotence Dual-Binary Falsification Engine (`src/nilplie/necropotence/`, `meshugah/`):**
   - Primary `python-flint` CLI (`engine_cli.py`) paired with a zero-dependency pure-Python stdlib verifier (`independent_verifier.py`), validated against the bundled Meshugah v0.1.5 schema & replay validator (`51/51` mutant checks).

---

## Quick Reproduction

```bash
# 1. Install package (exact-arithmetic core + census & dev tools)
pip install -e ".[dev]"

# 2. Lint & full test suite (115 tests across v0.1.0-v0.8.0)
ruff check src tests scripts
pytest -v

# 3. Auto-refute with track-sliced standalone lean -o + 5-kernel --paranoid replay (~5-7 s)
nilplie snipe --domain graphs --expr "dim_QCent == dim_Comm" --primes 2,3 --out RefuteQCent.lean --verify-lean --paranoid

# 4. Warm-worker batch streaming & stratified velocity benchmarks
nilplie doctor
nilplie bench run --tier T0,T1 --out baseline.jsonl
nilplie bench trend --dir ./outputs/telemetry

# 5. Parametric family auto-refutation: reproduce the (k+2, 3) Plucker threshold (B_4, B_5, B_6)
nilplie snipe --family plucker_bk2 --claim qder_eq_pure --min-n 4 --max-n 6 \
  --arities 2,3,4 --primes 3,5 --all-arities --bundle-dir ./REFUTATION_BUNDLE_BK2 --verify-lean

# 6. Build, clean-room replay & axiom-audit all 156 audited Lean 4.36.0 theorems
(cd lean_certs && lake build && lake env lean VerifyAxioms.lean && lake env leanchecker --fresh NilplieCert)
```

---

## Citation

Permanent Zenodo Concept DOI (resolves to the latest version): **[`10.5281/zenodo.25403231`](https://doi.org/10.5281/zenodo.25403231)** (v0.5.1 Version DOI: [`10.5281/zenodo.25510824`](https://doi.org/10.5281/zenodo.25510824); previous snapshots: `v0.5.0` at [`10.5281/zenodo.25473798`](https://doi.org/10.5281/zenodo.25473798), `v0.4.0` at [`10.5281/zenodo.25438413`](https://doi.org/10.5281/zenodo.25438413), `v0.3.0` at [`10.5281/zenodo.25403934`](https://doi.org/10.5281/zenodo.25403934), `v0.2.0` at [`10.5281/zenodo.25403232`](https://doi.org/10.5281/zenodo.25403232)).

```bibtex
@software{menet2026nilplie,
  author       = {Menet, Julien},
  title        = {{nilplie v0.8.0: Universal Z[1/2] K_{1,3} DVR-Blind A4 Lean 4 Cert, Slice Base-Change, 17,501x Artin Probe & Lattice Inclusion}},
  month        = dec,
  year         = 2026,
  publisher    = {Zenodo},
  version      = {0.8.0},
  doi          = {10.5281/zenodo.25403231},
  url          = {https://doi.org/10.5281/zenodo.25403231}
}
```

See [`CITATION.cff`](CITATION.cff) and [`.zenodo.json`](.zenodo.json). Companion papers and Lean 4 formalizations are hosted at [rrtrytcg/dani-mainkar-graph-lie-algebras](https://github.com/rrtrytcg/dani-mainkar-graph-lie-algebras).
