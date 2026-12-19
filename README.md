# `nilplie` — Exact Integral Tensor & Deformation Engine, Complete Censuses, and Zero-Dep Lean 4 Auto-Refutation Compiler

[![CI](https://github.com/rrtrytcg/nilplie/actions/workflows/ci.yml/badge.svg)](https://github.com/rrtrytcg/nilplie/actions/workflows/ci.yml)
[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25403934.svg)](https://doi.org/10.5281/zenodo.25403934)
![Version](https://img.shields.io/badge/version-v0.3.0-1B365D)
![Lean 4.36.0](https://img.shields.io/badge/Lean-4.36.0_(zero--dependency)-1E6B7B)
![License](https://img.shields.io/badge/License-MIT-4A607A)

Exact-arithmetic ($\mathbb{Z}$ and $\mathbb{F}_p$, zero floating-point) Python library backed by `python-flint` for arbitrary Lie, Leibniz, Lie superalgebra, and $k$-Lie / $k$-uniform hypergraph algebras, paired with an automated conjecture-sniping compiler (`nilplie snipe`) that turns counterexamples directly into standalone, zero-dependency, pure-kernel Lean 4.36.0 proofs.

## What Is Inside (`v0.3.0`)

1. **Exact FLINT Core + Sparse ±1 Markowitz SNF Pre-Reducer (`src/nilplie/`):**
   - Arbitrary-arity structure tensors (`IntegralStructureTensor`, `SuperStructureTensor`), exact SNF/HNF/saturation, derivation/biderivation/Leger–Luks operators, weight-graded adjoint $`H^2_{\mathrm{CE}}(\mathfrak{n}_G, \mathfrak{n}_G)_w`$, all $1$-vs-$(r-1)$ and balanced $2$-vs-$2$ flattening SNFs, and exact mod-$p$ slice-rank / invertibility-radical invariants.
   - `snf_invariants_sparse` drops a sparse ±1 Markowitz unit-pivot pre-reducer ahead of `flint.fmpz_mat.snf()`, cutting $K_4$ (`226 x 186`) to **0.83 ms**, $K_6$ (`3405 x 2115`) to **13.5 ms**, and $K_7$ (`9296 x 5439`) to **200 ms**.
2. **Universal Structure-Constant Ingestion & Exact Gerstenhaber Obstructions (`ingestion.py`, `deformations.py`):**
   - Native readers for **GAP** (`EmptySCTable`/`SetEntrySCTable` and raw `LieAlgDB` lists), **Magma** (`LieAlgebra<R, d | ...>`), and universal **JSON**, plus non-2-step benchmarks (`F_{2,3}`, model filiform $L_n$, Vergne filiform $Q_n$, solvable `aff(1)`, right-Leibniz, Heisenberg superalgebras, and `osp(1|2)`).
   - Exact general adjoint cohomology $`H^k_{\mathrm{CE}}(\mathfrak{g}, \mathfrak{g})`$ ($k = 1, 2, 3$) over $\mathbb{Z}$ and $\mathbb{F}_p$ plus exact char-universal primary Gerstenhaber / Nijenhuis–Richardson obstructions $`\mathrm{Sq}(c) \in H^3_{\mathrm{CE}}(\mathfrak{g}, \mathfrak{g})`$ (valid in all characteristics, including char 2) with explicit dual annihilators $`\lambda \in (\mathrm{im}\, d^2)^\perp`$.
   - Exposes exact char-5 torsion in 3-step free nilpotent $F_{2,3}$ ($`\dim H^2: 9 \to 11`$, `snf(d^2)` contains `[5, 5]`) and char-2/5 torsion + obstructed deformations in Vergne filiform $Q_6$ ($`\dim H^2: 7 \to 9`$ mod 2, $`7 \to 8`$ mod 5).
3. **Necropotence v0.2 → `nilplie certify` Auto-Refutation Pipe (`sniper.py`, `nilplie snipe`):**
   - Sweeps Dani–Mainkar graphs, $3$-uniform hypergraphs, or arbitrary Lie algebras (built-in claims or safe AST integer/boolean `--expr` predicates) across primes $p \in \{2, 3, 5, 7\}$ (and $\mathbb{Z}/\mathbb{Q}$), automatically emitting a standalone zero-dependency Lean 4.36.0 refutation certificate verified via `lake build` + 3-axiom allowlist + `leanchecker --fresh`.
4. **Frozen Censuses & Specialist CAS Bundle (`census/`):**
   - **All 208 graphs $`|V| \le 6`$ and all 1,044 graphs $`|V| = 7`$:** unconditional **100% exact integral $\mathbb{Z}$-SNF** of $`d^2_{-2}`$ (swept in 0.55 s and 6.73 s respectively) — proving exhaustively that all nontrivial invariant factors across all 1,252 graphs lie strictly in `{2, 3, 6}` (**zero $p^2$-torsion**, **zero stray primes $p \ge 5$**), alongside 856/856 Paper 4 Conjecture 5.1 witnesses at $|V| = 7$.
   - **All 12,346 graphs $`|V| = 8`$:** Paper 1–3 exact invariants + targeted modular $`H^2_{\mathrm{CE}, -2}`$ and Conjecture 5.1 slices.
   - **Complete OEIS A000665 ($3 \le n \le 6$): all 2,177 non-isomorphic $3$-uniform simple hypergraphs (`2 + 5 + 34 + 2,136`)** — 100% trivial across all four $1|3$ modes AND all three balanced $2|2$ cuts, 100% $\mathrm{Der}_0$ link-preorder agreement over $\mathbb{F}_2$ and $\mathbb{F}_3$, plus 159 seven-flattening-blind and 48 balanced-$2|2$-only torsion twist witnesses ($m \le 6$).
   - **42** ready-to-load **GAP** (`.g`), **Magma** (`.m`), and **SageMath** (`.sage`) witness files in [`census/cas_bundle/`](census/cas_bundle/) plus [`census/MANIFEST.json`](census/MANIFEST.json) and [`census/SHA256SUMS.txt`](census/SHA256SUMS.txt).
5. **Pure-Kernel Zero-Dependency Lean 4.36.0 Certificates (`lean_certs/`):**
   - **100 kernel-checked theorems across 10 zero-dependency modules** (`Prelude`, `Sunflower5Cert`, `TwoK3Cert`, `H3_5_4_Torsion2v2Cert`, `K3Char3Cert`, `K4Char3Cert`, `RefuteK2QCentNeComm`, `RefuteQ6ObsZ`, `RefuteQ6ObsF2`, `RefuteF23Char5H2`), including in-kernel computation and verification of the Gerstenhaber square `Sq(c)` directly from `c`.
   - Verified via `lake build`, `VerifyAxioms.lean`, and `leanchecker --fresh NilplieCert` (zero `sorry`, zero `native_decide`, strictly within `propext`, `Classical.choice`, `Quot.sound`). See [`lean_certs/SCOPE_AUDIT.md`](lean_certs/SCOPE_AUDIT.md).
6. **Necropotence v0.1.5 Dual-Binary Falsification Engine (`src/nilplie/necropotence/`, `meshugah/`):**
   - Primary `python-flint` CLI (`engine_cli.py`) paired with a zero-dependency pure-Python stdlib verifier (`independent_verifier.py`), validated against the bundled Meshugah v0.1.5 schema & replay validator (`meshugah/validate_certificate.py`, 51/51 mutant checks).

---

## Quick Reproduction

```bash
# 1. Install package (exact-arithmetic core + census & dev tools)
pip install -e ".[dev]"

# 2. Lint & full test suite (27 tests: Papers 1-4, Necropotence, Phase 2, Phase 3, v0.3.0 sniper & obstructions)
ruff check src tests
pytest -v

# 3. Run Meshugah v0.1.5 validator mutant suite (51 checks) & Artifact 3 dual-binary benchmark
(cd meshugah && python test_validator_mutants.py)
python -m nilplie.necropotence.benchmark

# 4. Auto-refute conjectures straight into verified zero-dep Lean 4.36.0 proofs
nilplie snipe --domain graphs --expr "dim_QCent == dim_Comm" --primes 2,3 --out RefuteQCent.lean --verify-lean
nilplie snipe --domain hypergraphs --claim k3_1v3_implies_2v2_trivial --min-n 5 --max-n 5 --verify-lean
nilplie snipe --domain algebras --claim all_h2_unobstructed --primes 0,2,3 --verify-lean
nilplie snipe --domain algebras --claim h2_ce_torsion_free --primes 5,7 --verify-lean

# 5. Build, clean-room replay & axiom-audit all 100 zero-dep Lean 4.36.0 theorems
(cd lean_certs && lake build && lake env lean VerifyAxioms.lean && lake env leanchecker --fresh NilplieCert)

# 6. Reproduce the unconditional |V| <= 7 exact Z-SNF and complete 2,177-hypergraph A000665 censuses
nilplie-census --output-dir ./v030_census_repro --skip-n8 --k3-twist-max-edges 6
```

---

## Citation

Permanent Zenodo archive (`v0.3.0`): **DOI [`10.5281/zenodo.25403934`](https://doi.org/10.5281/zenodo.25403934)** ([Zenodo record](https://zenodo.org/records/25403934)); Concept DOI (all versions): **[`10.5281/zenodo.25403231`](https://doi.org/10.5281/zenodo.25403231)** (`v0.2.0` at [`10.5281/zenodo.25403232`](https://doi.org/10.5281/zenodo.25403232)).

```bibtex
@software{menet2026nilplie,
  author       = {Menet, Julien},
  title        = {{nilplie v0.3.0: Exact Integral Tensor \& Deformation Engine, Complete |V|<=7 Z-SNF \& OEIS A000665 Censuses, and Zero-Dep Lean 4 Auto-Refutation Compiler}},
  month        = dec,
  year         = 2026,
  publisher    = {Zenodo},
  version      = {0.3.0},
  doi          = {10.5281/zenodo.25403934},
  url          = {https://doi.org/10.5281/zenodo.25403934}
}
```

See [`CITATION.cff`](CITATION.cff) and [`.zenodo.json`](.zenodo.json). Companion papers (Papers 1–4) and their Lean 4 formalizations are hosted at [rrtrytcg/dani-mainkar-graph-lie-algebras](https://github.com/rrtrytcg/dani-mainkar-graph-lie-algebras).
