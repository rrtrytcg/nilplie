# `nilplie` — Exact Integral Tensor Core, Census & CAS Suite, Necropotence v0.1.5, and Zero-Dep Lean 4 Certificates

[![CI](https://github.com/rrtrytcg/nilplie/actions/workflows/ci.yml/badge.svg)](https://github.com/rrtrytcg/nilplie/actions/workflows/ci.yml)
[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25403232.svg)](https://doi.org/10.5281/zenodo.25403232)
![Version](https://img.shields.io/badge/version-v0.2.0-1B365D)
![Lean 4.36.0](https://img.shields.io/badge/Lean-4.36.0_(zero--dependency)-1E6B7B)
![License](https://img.shields.io/badge/License-MIT-4A607A)

Exact-arithmetic ($\mathbb{Z}$ and $\mathbb{F}_p$, zero floating-point) Python library backed by `python-flint` for nilpotent Lie, Leibniz, and $k$-Lie / $k$-uniform hypergraph algebras, bundled with:

1. **Exact FLINT Tensor & Cohomology Core (`src/nilplie/`):** Arbitrary-arity structure tensors (`IntegralStructureTensor`), exact SNF/HNF/saturation, derivation/biderivation/Leger–Luks operators, weight-graded adjoint $`H^2_{\mathrm{CE}}(\mathfrak{n}_G, \mathfrak{n}_G)_w`$, all $1$-vs-$(r-1)$ and balanced $2$-vs-$2$ flattening SNFs, and exact mod-$p$ slice-rank / invertibility-radical invariants.
2. **Frozen Phase 2 Census & Specialist CAS Bundle (`census/`):**
   - Complete **Parquet + CSV + JSONL** datasets across all **208** graphs $`|V| \le 6`$, all **1,044** graphs $`|V| = 7`$ (verifying Paper 4 Conjecture 5.1 on **856 / 856** non-threshold $\delta \ge 1$ graphs), all **12,346** graphs $`|V| = 8`$, and **117** $3$-uniform simple hypergraphs ($3 \le n \le 6$) including all four $1$-vs-$3$ and all three balanced $2$-vs-$2$ flattening cuts (78 seven-flattening-blind witnesses and 18 hypergraphs exhibiting twists caught strictly on balanced $2$-vs-$2$ cuts).
   - **42** ready-to-load **GAP** (`.g`), **Magma** (`.m`), and **SageMath** (`.sage`) witness files in [`census/cas_bundle/`](census/cas_bundle/) plus [`census/MANIFEST.json`](census/MANIFEST.json) and [`census/SHA256SUMS.txt`](census/SHA256SUMS.txt).
3. **Pure-Kernel Zero-Dependency Lean 4.36.0 Certificates (`lean_certs/`):**
   - Two-track emitter (`nilplie certify`) using balanced binary row trees (`BTree SparseRow`, `BTree Int`), Track 1 integer right-inverses / rank-$r$ factorizations / linked mod-$p$ rank bounds, and Track 2 Markowitz-pivoted Extended SNF unimodular certificates.
   - **93 kernel-checked theorems** across 6 zero-dependency modules (`Prelude`, `Sunflower5Cert`, `TwoK3Cert`, `H3_5_4_Torsion2v2Cert`, `K3Char3Cert`, `K4Char3Cert`) verified via `lake build`, `VerifyAxioms.lean`, and `leanchecker --fresh NilplieCert` (zero `sorry`, zero `native_decide`, strictly within `propext`, `Classical.choice`, `Quot.sound`).
   - Explicit verification boundary documented in [`lean_certs/SCOPE_AUDIT.md`](lean_certs/SCOPE_AUDIT.md).
4. **Necropotence v0.1.5 Dual-Binary Falsification Engine (`src/nilplie/necropotence/`, `meshugah/`):**
   - Primary `python-flint` falsification CLI (`engine_cli.py`) paired with a zero-dependency pure-Python stdlib second-path witness verifier (`independent_verifier.py`), validated end-to-end against the bundled Meshugah v0.1.5 schema & replay validator (`meshugah/validate_certificate.py`, 51/51 mutant checks).

---

## Quick Reproduction

```bash
# 1. Install package (exact-arithmetic core + census & dev tools)
pip install -e ".[dev]"

# 2. Lint, exactness & full test suite (18 tests: Papers 1-4, Necropotence, Phase 2, Phase 3)
ruff check src tests
pytest -v

# 3. Run Meshugah v0.1.5 validator mutant suite (51 checks) & Artifact 3 dual-binary benchmark
(cd meshugah && python test_validator_mutants.py)
python -m nilplie.necropotence.benchmark

# 4. Reproduce Phase 2 censuses & CAS bundle
nilplie-census --output-dir ./phase2_census_repro

# 5. Build, clean-room replay & axiom-audit all 93 zero-dep Lean 4.36.0 theorems
(cd lean_certs && lake build && lake env lean VerifyAxioms.lean && lake env leanchecker --fresh NilplieCert)

# 6. Emit a new standalone pure-kernel Lean 4 certificate from the CLI
nilplie certify --graph "Bw" --h2-neg2 --prime 3 --out K3Cert.lean
nilplie certify --hypergraph "H3:5:0-1-2;0-3-4" --twist-quad 1,2,3,4 --out Sunflower5Cert.lean
```

---

## Citation

Permanent Zenodo archive (v0.2.0): **DOI [`10.5281/zenodo.25403232`](https://doi.org/10.5281/zenodo.25403232)** ([Zenodo record](https://zenodo.org/records/25403232)).

```bibtex
@software{menet2026nilplie,
  author       = {Menet, Julien},
  title        = {{nilplie v0.2.0: Exact Integral Tensor Core, |V|<=8 \& k=3 Hypergraph Censuses, GAP/Magma/Sage Bundles, Necropotence v0.1.5, and Pure-Kernel Zero-Dep Lean 4 Certificates}},
  month        = dec,
  year         = 2026,
  publisher    = {Zenodo},
  version      = {0.2.0},
  doi          = {10.5281/zenodo.25403232},
  url          = {https://doi.org/10.5281/zenodo.25403232}
}
```

See [`CITATION.cff`](CITATION.cff) and [`.zenodo.json`](.zenodo.json). Companion papers (Papers 1–4) and their Lean 4 formalizations are hosted at [rrtrytcg/dani-mainkar-graph-lie-algebras](https://github.com/rrtrytcg/dani-mainkar-graph-lie-algebras).
