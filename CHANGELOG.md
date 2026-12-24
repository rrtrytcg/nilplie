# Changelog

All notable changes to `nilplie` are documented in this file.

## [0.7.0] — 2026-12-24

### Zero-Axiom (`[]`), 5/5 Paranoid-Kernel `SatUNSATCert` & `NullstellensatzCert`
- **Sub-4 s 5-Kernel Seals (`src/nilplie/certificates.py`):** Targeted `leanexport`, `Init.Data.Option.Basic` swap, stock `closure_hash.py`, and opt-in `slean` frontend (`--slean-bin`).
- **Zero-Axiom `SatUNSATCert` (`lean_certs/NilplieCert/SatRUP.lean`, `src/nilplie/sat_cert.py`, `nilplie certify-sat`):** Pure `prelude` + `import Init.Core` RUP-only Lean 4.36.0 UNSAT certificate track with constructive `tseitin_and_sound`, `tseitin_xor2_sound`, `tseitin_xor3_sound`, and `exists_lex_sorted_perm` bridge lemmas, CaDiCaL `rup_only=True` LRAT emission, backward trimming/renumbering, and independent pure-Python verifier. Verified **5/5 paranoid kernels** with **`axioms_used = []`** on `SealSat_I3_r2` (`8.94 s`) and `SealSat_S3_r1_s2_lex` (`67.82 s`).
- **Zero-Axiom `NullstellensatzCert` (`lean_certs/NilplieCert/Nullstellensatz.lean`, `src/nilplie/nullstellensatz.py`, `nilplie certify-poly`):** Pure `prelude` + `import Init.Core` binary `Pos`/`ZInt` arithmetic, abstract `CommRing α`, sparse multivariate polynomial normalizer, degree-bounded FLINT Macaulay cofactor solver (`fmpz_mat` / `nmod_mat`), independent pure-Python verifier, and standalone emitters for `nullstellensatz_z_sound`, `nullstellensatz_mod_p_sound`, and `ideal_membership_sound`. Verified **5/5 paranoid kernels** with **`axioms_used = []`** on `SealNS_Z_CircleLine`, `SealNS_Mod3_Only`, and `SealNS_IdealMembership` (`~1.0 s` each).

### Palomar Registry v0.4 Export & `CVE-2026-72844` Supply-Chain Firewall
- **`src/nilplie/palomar_export.py` & `nilplie export-palomar`:** Exports TSMD v1.5 claims and standalone certs into Palomar v0.4 bundles with exact 4-key `comparator.json`, `._proof_\d+` subgoal rejection, `lakefile.toml` target parity, and zero-dependency `lake-manifest.json`.
- **`src/nilplie/supply_chain_guard.py` & `nilplie audit-supply-chain`:** Enforces the Lean `v4.36.0` (`CVE-2026-72844`) toolchain floor, rejects executable `lakefile.lean` by default in `scripts/wsl_sandbox.py`, and statically scans Lean sources for hard-block escape/metaprogram tokens.

### Zero-TCB `nilplie-blood` Screener Bridge & Exact Zero-Float Enclosures
- **`src/nilplie/blood_bridge.py` & `nilplie snipe --backend blood`:** Strictly untrusted screener firewall that hands every `HIT`, `OVERFLOW`, and `ERROR` back to Python + FLINT for exact re-verification before reporting refutations or emitting Lean 4 certificates.
- **`src/nilplie/exact_enclosures.py`:** Pure zero-float rational enclosures for `sqrt`, `log`, and rational-power comparisons.

## [0.6.0] — 2026-12-23

### Velocity & 5-Kernel Verification (`~14×` Faster T2 TTCR)
- **Parallel 5-Kernel Replay (`src/nilplie/certificates.py`):** Runs `leanchecker --fresh` concurrently with `leanchecker-paranoid`, `leanexport`, `nanoda_bin`, `con-leche`, and `con-ron`, shaving ~30% off 5-kernel verification wall time with zero soundness change.
- **Track-Sliced `prelude` + Minimal `Init.Data.*` Standalone Profiles:** Replaced the monolithic 1,064-line inline prelude in standalone auto-refutation and showcase emitters with compact track-specific profiles (`STANDALONE_MODP_PRELUDE`, `STANDALONE_EXTSNF_PRELUDE`, `STANDALONE_TRIVIAL_EXTSNF_PRELUDE`, `STANDALONE_GERSTENHABER_PRELUDE`), while keeping `NilplieCert/Prelude.lean` at `0` imports (5/5 `check_source.py` gates passing).
  - Generated standalone cert LOC reduced by **80–85%** (`1,116 → 210` lines for `ModPNullityDiffCert`, `1,092 → 166` lines for `ExtendedSNFCert`, `218` lines for `GerstenhaberObstructionCert`).
  - Exported `.export` NDJSON fed to `nanoda_bin` reduced **8.7×** (`333.4 MB → 38.3 MB`).
  - Lean compile heartbeats dropped **58–80%**, and end-to-end 5-kernel TTCR dropped **~13–14×** (`~96–101 s → 6.8–7.9 s`).

### Exact SAT Symmetry Breaking & Proof Emission (`src/nilplie/partition_rank.py`)
- Added `_CNFBuilder.add_lex_le` and `_CNFBuilder.add_rref_symmetry_breaking` (exact $\mathrm{GL}_r(\mathbb{F}_2)$ quotient), plus `exact_crossing_prank_f2_sat` with `"full"` symmetry breaking (simultaneous RREF + $r=s$ block-swap lex-ordering + $\mathrm{Sym}(n)$ diagonal-orbit canonical pinning).
  - Turned $S_4$ over $\mathbb{F}_2$ `(1, 5)` (`sum = 6`) from a >25 s timeout into **UNSAT in 274 ms** (>83× faster), proved `(2, 4)` **UNSAT in 11.95 s**, and cut `(1, 6)` SAT from 283 ms to **111 ms**.
- Added native CaDiCaL **LRAT / DRAT** proof emission (`proof_path`, `proof_format="lrat" | "drat"`) returning SHA-256 digests on UNSAT.

### Warm-Worker Batch CLI & Stratified Telemetry (`nilplie bench` v1.0)
- **`nilplie snipe --batch <FILE|->` (`src/nilplie/cli.py`):** Imports `nilplie` and `python-flint` once and streams JSONL refutations over stdin/stdout (**101.7 ms/conjecture** on a 10-conjecture mixed sweep, eliminating the ~730 ms cold-start floor).
- **`nilplie doctor` & `nilplie bench` (`src/nilplie/env_tools.py`, `src/nilplie/telemetry.py`, `scripts/run_bench.py`):** Stratified T0–T3 benchmark suite (`benchmarks/nilplie_suite/manifest.json`), warm-worker mode, deterministic Lean heartbeat capture (`-Dtrace.profiler.output`), real Windows/POSIX `PEAK RSS (MB)` tracking, CI regression gating (`nilplie bench diff`), and static Markdown/HTML trend reports (`nilplie bench trend`).

### Day-Fresh Lean Intake & WSL2 Sandbox Companion (`nilplie ingest-lean` v1.1)
- Companion workspace pipeline (`scripts/ingest_lean_feeds.py`, `scripts/ingest_lean_slice2.py`, `scripts/wsl_sandbox.py`, `scripts/daily_autopilot.py`) polling Hexagon, `formal-conjectures`, live Palomar Registry (`data.palomar-registry.org/recent.json`), and Lean Reservoir, with offline `--scan-dir` sweeping, `--network=none` WSL2 Ubuntu sandbox isolation, quarantined `snipe_vault/` dossiers, and `FACT-OR-FICTION-1.0` Sentinels S8–S9 (9/9 passing).

## [0.5.1] — 2026-12-22
- Previous sealed release with zero-Lake standalone `lean -o` verification, `TextbookBridge` dense semantics, and 5-kernel `--paranoid` replay.
