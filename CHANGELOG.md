# Changelog

All notable changes to `nilplie` are documented in this file.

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
