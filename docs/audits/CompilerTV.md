# Red-Team Audit Log: `Wrela/Spec/CompilerTV.lean`

- **Stage:** Stage 3 (Dual RVSDG `FluxIR` + `PhaseIR`, Deterministic PGO, 5 Pure-Lean Solvers, Context-Keyed Digest-Cached TV)
- **Tier:** Pure-Kernel (`leanchecker-paranoid` + `nanoda_bin`, zero `bv_decide`)
- **Round 1 Findings (Closed):**
  1. Bound `VerifiedCompilerTV` directly to `backendCompilerImpl` (`optimizeFlux`, `optimizePhase`, `verifyFlux`, `applyPhase`, `stepPgo`, `observe`) and rejected no-op stubs via `witness_reject_tv_noop_impl`.
  2. Added `CacheValid` (digest integrity + semantic soundness under `envSatisfiesFacts`) and proved `cachePreservesValid` on both `ok = true` and `ok = false` (blocking cache-poisoning exploits).
  3. Isolated all 4 `TvContext` fields (`accuracy`, `mdtHash`, `regionMasks`, `valueFacts`) in `tvCacheHit` with 4 single-field stale-cache rejection witnesses and fact-guarded `fluxSelectPosFromFact` (clearing `valueFacts` under De Bruijn-shifting `letShare`).
  4. Added multi-step trace-witnessed `tvTraceEquiv` + `runPgoWithTrace`, proving `pgoSelfValidates`, `pgoPreservesSem`, and `WcetHalts` honoring both `maxSteps` and `maxConflicts`.
  5. Verified bottom-up `optimizePhaseExpr` (`optimizePhaseExpr_sound`, `phaseOptNonVacuous`) and replaced clamped `Int` digesting with lossless `mixInt64` + full 64-bit `GenesisObs`.
  6. Fixed `Lia.lean` (unbounded `Option Int` + Bellman-Ford over `ℤ`), `CdclLrat.lean` (literal-`0` rejection, threaded `budgetLeft`, ancestor `ancHints`), `Bfs.lean` (duplicate-key merging), and `Cyk.lean` (rule dedup + bounds-safe indexing + `maxChecks`).

REVIEWER_SIGNOFF: PASS (0 exploits) — Independent Red-Team Auditor #1 (`ac0188dc-2a26-4793-a4db-859acebd8c37`)
REVIEWER_SIGNOFF: PASS (0 exploits) — Independent Red-Team Auditor #2 (`64fa4b6c-ed8d-4207-8726-3dfd47b6c3d7`)
