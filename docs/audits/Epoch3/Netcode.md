# Red-Team Audit Log: `Wrela/Spec/Epoch3/Netcode.lean` (`E3e`)

- **Target:** `Wrela/Spec/Epoch3/Netcode.lean` (Epoch 3 Track C5 — Verified MMO Rollback Netcode, Proof-Carrying `WTZ3` Spells, & Certified Multi-GPU Auto-Tuner)
- **Plan Reference:** `docs/plans/verified-compiler-sim-and-spec-dsl.md` Section 4.5 & Section 6.2 (Mutants `#20..#22`)
- **Pure-Kernel Gate:** `nanoda_bin` + `leanchecker-paranoid` + `0` wildcards on closed enums + `0` sorry/partial/Float

## Audit Rounds

### Round 1 (`E1`, `E2` — FAIL)
- **Findings:**
  - `NetcodeMemoryConfig.valid` placed input ring below `0x040000` without lower bound (colliding with `DECK_STATE` / `LRU_GEN_TABLE` / `GATE_BITMAP`) instead of `SCRATCH`.
  - `isTierATickSimBody` checked a single body without validating `.call` callees or `WasmBlockType`/locals.
  - `deliverPacket` lacked duplicate-packet idempotence, future-tick circular-ring bounds, and `authTag != 0` checks; `VerifiedNetcode` lacked operational invariant preservation (`deliver_preserves`/`step_head_preserves`) and non-tautological `online_rollback_converges`; `checkTwoPeerConvergence` allowed `targetTick = 0` / empty `initMem`.
  - `checkWtz3SpellPolicy` relied on self-reported CYK/BFS counters with uncapped `maxCounterHops`.
  - `checkAutoTuneCandidate` used fabricated GPU profile names, allowed `.refl` no-op rewrites and `simTimeMs = 0`, and decoupled `afterNode` from `fieldExpr`.
- **Resolution:** Moved input ring into `SCRATCH`, upgraded to full-module `isTierATickSimModule`, added `RollbackPeerState.wf`, duplicate idempotence, future-tick bounds, `online_rollback_converges`, real `GameInvariants.{cykCountParses, everyStrikeCounterable}` binding, structurally linked `rvsdgToFluxDomainExpr?`, exact 9 `tools/machines/*.json` GPU IDs, and strict Pareto dominance.

### Round 2 (`E1-R2`, `E2-R2` — FAIL)
- **Findings:**
  - `netcodeScratchRegionLo := 0x244000` still overlapped `deck_wtz3_eval` `r0..r7` (`0x244000..0x24401F`) and `deck_check_aot_wasm` scratch (`0x245000..0x245007`) in `EmitAotWasm.lean`.
  - `isTierATickSimModule` rejected imported `("deck", "memory", .mem 64 64)` modules (`m.imports.isEmpty`), and `#20` WASM mutants failed `checkStaticModuleV2` on type errors instead of isolating Tier A checks.
  - `checkAutoTuneCandidate` allowed unlinked `TierCFloatRewriteCert.domainBox` (empty-box scene deletion), unbounded `maxErrMicro`, `tyI64`↔`tyF32` type confusion, and extra 10th bogus GPU entries.
- **Resolution:** Raised `netcodeScratchRegionLo := 0x250000` (`[0x250000, 0x260000)` cleanly disjoint from all `EmitAotWasm` bands), allowed `deck.memory` import + required exported func, asserted `checkStaticModuleV2 badMod = true ∧ isTierATickSimModule badMod = false` on all 5 WASM mutants in `#20`, added `domainBoxCovers4` + `maxErrMicro <= 1000` + non-degenerate `fieldBox` + strict `.tyF32` + exact 9-GPU count.

### Round 3 (`E1-R3`, `E2-R3` — FAIL)
- **Findings:**
  - Per-leaf `maxErrMicro <= 1000` could still be amplified via `.congSimple (.prim .mulF32)` / `.sqrtF32` or accumulated via `.trans` chains.
  - `rvsdgToFluxDomainExpr?` allowed arbitrary `kImm` on `.sminF32` whereas `RvsdgCompiler` evaluates `.sminF32` strictly with `kImm = 0x0380#13`.
  - `beforeNode` and `.trans mid` could reference unconstrained out-of-domain `.param idx` (`idx >= 4`).
- **Resolution:** Replaced boolean check with cumulative `rewriteCertTotalErrMicro?` (summing `.trans` and 1-Lipschitz ops, rejecting nonzero child error under `.mulF32`/`.sqrtF32`/amplifying ops and `.congGamma`), pinned `.sminF32` `kImm == 0x0380#13` and `.param idx < 4` in `rvsdgToFluxDomainExpr?` across `beforeNode`, `afterNode`, and every `.trans mid`, updated stale comments, and added all 4 isolated exploit witnesses to `#22`.

### Round 4 (`E1-R4`, `E2-R4` — FINAL SIGN-OFF)
- Auditor E1-R4 (`015d25c4`):
REVIEWER_SIGNOFF: PASS (0 exploits)
- Auditor E2-R4 (`c1c2f04f`):
REVIEWER_SIGNOFF: PASS (0 exploits)
- **Ratified Witnesses (3/3 isolated Section 6.2 mutants `#20..#22`):**
  - `Wrela.Spec.Epoch3.Netcode.witness_reject_netcode_rollback_desync`
  - `Wrela.Spec.Epoch3.Netcode.witness_reject_spell_policy_violation`
  - `Wrela.Spec.Epoch3.Netcode.witness_reject_autotune_unverified_rewrite`
