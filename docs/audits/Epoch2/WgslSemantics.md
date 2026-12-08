# Red-Team Audit Log: `Wrela/Spec/Epoch2/WgslSemantics.lean`

- Round 1 (Independent Fresh-Context Red-Team Auditors A1 & A2):
  - Documented and modeled the Tier A FTZ-immune integer bit-level `STORE_OUT` canonicalizer (`(u & 0x7FFFFFFFu) == 0u`), preserving subnormals and NaN bit-patterns while canonicalizing `-0.0` to `+0.0`.
  - Fixed `VerifiedWgslSemanticsV2.obsMatches` to be universally quantified over all `m : WgslModuleAst`.
- Round 2 (Independent Fresh-Context Red-Team Auditors A1 & A2):
  - Tightened `WgslSwitchArm.valid` from one-way `usesWorkgroupBarrier → hasBarrier` to exact `arm.hasBarrier == arm.op.usesWorkgroupBarrier`, closing cross-boundary GPU workgroup deadlock from rogue ALU barriers.
  - Bound `(impl.observe m).gpuBarrierUniform` to arm-level `m.arms.all (fun a => !a.hasBarrier || a.barrierUniform)`.
- Round 3 (Independent Fresh-Context Sign-Off Auditors A1 & A2):
  - Verified Tier B GPU ban (`!hasTierBFpHelper` + `arm.tier != .tierBStrictRne`), exact `arms ↔ switchOps ↔ expectedPassSwitchOps` coverage, FTZ-immune `wgslCanonicalizeZero32` pinned to `Genesis.canonicalizeZero32` via `ExactBitDet`, zero wildcards, and all negative witnesses (`witness_reject_wgsl_tier_b_fp`).

REVIEWER_SIGNOFF: PASS (0 exploits) — Independent Red-Team Sign-Off Auditor A1
REVIEWER_SIGNOFF: PASS (0 exploits) — Independent Red-Team Sign-Off Auditor A2
