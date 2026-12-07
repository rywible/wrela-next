# Red-Team Formal Specification Audit — `Wrela/Spec/FluxBoundsConst.lean` (Stage 4)

## Audited Scope
- `Wrela/Spec/FluxBoundsConst.lean` (Pure-Kernel, zero Mathlib, `11`-op closed `WgslFloatOp`)
- `Wrela/Proof/FluxBoundsConst.lean` (Pure-Kernel `VerifiedFluxBoundsConst` witness)
- `Wrela/Impl/Ir/FluxBounds.lean` + `Wrela/Impl/Wgsl/EmitWgsl.lean` + `web/deck_trace.wgsl`
- Leaf Mathlib package `proofs/` (`proofs/Theory/{Air,Bernstein,Taylor,Motion,FloatError}/*`, `proofs/ProofMath/FluxBoundsSound.lean`)
- `tools/deps-lock.json` (`proofs/lake-manifest.json` SHA-256 + 10 pinned entries)

## Audit Rounds & Closed Findings
- **Round 1 (2 independent auditors):**
  1. Replaced `<` with exact IEEE-754 positive-normal bit ranges `isPositiveNormalF32` (`[0x00800000, 0x7F7FFFFF]`) and `isPositiveNormalF16` (`[0x0400, 0x7BFF]`), blocking NaN/Inf/-0.0/subnormals/negatives.
  2. Added `r16FloatInRangeMicro` (`<= 65504 * 10^6`), `r16QuantMarginMicro` (`max 62 ((x+1023)/1024)`), `convexSagittaUpperMicro`, `brickTotalMarginMicro`, `Ccd4Query.dynamicTopology`, and `MarchStepResult`, and bound `specObserveImpl` directly to `impl`.
  3. Added WGSL §14.6 `wgslOpAbsErrNegExp?` (`sin`/`cos` `2^-11` on `[-π, π]`, `log2` `2^-21`) and full `ℝ → f32` / `ℝ → f16` proofs in `proofs/Theory/FloatError/OutwardBounds.lean` and `proofs/ProofMath/FluxBoundsSound.lean`.
  4. Wired `FLUX_FTZ_MIN_NORMAL_BITS`, `FLUX_SAGITTA_RATIO`, `ccd4_motion_margin`, and `slopebox_tangent_step` into `EmitWgsl.lean` / `web/deck_trace.wgsl` and verified with `naga` + Dawn/Metal WebGPU.
- **Round 2 (2 independent auditors):**
  1. Strengthened `VerifiedFluxBoundsConst.widenPreservesEnc` to quantify over perturbed `xHw` (`x - m ≤ xHw ≤ x + m`), blocking zero-/under-widening `fun iv _ => iv` exploits, with `witness_reject_bounds_noop_widen`.
  2. Fixed `deck_trace.wgsl` to use additive sagitta (no subnormal FTZ flush), zero-overshoot `slopebox_tangent_step`, and `[-3.141, 3.141]` trig clamping (`< π`).
  3. Hardened `cmdProveMath` `#print axioms` parser to reject any axiom outside `["propext", "Classical.choice", "Quot.sound"]`.

## Sign-Offs
- Independent Red-Team Auditor 1 (`2e26378d-c45f-4da1-943b-ea43ebe514e0`): `REVIEWER_SIGNOFF: PASS (0 exploits)`
- Independent Red-Team Auditor 2 (`f6526eee-336e-4d14-9f00-4147dbbe720f`): `REVIEWER_SIGNOFF: PASS (0 exploits)`
