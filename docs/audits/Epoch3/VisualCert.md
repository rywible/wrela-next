# Adversarial Red-Team Spec Audit: `Wrela/Spec/Epoch3/VisualCert.lean`

## Audit Summary
- **Spec:** `Wrela/Spec/Epoch3/VisualCert.lean` (Epoch 3 Track C3 — `ClarkeAffineJet4`, WGSL §14.6 error envelopes, closed BSDF algebra `OpticalCert`, witness-driven `SpatialCert`, CPU reference oracle parity & web-bundle isolation)
- **Auditors:** 4 rounds of independent fresh-context Red-Team auditors (`C1`/`C2`, `C1-R2`/`C2-R2`, `C1-R3`/`C2-R3`, `C1-R4`/`C2-R4`)

## Fixes Applied Across Rounds 1–3
- **Round 1 -> Round 2:**
  - Replaced downward-truncated `decodeF12Micro` Lipschitz folding check with exact dyadic rational `f12ProdLeOne` and 11-step binary-search `floorF12InvLip : Nat → Option (BitVec 13)` (fail-closed `none` for `L_b > 16384`), making `VerifiedVisualCert` provably inhabited.
  - Replaced 64-bit `fastIsqrt` in `ceilIsqrt` with unbounded `isqrtAux n (Nat.log2 n / 2 + 1) 0`.
  - Tightened `exp2D`/`log2D` to true real outward-rounded enclosures, added `isFiniteF12` checks to `sminD`/`smaxD`/`polarWaveD`, and added WGSL boundary margin (`branchBoundaryMarginMicro = 10`) to `ivSingleFloorCell`/`selectD`.
  - Replaced `wgslOpMaxUlp` with 3-component `WgslOpErrorSpec` faithfully matching WGSL §14.6.
  - Bounded `.ggx` grazing reflectance at `microScale`, enforced local `rho + tau <= 1` on `.dielectricInterface` over `eta ∈ [1/3, 3.0]`, and tracked convex `totalEnergyMaxMicro` across `.fresnelLayer`/`.convexMix`.
  - Upgraded `checkRestingOn` to require `pointInBox3 w.contactPt overlapBox`, 3-axis finite-difference upward normal (`>= cos 35°`), unit-SDF gradient magnitude, and opposing prop normal; upgraded `checkOctreeSeparation` to require unit-Lipschitzness; upgraded `checkCorridorSegment` to require Minkowski-inflated 3D `capsuleInBox3` and `L_b * (r_caps + halfLen)`.
  - Added positive scan floors (`checkedPixels >= 230400`, non-empty import lists) and submodule/umbrella `Wrela.Impl.Sim` rejection to `checkCpuRefParityAndIsolation`.
- **Round 2 -> Round 3:**
  - Added exact outward-rounded `decodeF12Interval` in `ClarkeAffineJet4.constF12`.
  - Used unbounded `floorIsqrt`/`ceilIsqrt` directly for value intervals in `ClarkeAffineJet4.{sqrtD, rsqrtD, norm3D}`.
  - Eliminated approximate `evalFieldPoint3` (`MicroScalar`) from `SpatialCert`, replacing it with outward-rounded `evalFieldPointJet3` + worst-case interval `centralGradBox3`/`checkUpwardContactNormals`.
- **Round 3 -> Round 4:**
  - Enforced full `[pt - h, pt + h]^3` stencil-box unit-Lipschitzness inside `centralGradBox3` to close boundary-escape `select` normal spoofing.
  - Updated `polarWaveD` slope bound to `ceilDiv (3 * invBand + 2 * fAbs) 8` (`(1.5 / span + |f|) / 4`), covering both linear-ramp and cubic-Hermite smoothstep (`masonry.wrela`).

## Round-4 Sign-Off Auditor C1-R4
Verified all Round-3 fixes (`centralGradBox3` stencil-box unit-Lipschitz check, `polarWaveD` `1.5/span` smoothstep slope bound, boundary-escape upside-down ceiling regression in `witness_reject_spatial_interpenetration`) and audited Sections 1–8 end-to-end with zero remaining P0/P1 exploits.

REVIEWER_SIGNOFF: PASS (0 exploits)

## Round-4 Sign-Off Auditor C2-R4
Verified all Round-3 fixes (`centralGradBox3` `[pt - h, pt + h]^3` check, `polarWaveD` outward-rounded smoothstep slope bound, non-vacuous Mutant #10 regression) and audited Sections 1–8 end-to-end (`nanoda_bin` + `leanchecker-paranoid` Pure-Kernel clean, 0 wildcards, 7/7 Sec 6.2 negative witnesses, inhabited `VerifiedVisualCert`).

REVIEWER_SIGNOFF: PASS (0 exploits)
