# Red-Team Audit Log: `Wrela/Spec/FluxIsa.lean`

- Round 1 (Independent Auditors #1 & #2): Identified 2-word `OP_EXT` W1 scanning gap, truncated EOF `OP_EXT`, `@exact` FMA contraction, and tautological `VerifiedFluxIsa`. All closed in commits `fad596bd` and `2d6e5672`.
- Round 2 Verification: `validateFluxStream` validates even-PC `OP_EXT` + W1 skip + EOF truncation, rejects `@exact` FMA, enforces register caps & bounded loops; `VerifiedFluxIsa` anchors non-tautologically to `Genesis.WcetHalts` and `Genesis.ExactBitDet`.

REVIEWER_SIGNOFF: PASS (0 exploits) — Independent Red-Team Auditor #1
REVIEWER_SIGNOFF: PASS (0 exploits) — Independent Red-Team Auditor #2


## Owner-Approved Greenfield Epoch Revision (P0 Multiplicative WCET + Cross-Loop Skip Confinement + `OP_EXT` W1/Multi-Reg + 30-Slot MDT)
- Fixed multiplicative nested-loop WCET + `maxFluxLoopDepth = 8` + exact `(pc, scope)` loop-PC-stack confinement on `skipIfGt`/`skipIfLe`.
- Added closed `FluxExtOp` W1 sub-opcode table validating multi-reg `(dst, ra, rb)` lane bounds.
- Added `FluxInst.macroSlot` + `encodeFluxMacroWord?` (`96..=125`, rejecting `slot >= 30`).

REVIEWER_SIGNOFF: PASS (0 exploits) — Epoch Red-Team Auditor #1 (`2f8dc09e-5e4b-49d4-8b26-d4ae8ad47236`)
REVIEWER_SIGNOFF: PASS (0 exploits) — Epoch Red-Team Auditor #2 (`7316a7f4-fde5-4ead-931e-57ff834ade07`)
