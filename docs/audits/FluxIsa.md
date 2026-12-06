# Red-Team Audit Log: `Wrela/Spec/FluxIsa.lean`

- Round 1 (Independent Auditors #1 & #2): Identified 2-word `OP_EXT` W1 scanning gap, truncated EOF `OP_EXT`, `@exact` FMA contraction, and tautological `VerifiedFluxIsa`. All closed in commits `fad596bd` and `2d6e5672`.
- Round 2 Verification: `validateFluxStream` validates even-PC `OP_EXT` + W1 skip + EOF truncation, rejects `@exact` FMA, enforces register caps & bounded loops; `VerifiedFluxIsa` anchors non-tautologically to `Genesis.WcetHalts` and `Genesis.ExactBitDet`.

REVIEWER_SIGNOFF: PASS (0 exploits) — Independent Red-Team Auditor #1
REVIEWER_SIGNOFF: PASS (0 exploits) — Independent Red-Team Auditor #2
