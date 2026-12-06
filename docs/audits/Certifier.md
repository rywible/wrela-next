# Red-Team Audit Log: `Wrela/Spec/Certifier.lean`

- Round 1 & 2 (Independent Auditors #1 & #2): Closed untrusted side-channel `branches`, `.data` store rejection, strict MDT scratch `width == 1` + reads + early-clobber, truncated Format E, and `brFar`/`brTable` W1-jump validation (`2d6e5672`).
- Verification: `VerifiedCertifier` instantiated in Pure-Kernel `Wrela.Proof.Certifier` anchored to `Genesis.NoVramAlias`.

REVIEWER_SIGNOFF: PASS (0 exploits) — Independent Red-Team Auditor #1
REVIEWER_SIGNOFF: PASS (0 exploits) — Independent Red-Team Auditor #2
