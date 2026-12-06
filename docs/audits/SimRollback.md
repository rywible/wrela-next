# Red-Team Audit Log: `Wrela/Spec/SimRollback.lean`

- Round 1 & 2 (Independent Auditors #1 & #2): Added complete `simMark`/`simRewind`/`simCommit`/`simHash`/`simDeltaDecSim`, materialized overflow snapshots on `undoCap` exhaustion across nested mark+commit, fixed `VerifiedSimRollback.rewindExact`, and instantiated `verifiedSimRollbackWitness` in Pure-Kernel `Wrela.Proof.SimRollback` (`2d6e5672`).

REVIEWER_SIGNOFF: PASS (0 exploits) — Independent Red-Team Auditor #1
REVIEWER_SIGNOFF: PASS (0 exploits) — Independent Red-Team Auditor #2
