# Red-Team Audit Log: `Wrela/Spec/SimRollback.lean`

- Round 1 & 2 (Independent Auditors #1 & #2): Added complete `simMark`/`simRewind`/`simCommit`/`simHash`/`simDeltaDecSim`, materialized overflow snapshots on `undoCap` exhaustion across nested mark+commit, fixed `VerifiedSimRollback.rewindExact`, and instantiated `verifiedSimRollbackWitness` in Pure-Kernel `Wrela.Proof.SimRollback` (`2d6e5672`).

REVIEWER_SIGNOFF: PASS (0 exploits) — Independent Red-Team Auditor #1
REVIEWER_SIGNOFF: PASS (0 exploits) — Independent Red-Team Auditor #2


## Owner-Approved Greenfield Epoch Revision (P1 `O(written_lines)` `clearBitsByList` + No Depth-2 Snapshot Cliff + `SimWellFormed`)
- Added `clearBitsByList` (`O(written_lines)` dirty clearing) + `gateSetLines`/`cowSetLines` + `SimWellFormed` invariant.
- Eliminated depth-2 eager snapshot cliff and dead pre-mark undo leaks while proving `clearBitsZero`, `rewindUndoExact`, and `rewindSnapshotExact`.

REVIEWER_SIGNOFF: PASS (0 exploits) — Epoch Red-Team Auditor #1 (`2f8dc09e-5e4b-49d4-8b26-d4ae8ad47236`)
REVIEWER_SIGNOFF: PASS (0 exploits) — Epoch Red-Team Auditor #2 (`7316a7f4-fde5-4ead-931e-57ff834ade07`)
