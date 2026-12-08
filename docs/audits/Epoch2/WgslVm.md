# Red-Team Audit Log: `Wrela/Spec/Epoch2/WgslVm.lean`

- Round 1 (Independent Fresh-Context Red-Team Auditors A1 & A2):
  - Fixed `VerifiedWgslVmV2.obsMatches` to be universally quantified over all `d : WgslPassDesc`.
  - Added `listNoDup d.readSlabs && listNoDup d.writeSlabs` (write-write uniqueness) and tightened VM `regFileVec4Count` to `8..9`.
- Round 2 (Independent Fresh-Context Red-Team Auditors A1 & A2):
  - Coupled `readSlabs`/`writeSlabs` to Core WebGPU 1.0 `storageBuffers`/`filteredTextures` limits (`!readSlabs.isEmpty`, `!writeSlabs.isEmpty`, `readSlabs.length + writeSlabs.length ≤ storageBuffers + filteredTextures`, and on VM passes `0 < maxBufBytes` and `writeSlabs.length ≤ storageBuffers`).
  - Strengthened `VerifiedWgslVmV2.uniformBarriers` with both positive (`barriersUniform = true → UniformBarrier`) and negative (`barriersUniform = false → lanes ≥ 2 → ¬ UniformBarrier`) clauses.
- Round 3 (Independent Fresh-Context Sign-Off Auditors A1 & A2):
  - Auditor A1: `PASS (0 exploits)`.
  - Fixed Auditor A2's 1-line P1: added `(impl.laneBarriers d lanes).length = lanes` in `VerifiedWgslVmV2.uniformBarriers` so empty 0-lane lists cannot vacuously discharge `UniformBarrier`.
- Round 4 (Independent Fresh-Context Final Sign-Off Auditors 1 & 2):
  - Both auditors independently verified 0 P0 / 0 P1 exploits across Core WebGPU 1.0 limits, SRAM ceilings, VGPR bounds, pruned switch permutation, VRAM disjointness, barrier uniformity, and `witness_reject_reg_or_sram_overflow`.

REVIEWER_SIGNOFF: PASS (0 exploits) — Independent Red-Team Final Sign-Off Auditor 1
REVIEWER_SIGNOFF: PASS (0 exploits) — Independent Red-Team Final Sign-Off Auditor 2
