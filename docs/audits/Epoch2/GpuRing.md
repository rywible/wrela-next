# Red-Team Audit Log: `Wrela/Spec/Epoch2/GpuRing.lean`

- Round 1 (Independent Fresh-Context Red-Team Auditors A1 & A2):
  - Eliminated closed-enum `SyntaxAudit` CST wildcard via `decodeRingCmd8` + explicit length check.
  - Enforced unbounded-`Nat` `offset + slabAccessBytes ≤ maxStorageBufferBytes` (`128 MiB`) and `srcSlab != dstSlab` (`Genesis.NoVramAlias`) across all copy/upload/dispatch ops, rejecting `.present` in `.dispatchPass`.
  - Anchored `VerifiedGpuRingV2.slabCopyContained` to `Genesis.SandboxContained`.
- Round 2 (Independent Fresh-Context Red-Team Auditors A1 & A2):
  - Enforced Core WebGPU 1.0 `256 B` `bytesPerRow` alignment (`(sizeOrX * 4) % 256 == 0`) on `.copySlabToTex3d` and `.copySlabToTex2dArray`, eliminating padded-stride `128 MiB` buffer OOB.
  - Scoped `.uploadFluxV2Tape` to VM passes and `pass.maxProgOps * 4`, scoped `.uploadMdtTable` to `FluxV2Op.macroMdt.allowedInPass` with `16 B` slot alignment and `0 < size ≤ 480 B`, and added `.uploadMdtTable` to `VerifiedGpuRingV2.slabCopyContained`.
- Round 3 (Independent Fresh-Context Sign-Off Auditors A1 & A2):
  - Verified exact `32 B` (`8 × u32`) round-trip, `64 KiB` `indirect_buf` containment, `128 MiB` containment across all 5 copy/upload ops in unbounded `Nat`, `NoVramAlias`, non-constant `obsMatches`, zero wildcards, and all negative witnesses (`witness_reject_gpu_ring_v2_indirect_oob_or_alias`).

REVIEWER_SIGNOFF: PASS (0 exploits) — Independent Red-Team Sign-Off Auditor A1
REVIEWER_SIGNOFF: PASS (0 exploits) — Independent Red-Team Sign-Off Auditor A2
