# Red-Team Audit Log: `Wrela/Spec/Epoch2/Certifier.lean`

- Round 1 (Independent Fresh-Context Red-Team Auditors A1 & A2):
  - Bound `bundle.fluxV2Bytes` byte-for-byte to `encodeWordsLE (flattenFluxV2Region inp.fluxRegion)`, validated every per-brick `(wordOffset, wordLen)` sub-tape slice, validated `bundle.mdtBytes`, capped `maxWcet ≤ 4096`, gated `RawCert` against `bundle.capMask`, and bound `ringCmdCoherent` to declared slabs and section byte lengths.
- Round 2 (Independent Fresh-Context Red-Team Auditors A1 & A2):
  - Added prefix-free injective CFG tree commitment `encodeFluxV2RegionTag` in signed `bundle.dataBytes` and `inp.pass` wire-code commitment in `bundle.flags`.
  - Enforced independent `16 B` (`4`-word) per-slot `validateMdtSlots` (closing cross-slot `-0.0` smuggling) + `macroMdtSlotsInBounds`, non-empty `.traceVm` brick counts, and non-vacuous `ringCmdCoherent` across all 8 `RingOp`s.
- Round 3–5 (Independent Fresh-Context Sign-Off Auditors & Verifiers):
  - Added `aotWasmSandboxValid`: arity-exact abstract-stack `SIM`-only store containment (`off == 0x040000`, `addr + width ≤ 262144`), unreachable-tail store rejection, strict call-graph acyclicity (`callee < fnIdx`), and exact structured-control-flow `analyzeInstFlow`/`loopHasReachableExit` rejecting unconditional and nested non-falling-through infinite loops.
  - Added `ringPhaseOrdered`, `Nat` `uploadRangesDisjoint`, per-dispatch `ringHasWiredUploadAndDispatch`, `maxBufBytes` containment, GPU W^X upload-slab write-protection (`mods.all (!writeSlabs.contains dstSlab)`), and `uploadedSlabsIsolated` (closing GPU bytecode-slab clobber and cross-pass bytecode type-confusion).
- Final Sign-Off (Independent Fresh-Context Final Signoff-1 & Signoff-2):
  - Both auditors independently confirmed 0 P0 / 0 P1 exploits, full satisfiability across all 3 VM passes under `canonicalEpoch2PassSuite`, zero wildcards, and all 4 reject witness theorems (`witness_reject_certifier_v2_wasm_sandbox`, `witness_reject_certifier_v2_wasm_loops`, `witness_reject_certifier_v2_wasm_stores`, `witness_reject_certifier_v2_flux_and_mdt`, `witness_reject_certifier_v2_ring_and_wgsl`).

REVIEWER_SIGNOFF: PASS (0 exploits) — Independent Red-Team Final Signoff-1
REVIEWER_SIGNOFF: PASS (0 exploits) — Independent Red-Team Final Signoff-2
