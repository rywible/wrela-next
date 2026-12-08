# Red-Team Audit Log: `Wrela/Spec/Epoch2/CompilerTV.lean`

- Round 1 (Independent Fresh-Context Red-Team Auditors A1 & A2):
  - Added symbolic `ReduceTree.var` + sound & complete `checkAssocTreeEq` (reflexive, associative, SLP-4), killing constant `fun _ _ => false` stubs.
  - Added `MdtMacroEntry.sourceBody`, `maxMdtWordsPerSlot := 4` (`480 B` cap), `macroMdt.allowedInPass`, `mdtWordSafe`, and `validateFluxV2StreamState ... true 0#8 ... == some 0#8` (killing divergent barriers & `-0.0` leaks).
  - Added `PruneKind` (`minOp`/`maxOp`/`gammaTrue`/`gammaFalse`/`addForbidden`) and symmetric `pruneMaxEncloses`.
- Round 2 (Independent Fresh-Context Red-Team Auditors A1 & A2):
  - Scoped `AssocReduceOp` strictly to exact integer `i32Add`, `minOp`, `maxOp` (never unguarded Tier C float `add4`).
  - Added Pure-Kernel `evalMdtStream` + sound `checkMdtStreamBisim` (stripping `.nop` and commuting `.xyzw` `i32Add4`/`i32Mul4`/`bitLogic4`), bound `evalMacroMatches` universally (killing constant stubs), and removed the tautological `e.sourceBody = e.body` premise from `mdtBisimExact`.
- Round 3 (Independent Fresh-Context Sign-Off Auditors A1 & A2):
  - Verified non-tautological `mdtBisimExact` (witnessed with non-identical `sourceBody ≠ body`), `Genesis.EnclosureSound` on both `min` and `max`, `Genesis.ExactBitDet`, zero wildcards, and all negative witnesses (`witness_reject_compiler_tv_v2_unsound_rewrite_or_mdt`).

REVIEWER_SIGNOFF: PASS (0 exploits) — Independent Red-Team Sign-Off Auditor A1
REVIEWER_SIGNOFF: PASS (0 exploits) — Independent Red-Team Sign-Off Auditor A2
