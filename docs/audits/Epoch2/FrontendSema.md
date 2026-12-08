# Red-Team Audit Log: `Wrela/Spec/Epoch2/FrontendSema.lean`

- Round 1 (Independent Fresh-Context Red-Team Auditors B1 & B2):
  - Removed unused `ApproxConst` import; rejected `-0.0` (`0x80000000`) in `isFiniteF32Bits`.
  - Added lexical scope & type checking (`inferExprTy`/`checkStmtTy`), multi-byte `SIM` (`256 KiB`) vs `PERSIST` (`64 KiB`) region bounds, strict intra-module topological acyclicity (`priorFns`), `field fn` purity & spatial parameter rules, and strict Rule 10 (`.rawSdfCall` restricted strictly to `.libKitShapes`).
- Round 2 (Independent Fresh-Context Red-Team Auditors B1 & B2):
  - Enforced `targetModLayer m.name == some m.layer` in `checkModuleV2` (blocking Rule 10 & upward-import layer spoofing).
  - Added flat `WrelaStructDecl` schemas with exact `structByteSize` and declared `fieldGet` typing (blocking 16B OOB and field type-punning).
  - Added `WrelaImportSig` with strict downward layer discipline (`callee.rank < caller.rank`) preserving `isFieldFn` purity and exact param/return types.
  - Added transitive call-DAG + multiplicative loop WCET cap (`maxFnWcet := 65536`) anchored to `Genesis.WcetHalts`.
- Round 3 (Independent Fresh-Context Sign-Off Auditors B1 & B2):
  - Added `calleeWcet` (`0 < calleeWcet ≤ maxFnWcet`) to `WrelaImportSig` and charged `lookupImportWcet` in `exprWcet` (closing cross-module `1024^4` WCET blowup).
  - Closed `targetModLayer` trailing-dot prefix fall-through (`"lib.kit.shapes."` / `"game.world."` return `none`) and enforced `isFieldFn` signature rules in `checkImportSig`.
- Round 4 (Independent Fresh-Context Final Sign-Off Auditors 1 & 2):
  - Both auditors independently verified 0 P0 / 0 P1 exploits across Rule 10, layer consistency, typing, struct multi-byte bounds, transitive WCET, acyclicity, and `witness_reject_frontend_sema_v2_violations`.

REVIEWER_SIGNOFF: PASS (0 exploits) — Independent Red-Team Final Sign-Off Auditor 1
REVIEWER_SIGNOFF: PASS (0 exploits) — Independent Red-Team Final Sign-Off Auditor 2
