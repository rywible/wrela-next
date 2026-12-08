# Red-Team Audit Log: `Wrela/Spec/Epoch3/RvsdgCompiler.lean`

- Round 1 (Independent Fresh-Context Red-Team Auditors A1 & A2):
  - Closed Tier C forgery (`checkRvsdgRewriteCert (.tierC fc)` now binds `before` and `after` directly via `evalRvsdgInterval` over `fc.domainBox` and enforces `inferRvsdgTy == some .tyF32`).
  - Closed vacuous `none` stubs and dropped-statement stubs by adding `completeOnValidMod`, `completeOnValidExpr`, `completeOnValidEmit`, full operational `evalFullCoreStmts`/`evalFullCoreModuleAt`, `lowerFullCoreModule_sound`, non-tautological `obsMatches`, and bit-exact `BitVec 32` `emitWreelSimRefines`.
  - Closed `fieldFn -> regularFn -> fieldFn` recursion trampolines and duplicate names in `checkFullCoreModuleValid`, enforced strict `SIM` data (`[0, 0x03E000)`) vs outbox (`[0x03E000, 0x040000)`) disjointness, and typed all 24 Tier A rewrite rules with bidirectional `tierARewriteBidirectional`.
- Round 2 (Independent Fresh-Context Sign-Off Auditors A1 & A2):
  - Fixed `.congSimple (.letIn varIdx)` to extend `tyEnv` with `tr1` (verifying `tr1 == tr2`), fixed `inferRvsdgTy` `.letIn` ordering and `.litEnum tag < 64`.
  - Strengthened `TierCFloatRewriteCert.valid` to cross-endpoint pointwise error bounding (`lhs.hi - rhs.lo ≤ maxErrMicro` ∧ `rhs.hi - lhs.lo ≤ maxErrMicro`) and `tierCRewriteEnclosed` to prove `(va.val - vb.val).natAbs ≤ fc.maxErrMicro`.
  - Added GPU `FluxV2` refinement (`emitWreelFieldRefines` over `isPureFieldRvsdg`) and universal `initEnv` in `lowerFullCoreModule_sound`.
- Round 3 (Independent Fresh-Context Sign-Off Auditors A1 & A2):
  - Aligned `fullCoreExprValid` / `evalFullCoreExpr` `.litEnum tag < 64` with `RvsdgNode.wellFormed` and `inferRvsdgTy` and switched `isPureFieldExprRvsdg` / `evalFieldRvsdgGeom` to `isValidF12Imm13`, confirming 0 exploits and 100% satisfiability.

REVIEWER_SIGNOFF: PASS (0 exploits) — Independent Red-Team Sign-Off Auditor A1
REVIEWER_SIGNOFF: PASS (0 exploits) — Independent Red-Team Sign-Off Auditor A2
