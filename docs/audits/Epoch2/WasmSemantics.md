# Red-Team Audit Log: `Wrela/Spec/Epoch2/WasmSemantics.lean`

- Round 1 (Independent Fresh-Context Red-Team Auditors #1 & #2):
  - Added full $O(N)$ binary module decoder `decodeWasmModuleV2` (enforcing `\0asm\1\0\0\0`, ascending sections, rejecting Sec 0/6/8/9/11/12, `0x3F`/`0x40`/`0xFC`/`0xFE`, unemitted `0xFD` sub-opcodes, empty/non-ASCII names, and invalid limits), WASM 2.0 Appendix A.2 polymorphic unreachable stack validator `PolyStack` + `checkStaticModuleV2`, `evalWasmFuncV2`, `memarg.offset < maxMemBytes`, and full 128-bit `v128ToWords4` `simdExactDet128`.
- Round 2 (Independent Fresh-Context Re-Auditors #1 & #2):
  - Fixed WASM 2.0 §5.2.2 signed LEB128 final-byte sign-extension validation in `decSlebBitsAux` (`s32` & `s64`), removed nested `match inst` wildcard in `evalWasmInstV2` (single clean `.simd sop` dispatch), and exposed `checkStaticModuleWithPagesV2` for standalone 1-page `modal16.wasm` validation.
- Round 3 (Independent Fresh-Context Final Sign-Off Auditors #1 & #2):
  - Both auditors independently verified 0 P0 / 0 P1 exploits, verified all 31/31 emitted SIMD128 `0xFD` sub-opcodes against WASM 2.0 / Binaryen `wasm-as --enable-simd`, verified strict `{ deck.memory, deck.tbl }` import allowlist, polymorphic stack soundness, and Section 7.2 Witness #10 (`witness_reject_aot_wasm_unverified_import`).

REVIEWER_SIGNOFF: PASS (0 exploits) — Independent Red-Team Final Sign-Off Auditor #1
REVIEWER_SIGNOFF: PASS (0 exploits) — Independent Red-Team Final Sign-Off Auditor #2
