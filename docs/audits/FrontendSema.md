# Red-Team Audit Log: `Wrela/Spec/FrontendSema.lean`

- **Stage:** Stage 5 (Pure `.wrela` Frontend, Linear `Sema`, Explicit Masked Byte-Address `SimStore`, Lowering Refinement, Built-In Decidable Verifier, `wrela` & `wrela-daemon`)
- **Tier:** Pure-Kernel (`leanchecker-paranoid` + `nanoda_bin`, zero `bv_decide`, zero Mathlib, zero wildcards)
- **Round 1 & Round 2 Findings (All Closed):**
  1. Added explicit masked byte-address `SimStore` (`(base + off) &&& (simMask &&& alignMask)`), `simRefByteOverlap` wrap-around aliasing check, `simWriteExact`, and `simWriteReadBack`.
  2. Closed all `semaCheckModule` loopholes: untracked/duplicate/in-loop linear tokens (`used.length == f.linearTokenIds.length`), multiset `removeOneNat` `SCRATCH` + `callFiber` barrier, full-graph deduplicated `checkFiberGraphAcyclic`, downward-only `checkLayerBoundary` (`game/ -> std::gpu` AND `lib/ -> game/` banned), and `!f.vcs.isEmpty` in `checkVerifiedClauses`.
  3. Added `Frontend -> FluxIR/PhaseIR` lowering (`specLowerFn`, `lowerExact`), `Genesis.WcetHalts` (`vcWorkStep`), non-vacuity on real VCs (`benchImpliesVc`, `benchArithVc`, `benchBrokenCipherVc`), pure spec `specObserveFrontend`, and `witness_reject_evil_frontend_stub`.
  4. Fixed LIA var `0` collision in `VcGen.lean` (shifted all user `.var id` to `id + 1`, reserving var `0` exclusively for constant zero) and left-associative `*`/`%`/`+`/`-` in `Parser.lean` (`parseMulTail`/`parseAddTail`), zero wildcards on `VcExpr`/`TokKind`, real Stage 0 `WREL` + `Sha256` + `Certifier` in `Lower.lean`, and live 6/6 negative exploit rejection in the isolated `PATH=/usr/bin:/bin` Zero-Lean Game Repo Smoke Test.

REVIEWER_SIGNOFF: PASS (0 exploits) — Independent Red-Team Auditor #1 (`843f34bf-f729-4b53-b0b4-3ac093f9d111`)
REVIEWER_SIGNOFF: PASS (0 exploits) — Independent Red-Team Auditor #2 (`c6bbda68-0b3b-4e3a-a88c-f584399c3f70`)
