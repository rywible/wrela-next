/-
Typed Core WebAssembly 2.0 `PHASE` ISA Interpreter Functions (`Wrela.Impl.Deck.EmitPhaseVm`).

Zero `Lean.*` imports, zero `@[extern]`, zero `partial`, zero `unsafe`, zero wildcards.
Emits the `deck_phase_run(progLen : i32, maxSteps : i32) -> i32` VM and its modular helper
functions (`phase_div_s64`, `phase_rem_s64`, `phase_step_r32`, `phase_step_r64`,
`phase_step_imm`, `phase_step_ctrl`, `phase_step_one`) directly as `WasmFunc` ASTs matching
`Wrela.Spec.LowerRefinement.stepPhaseWord` / `evalPhaseStream` bit-for-bit across all `53`
modeled `PhaseOp`s and strictly trapping on every unmodeled/illegal opcode or OOB `pc`.
-/

import Wrela.Spec.WasmSemantics

namespace Wrela.Impl.Deck.EmitPhaseVm

open Wrela.Spec.WasmSemantics

-- Canonical function indices inside `deckWasmAst`
def fnIdxPhaseDivS32  : Nat := 8
def fnIdxPhaseRemS32  : Nat := 9
def fnIdxPhaseDivS64  : Nat := 16
def fnIdxPhaseRemS64  : Nat := 17
def fnIdxPhaseStepR32 : Nat := 18
def fnIdxPhaseStepR64 : Nat := 19
def fnIdxPhaseStepImm : Nat := 20
def fnIdxPhaseStepCtl : Nat := 21
def fnIdxPhaseStepOne : Nat := 22
def fnIdxPhaseRun     : Nat := 23

-- Canonical type indices inside `deckWasmAst`
def tyIdxI32x2ToI32 : Nat := 2
def tyIdxI32x3ToI32 : Nat := 3
def tyIdxI32ToI32   : Nat := 1
def tyIdxI64x2ToI64 : Nat := 7
def tyIdxI32x4ToI32 : Nat := 8
def tyIdxI32x5ToI32 : Nat := 9

/-- Writes `halted := 1`, `trapped := 1` into `PHASE_STATE` (`0x44304..0x4430B`). -/
def emitPhaseSetTrap : List WasmInst := [
  .i32Const 0, .i32Const 1, .i32Store 2 (wasmMemPhaseStateBase + 4),
  .i32Const 0, .i32Const 1, .i32Store 2 (wasmMemPhaseStateBase + 8)
]

/-- Stores `valExpr` into `PHASE_STATE.pc` (`0x44300`). -/
def emitPhaseStorePc (valExpr : List WasmInst) : List WasmInst :=
  [.i32Const 0] ++ valExpr ++ [.i32Store 2 wasmMemPhaseStateBase]

/-- Increments `PHASE_STATE.pc` (`0x44300`) by `1`. -/
def emitPhaseAdvPc : List WasmInst :=
  emitPhaseStorePc [.i32Const 0, .i32Load 2 wasmMemPhaseStateBase, .i32Const 1, .i32Add]

/-- Loads `REG32[local rLocal]` from `0x44000 + r * 4`. -/
def emitLoadReg32 (rLocal : Nat) : List WasmInst :=
  [.localGet rLocal, .i32Const 4, .i32Mul, .i32Load 2 wasmMemPhaseReg32Base]

/-- Stores `valExpr` into `REG32[local rdLocal]` at `0x44000 + rd * 4`. -/
def emitStoreReg32 (rdLocal : Nat) (valExpr : List WasmInst) : List WasmInst :=
  [.localGet rdLocal, .i32Const 4, .i32Mul] ++ valExpr ++ [.i32Store 2 wasmMemPhaseReg32Base]

/-- Loads `REG64[local rLocal]` from `0x44100 + r * 8`. -/
def emitLoadReg64 (rLocal : Nat) : List WasmInst :=
  [.localGet rLocal, .i32Const 8, .i32Mul, .i64Load 3 wasmMemPhaseReg64Base]

/-- Stores `valExpr` into `REG64[local rdLocal]` at `0x44100 + rd * 8`. -/
def emitStoreReg64 (rdLocal : Nat) (valExpr : List WasmInst) : List WasmInst :=
  [.localGet rdLocal, .i32Const 8, .i32Mul] ++ valExpr ++ [.i64Store 3 wasmMemPhaseReg64Base]

/-- Emits `if (local opLocal == code) { body; return 0; }`. -/
def emitOpCase (opLocal : Nat) (code : Int) (body : List WasmInst) : List WasmInst := [
  .localGet opLocal, .i32Const code, .i32Eq,
  .ifElse .empty (body ++ [.i32Const 0, .ret]) []
]

/-- Internal fn 16: `phase_div_s64(a: 0, b: 1) -> i64` matching `PhaseIsa.trapFreeDivS64`. -/
def phaseDivS64Func : WasmFunc := {
  typeIdx := tyIdxI64x2ToI64
  locals := []
  body := [
    .localGet 1, .i64Eqz,
    .ifElse (.val .i64) [.i64Const 0] [
      .localGet 0, .i64Const (-9223372036854775808), .i64Eq,
      .localGet 1, .i64Const (-1), .i64Eq, .i32And,
      .ifElse (.val .i64) [.i64Const (-9223372036854775808)] [
        .localGet 0, .localGet 1, .i64DivS
      ]
    ]
  ]
}

/-- Internal fn 17: `phase_rem_s64(a: 0, b: 1) -> i64` matching `PhaseIsa.trapFreeRemS64`. -/
def phaseRemS64Func : WasmFunc := {
  typeIdx := tyIdxI64x2ToI64
  locals := []
  body := [
    .localGet 1, .i64Eqz,
    .ifElse (.val .i64) [.i64Const 0] [
      .localGet 0, .i64Const (-9223372036854775808), .i64Eq,
      .localGet 1, .i64Const (-1), .i64Eq, .i32And,
      .ifElse (.val .i64) [.i64Const 0] [
        .localGet 0, .localGet 1, .i64RemS
      ]
    ]
  ]
}

/-- Internal fn 18: `phase_step_r32(op: 0, rd: 1, ra: 2, rb: 3, rc: 4) -> i32`
    Handles all `19` modeled Band 0..2 `i32` / move / convert opcodes (`0, 2..4, 7..21`);
    strictly traps on `1, 5, 6` (`.trap`, `.memCopyR`, `.memFillR`) or any other code.
    Locals: `5 = va`, `6 = vb`, `7 = vc`. -/
def phaseStepR32Func : WasmFunc := {
  typeIdx := tyIdxI32x5ToI32
  locals := [.i32, .i32, .i32]
  body :=
    emitLoadReg32 2 ++ [.localSet 5] ++
    emitLoadReg32 3 ++ [.localSet 6] ++
    emitLoadReg32 4 ++ [.localSet 7] ++
    emitOpCase 0 0 emitPhaseAdvPc ++
    emitOpCase 0 2 (emitStoreReg32 1 [.localGet 5] ++ emitPhaseAdvPc) ++
    emitOpCase 0 3 (emitStoreReg32 1 [.localGet 5, .localGet 6, .localGet 7, .select] ++ emitPhaseAdvPc) ++
    emitOpCase 0 4 (emitStoreReg64 1 [.localGet 5, .i64ExtendI32U] ++ emitPhaseAdvPc) ++
    emitOpCase 0 7 (emitStoreReg32 1 [.localGet 5, .localGet 6, .i32Add] ++ emitPhaseAdvPc) ++
    emitOpCase 0 8 (emitStoreReg32 1 [.localGet 5, .localGet 6, .i32Sub] ++ emitPhaseAdvPc) ++
    emitOpCase 0 9 (emitStoreReg32 1 [.localGet 5, .localGet 6, .i32Mul] ++ emitPhaseAdvPc) ++
    emitOpCase 0 10 (emitStoreReg32 1 [.localGet 5, .localGet 6, .call fnIdxPhaseDivS32] ++ emitPhaseAdvPc) ++
    emitOpCase 0 11 (emitStoreReg32 1 [
      .localGet 6, .i32Eqz,
      .ifElse (.val .i32) [.i32Const 0] [.localGet 5, .localGet 6, .i32DivU]
    ] ++ emitPhaseAdvPc) ++
    emitOpCase 0 12 (emitStoreReg32 1 [.localGet 5, .localGet 6, .call fnIdxPhaseRemS32] ++ emitPhaseAdvPc) ++
    emitOpCase 0 13 (emitStoreReg32 1 [
      .localGet 6, .i32Eqz,
      .ifElse (.val .i32) [.i32Const 0] [.localGet 5, .localGet 6, .i32RemU]
    ] ++ emitPhaseAdvPc) ++
    emitOpCase 0 14 (emitStoreReg32 1 [.localGet 5, .localGet 6, .i32And] ++ emitPhaseAdvPc) ++
    emitOpCase 0 15 (emitStoreReg32 1 [.localGet 5, .localGet 6, .i32Or] ++ emitPhaseAdvPc) ++
    emitOpCase 0 16 (emitStoreReg32 1 [.localGet 5, .localGet 6, .i32Xor] ++ emitPhaseAdvPc) ++
    emitOpCase 0 17 (emitStoreReg32 1 [.localGet 5, .localGet 6, .i32Shl] ++ emitPhaseAdvPc) ++
    emitOpCase 0 18 (emitStoreReg32 1 [.localGet 5, .localGet 6, .i32ShrS] ++ emitPhaseAdvPc) ++
    emitOpCase 0 19 (emitStoreReg32 1 [.localGet 5, .localGet 6, .i32ShrU] ++ emitPhaseAdvPc) ++
    emitOpCase 0 20 (emitStoreReg32 1 [.localGet 5, .i32Const (-1), .i32Xor] ++ emitPhaseAdvPc) ++
    emitOpCase 0 21 (emitStoreReg32 1 [.localGet 5, .localGet 6, .i32LtS] ++ emitPhaseAdvPc) ++
    emitPhaseSetTrap ++ [.i32Const 0]
}

/-- Internal fn 19: `phase_step_r64(op: 0, rd: 1, ra: 2, rb: 3) -> i32`
    Handles all `14` modeled Band 2..4 `i64` opcodes (`22..35`).
    Locals: `4 = va64`, `5 = vb64`. -/
def phaseStepR64Func : WasmFunc := {
  typeIdx := tyIdxI32x4ToI32
  locals := [.i64, .i64]
  body :=
    emitLoadReg64 2 ++ [.localSet 4] ++
    emitLoadReg64 3 ++ [.localSet 5] ++
    emitOpCase 0 22 (emitStoreReg64 1 [.localGet 4, .localGet 5, .i64Add] ++ emitPhaseAdvPc) ++
    emitOpCase 0 23 (emitStoreReg64 1 [.localGet 4, .localGet 5, .i64Sub] ++ emitPhaseAdvPc) ++
    emitOpCase 0 24 (emitStoreReg64 1 [.localGet 4, .localGet 5, .i64Mul] ++ emitPhaseAdvPc) ++
    emitOpCase 0 25 (emitStoreReg64 1 [.localGet 4, .localGet 5, .call fnIdxPhaseDivS64] ++ emitPhaseAdvPc) ++
    emitOpCase 0 26 (emitStoreReg64 1 [
      .localGet 5, .i64Eqz,
      .ifElse (.val .i64) [.i64Const 0] [.localGet 4, .localGet 5, .i64DivU]
    ] ++ emitPhaseAdvPc) ++
    emitOpCase 0 27 (emitStoreReg64 1 [.localGet 4, .localGet 5, .call fnIdxPhaseRemS64] ++ emitPhaseAdvPc) ++
    emitOpCase 0 28 (emitStoreReg64 1 [
      .localGet 5, .i64Eqz,
      .ifElse (.val .i64) [.i64Const 0] [.localGet 4, .localGet 5, .i64RemU]
    ] ++ emitPhaseAdvPc) ++
    emitOpCase 0 29 (emitStoreReg64 1 [.localGet 4, .localGet 5, .i64And] ++ emitPhaseAdvPc) ++
    emitOpCase 0 30 (emitStoreReg64 1 [.localGet 4, .localGet 5, .i64Or] ++ emitPhaseAdvPc) ++
    emitOpCase 0 31 (emitStoreReg64 1 [.localGet 4, .localGet 5, .i64Xor] ++ emitPhaseAdvPc) ++
    emitOpCase 0 32 (emitStoreReg64 1 [.localGet 4, .localGet 5, .i64Shl] ++ emitPhaseAdvPc) ++
    emitOpCase 0 33 (emitStoreReg64 1 [.localGet 4, .localGet 5, .i64ShrS] ++ emitPhaseAdvPc) ++
    emitOpCase 0 34 (emitStoreReg64 1 [.localGet 4, .localGet 5, .i64ShrU] ++ emitPhaseAdvPc) ++
    emitOpCase 0 35 (emitStoreReg32 1 [.localGet 4, .localGet 5, .i64LtS] ++ emitPhaseAdvPc) ++
    emitPhaseSetTrap ++ [.i32Const 0]
}

/-- Internal fn 20: `phase_step_imm(w: 0, op: 1, rd: 2, ra: 3) -> i32`
    Handles all `11` modeled Band 8..9 Format-I opcodes (`64, 66..75`); strictly traps on `65` (`.constPool`).
    Locals: `4 = va`, `5 = simm13`, `6 = uimm13`. -/
def phaseStepImmFunc : WasmFunc := {
  typeIdx := tyIdxI32x4ToI32
  locals := [.i32, .i32, .i32]
  body :=
    emitLoadReg32 3 ++ [.localSet 4] ++
    [.localGet 0, .i32Const 19, .i32ShrS, .localSet 5,
     .localGet 0, .i32Const 19, .i32ShrU, .localSet 6] ++
    emitOpCase 1 64 (emitStoreReg32 2 [.localGet 5] ++ emitPhaseAdvPc) ++
    emitOpCase 1 66 (emitStoreReg32 2 [.localGet 4, .localGet 5, .i32Add] ++ emitPhaseAdvPc) ++
    emitOpCase 1 67 (emitStoreReg32 2 [.localGet 4, .localGet 5, .i32And] ++ emitPhaseAdvPc) ++
    emitOpCase 1 68 (emitStoreReg32 2 [.localGet 4, .localGet 5, .i32Or] ++ emitPhaseAdvPc) ++
    emitOpCase 1 69 (emitStoreReg32 2 [.localGet 4, .localGet 5, .i32Xor] ++ emitPhaseAdvPc) ++
    emitOpCase 1 70 (emitStoreReg32 2 [.localGet 4, .localGet 6, .i32Shl] ++ emitPhaseAdvPc) ++
    emitOpCase 1 71 (emitStoreReg32 2 [.localGet 4, .localGet 6, .i32ShrS] ++ emitPhaseAdvPc) ++
    emitOpCase 1 72 (emitStoreReg32 2 [.localGet 4, .localGet 6, .i32ShrU] ++ emitPhaseAdvPc) ++
    emitOpCase 1 73 (emitStoreReg32 2 [.localGet 4, .localGet 5, .i32Eq] ++ emitPhaseAdvPc) ++
    emitOpCase 1 74 (emitStoreReg32 2 [.localGet 4, .localGet 5, .i32LtS] ++ emitPhaseAdvPc) ++
    emitOpCase 1 75 (emitStoreReg32 2 [.localGet 4, .localGet 6, .i32LtU] ++ emitPhaseAdvPc) ++
    emitPhaseSetTrap ++ [.i32Const 0]
}

/-- Helper emitting signed relative branch `tgt64 = zext(pc) + sext(simm13)`:
    if `tgt64 <s 0` traps, else updates `PHASE_STATE.pc := wrap(tgt64)`. -/
private def emitRelBranch (pcLocal simmLocal tgt64Local : Nat) : List WasmInst := [
  .localGet pcLocal, .i64ExtendI32U,
  .localGet simmLocal, .i64ExtendI32S,
  .i64Add, .localTee tgt64Local,
  .i64Const 0, .i64LtS,
  .ifElse .empty emitPhaseSetTrap (emitPhaseStorePc [.localGet tgt64Local, .i32WrapI64])
]

/-- Internal fn 21: `phase_step_ctrl(w: 0, op: 1, rd: 2) -> i32`
    Handles all `9` modeled Band 12..13 Format-B control opcodes (`96..104`).
    Locals: `3 = pc`, `4 = cond`, `5 = simm13`, `6 = tgt64 (i64)`. -/
def phaseStepCtrlFunc : WasmFunc := {
  typeIdx := tyIdxI32x3ToI32
  locals := [.i32, .i32, .i32, .i64]
  body :=
    [.i32Const 0, .i32Load 2 wasmMemPhaseStateBase, .localSet 3] ++
    emitLoadReg32 2 ++ [.localSet 4] ++
    [.localGet 0, .i32Const 19, .i32ShrS, .localSet 5] ++
    emitOpCase 1 96 (emitPhaseStorePc [.localGet 3, .i32Const 1, .i32Add]) ++
    emitOpCase 1 97 (emitPhaseStorePc [.localGet 3, .i32Const 1, .i32Add]) ++
    emitOpCase 1 98 (emitPhaseStorePc [
      .localGet 3, .localGet 0, .i32Const 7, .i32ShrU, .i32Add, .i32Const 1, .i32Add
    ]) ++
    emitOpCase 1 99 (emitPhaseStorePc [.localGet 3, .i32Const 1, .i32Add]) ++
    emitOpCase 1 100 [.i32Const 0, .i32Const 1, .i32Store 2 (wasmMemPhaseStateBase + 4)] ++
    emitOpCase 1 101 [
      .localGet 4,
      .ifElse .empty
        (emitPhaseStorePc [.localGet 3, .i32Const 1, .i32Add])
        (emitPhaseStorePc [.localGet 3, .localGet 0, .i32Const 13, .i32ShrU, .i32Add, .i32Const 1, .i32Add])
    ] ++
    emitOpCase 1 102 (emitRelBranch 3 5 6) ++
    emitOpCase 1 103 [
      .localGet 4,
      .ifElse .empty
        (emitRelBranch 3 5 6)
        (emitPhaseStorePc [.localGet 3, .i32Const 1, .i32Add])
    ] ++
    emitOpCase 1 104 [
      .localGet 4, .i32Eqz,
      .ifElse .empty
        (emitRelBranch 3 5 6)
        (emitPhaseStorePc [.localGet 3, .i32Const 1, .i32Add])
    ] ++
    emitPhaseSetTrap ++ [.i32Const 0]
}

/-- Internal fn 22: `phase_step_one(w: 0) -> i32`
    Decodes 7-bit `op` and 6-bit `rd`/`ra`/`rb`/`rc` and dispatches to the 4 modeled bands,
    strictly trapping on all other `75` opcodes (`0` silent NOPs!).
    Locals: `1 = op`, `2 = rd`, `3 = ra`, `4 = rb`, `5 = rc`. -/
def phaseStepOneFunc : WasmFunc := {
  typeIdx := tyIdxI32ToI32
  locals := [.i32, .i32, .i32, .i32, .i32]
  body := [
    .localGet 0, .i32Const 0x7F, .i32And, .localSet 1,
    .localGet 0, .i32Const 7, .i32ShrU, .i32Const 0x3F, .i32And, .localSet 2,
    .localGet 0, .i32Const 13, .i32ShrU, .i32Const 0x3F, .i32And, .localSet 3,
    .localGet 0, .i32Const 19, .i32ShrU, .i32Const 0x3F, .i32And, .localSet 4,
    .localGet 0, .i32Const 25, .i32ShrU, .i32Const 0x3F, .i32And, .localSet 5,
    -- Band 0..2 (op < 22)
    .localGet 1, .i32Const 22, .i32LtU,
    .ifElse .empty [
      .localGet 1, .localGet 2, .localGet 3, .localGet 4, .localGet 5,
      .call fnIdxPhaseStepR32, .ret
    ] [],
    -- Band 2..4 (22 <= op < 36)
    .localGet 1, .i32Const 36, .i32LtU,
    .ifElse .empty [
      .localGet 1, .localGet 2, .localGet 3, .localGet 4,
      .call fnIdxPhaseStepR64, .ret
    ] [],
    -- Band 8..9 (64 <= op < 76)
    .localGet 1, .i32Const 64, .i32GeU,
    .localGet 1, .i32Const 76, .i32LtU, .i32And,
    .ifElse .empty [
      .localGet 0, .localGet 1, .localGet 2, .localGet 3,
      .call fnIdxPhaseStepImm, .ret
    ] [],
    -- Band 12..13 (96 <= op < 105)
    .localGet 1, .i32Const 96, .i32GeU,
    .localGet 1, .i32Const 105, .i32LtU, .i32And,
    .ifElse .empty [
      .localGet 0, .localGet 1, .localGet 2,
      .call fnIdxPhaseStepCtl, .ret
    ] []
  ] ++ emitPhaseSetTrap ++ [.i32Const 0]
}

/-- Exported fn 23: `deck_phase_run(progLen: 0, maxSteps: 1) -> i32`
    Executes up to `maxSteps` steps of the `PhaseIsa` word stream stored at `0x40000` over
    `REG32` (`0x44000`), `REG64` (`0x44100`), and `STATE` (`0x44300..0x4430B`), preserving
    every byte outside `[0x44000, 0x4430C)` and returning `1` iff `halted && !trapped`.
    Locals: `2 = rem`, `3 = pc`, `4 = w`. -/
def phaseRunFunc : WasmFunc := {
  typeIdx := tyIdxI32x2ToI32
  locals := [.i32, .i32, .i32]
  body := [
    .localGet 1, .localSet 2,
    .block .empty [
      .loop .empty [
        -- Stop when rem == 0
        .localGet 2, .i32Eqz, .brIf 1,
        -- Stop when halted != 0 or trapped != 0
        .i32Const 0, .i32Load 2 (wasmMemPhaseStateBase + 4),
        .i32Const 0, .i32Load 2 (wasmMemPhaseStateBase + 8),
        .i32Or, .brIf 1,
        -- rem := rem - 1
        .localGet 2, .i32Const 1, .i32Sub, .localSet 2,
        -- pc := STATE.pc; if pc >=u progLen then trap and exit
        .i32Const 0, .i32Load 2 wasmMemPhaseStateBase, .localTee 3,
        .localGet 0, .i32GeU,
        .ifElse .empty (emitPhaseSetTrap ++ [.br 2]) [],
        -- Fetch w = PROG[pc] and execute 1 step
        .localGet 3, .i32Const 4, .i32Mul, .i32Load 2 wasmMemPhaseProgBase, .localSet 4,
        .localGet 4, .call fnIdxPhaseStepOne, .drop,
        .br 0
      ]
    ],
    -- Return 1 iff halted != 0 && trapped == 0
    .i32Const 0, .i32Load 2 (wasmMemPhaseStateBase + 4), .i32Const 0, .i32Ne,
    .i32Const 0, .i32Load 2 (wasmMemPhaseStateBase + 8), .i32Eqz,
    .i32And
  ]
}

/-- All `8` `PHASE` VM functions appended to `deckWasmAst` (`fn 16..23`). -/
def phaseVmFuncs : List WasmFunc := [
  phaseDivS64Func,
  phaseRemS64Func,
  phaseStepR32Func,
  phaseStepR64Func,
  phaseStepImmFunc,
  phaseStepCtrlFunc,
  phaseStepOneFunc,
  phaseRunFunc
]

end Wrela.Impl.Deck.EmitPhaseVm
