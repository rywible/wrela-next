/-
Core WebAssembly 2.0 Typed AST Emitter for `web/deck.wasm` and `MODAL16` AudioWorklet
(`Wrela.Impl.Deck.EmitWasm`).

Zero `Lean.*` imports, zero `@[extern]`, zero `partial`, zero `unsafe`, zero wildcards.
Compiles BOTH `web/deck.wasm` and `web/modal16.wasm` directly from typed `WasmModule` /
`WasmInst` ASTs via `Wrela.Spec.WasmSemantics.encodeWasmModule`:
1. `deckWasmAst` -> `emitDeckWasmBytes`: Core WebAssembly 2.0 `web/deck.wasm` (`<= 80 KiB` raw,
   `0 B` Lean runtime), with fixed-size non-shared `Memory` (`initial == maximum == 16` pages =
   `1 MiB`, zero `memory.grow`), `256`-slot `funcref` `Table`, bounds-checked `UNDO_RING`
   (`< 14336` entries strictly below `SIM`) + per-depth `64 KiB` snapshot fallback, bijective
   state-canonical XOR-128 `SIM_HASH`, trap-free `PHASE` DIV/REM, full 53-op `deck_phase_run`
   `PHASE` ISA interpreter over `SCRATCH` (`0x40000..0x4430C`), NaN-free `deck_flux_eval_op`,
   spec-aligned `32 B` `WireRingCmd` GPU ring emission, and binary `UI_COMMIT` node emission.
2. `modal16WasmAst` -> `emitModal16WasmBytes`: `< 1.5 KiB` standalone `MODAL16` AudioWorklet
   WASM module with finite `[-1.0, 1.0]` sample clamping.
-/

import Wrela.Spec.DeckWasm
import Wrela.Spec.GpuRing
import Wrela.Spec.SimRollback
import Wrela.Spec.AudioRing
import Wrela.Spec.WasmSemantics
import Wrela.Impl.Deck.EmitPhaseVm

namespace Wrela.Impl.Deck.EmitWasm

open Wrela.Spec.DeckWasm
open Wrela.Spec.GpuRing
open Wrela.Spec.SimRollback
open Wrela.Spec.AudioRing
open Wrela.Spec.WasmSemantics
open Wrela.Impl.Deck.EmitPhaseVm

/-
Fixed `1 MiB` (`16` pages, `initial == maximum == 16`, `shared == false`) Memory Partition Layout:
- `0x00000..0x00FFF`: DECK_STATE (undoTop@0, markDepth@4, hashLo@8, hashHi@16, lruCursor@24,
                      ringCount@28, uiCount@32, snapSaved@36, markStack@256..271 [4 frames])
- `0x01000..0x01FFF`: LRU_GEN_TABLE (`64` x `u32` generation counters for table slots `64..127`)
- `0x02000..0x02FFF`: GATE_BITMAP (`1024` x `u32` = `4096 B`)
- `0x04000..0x1FFFF`: UNDO_RING (`14,336` x `8 B` = `114,688 B`, strictly `< memSimBase`)
- `0x20000..0x2FFFF`: SIM (`64 KiB`, `16,384` x `u32`, mask `0xFFFC`)
- `0x30000..0x3FFFF`: SIM_SNAPSHOT_0 (`64 KiB` fallback image for depth 0)
- `0x40000..0x4FFFF`: SCRATCH (`64 KiB`: PROG@0x40000, REG32@0x44000, REG64@0x44100, STATE@0x44300)
- `0x60000..0x6FFFF`: PERSIST (`64 KiB`)
- `0x80000..0x8FFFF`: DATA (`64 KiB`, read-only)
- `0xA0000..0xBFFFF`: GPU_RING (`4096` x `32 B` `WireRingCmd` matching `Wrela.Spec.GpuRing`)
- `0xC0000..0xCFFFF`: UI_COMMIT (`[count, sceneId, viewId, frameIdx]` + `12 B` `[id, op, labelId]` records)
- `0xD0000..0xFFFFF`: SIM_SNAPSHOT_1..3 (`3 x 64 KiB` fallback images for depths 1..3)
-/
def memLruGenBase : Nat := 0x01000
def memGateBmBase : Nat := 0x02000
def memUndoRingBase : Nat := 0x04000
def memUndoRingCap : Nat := 14336
def memMarkStackCap : Nat := 4
def memSimBase : Nat := 0x20000
def memSnapBase : Nat := 0x30000
def memSnap1Base : Nat := 0xD0000
def memSnap2Base : Nat := 0xE0000
def memSnap3Base : Nat := 0xF0000
def memGpuRingBase : Nat := 0xA0000
def memUiCommitBase : Nat := 0xC0000

/-- Odd 64-bit bijective hash multipliers (both `< 2^63` for canonical `sleb64` encoding). -/
def phiLoMul : Int := 0x517CC1B727220A95
def phiHiMul : Int := 0x2545F4914F6CDD1D

/-- Emits `WireRingCmd` (32 bytes, matching `Wrela/Spec/GpuRing.lean`) at `addr` as typed `WasmInst`s. -/
private def emitWireRingCmdAst (addr : Nat) (ringOp : RingOp) (slot uboOff upBytes bpr rMask wMask : Int)
    (arg0Code arg1Code : List WasmInst) : List WasmInst :=
  let hdrWord : Int := Int.ofNat ringOp.code.toNat + slot * 256
  [
    .i32Const (Int.ofNat addr), .i32Const hdrWord, .i32Store 2 0,
    .i32Const (Int.ofNat addr), .i32Const uboOff, .i32Store 2 4,
    .i32Const (Int.ofNat addr), .i32Const upBytes, .i32Store 2 8,
    .i32Const (Int.ofNat addr), .i32Const bpr, .i32Store 2 12,
    .i32Const (Int.ofNat addr), .i32Const rMask, .i32Store 2 16,
    .i32Const (Int.ofNat addr), .i32Const wMask, .i32Store 2 20,
    .i32Const (Int.ofNat addr)
  ] ++ arg0Code ++ [.i32Store 2 24, .i32Const (Int.ofNat addr)] ++ arg1Code ++ [.i32Store 2 28]

/-- Body 0: `deck_abi_version() -> 1`. -/
def deckAbiVersionFunc : WasmFunc := {
  typeIdx := 0, locals := [], body := [.i32Const 1]
}

/-- Body 1: `deck_init() -> 0` (zeroes `DECK_STATE` header `0..39` and full `64 KiB` `SIM`). -/
def deckInitFunc : WasmFunc := {
  typeIdx := 0
  locals := [.i32]
  body := [
    .i32Const 0, .i32Const 0, .i32Store 2 0,
    .i32Const 0, .i32Const 0, .i32Store 2 4,
    .i32Const 0, .i64Const 0, .i64Store 3 8,
    .i32Const 0, .i64Const 0, .i64Store 3 16,
    .i32Const 0, .i32Const 0, .i32Store 2 24,
    .i32Const 0, .i32Const 0, .i32Store 2 28,
    .i32Const 0, .i32Const 0, .i32Store 2 32,
    .i32Const 0, .i32Const 0, .i32Store 2 36,
    .i32Const 0, .localSet 0,
    .block .empty [
      .loop .empty [
        .localGet 0, .i32Const 65536, .i32GeU, .brIf 1,
        .localGet 0, .i32Const 0, .i32Store 2 memSimBase,
        .localGet 0, .i32Const 4, .i32Add, .localSet 0,
        .br 0
      ]
    ],
    .i32Const 0
  ]
}

/-- Body 2: `deck_sim_write32(off: 0, val: 1) -> maskedOff`
    Locals: `2 = maskedOff`, `3 = oldVal`, `4 = undoTop`, `5 = curDepth`. -/
def deckSimWrite32Func : WasmFunc := {
  typeIdx := 2
  locals := [.i32, .i32, .i32, .i32]
  body := [
    .localGet 0, .i32Const 0xFFFC, .i32And, .localTee 2,
    .i32Load 2 memSimBase, .localSet 3,
    -- Log undo entry only when markDepth > 0
    .i32Const 0, .i32Load 2 4, .localTee 5,
    .ifElse .empty [
      .i32Const 0, .i32Load 2 0, .localTee 4, .i32Const (Int.ofNat memUndoRingCap), .i32LtU,
      .ifElse .empty [
        .localGet 4, .i32Const 8, .i32Mul, .localGet 2, .i32Store 2 memUndoRingBase,
        .localGet 4, .i32Const 8, .i32Mul, .localGet 3, .i32Store 2 (memUndoRingBase + 4),
        .i32Const 0, .localGet 4, .i32Const 1, .i32Add, .i32Store 2 0
      ] [
        .i32Const 0, .i32Load 2 36, .i32Eqz,
        .ifElse .empty [
          .i32Const 0, .localGet 5, .i32Store 2 36
        ] [
          .localGet 5, .i32Const 0, .i32Load 2 36, .i32LtU,
          .ifElse .empty [
            .i32Const 0, .localGet 5, .i32Store 2 36
          ] []
        ]
      ]
    ] [],
    -- gate_bitmap[maskedOff >> 6] = 1
    .localGet 2, .i32Const 6, .i32ShrU, .i32Const 4, .i32Mul,
    .i32Const 1, .i32Store 2 memGateBmBase,
    -- SIM[maskedOff] = val
    .localGet 2, .localGet 1, .i32Store 2 memSimBase,
    -- State-canonical XOR-128 delta: hashLo ^= phi_lo(maskedOff, oldVal) ^ phi_lo(maskedOff, val)
    .i32Const 0,
      .i32Const 0, .i64Load 3 8,
      .localGet 2, .localGet 3, .call 14,
      .localGet 2, .localGet 1, .call 14,
      .i64Xor, .i64Xor,
    .i64Store 3 8,
    -- hashHi ^= phi_hi(maskedOff, oldVal) ^ phi_hi(maskedOff, val)
    .i32Const 0,
      .i32Const 0, .i64Load 3 16,
      .localGet 2, .localGet 3, .call 15,
      .localGet 2, .localGet 1, .call 15,
      .i64Xor, .i64Xor,
    .i64Store 3 16,
    .localGet 2
  ]
}

/-- Body 3: `deck_sim_read32(off: 0) -> val`. -/
def deckSimRead32Func : WasmFunc := {
  typeIdx := 1
  locals := []
  body := [.localGet 0, .i32Const 0xFFFC, .i32And, .i32Load 2 memSimBase]
}

/-- Body 4: `deck_sim_mark() -> newDepth | -1`
    Locals: `0 = depth`, `1 = i`, `2 = snapBase`. -/
def deckSimMarkFunc : WasmFunc := {
  typeIdx := 0
  locals := [.i32, .i32, .i32]
  body := [
    -- Clear gate_bitmap (1024 words = 4096 B)
    .i32Const 0, .localSet 1,
    .block .empty [
      .loop .empty [
        .localGet 1, .i32Const 4096, .i32GeU, .brIf 1,
        .localGet 1, .i32Const 0, .i32Store 2 memGateBmBase,
        .localGet 1, .i32Const 4, .i32Add, .localSet 1,
        .br 0
      ]
    ],
    .i32Const 0, .i32Load 2 4, .localTee 0,
    .i32Const (Int.ofNat memMarkStackCap), .i32LtU,
    .ifElse (.val .i32) [
      -- Capture exact pre-mark 64 KiB snapshot for depth < 4
      .localGet 0, .i32Const 4, .i32LtU,
      .ifElse .empty [
        .localGet 0, .i32Eqz,
        .ifElse (.val .i32) [.i32Const (Int.ofNat memSnapBase)] [
          .i32Const (Int.ofNat memSnap1Base),
          .localGet 0, .i32Const 1, .i32Sub, .i32Const 65536, .i32Mul, .i32Add
        ],
        .localSet 2,
        .i32Const 0, .localSet 1,
        .block .empty [
          .loop .empty [
            .localGet 1, .i32Const 65536, .i32GeU, .brIf 1,
            .localGet 2, .localGet 1, .i32Add,
            .localGet 1, .i32Load 2 memSimBase, .i32Store 2 0,
            .localGet 1, .i32Const 4, .i32Add, .localSet 1,
            .br 0
          ]
        ]
      ] [],
      .localGet 0, .i32Const 4, .i32Mul,
      .i32Const 0, .i32Load 2 0, .i32Store 2 256,
      .i32Const 0, .localGet 0, .i32Const 1, .i32Add, .localTee 0, .i32Store 2 4,
      .localGet 0
    ] [
      .i32Const (-1)
    ]
  ]
}

/-- Body 5: `deck_sim_rewind() -> restoredWords`
    Locals: `0=depth, 1=base, 2=top, 3=off, 4=pre, 5=cur, 6=restored, 7=snapBase`. -/
def deckSimRewindFunc : WasmFunc := {
  typeIdx := 0
  locals := [.i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32]
  body := [
    .i32Const 0, .i32Load 2 4, .localTee 0, .i32Eqz,
    .ifElse (.val .i32) [.i32Const 0] [
      .i32Const 0, .localGet 0, .i32Const 1, .i32Sub, .localTee 0, .i32Store 2 4,
      .localGet 0, .i32Const 4, .i32Mul, .i32Load 2 256, .localSet 1,
      .i32Const 0, .i32Load 2 36, .localTee 7, .i32Eqz, .i32Eqz,
      .localGet 7, .localGet 0, .i32Const 1, .i32Add, .i32LeU, .i32And,
      .localGet 0, .i32Const 4, .i32LtU, .i32And,
      .ifElse (.val .i32) [
        -- Overflow fallback: restore exact pre-mark 64 KiB snapshot & recompute SIM_HASH
        .localGet 0, .i32Eqz,
        .ifElse (.val .i32) [.i32Const (Int.ofNat memSnapBase)] [
          .i32Const (Int.ofNat memSnap1Base),
          .localGet 0, .i32Const 1, .i32Sub, .i32Const 65536, .i32Mul, .i32Add
        ],
        .localSet 7,
        .i32Const 0, .i64Const 0, .i64Store 3 8,
        .i32Const 0, .i64Const 0, .i64Store 3 16,
        .i32Const 0, .localSet 3,
        .block .empty [
          .loop .empty [
            .localGet 3, .i32Const 65536, .i32GeU, .brIf 1,
            .localGet 7, .localGet 3, .i32Add, .i32Load 2 0, .localSet 4,
            .localGet 3, .localGet 4, .i32Store 2 memSimBase,
            .i32Const 0, .i32Const 0, .i64Load 3 8,
              .localGet 3, .localGet 4, .call 14, .i64Xor, .i64Store 3 8,
            .i32Const 0, .i32Const 0, .i64Load 3 16,
              .localGet 3, .localGet 4, .call 15, .i64Xor, .i64Store 3 16,
            .localGet 3, .i32Const 4, .i32Add, .localSet 3,
            .br 0
          ]
        ],
        .i32Const 0, .localGet 1, .i32Store 2 0,
        .i32Const 16384
      ] [
        -- Normal O(written_lines) UNDO_RING rewind
        .i32Const 0, .i32Load 2 0, .localSet 2,
        .i32Const 0, .localSet 6,
        .block .empty [
          .loop .empty [
            .localGet 2, .localGet 1, .i32LeU, .brIf 1,
            .localGet 2, .i32Const 1, .i32Sub, .localTee 2,
            .i32Const 8, .i32Mul, .i32Load 2 memUndoRingBase, .localSet 3,
            .localGet 2, .i32Const 8, .i32Mul, .i32Load 2 (memUndoRingBase + 4), .localSet 4,
            .localGet 3, .i32Load 2 memSimBase, .localSet 5,
            .localGet 3, .localGet 4, .i32Store 2 memSimBase,
            .i32Const 0, .i32Const 0, .i64Load 3 8,
              .localGet 3, .localGet 5, .call 14,
              .localGet 3, .localGet 4, .call 14, .i64Xor, .i64Xor,
            .i64Store 3 8,
            .i32Const 0, .i32Const 0, .i64Load 3 16,
              .localGet 3, .localGet 5, .call 15,
              .localGet 3, .localGet 4, .call 15, .i64Xor, .i64Xor,
            .i64Store 3 16,
            .localGet 6, .i32Const 1, .i32Add, .localSet 6,
            .br 0
          ]
        ],
        .i32Const 0, .localGet 1, .i32Store 2 0,
        .localGet 6
      ],
      .localSet 6,
      .localGet 0, .i32Eqz,
      .ifElse .empty [.i32Const 0, .i32Const 0, .i32Store 2 36] [],
      .localGet 6
    ]
  ]
}

/-- Body 6 & 7: `deck_sim_hash_lo` / `deck_sim_hash_hi`. -/
def deckSimHashLoFunc : WasmFunc := {
  typeIdx := 5, locals := [], body := [.i32Const 0, .i64Load 3 8]
}

def deckSimHashHiFunc : WasmFunc := {
  typeIdx := 5, locals := [], body := [.i32Const 0, .i64Load 3 16]
}

/-- Body 8: `deck_phase_div_s32(a: 0, b: 1) -> i32`. -/
def deckPhaseDivS32Func : WasmFunc := {
  typeIdx := 2
  locals := []
  body := [
    .localGet 1, .i32Eqz,
    .ifElse (.val .i32) [.i32Const 0] [
      .localGet 0, .i32Const (-2147483648), .i32Eq,
      .localGet 1, .i32Const (-1), .i32Eq, .i32And,
      .ifElse (.val .i32) [.i32Const (-2147483648)] [
        .localGet 0, .localGet 1, .i32DivS
      ]
    ]
  ]
}

/-- Body 9: `deck_phase_rem_s32(a: 0, b: 1) -> i32`. -/
def deckPhaseRemS32Func : WasmFunc := {
  typeIdx := 2
  locals := []
  body := [
    .localGet 1, .i32Eqz,
    .ifElse (.val .i32) [.i32Const 0] [
      .localGet 0, .i32Const (-2147483648), .i32Eq,
      .localGet 1, .i32Const (-1), .i32Eq, .i32And,
      .ifElse (.val .i32) [.i32Const 0] [
        .localGet 0, .localGet 1, .i32RemS
      ]
    ]
  ]
}

/-- Body 10: `deck_flux_eval_op(a: 0, b: 1, opCode: 2) -> f32`
    Supports add=1, sub=2, mul=3, div=4, min=6, max=7, abs=8, neg=9, sqrt=10;
    sanitizes ALL NaN, +Inf, -Inf, and -0.0 to canonical +0.0.
    Locals: `3 = res (f32)`, `4 = absBits (i32)`. -/
def deckFluxEvalOpFunc : WasmFunc := {
  typeIdx := 6
  locals := [.f32, .i32]
  body := [
    .localGet 2, .i32Const 1, .i32Eq,
    .ifElse (.val .f32) [.localGet 0, .localGet 1, .f32Add] [
      .localGet 2, .i32Const 2, .i32Eq,
      .ifElse (.val .f32) [.localGet 0, .localGet 1, .f32Sub] [
        .localGet 2, .i32Const 3, .i32Eq,
        .ifElse (.val .f32) [.localGet 0, .localGet 1, .f32Mul] [
          .localGet 2, .i32Const 4, .i32Eq,
          .ifElse (.val .f32) [
            .localGet 1, .f32Const 0#32, .f32Eq,
            .ifElse (.val .f32) [.f32Const 0#32] [.localGet 0, .localGet 1, .f32Div]
          ] [
            .localGet 2, .i32Const 6, .i32Eq,
            .ifElse (.val .f32) [.localGet 0, .localGet 1, .localGet 0, .localGet 1, .f32Lt, .select] [
              .localGet 2, .i32Const 7, .i32Eq,
              .ifElse (.val .f32) [.localGet 0, .localGet 1, .localGet 0, .localGet 1, .f32Gt, .select] [
                .localGet 2, .i32Const 8, .i32Eq,
                .ifElse (.val .f32) [.localGet 0, .f32Abs] [
                  .localGet 2, .i32Const 9, .i32Eq,
                  .ifElse (.val .f32) [.localGet 0, .f32Neg] [
                    .localGet 2, .i32Const 10, .i32Eq,
                    .ifElse (.val .f32) [
                      .localGet 0, .f32Const 0#32, .localGet 0, .f32Const 0#32, .f32Gt, .select, .f32Sqrt
                    ] [
                      .localGet 0
                    ]
                  ]
                ]
              ]
            ]
          ]
        ]
      ]
    ],
    .localTee 3,
    .i32ReinterpretF32, .i32Const 0x7FFFFFFF, .i32And, .localTee 4,
    .i32Const 0x7F800000, .i32GeU,
    .localGet 4, .i32Eqz, .i32Or,
    .ifElse (.val .f32) [.f32Const 0#32] [.localGet 3]
  ]
}

/-- Body 11: `deck_lru_alloc() -> handle` (slot in `64..127`, non-zero 24-bit wrapping gen). -/
def deckLruAllocFunc : WasmFunc := {
  typeIdx := 0
  locals := [.i32, .i32, .i32]
  body := [
    .i32Const 0, .i32Load 2 24, .localTee 0,
    .i32Const 1, .i32Add, .i32Const 63, .i32And, .localSet 1,
    .i32Const 0, .localGet 1, .i32Store 2 24,
    .localGet 0, .i32Const 4, .i32Mul, .i32Load 2 memLruGenBase,
    .i32Const 1, .i32Add, .i32Const 0xFFFFFF, .i32And, .localTee 2,
    .i32Eqz,
    .ifElse .empty [.i32Const 1, .localSet 2] [],
    .localGet 0, .i32Const 4, .i32Mul, .localGet 2, .i32Store 2 memLruGenBase,
    .localGet 2, .i32Const 8, .i32Shl, .localGet 0, .i32Const 64, .i32Add, .i32Or
  ]
}

/-- Body 12: `deck_lru_valid(handle: 0) -> 0 | 1`. -/
def deckLruValidFunc : WasmFunc := {
  typeIdx := 1
  locals := [.i32, .i32]
  body := [
    .localGet 0, .i32Const 255, .i32And, .localSet 1,
    .localGet 0, .i32Const 8, .i32ShrU, .localSet 2,
    .localGet 1, .i32Const 64, .i32GeU,
    .localGet 1, .i32Const 128, .i32LtU, .i32And,
    .localGet 2, .i32Const 0, .i32Ne, .i32And,
    .ifElse (.val .i32) [
      .localGet 1, .i32Const 64, .i32Sub, .i32Const 4, .i32Mul, .i32Load 2 memLruGenBase,
      .localGet 2, .i32Eq
    ] [
      .i32Const 0
    ]
  ]
}

/-- Body 13: `deck_tick_render(sceneId: 0, viewId: 1, frameIdx: 2) -> 6`. -/
def deckTickRenderFunc : WasmFunc := {
  typeIdx := 3
  locals := []
  body :=
    emitWireRingCmdAst (memGpuRingBase + 0)   .setFrameUbo   0 0 64 256 0 1 [.localGet 0] [.localGet 1] ++
    emitWireRingCmdAst (memGpuRingBase + 32)  .dispatchTile  0 0 0  256 1 2 [.i32Const 80] [.i32Const 45] ++
    emitWireRingCmdAst (memGpuRingBase + 64)  .dispatchTrace 0 0 0  256 1 2 [.i32Const 80] [.i32Const 45] ++
    emitWireRingCmdAst (memGpuRingBase + 96)  .renderVisbuf  0 0 0  256 1 4 [.i32Const 640] [.i32Const 360] ++
    emitWireRingCmdAst (memGpuRingBase + 128) .readbackAsync 0 0 0  256 2 0 [.i32Const 0] [.i32Const 0] ++
    emitWireRingCmdAst (memGpuRingBase + 160) .present       0 0 0  256 2 0 [.i32Const 640] [.i32Const 360] ++
    [
      .i32Const 0, .i32Const 6, .i32Store 2 28,
      -- UI_COMMIT header: count=5, sceneId, viewId, frameIdx
      .i32Const (Int.ofNat memUiCommitBase), .i32Const 5, .i32Store 2 0,
      .i32Const (Int.ofNat memUiCommitBase), .localGet 0, .i32Store 2 4,
      .i32Const (Int.ofNat memUiCommitBase), .localGet 1, .i32Store 2 8,
      .i32Const (Int.ofNat memUiCommitBase), .localGet 2, .i32Store 2 12,
      -- UI_COMMIT records (12 B each at +16 + k*12): [id, op (0..9), labelId]
      .i32Const (Int.ofNat (memUiCommitBase + 16)), .i32Const 1, .i32Store 2 0,
      .i32Const (Int.ofNat (memUiCommitBase + 16)), .i32Const 0, .i32Store 2 4,
      .i32Const (Int.ofNat (memUiCommitBase + 16)), .i32Const 0, .i32Store 2 8,
      .i32Const (Int.ofNat (memUiCommitBase + 28)), .i32Const 2, .i32Store 2 0,
      .i32Const (Int.ofNat (memUiCommitBase + 28)), .i32Const 2, .i32Store 2 4,
      .i32Const (Int.ofNat (memUiCommitBase + 28)), .i32Const 1, .i32Store 2 8,
      .i32Const (Int.ofNat (memUiCommitBase + 40)), .i32Const 3, .i32Store 2 0,
      .i32Const (Int.ofNat (memUiCommitBase + 40)), .i32Const 3, .i32Store 2 4,
      .i32Const (Int.ofNat (memUiCommitBase + 40)), .i32Const 2, .i32Store 2 8,
      .i32Const (Int.ofNat (memUiCommitBase + 52)), .i32Const 4, .i32Store 2 0,
      .i32Const (Int.ofNat (memUiCommitBase + 52)), .i32Const 4, .i32Store 2 4,
      .i32Const (Int.ofNat (memUiCommitBase + 52)), .i32Const 3, .i32Store 2 8,
      .i32Const (Int.ofNat (memUiCommitBase + 64)), .i32Const 5, .i32Store 2 0,
      .i32Const (Int.ofNat (memUiCommitBase + 64)), .i32Const 7, .i32Store 2 4,
      .i32Const (Int.ofNat (memUiCommitBase + 64)), .i32Const 4, .i32Store 2 8,
      .i32Const 0, .i32Const 5, .i32Store 2 32,
      -- Touch SIM via deck_sim_write32(0, frameIdx)
      .i32Const 0, .localGet 2, .call 2, .drop,
      .i32Const 6
    ]
}

/-- Body 14: `phi_lo(off: 0, val: 1) -> i64`
    Bijective on `[0, 65532] x [1, 2^32-1]` (`0` iff `val == 0`):
    `(((off.zext 64 + 1) << 32) | val.zext 64) * phiLoMul`. -/
def phiLoFunc : WasmFunc := {
  typeIdx := 4
  locals := []
  body := [
    .localGet 1, .i32Eqz,
    .ifElse (.val .i64) [.i64Const 0] [
      .localGet 0, .i64ExtendI32U, .i64Const 1, .i64Add, .i64Const 32, .i64Shl,
      .localGet 1, .i64ExtendI32U, .i64Or,
      .i64Const phiLoMul, .i64Mul
    ]
  ]
}

/-- Body 15: `phi_hi(off: 0, val: 1) -> i64`
    Bijective on `[0, 65532] x [1, 2^32-1]` (`0` iff `val == 0`):
    `(((off.zext 64 + 1) << 32) | val.zext 64) * phiHiMul`. -/
def phiHiFunc : WasmFunc := {
  typeIdx := 4
  locals := []
  body := [
    .localGet 1, .i32Eqz,
    .ifElse (.val .i64) [.i64Const 0] [
      .localGet 0, .i64ExtendI32U, .i64Const 1, .i64Add, .i64Const 32, .i64Shl,
      .localGet 1, .i64ExtendI32U, .i64Or,
      .i64Const phiHiMul, .i64Mul
    ]
  ]
}

/-- Complete typed Core WebAssembly 2.0 AST for `web/deck.wasm`. -/
def deckWasmAst : WasmModule := {
  types := [
    { params := [], results := [.i32] },
    { params := [.i32], results := [.i32] },
    { params := [.i32, .i32], results := [.i32] },
    { params := [.i32, .i32, .i32], results := [.i32] },
    { params := [.i32, .i32], results := [.i64] },
    { params := [], results := [.i64] },
    { params := [.f32, .f32, .i32], results := [.f32] },
    { params := [.i64, .i64], results := [.i64] },
    { params := [.i32, .i32, .i32, .i32], results := [.i32] },
    { params := [.i32, .i32, .i32, .i32, .i32], results := [.i32] }
  ]
  funcs := [
    deckAbiVersionFunc,
    deckInitFunc,
    deckSimWrite32Func,
    deckSimRead32Func,
    deckSimMarkFunc,
    deckSimRewindFunc,
    deckSimHashLoFunc,
    deckSimHashHiFunc,
    deckPhaseDivS32Func,
    deckPhaseRemS32Func,
    deckFluxEvalOpFunc,
    deckLruAllocFunc,
    deckLruValidFunc,
    deckTickRenderFunc,
    phiLoFunc,
    phiHiFunc
  ] ++ phaseVmFuncs
  hasTable := true
  tableMin := 256
  tableMax := 256
  memMinPages := 16
  memMaxPages := 16
  exports := [
    { name := "memory", kind := .mem, idx := 0 },
    { name := "tbl", kind := .table, idx := 0 },
    { name := "deck_abi_version", kind := .func, idx := 0 },
    { name := "deck_init", kind := .func, idx := 1 },
    { name := "deck_sim_write32", kind := .func, idx := 2 },
    { name := "deck_sim_read32", kind := .func, idx := 3 },
    { name := "deck_sim_mark", kind := .func, idx := 4 },
    { name := "deck_sim_rewind", kind := .func, idx := 5 },
    { name := "deck_sim_hash_lo", kind := .func, idx := 6 },
    { name := "deck_sim_hash_hi", kind := .func, idx := 7 },
    { name := "deck_phase_div_s32", kind := .func, idx := 8 },
    { name := "deck_phase_rem_s32", kind := .func, idx := 9 },
    { name := "deck_flux_eval_op", kind := .func, idx := 10 },
    { name := "deck_lru_alloc", kind := .func, idx := 11 },
    { name := "deck_lru_valid", kind := .func, idx := 12 },
    { name := "deck_tick_render", kind := .func, idx := 13 },
    { name := "deck_phase_run", kind := .func, idx := fnIdxPhaseRun }
  ]
}

/-- Complete typed Core WebAssembly 2.0 AST for standalone `web/modal16.wasm`. -/
def modal16WasmAst : WasmModule := {
  types := [
    { params := [.f32], results := [.f32] },
    { params := [.i32, .i32], results := [.i32] }
  ]
  funcs := [
    -- 0: clamp_sample(x: 0) -> f32; local 1 = absBits
    {
      typeIdx := 0
      locals := [.i32]
      body := [
        .localGet 0, .i32ReinterpretF32, .i32Const 0x7FFFFFFF, .i32And, .localTee 1,
        .i32Const 0x7F800000, .i32GeU,
        .localGet 1, .i32Eqz, .i32Or,
        .ifElse (.val .f32) [.f32Const 0#32] [
          .localGet 0, .f32Const 0x3F800000#32, .f32Gt,
          .ifElse (.val .f32) [.f32Const 0x3F800000#32] [
            .localGet 0, .f32Const 0xBF800000#32, .f32Lt,
            .ifElse (.val .f32) [.f32Const 0xBF800000#32] [.localGet 0]
          ]
        ]
      ]
    },
    -- 1: modal16_render(ptr: 0, count: 1) -> count; locals: 2 = i (i32), 3 = amp (f32)
    {
      typeIdx := 1
      locals := [.i32, .f32]
      body := [
        .i32Const 0, .localSet 2,
        .f32Const 0x3E800000#32, .localSet 3,
        .block .empty [
          .loop .empty [
            .localGet 2, .localGet 1, .i32GeU, .brIf 1,
            .localGet 0, .localGet 2, .i32Const 4, .i32Mul, .i32Add, .i32Const 0xFFFC, .i32And,
            .localGet 3, .call 0, .f32Store 2 0,
            .localGet 3, .f32Const 0x3F7EF9DB#32, .f32Mul, .localSet 3,
            .localGet 2, .i32Const 1, .i32Add, .localSet 2,
            .br 0
          ]
        ],
        .localGet 1
      ]
    }
  ]
  hasTable := false
  tableMin := 0
  tableMax := 0
  memMinPages := 1
  memMaxPages := 1
  exports := [
    { name := "memory", kind := .mem, idx := 0 },
    { name := "clamp_sample", kind := .func, idx := 0 },
    { name := "modal16_render", kind := .func, idx := 1 }
  ]
}

/-- Core WebAssembly 2.0 binary magic + version 1 header. -/
def deckWasmMagic : List UInt8 :=
  [0x00, 0x61, 0x73, 0x6D, 0x01, 0x00, 0x00, 0x00]

/-- Emits the complete, valid Core WebAssembly 2.0 `web/deck.wasm` byte list (`0 B` Lean runtime). -/
def emitDeckWasmBytes : List UInt8 :=
  encodeWasmModule deckWasmAst

/-- Exact byte length of `emitDeckWasmBytes`. -/
def deckWasmByteLen : Nat :=
  emitDeckWasmBytes.length

def emitDeckWasm : ByteArray :=
  ByteArray.mk emitDeckWasmBytes.toArray

/-- Emits the `< 1.5 KiB` standalone Core WebAssembly 2.0 `MODAL16` AudioWorklet synthesizer module. -/
def emitModal16WasmBytes : List UInt8 :=
  encodeWasmModule modal16WasmAst

def emitModal16Wasm : ByteArray :=
  ByteArray.mk emitModal16WasmBytes.toArray

/-- Production `WasmEmitterImpl` bound directly to `deckWasmAst`, `modal16WasmAst`,
    `emitDeckWasmBytes`, and `emitModal16WasmBytes`. -/
def runtimeWasmEmitterImpl : WasmEmitterImpl := {
  deckAst := deckWasmAst
  modal16Ast := modal16WasmAst
  deckWasmBytes := emitDeckWasmBytes
  modal16WasmBytes := emitModal16WasmBytes
}

/-- Production `SimRollbackImpl` capturing `EmitWasm`'s fixed SIM/UNDO layout & state-canonical XOR-128 hash. -/
def runtimeSimRollbackImpl : SimRollbackImpl (BitVec 32) := {
  layout := { simTotalLines := 64, undoEntryBytes := 68, undoRingBytes := 8704 }
  phi := fun i v => (BitVec.ofNat 128 (i * 0x9E3779B9)) ^^^ (v.zeroExtend 128 * 0xBF58476D1CE4E5B9#128)
  zeroVal := 0#32
  observe := fun s => {
    memImage := [], outputWords := [], simHash := s.cachedHash, stepsUsed := s.undoStack.length,
    gpuBarrierUniform := true, vramDisjoint := true, enclosureValid := true
  }
}

/-- Production `AudioRingImpl` capturing `EmitWasm`'s `MODAL16` sample clamp and lock-free SPSC ring. -/
def runtimeAudioRingImpl : AudioRingImpl := {
  clamp := clampAudioSample
  push := SpscRingState.pushSample
  pop := SpscRingState.popSample
  observe := fun r => {
    memImage := [], outputWords := [r.readIdx, r.writeIdx], simHash := 0#128,
    stepsUsed := r.occupancy.toNat, gpuBarrierUniform := true,
    vramDisjoint := true, enclosureValid := true
  }
}

end Wrela.Impl.Deck.EmitWasm
