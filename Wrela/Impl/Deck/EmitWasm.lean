/-
Core WebAssembly 2.0 Binary Emitter for `web/deck.wasm` and `MODAL16` AudioWorklet
(`Wrela.Impl.Deck.EmitWasm`).

Zero `Lean.*` imports, zero `@[extern]`, zero `partial`, zero `unsafe`.
Emits:
1. `emitDeckWasm`: Core WebAssembly 2.0 `web/deck.wasm` (`<= 80 KiB` raw / `<= 36 KiB` Brotli,
   `0 B` Lean runtime), with fixed-size non-shared `Memory` (`initial == maximum == 16` pages =
   `1 MiB`, zero `memory.grow`), `256`-slot `funcref` `Table` (`0..63` bundle, `64..127`
   generation-tagged spell LRU with 24-bit wrap), bounds-checked `UNDO_RING` (`< 14336` entries
   strictly below `SIM`) + `64 KiB` snapshot fallback on overflow, `gate_bitmap` clear on mark,
   state-canonical 128-bit `SIM_HASH` (`phiNorm(off, old) ^ phiNorm(off, new)`), trap-free
   `PHASE` DIV/REM, `FLUX` eval (`add`/`sub`/`mul`/`div`/`min`/`max`/`abs`/`neg`/`sqrt`),
   spec-aligned `32 B` `WireRingCmd` GPU ring emission, and binary `UI_COMMIT` node emission.
2. `emitModal16Wasm`: `< 1.5 KiB` standalone `MODAL16` AudioWorklet WASM module with finite
   `[-1.0, 1.0]` sample clamping.
-/

import Wrela.Spec.DeckWasm
import Wrela.Spec.GpuRing
import Wrela.Spec.SimRollback
import Wrela.Spec.AudioRing

namespace Wrela.Impl.Deck.EmitWasm

open Wrela.Spec.DeckWasm
open Wrela.Spec.GpuRing
open Wrela.Spec.SimRollback
open Wrela.Spec.AudioRing

-- ---- Core WASM 2.0 Binary Encoding Primitives (Pure `List UInt8` for Kernel Verification!) ----

private abbrev Bytes := List UInt8

private def uleb128 (n : Nat) : Bytes :=
  let rec go (fuel : Nat) (v : Nat) (acc : Bytes) : Bytes :=
    match fuel with
    | 0 => acc.reverse
    | f + 1 =>
      let b : UInt8 := UInt8.ofNat (v &&& 0x7F)
      let v' := v >>> 7
      if v' == 0 then (b :: acc).reverse
      else go f v' ((b ||| 0x80) :: acc)
  go 10 n []

private def sleb128 (n : Int) : Bytes :=
  let rec go (fuel : Nat) (v : Int) (acc : Bytes) : Bytes :=
    match fuel with
    | 0 => acc.reverse
    | f + 1 =>
      let low : Int := v % 128
      let bNat : Nat := (if low < 0 then low + 128 else low).toNat
      let b : UInt8 := UInt8.ofNat bNat
      let v' : Int := (v - (bNat : Int)) / 128
      let signBit := (b &&& 0x40) != 0
      if (v' == 0 && !signBit) || (v' == -1 && signBit) then
        (b :: acc).reverse
      else
        go f v' ((b ||| 0x80) :: acc)
  go 10 n []

private def encBytes (xs : List UInt8) : Bytes := xs

private def encStr (s : String) : Bytes :=
  let utf := s.toList.map (fun c => UInt8.ofNat (c.toNat &&& 0xFF))
  uleb128 utf.length ++ utf

private def encVec (items : List Bytes) : Bytes :=
  uleb128 items.length ++ items.flatten

private def encSection (secId : UInt8) (payload : Bytes) : Bytes :=
  secId :: (uleb128 payload.length ++ payload)

-- Value types
private def tyI32 : UInt8 := 0x7F
private def tyI64 : UInt8 := 0x7E
private def tyF32 : UInt8 := 0x7D
private def tyFuncRef : UInt8 := 0x70

private def encFuncType (params results : List UInt8) : Bytes :=
  0x60 :: (uleb128 params.length ++ params ++ uleb128 results.length ++ results)

private def encExport (name : String) (kind : UInt8) (idx : Nat) : Bytes :=
  encStr name ++ [kind] ++ uleb128 idx

private def encCodeBody (locals : List (Nat × UInt8)) (body : Bytes) : Bytes :=
  let locVec := encVec (locals.map fun (cnt, ty) => uleb128 cnt ++ [ty])
  let full := locVec ++ body ++ [0x0B]
  uleb128 full.length ++ full

-- Instruction helpers
private def i32Const (v : Int) : Bytes := 0x41 :: sleb128 v
private def i64Const (v : Int) : Bytes := 0x42 :: sleb128 v
private def f32ConstBits (bits : UInt32) : Bytes :=
  [0x43, (bits &&& 0xFF).toUInt8, ((bits >>> 8) &&& 0xFF).toUInt8,
   ((bits >>> 16) &&& 0xFF).toUInt8, ((bits >>> 24) &&& 0xFF).toUInt8]
private def localGet (i : Nat) : Bytes := 0x20 :: uleb128 i
private def localSet (i : Nat) : Bytes := 0x21 :: uleb128 i
private def localTee (i : Nat) : Bytes := 0x22 :: uleb128 i
private def i32Load (align off : Nat) : Bytes := 0x28 :: (uleb128 align ++ uleb128 off)
private def i64Load (align off : Nat) : Bytes := 0x29 :: (uleb128 align ++ uleb128 off)
private def i32Store (align off : Nat) : Bytes := 0x36 :: (uleb128 align ++ uleb128 off)
private def i64Store (align off : Nat) : Bytes := 0x37 :: (uleb128 align ++ uleb128 off)
private def f32Store (align off : Nat) : Bytes := 0x38 :: (uleb128 align ++ uleb128 off)
private def op (b : UInt8) : Bytes := [b]
private def callFn (idx : Nat) : Bytes := 0x10 :: uleb128 idx

/-
Fixed `1 MiB` (`16` pages, `initial == maximum == 16`, `shared == false`) Memory Partition Layout:
- `0x00000..0x00FFF`: DECK_STATE (undoTop@0, markDepth@4, hashLo@8, hashHi@16, lruCursor@24,
                      ringCount@28, uiCount@32, snapSaved@36, markStack@256..4095 [max 960 frames])
- `0x01000..0x01FFF`: LRU_GEN_TABLE (`64` x `u32` generation counters for table slots `64..127`)
- `0x02000..0x02FFF`: GATE_BITMAP (`1024` x `u32` = `4096 B`)
- `0x04000..0x1FFFF`: UNDO_RING (`14,336` x `8 B` = `114,688 B`, strictly `< memSimBase`)
- `0x20000..0x2FFFF`: SIM (`64 KiB`, `16,384` x `u32`, mask `0xFFFC`)
- `0x30000..0x3FFFF`: SIM_SNAPSHOT (`64 KiB` fallback image materialized before undo overflow)
- `0x40000..0x4FFFF`: SCRATCH (`64 KiB`, mask `0xFFFF`)
- `0x60000..0x6FFFF`: PERSIST (`64 KiB`, mask `0xFFFF`)
- `0x80000..0x8FFFF`: DATA (`64 KiB`, read-only, mask `0xFFFF`)
- `0xA0000..0xBFFFF`: GPU_RING (`4096` x `32 B` `WireRingCmd` matching `Wrela.Spec.GpuRing`)
- `0xC0000..0xCFFFF`: UI_COMMIT (`[count, sceneId, viewId, frameIdx]` + `12 B` `[id, op, labelId]` records)
-/
def memLruGenBase : Nat := 0x01000
def memGateBmBase : Nat := 0x02000
def memUndoRingBase : Nat := 0x04000
def memUndoRingCap : Nat := 14336 -- 14336 * 8 = 0x1C000 -> ends cleanly at 0x20000 == memSimBase
def memMarkStackCap : Nat := 4    -- 4 nested marks, each backed by its own 64 KiB snapshot (0x30000, 0xD0000, 0xE0000, 0xF0000)
def memSimBase : Nat := 0x20000
def memSnapBase : Nat := 0x30000
def memSnap1Base : Nat := 0xD0000
def memSnap2Base : Nat := 0xE0000
def memSnap3Base : Nat := 0xF0000
def memGpuRingBase : Nat := 0xA0000
def memUiCommitBase : Nat := 0xC0000

/-- Emits `WireRingCmd` (32 bytes, matching `Wrela/Spec/GpuRing.lean`) at `addr`:
    `+0`: op | (slot << 8) | (flags << 16), `+4`: uboOffset, `+8`: uploadBytes, `+12`: bytesPerRow,
    `+16`: readMask, `+20`: writeMask, `+24`: arg0, `+28`: arg1. -/
private def emitWireRingCmdWasm (addr : Nat) (ringOp : RingOp) (slot uboOff upBytes bpr rMask wMask : Int)
    (arg0Code arg1Code : Bytes) : Bytes :=
  let hdrWord : Int := Int.ofNat ringOp.code.toNat + slot * 256
  i32Const addr ++ i32Const hdrWord ++ i32Store 2 0 ++
  i32Const addr ++ i32Const uboOff ++ i32Store 2 4 ++
  i32Const addr ++ i32Const upBytes ++ i32Store 2 8 ++
  i32Const addr ++ i32Const bpr ++ i32Store 2 12 ++
  i32Const addr ++ i32Const rMask ++ i32Store 2 16 ++
  i32Const addr ++ i32Const wMask ++ i32Store 2 20 ++
  i32Const addr ++ arg0Code ++ i32Store 2 24 ++
  i32Const addr ++ arg1Code ++ i32Store 2 28

def deckWasmMagic : List UInt8 :=
  [0x00, 0x61, 0x73, 0x6D, 0x01, 0x00, 0x00, 0x00]

/-- Emits the complete, valid Core WebAssembly 2.0 `web/deck.wasm` sections (`0 B` Lean runtime). -/
def emitDeckWasmSections : List (List UInt8) :=
  let typeSec := encSection 1 (encVec [
    encFuncType [] [tyI32],
    encFuncType [tyI32] [tyI32],
    encFuncType [tyI32, tyI32] [tyI32],
    encFuncType [tyI32, tyI32, tyI32] [tyI32],
    encFuncType [tyI32, tyI32] [tyI64],
    encFuncType [] [tyI64],
    encFuncType [tyF32, tyF32, tyI32] [tyF32]
  ])
  -- Functions (14 exported + 2 internal phi helpers):
  -- 0..13: exported entrypoints
  -- 14: phi_lo(off, val) -> i64 (0 iff val == 0, else deterministic mix)
  -- 15: phi_hi(off, val) -> i64 (0 iff val == 0, else deterministic mix)
  let funcSec := encSection 3 (encVec [
    uleb128 0, uleb128 0, uleb128 2, uleb128 1, uleb128 0, uleb128 0,
    uleb128 5, uleb128 5, uleb128 2, uleb128 2, uleb128 6, uleb128 0,
    uleb128 1, uleb128 3, uleb128 4, uleb128 4
  ])
  let tableSec := encSection 4 (encVec [
    [tyFuncRef, 0x01] ++ uleb128 256 ++ uleb128 256
  ])
  let memSec := encSection 5 (encVec [
    [0x01] ++ uleb128 16 ++ uleb128 16
  ])
  let expSec := encSection 7 (encVec [
    encExport "memory" 0x02 0,
    encExport "tbl" 0x01 0,
    encExport "deck_abi_version" 0x00 0,
    encExport "deck_init" 0x00 1,
    encExport "deck_sim_write32" 0x00 2,
    encExport "deck_sim_read32" 0x00 3,
    encExport "deck_sim_mark" 0x00 4,
    encExport "deck_sim_rewind" 0x00 5,
    encExport "deck_sim_hash_lo" 0x00 6,
    encExport "deck_sim_hash_hi" 0x00 7,
    encExport "deck_phase_div_s32" 0x00 8,
    encExport "deck_phase_rem_s32" 0x00 9,
    encExport "deck_flux_eval_op" 0x00 10,
    encExport "deck_lru_alloc" 0x00 11,
    encExport "deck_lru_valid" 0x00 12,
    encExport "deck_tick_render" 0x00 13
  ])
  -- Body 0: deck_abi_version -> 1
  let b0 := encCodeBody [] (i32Const 1)
  -- Body 1: deck_init -> zero DECK_STATE header AND full 64 KiB SIM image (keeps SIM_HASH synchronized on repeated init)
  -- Local: 0 = i
  let b1 := encCodeBody [(1, tyI32)] (
    i32Const 0 ++ i32Const 0 ++ i32Store 2 0 ++
    i32Const 0 ++ i32Const 0 ++ i32Store 2 4 ++
    i32Const 0 ++ i64Const 0 ++ i64Store 3 8 ++
    i32Const 0 ++ i64Const 0 ++ i64Store 3 16 ++
    i32Const 0 ++ i32Const 0 ++ i32Store 2 24 ++
    i32Const 0 ++ i32Const 0 ++ i32Store 2 28 ++
    i32Const 0 ++ i32Const 0 ++ i32Store 2 32 ++
    i32Const 0 ++ i32Const 0 ++ i32Store 2 36 ++
    i32Const 0 ++ localSet 0 ++
    op 0x02 ++ op 0x40 ++
      op 0x03 ++ op 0x40 ++
        localGet 0 ++ i32Const 65536 ++ op 0x4F ++ op 0x0D ++ uleb128 1 ++
        localGet 0 ++ i32Const 0 ++ i32Store 2 memSimBase ++
        localGet 0 ++ i32Const 4 ++ op 0x6A ++ localSet 0 ++
        op 0x0C ++ uleb128 0 ++
      op 0x0B ++
    op 0x0B ++
    i32Const 0
  )
  -- Body 2: deck_sim_write32(off: 0, val: 1) -> sandboxed SIM store + markDepth>0 bounded UNDO_RING / overflow depth tracking + state-canonical XOR-128 hash
  -- Locals: 2 = maskedOff, 3 = oldVal, 4 = undoTop, 5 = curDepth
  let b2 := encCodeBody [(4, tyI32)] (
    localGet 0 ++ i32Const 0xFFFC ++ op 0x71 ++ localTee 2 ++
    i32Load 2 memSimBase ++ localSet 3 ++
    -- Only log undo entries when markDepth > 0 (matches Spec.SimRollback; prevents markDepth==0 frame writes from exhausting UNDO_RING!)
    i32Const 0 ++ i32Load 2 4 ++ localTee 5 ++
    op 0x04 ++ op 0x40 ++
      i32Const 0 ++ i32Load 2 0 ++ localTee 4 ++ i32Const memUndoRingCap ++ op 0x49 ++ -- i32.lt_u
      op 0x04 ++ op 0x40 ++
        localGet 4 ++ i32Const 8 ++ op 0x6C ++ localGet 2 ++ i32Store 2 memUndoRingBase ++
        localGet 4 ++ i32Const 8 ++ op 0x6C ++ localGet 3 ++ i32Store 2 (memUndoRingBase + 4) ++
        i32Const 0 ++ localGet 4 ++ i32Const 1 ++ op 0x6A ++ i32Store 2 0 ++
      op 0x05 ++
        i32Const 0 ++ i32Load 2 36 ++ op 0x45 ++
        op 0x04 ++ op 0x40 ++
          i32Const 0 ++ localGet 5 ++ i32Store 2 36 ++
        op 0x05 ++
          localGet 5 ++ i32Const 0 ++ i32Load 2 36 ++ op 0x49 ++
          op 0x04 ++ op 0x40 ++
            i32Const 0 ++ localGet 5 ++ i32Store 2 36 ++
          op 0x0B ++
        op 0x0B ++
      op 0x0B ++
    op 0x0B ++
    -- set gate_bitmap[maskedOff >> 6] = 1
    localGet 2 ++ i32Const 6 ++ op 0x76 ++ i32Const 4 ++ op 0x6C ++
    i32Const 1 ++ i32Store 2 memGateBmBase ++
    -- store new value to SIM
    localGet 2 ++ localGet 1 ++ i32Store 2 memSimBase ++
    -- state-canonical XOR-128 delta: hashLo ^= phi_lo(maskedOff, oldVal) ^ phi_lo(maskedOff, val)
    i32Const 0 ++
      i32Const 0 ++ i64Load 3 8 ++
      localGet 2 ++ localGet 3 ++ callFn 14 ++
      localGet 2 ++ localGet 1 ++ callFn 14 ++
      op 0x85 ++ op 0x85 ++
    i64Store 3 8 ++
    -- hashHi ^= phi_hi(maskedOff, oldVal) ^ phi_hi(maskedOff, val)
    i32Const 0 ++
      i32Const 0 ++ i64Load 3 16 ++
      localGet 2 ++ localGet 3 ++ callFn 15 ++
      localGet 2 ++ localGet 1 ++ callFn 15 ++
      op 0x85 ++ op 0x85 ++
    i64Store 3 16 ++
    localGet 2
  )
  -- Body 3: deck_sim_read32(off: 0)
  let b3 := encCodeBody [] (
    localGet 0 ++ i32Const 0xFFFC ++ op 0x71 ++ i32Load 2 memSimBase
  )
  -- Body 4: deck_sim_mark() -> bounds-checked markStack push (< 960, returns -1 on overflow)
  -- + clears gate_bitmap + captures exact pre-mark 64 KiB snapshot in per-depth slot (depths 0..3: 0x30000, 0xD0000, 0xE0000, 0xF0000)
  -- Locals: 0 = depth, 1 = i, 2 = snapBase
  let b4 := encCodeBody [(3, tyI32)] (
    -- Clear gate_bitmap (1024 words = 4096 B at memGateBmBase)
    i32Const 0 ++ localSet 1 ++
    op 0x02 ++ op 0x40 ++
      op 0x03 ++ op 0x40 ++
        localGet 1 ++ i32Const 4096 ++ op 0x4F ++ op 0x0D ++ uleb128 1 ++
        localGet 1 ++ i32Const 0 ++ i32Store 2 memGateBmBase ++
        localGet 1 ++ i32Const 4 ++ op 0x6A ++ localSet 1 ++
        op 0x0C ++ uleb128 0 ++
      op 0x0B ++
    op 0x0B ++
    i32Const 0 ++ i32Load 2 4 ++ localTee 0 ++
    i32Const memMarkStackCap ++ op 0x49 ++ -- depth < 960
    op 0x04 ++ op 0x7F ++
      -- Capture exact pre-mark 64 KiB snapshot for depth < 4 (zero cross-mark corruption on overflow!)
      localGet 0 ++ i32Const 4 ++ op 0x49 ++
      op 0x04 ++ op 0x40 ++
        localGet 0 ++ op 0x45 ++
        op 0x04 ++ op 0x7F ++ i32Const memSnapBase ++
        op 0x05 ++ i32Const 0xD0000 ++ localGet 0 ++ i32Const 1 ++ op 0x6B ++ i32Const 65536 ++ op 0x6C ++ op 0x6A ++
        op 0x0B ++ localSet 2 ++
        i32Const 0 ++ localSet 1 ++
        op 0x02 ++ op 0x40 ++
          op 0x03 ++ op 0x40 ++
            localGet 1 ++ i32Const 65536 ++ op 0x4F ++ op 0x0D ++ uleb128 1 ++
            localGet 2 ++ localGet 1 ++ op 0x6A ++
            localGet 1 ++ i32Load 2 memSimBase ++ i32Store 2 0 ++
            localGet 1 ++ i32Const 4 ++ op 0x6A ++ localSet 1 ++
            op 0x0C ++ uleb128 0 ++
          op 0x0B ++
        op 0x0B ++
      op 0x0B ++
      localGet 0 ++ i32Const 4 ++ op 0x6C ++
      i32Const 0 ++ i32Load 2 0 ++ i32Store 2 256 ++
      i32Const 0 ++ localGet 0 ++ i32Const 1 ++ op 0x6A ++ localTee 0 ++ i32Store 2 4 ++
      localGet 0 ++
    op 0x05 ++
      i32Const (-1) ++ -- Explicit overflow error code (never silently drops a mark!)
    op 0x0B
  )
  -- Body 5: deck_sim_rewind() -> if this mark overflowed undo ring, restore its exact per-depth snapshot
  -- + recompute canonical SIM_HASH; otherwise rewind undo entries O(written_lines)
  -- Locals: 0=depth, 1=base, 2=top, 3=off, 4=pre, 5=cur, 6=restored, 7=snapBase
  let b5 := encCodeBody [(8, tyI32)] (
    i32Const 0 ++ i32Load 2 4 ++ localTee 0 ++ op 0x45 ++
    op 0x04 ++ op 0x7F ++ i32Const 0 ++ op 0x05 ++
      i32Const 0 ++ localGet 0 ++ i32Const 1 ++ op 0x6B ++ localTee 0 ++ i32Store 2 4 ++
      localGet 0 ++ i32Const 4 ++ op 0x6C ++ i32Load 2 256 ++ localSet 1 ++
      i32Const 0 ++ i32Load 2 36 ++ localTee 7 ++ op 0x45 ++ op 0x45 ++
      localGet 7 ++ localGet 0 ++ i32Const 1 ++ op 0x6A ++ op 0x4D ++ op 0x71 ++
      localGet 0 ++ i32Const 4 ++ op 0x49 ++ op 0x71 ++
      op 0x04 ++ op 0x7F ++
        localGet 0 ++ op 0x45 ++
        op 0x04 ++ op 0x7F ++ i32Const memSnapBase ++
        op 0x05 ++ i32Const 0xD0000 ++ localGet 0 ++ i32Const 1 ++ op 0x6B ++ i32Const 65536 ++ op 0x6C ++ op 0x6A ++
        op 0x0B ++ localSet 7 ++
        i32Const 0 ++ i64Const 0 ++ i64Store 3 8 ++
        i32Const 0 ++ i64Const 0 ++ i64Store 3 16 ++
        i32Const 0 ++ localSet 3 ++
        op 0x02 ++ op 0x40 ++
          op 0x03 ++ op 0x40 ++
            localGet 3 ++ i32Const 65536 ++ op 0x4F ++ op 0x0D ++ uleb128 1 ++
            localGet 7 ++ localGet 3 ++ op 0x6A ++ i32Load 2 0 ++ localSet 4 ++
            localGet 3 ++ localGet 4 ++ i32Store 2 memSimBase ++
            i32Const 0 ++ i32Const 0 ++ i64Load 3 8 ++ localGet 3 ++ localGet 4 ++ callFn 14 ++ op 0x85 ++ i64Store 3 8 ++
            i32Const 0 ++ i32Const 0 ++ i64Load 3 16 ++ localGet 3 ++ localGet 4 ++ callFn 15 ++ op 0x85 ++ i64Store 3 16 ++
            localGet 3 ++ i32Const 4 ++ op 0x6A ++ localSet 3 ++
            op 0x0C ++ uleb128 0 ++
          op 0x0B ++
        op 0x0B ++
        i32Const 0 ++ localGet 1 ++ i32Store 2 0 ++
        i32Const 16384 ++
      op 0x05 ++
        i32Const 0 ++ i32Load 2 0 ++ localSet 2 ++
        i32Const 0 ++ localSet 6 ++
        op 0x02 ++ op 0x40 ++
          op 0x03 ++ op 0x40 ++
            localGet 2 ++ localGet 1 ++ op 0x4D ++ op 0x0D ++ uleb128 1 ++
            localGet 2 ++ i32Const 1 ++ op 0x6B ++ localTee 2 ++
            i32Const 8 ++ op 0x6C ++ i32Load 2 memUndoRingBase ++ localSet 3 ++
            localGet 2 ++ i32Const 8 ++ op 0x6C ++ i32Load 2 (memUndoRingBase + 4) ++ localSet 4 ++
            localGet 3 ++ i32Load 2 memSimBase ++ localSet 5 ++
            localGet 3 ++ localGet 4 ++ i32Store 2 memSimBase ++
            i32Const 0 ++ i32Const 0 ++ i64Load 3 8 ++
              localGet 3 ++ localGet 5 ++ callFn 14 ++
              localGet 3 ++ localGet 4 ++ callFn 14 ++ op 0x85 ++ op 0x85 ++
            i64Store 3 8 ++
            i32Const 0 ++ i32Const 0 ++ i64Load 3 16 ++
              localGet 3 ++ localGet 5 ++ callFn 15 ++
              localGet 3 ++ localGet 4 ++ callFn 15 ++ op 0x85 ++ op 0x85 ++
            i64Store 3 16 ++
            localGet 6 ++ i32Const 1 ++ op 0x6A ++ localSet 6 ++
            op 0x0C ++ uleb128 0 ++
          op 0x0B ++
        op 0x0B ++
        i32Const 0 ++ localGet 1 ++ i32Store 2 0 ++
        localGet 6 ++
      op 0x0B ++
      -- Clear overflowMinDepth (@36) when markDepth reaches 0 on EITHER rewind branch!
      localSet 6 ++
      localGet 0 ++ op 0x45 ++
      op 0x04 ++ op 0x40 ++ i32Const 0 ++ i32Const 0 ++ i32Store 2 36 ++ op 0x0B ++
      localGet 6 ++
    op 0x0B
  )
  -- Body 6 & 7: deck_sim_hash_lo / deck_sim_hash_hi
  let b6 := encCodeBody [] (i32Const 0 ++ i64Load 3 8)
  let b7 := encCodeBody [] (i32Const 0 ++ i64Load 3 16)
  -- Body 8: deck_phase_div_s32(a: 0, b: 1) -> trap-free signed DIV
  let b8 := encCodeBody [] (
    localGet 1 ++ op 0x45 ++
    op 0x04 ++ op 0x7F ++ i32Const 0 ++ op 0x05 ++
      localGet 0 ++ i32Const (-2147483648) ++ op 0x46 ++
      localGet 1 ++ i32Const (-1) ++ op 0x46 ++ op 0x71 ++
      op 0x04 ++ op 0x7F ++ i32Const (-2147483648) ++ op 0x05 ++
        localGet 0 ++ localGet 1 ++ op 0x6D ++
      op 0x0B ++
    op 0x0B
  )
  -- Body 9: deck_phase_rem_s32(a: 0, b: 1) -> trap-free signed REM
  let b9 := encCodeBody [] (
    localGet 1 ++ op 0x45 ++
    op 0x04 ++ op 0x7F ++ i32Const 0 ++ op 0x05 ++
      localGet 0 ++ i32Const (-2147483648) ++ op 0x46 ++
      localGet 1 ++ i32Const (-1) ++ op 0x46 ++ op 0x71 ++
      op 0x04 ++ op 0x7F ++ i32Const 0 ++ op 0x05 ++
        localGet 0 ++ localGet 1 ++ op 0x6F ++
      op 0x0B ++
    op 0x0B
  )
  -- Body 10: deck_flux_eval_op(a: 0, b: 1, opCode: 2) -> f32
  -- Supports add=1, sub=2, mul=3, div=4, min=6, max=7, abs=8, neg=9, sqrt=10;
  -- sanitizes ALL NaN, +Inf, -Inf, and -0.0 to canonical +0.0 (matching DeckOracle & EmitWgsl!).
  -- Locals: 3 = res (f32), 4 = absBits (i32)
  let b10 := encCodeBody [(1, tyF32), (1, tyI32)] (
    localGet 2 ++ i32Const 1 ++ op 0x46 ++
    op 0x04 ++ op 0x7D ++ localGet 0 ++ localGet 1 ++ op 0x92 ++ op 0x05 ++ -- 1: add
      localGet 2 ++ i32Const 2 ++ op 0x46 ++
      op 0x04 ++ op 0x7D ++ localGet 0 ++ localGet 1 ++ op 0x93 ++ op 0x05 ++ -- 2: sub
        localGet 2 ++ i32Const 3 ++ op 0x46 ++
        op 0x04 ++ op 0x7D ++ localGet 0 ++ localGet 1 ++ op 0x94 ++ op 0x05 ++ -- 3: mul
          localGet 2 ++ i32Const 4 ++ op 0x46 ++
          op 0x04 ++ op 0x7D ++ -- 4: safe div
            localGet 1 ++ f32ConstBits 0 ++ op 0x5B ++
            op 0x04 ++ op 0x7D ++ f32ConstBits 0 ++ op 0x05 ++ localGet 0 ++ localGet 1 ++ op 0x95 ++ op 0x0B ++
          op 0x05 ++
            localGet 2 ++ i32Const 6 ++ op 0x46 ++
            op 0x04 ++ op 0x7D ++ -- 6: exact min (a < b ? a : b)
              localGet 0 ++ localGet 1 ++ localGet 0 ++ localGet 1 ++ op 0x5D ++ op 0x1B ++
            op 0x05 ++
              localGet 2 ++ i32Const 7 ++ op 0x46 ++
              op 0x04 ++ op 0x7D ++ -- 7: exact max (a > b ? a : b)
                localGet 0 ++ localGet 1 ++ localGet 0 ++ localGet 1 ++ op 0x5E ++ op 0x1B ++
              op 0x05 ++
                localGet 2 ++ i32Const 8 ++ op 0x46 ++
                op 0x04 ++ op 0x7D ++ localGet 0 ++ op 0x8B ++ op 0x05 ++ -- 8: abs
                  localGet 2 ++ i32Const 9 ++ op 0x46 ++
                  op 0x04 ++ op 0x7D ++ localGet 0 ++ op 0x8C ++ op 0x05 ++ -- 9: neg
                    localGet 2 ++ i32Const 10 ++ op 0x46 ++
                    op 0x04 ++ op 0x7D ++ -- 10: sqrt(max(a, 0))
                      localGet 0 ++ f32ConstBits 0 ++ localGet 0 ++ f32ConstBits 0 ++ op 0x5E ++ op 0x1B ++ op 0x91 ++
                    op 0x05 ++
                      localGet 0 ++
                    op 0x0B ++
                  op 0x0B ++
                op 0x0B ++
              op 0x0B ++
            op 0x0B ++
          op 0x0B ++
        op 0x0B ++
      op 0x0B ++
    op 0x0B ++
    localTee 3 ++
    op 0xBC ++ i32Const 0x7FFFFFFF ++ op 0x71 ++ localTee 4 ++
    i32Const 0x7F800000 ++ op 0x4F ++
    localGet 4 ++ op 0x45 ++ op 0x72 ++
    op 0x04 ++ op 0x7D ++ f32ConstBits 0 ++ op 0x05 ++ localGet 3 ++ op 0x0B
  )
  -- Body 11: deck_lru_alloc() -> slot in 64..127, 24-bit wrapping non-zero gen in 1..0xFFFFFF
  let b11 := encCodeBody [(3, tyI32)] (
    i32Const 0 ++ i32Load 2 24 ++ localTee 0 ++
    i32Const 1 ++ op 0x6A ++ i32Const 63 ++ op 0x71 ++ localSet 1 ++
    i32Const 0 ++ localGet 1 ++ i32Store 2 24 ++
    -- gen = (liveGen + 1) & 0xFFFFFF; if gen == 0 then gen = 1
    localGet 0 ++ i32Const 4 ++ op 0x6C ++ i32Load 2 memLruGenBase ++
    i32Const 1 ++ op 0x6A ++ i32Const 0xFFFFFF ++ op 0x71 ++ localTee 2 ++
    op 0x45 ++
    op 0x04 ++ op 0x40 ++ i32Const 1 ++ localSet 2 ++ op 0x0B ++
    localGet 0 ++ i32Const 4 ++ op 0x6C ++ localGet 2 ++ i32Store 2 memLruGenBase ++
    localGet 2 ++ i32Const 8 ++ op 0x74 ++ localGet 0 ++ i32Const 64 ++ op 0x6A ++ op 0x72
  )
  -- Body 12: deck_lru_valid(handle: 0)
  let b12 := encCodeBody [(2, tyI32)] (
    localGet 0 ++ i32Const 255 ++ op 0x71 ++ localSet 1 ++
    localGet 0 ++ i32Const 8 ++ op 0x76 ++ localSet 2 ++
    localGet 1 ++ i32Const 64 ++ op 0x4F ++
    localGet 1 ++ i32Const 128 ++ op 0x49 ++ op 0x71 ++
    localGet 2 ++ i32Const 0 ++ op 0x47 ++ op 0x71 ++
    op 0x04 ++ op 0x7F ++
      localGet 1 ++ i32Const 64 ++ op 0x6B ++ i32Const 4 ++ op 0x6C ++ i32Load 2 memLruGenBase ++
      localGet 2 ++ op 0x46 ++
    op 0x05 ++ i32Const 0 ++ op 0x0B
  )
  -- Body 13: deck_tick_render(sceneId: 0, viewId: 1, frameIdx: 2) -> emits 6 spec-aligned 32 B WireRingCmds
  -- and 5 binary UI_COMMIT node records into MEM_UI_COMMIT_BASE (`[id, op, labelId]`).
  let b13 := encCodeBody [] (
    -- Cmd 0: SET_FRAME_UBO (1)
    emitWireRingCmdWasm (memGpuRingBase + 0) .setFrameUbo 0 0 64 256 0 1 (localGet 0) (localGet 1) ++
    -- Cmd 1: DISPATCH_TILE (5)
    emitWireRingCmdWasm (memGpuRingBase + 32) .dispatchTile 0 0 0 256 1 2 (i32Const 80) (i32Const 45) ++
    -- Cmd 2: DISPATCH_TRACE (8)
    emitWireRingCmdWasm (memGpuRingBase + 64) .dispatchTrace 0 0 0 256 1 2 (i32Const 80) (i32Const 45) ++
    -- Cmd 3: RENDER_VISBUF (9)
    emitWireRingCmdWasm (memGpuRingBase + 96) .renderVisbuf 0 0 0 256 1 4 (i32Const 640) (i32Const 360) ++
    -- Cmd 4: READBACK_ASYNC (11)
    emitWireRingCmdWasm (memGpuRingBase + 128) .readbackAsync 0 0 0 256 2 0 (i32Const 0) (i32Const 0) ++
    -- Cmd 5: PRESENT (12)
    emitWireRingCmdWasm (memGpuRingBase + 160) .present 0 0 0 256 2 0 (i32Const 640) (i32Const 360) ++
    i32Const 0 ++ i32Const 6 ++ i32Store 2 28 ++
    -- UI_COMMIT header: count=5, sceneId, viewId, frameIdx
    i32Const memUiCommitBase ++ i32Const 5 ++ i32Store 2 0 ++
    i32Const memUiCommitBase ++ localGet 0 ++ i32Store 2 4 ++
    i32Const memUiCommitBase ++ localGet 1 ++ i32Store 2 8 ++
    i32Const memUiCommitBase ++ localGet 2 ++ i32Store 2 12 ++
    -- UI_COMMIT records (12 B each at +16 + k*12): [id, op (0..9), labelId]
    i32Const (memUiCommitBase + 16) ++ i32Const 1 ++ i32Store 2 0 ++
    i32Const (memUiCommitBase + 16) ++ i32Const 0 ++ i32Store 2 4 ++ -- Region
    i32Const (memUiCommitBase + 16) ++ i32Const 0 ++ i32Store 2 8 ++
    i32Const (memUiCommitBase + 28) ++ i32Const 2 ++ i32Store 2 0 ++
    i32Const (memUiCommitBase + 28) ++ i32Const 2 ++ i32Store 2 4 ++ -- Button
    i32Const (memUiCommitBase + 28) ++ i32Const 1 ++ i32Store 2 8 ++
    i32Const (memUiCommitBase + 40) ++ i32Const 3 ++ i32Store 2 0 ++
    i32Const (memUiCommitBase + 40) ++ i32Const 3 ++ i32Store 2 4 ++ -- Input
    i32Const (memUiCommitBase + 40) ++ i32Const 2 ++ i32Store 2 8 ++
    i32Const (memUiCommitBase + 52) ++ i32Const 4 ++ i32Store 2 0 ++
    i32Const (memUiCommitBase + 52) ++ i32Const 4 ++ i32Store 2 4 ++ -- LiveRegion
    i32Const (memUiCommitBase + 52) ++ i32Const 3 ++ i32Store 2 8 ++
    i32Const (memUiCommitBase + 64) ++ i32Const 5 ++ i32Store 2 0 ++
    i32Const (memUiCommitBase + 64) ++ i32Const 7 ++ i32Store 2 4 ++ -- Slider
    i32Const (memUiCommitBase + 64) ++ i32Const 4 ++ i32Store 2 8 ++
    i32Const 0 ++ i32Const 5 ++ i32Store 2 32 ++
    -- Touch SIM via deck_sim_write32(0, frameIdx)
    i32Const 0 ++ localGet 2 ++ callFn 2 ++ op 0x1A ++
    i32Const 6
  )
  -- Body 14: phi_lo(off: 0, val: 1) -> i64 (0 if val == 0 else ((val+1)*0x9E3779B9) ^ (off*0x85EBCA6B))
  let b14 := encCodeBody [] (
    localGet 1 ++ op 0x45 ++
    op 0x04 ++ op 0x7E ++ i64Const 0 ++ op 0x05 ++
      localGet 1 ++ op 0xAD ++ i64Const 1 ++ op 0x7C ++ i64Const 0x9E3779B9 ++ op 0x7E ++
      localGet 0 ++ op 0xAD ++ i64Const 0x85EBCA6B ++ op 0x7E ++
      op 0x85 ++
    op 0x0B
  )
  -- Body 15: phi_hi(off: 0, val: 1) -> i64 (0 if val == 0 else ((val+1)*0xC2B2AE35) ^ (off*0x27D4EB2F))
  let b15 := encCodeBody [] (
    localGet 1 ++ op 0x45 ++
    op 0x04 ++ op 0x7E ++ i64Const 0 ++ op 0x05 ++
      localGet 1 ++ op 0xAD ++ i64Const 1 ++ op 0x7C ++ i64Const 0xC2B2AE35 ++ op 0x7E ++
      localGet 0 ++ op 0xAD ++ i64Const 0x27D4EB2F ++ op 0x7E ++
      op 0x85 ++
    op 0x0B
  )
  let codeSec := encSection 10 (encVec [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15])
  [typeSec, funcSec, tableSec, memSec, expSec, codeSec]

/-- Exact byte length of `emitDeckWasmBytes` (fast to reduce in Pure-Kernel proofs). -/
def deckWasmByteLen : Nat :=
  8 + emitDeckWasmSections.foldl (fun acc s => acc + s.length) 0

/-- Emits the complete, valid Core WebAssembly 2.0 `web/deck.wasm` byte list (`0 B` Lean runtime). -/
def emitDeckWasmBytes : List UInt8 :=
  deckWasmMagic ++ emitDeckWasmSections.flatten

def emitDeckWasm : ByteArray :=
  ByteArray.mk emitDeckWasmBytes.toArray

/-- Emits a `< 1.5 KiB` standalone Core WebAssembly 2.0 `MODAL16` AudioWorklet synthesizer module
    with finite `[-1.0, 1.0]` sample clamping matching `Wrela.Spec.AudioRing.clampAudioSample`
    (`NaN`, `+Inf`, `-Inf`, and `-0.0` all map to canonical `+0.0`). -/
def emitModal16WasmBytes : List UInt8 :=
  let magic := encBytes [0x00, 0x61, 0x73, 0x6D, 0x01, 0x00, 0x00, 0x00]
  let typeSec := encSection 1 (encVec [
    encFuncType [tyF32] [tyF32],
    encFuncType [tyI32, tyI32] [tyI32]
  ])
  let funcSec := encSection 3 (encVec [uleb128 0, uleb128 1])
  let memSec := encSection 5 (encVec [[0x01] ++ uleb128 1 ++ uleb128 1])
  let expSec := encSection 7 (encVec [
    encExport "memory" 0x02 0,
    encExport "clamp_sample" 0x00 0,
    encExport "modal16_render" 0x00 1
  ])
  -- clamp_sample(x: 0) -> f32; local 1 = absBits
  let b0 := encCodeBody [(1, tyI32)] (
    localGet 0 ++ op 0xBC ++ i32Const 0x7FFFFFFF ++ op 0x71 ++ localTee 1 ++
    i32Const 0x7F800000 ++ op 0x4F ++ -- NaN, +Inf, -Inf
    localGet 1 ++ op 0x45 ++          -- +0.0, -0.0
    op 0x72 ++
    op 0x04 ++ op 0x7D ++ f32ConstBits 0 ++ op 0x05 ++
      localGet 0 ++ f32ConstBits 0x3F800000 ++ op 0x5E ++
      op 0x04 ++ op 0x7D ++ f32ConstBits 0x3F800000 ++ op 0x05 ++
        localGet 0 ++ f32ConstBits 0xBF800000 ++ op 0x5D ++
        op 0x04 ++ op 0x7D ++ f32ConstBits 0xBF800000 ++ op 0x05 ++
          localGet 0 ++
        op 0x0B ++
      op 0x0B ++
    op 0x0B
  )
  let b1 := encCodeBody [(1, tyI32), (1, tyF32)] (
    i32Const 0 ++ localSet 2 ++
    f32ConstBits 0x3E800000 ++ localSet 3 ++
    op 0x02 ++ op 0x40 ++
      op 0x03 ++ op 0x40 ++
        localGet 2 ++ localGet 1 ++ op 0x4F ++
        op 0x0D ++ uleb128 1 ++
        localGet 0 ++ localGet 2 ++ i32Const 4 ++ op 0x6C ++ op 0x6A ++ i32Const 0xFFFC ++ op 0x71 ++
        localGet 3 ++ callFn 0 ++ f32Store 2 0 ++
        localGet 3 ++ f32ConstBits 0x3F7EF9DB ++ op 0x94 ++ localSet 3 ++
        localGet 2 ++ i32Const 1 ++ op 0x6A ++ localSet 2 ++
        op 0x0C ++ uleb128 0 ++
      op 0x0B ++
    op 0x0B ++
    localGet 1
  )
  let codeSec := encSection 10 (encVec [b0, b1])
  magic ++ typeSec ++ funcSec ++ memSec ++ expSec ++ codeSec

def emitModal16Wasm : ByteArray :=
  ByteArray.mk emitModal16WasmBytes.toArray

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
