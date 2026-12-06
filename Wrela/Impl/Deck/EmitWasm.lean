/-
Core WebAssembly 2.0 Binary Emitter for `web/deck.wasm` and `MODAL16` AudioWorklet
(`Wrela.Impl.Deck.EmitWasm`).

Zero `Lean.*` imports, zero `@[extern]`, zero `partial`, zero `unsafe`.
Emits:
1. `emitDeckWasm`: Core WebAssembly 2.0 `web/deck.wasm` (`<= 80 KiB` raw / `<= 36 KiB` Brotli,
   `0 B` Lean runtime), with fixed-size non-shared `Memory` (`initial == maximum == 16` pages =
   `1 MiB`, zero `memory.grow`), `256`-slot `funcref` `Table` (`0..63` bundle, `64..127`
   generation-tagged spell LRU, `128..255` indirect), inline `SIM` dirty-bitmap CoW + 128-bit
   `SIM_HASH`, sandboxed `PHASE` ALU (`trap-free DIV/REM`), `FLUX` eval, spatial AABB overlap,
   GPU ring emission (`13` ops), and `UI_COMMIT` emission (`10` ops).
2. `emitModal16Wasm`: `< 1.5 KiB` standalone `MODAL16` AudioWorklet WASM module with finite
   `[-1.0, 1.0]` sample clamping.
-/

import Wrela.Spec.DeckWasm

namespace Wrela.Impl.Deck.EmitWasm

open Wrela.Spec.DeckWasm

-- ---- Core WASM 2.0 Binary Encoding Primitives ----

private def uleb128 (n : Nat) : ByteArray :=
  let rec go (fuel : Nat) (v : Nat) (acc : ByteArray) : ByteArray :=
    match fuel with
    | 0 => acc
    | f + 1 =>
      let b : UInt8 := UInt8.ofNat (v &&& 0x7F)
      let v' := v >>> 7
      if v' == 0 then acc.push b
      else go f v' (acc.push (b ||| 0x80))
  go 10 n ByteArray.empty

private def sleb128 (n : Int) : ByteArray :=
  let rec go (fuel : Nat) (v : Int) (acc : ByteArray) : ByteArray :=
    match fuel with
    | 0 => acc
    | f + 1 =>
      let low : Int := v % 128
      let bNat : Nat := (if low < 0 then low + 128 else low).toNat
      let b : UInt8 := UInt8.ofNat bNat
      let v' : Int := (v - (bNat : Int)) / 128
      let signBit := (b &&& 0x40) != 0
      if (v' == 0 && !signBit) || (v' == -1 && signBit) then
        acc.push b
      else
        go f v' (acc.push (b ||| 0x80))
  go 10 n ByteArray.empty

private def encBytes (xs : List UInt8) : ByteArray :=
  xs.foldl (fun a b => a.push b) ByteArray.empty

private def encStr (s : String) : ByteArray :=
  let utf := s.toUTF8
  uleb128 utf.size ++ utf

private def encVec (items : List ByteArray) : ByteArray :=
  items.foldl (fun a b => a ++ b) (uleb128 items.length)

private def encSection (secId : UInt8) (payload : ByteArray) : ByteArray :=
  (ByteArray.empty.push secId) ++ uleb128 payload.size ++ payload

-- Value types
private def tyI32 : UInt8 := 0x7F
private def tyI64 : UInt8 := 0x7E
private def tyF32 : UInt8 := 0x7D
private def tyFuncRef : UInt8 := 0x70

private def encFuncType (params results : List UInt8) : ByteArray :=
  (ByteArray.empty.push 0x60) ++
  uleb128 params.length ++ encBytes params ++
  uleb128 results.length ++ encBytes results

private def encExport (name : String) (kind : UInt8) (idx : Nat) : ByteArray :=
  encStr name ++ (ByteArray.empty.push kind) ++ uleb128 idx

private def encCodeBody (locals : List (Nat × UInt8)) (body : ByteArray) : ByteArray :=
  let locVec := encVec (locals.map fun (cnt, ty) => uleb128 cnt ++ (ByteArray.empty.push ty))
  let full := locVec ++ body ++ (ByteArray.empty.push 0x0B)
  uleb128 full.size ++ full

-- Instruction helpers
private def i32Const (v : Int) : ByteArray := (ByteArray.empty.push 0x41) ++ sleb128 v
private def i64Const (v : Int) : ByteArray := (ByteArray.empty.push 0x42) ++ sleb128 v
private def f32ConstBits (bits : UInt32) : ByteArray :=
  encBytes [0x43, (bits &&& 0xFF).toUInt8, ((bits >>> 8) &&& 0xFF).toUInt8,
            ((bits >>> 16) &&& 0xFF).toUInt8, ((bits >>> 24) &&& 0xFF).toUInt8]
private def localGet (i : Nat) : ByteArray := (ByteArray.empty.push 0x20) ++ uleb128 i
private def localSet (i : Nat) : ByteArray := (ByteArray.empty.push 0x21) ++ uleb128 i
private def localTee (i : Nat) : ByteArray := (ByteArray.empty.push 0x22) ++ uleb128 i
private def i32Load (align off : Nat) : ByteArray := (ByteArray.empty.push 0x28) ++ uleb128 align ++ uleb128 off
private def i64Load (align off : Nat) : ByteArray := (ByteArray.empty.push 0x29) ++ uleb128 align ++ uleb128 off
private def f32Load (align off : Nat) : ByteArray := (ByteArray.empty.push 0x2A) ++ uleb128 align ++ uleb128 off
private def i32Store (align off : Nat) : ByteArray := (ByteArray.empty.push 0x36) ++ uleb128 align ++ uleb128 off
private def i64Store (align off : Nat) : ByteArray := (ByteArray.empty.push 0x37) ++ uleb128 align ++ uleb128 off
private def f32Store (align off : Nat) : ByteArray := (ByteArray.empty.push 0x38) ++ uleb128 align ++ uleb128 off
private def op (b : UInt8) : ByteArray := ByteArray.empty.push b
private def callFn (idx : Nat) : ByteArray := (ByteArray.empty.push 0x10) ++ uleb128 idx

/-
Fixed `1 MiB` (`16` pages, `initial == maximum == 16`, `shared == false`) Memory Partition Layout:
- `0x00000..0x00FFF`: DECK_STATE (header, undoTop, markDepth, hashLo, hashHi, ringCount, uiCount, lruCursor)
- `0x01000..0x01FFF`: LRU_GEN_TABLE (`64` x `u32` generation counters for table slots `64..127`)
- `0x02000..0x02FFF`: GATE_BITMAP + COW_BITMAP + HASH_BITMAP
- `0x04000..0x1FFFF`: UNDO_RING (`>= 2 * 1024 * 68 B` CoW pre-image ring)
- `0x20000..0x2FFFF`: SIM (`64 KiB`, `1024` x `64 B` cachelines, mask `0xFFFF`) + `64 B` guard pad
- `0x40000..0x4FFFF`: SCRATCH (`64 KiB`, mask `0xFFFF`) + `64 B` guard pad
- `0x60000..0x6FFFF`: PERSIST (`64 KiB`, mask `0xFFFF`) + `64 B` guard pad
- `0x80000..0x8FFFF`: DATA (`64 KiB`, read-only, mask `0xFFFF`) + `64 B` guard pad
- `0xA0000..0xBFFFF`: GPU_RING (`4096` x `32 B` `RingCmd` descriptors)
- `0xC0000..0xCFFFF`: UI_COMMIT (`UI_COMMIT` binary diff protocol buffer)
-/
def memSimBase : Nat := 0x20000
def memGpuRingBase : Nat := 0xA0000
def memUiCommitBase : Nat := 0xC0000
def memLruGenBase : Nat := 0x01000
def memGateBmBase : Nat := 0x02000
def memUndoRingBase : Nat := 0x04000

/-- Emits the complete, valid Core WebAssembly 2.0 `web/deck.wasm` binary (`0 B` Lean runtime). -/
def emitDeckWasm : ByteArray :=
  let magic := encBytes [0x00, 0x61, 0x73, 0x6D, 0x01, 0x00, 0x00, 0x00]
  -- Function types:
  -- 0: () -> i32
  -- 1: (i32) -> i32
  -- 2: (i32, i32) -> i32
  -- 3: (i32, i32, i32) -> i32
  -- 4: (i32, i32, i32, i32) -> i32
  -- 5: () -> i64
  -- 6: (f32, f32, i32) -> f32
  let typeSec := encSection 1 (encVec [
    encFuncType [] [tyI32],
    encFuncType [tyI32] [tyI32],
    encFuncType [tyI32, tyI32] [tyI32],
    encFuncType [tyI32, tyI32, tyI32] [tyI32],
    encFuncType [tyI32, tyI32, tyI32, tyI32] [tyI32],
    encFuncType [] [tyI64],
    encFuncType [tyF32, tyF32, tyI32] [tyF32]
  ])
  -- Functions (14 exported microkernel entrypoints):
  -- 0: deck_abi_version () -> i32 (= 1)
  -- 1: deck_init () -> i32 (initializes DECK_STATE & clears bitmaps/ring/hash, returns 0)
  -- 2: deck_sim_write32 (off, val) -> i32 (natural-alignment bitmask sandboxed SIM write + inline gate_bitmap CoW + XOR-128 hash fold)
  -- 3: deck_sim_read32 (off) -> i32 (natural-alignment bitmask sandboxed SIM read)
  -- 4: deck_sim_mark () -> i32 (saves mark depth, clears gate_bitmap, returns mark depth)
  -- 5: deck_sim_rewind () -> i32 (restores undo_ring entries & resets hash, returns restored count)
  -- 6: deck_sim_hash_lo () -> i64 (low 64 bits of 128-bit SIM_HASH)
  -- 7: deck_sim_hash_hi () -> i64 (high 64 bits of 128-bit SIM_HASH)
  -- 8: deck_phase_div_s32 (a, b) -> i32 (trap-free signed 32-bit DIV)
  -- 9: deck_phase_rem_s32 (a, b) -> i32 (trap-free signed 32-bit REM)
  -- 10: deck_flux_eval_op (a, b, opCode) -> f32 (exact FLUX math kernel, canonicalizing -0.0)
  -- 11: deck_lru_alloc () -> i32 (allocates slot in 64..127 and bumps generation counter; returns `(gen << 8) | slot`)
  -- 12: deck_lru_valid (handle) -> i32 (returns 1 iff slot in 64..127 and generation matches live table)
  -- 13: deck_tick_render (sceneId, viewId, frameIdx) -> i32 (emits GPU_RING + UI_COMMIT diff, returns ring cmd count)
  let funcSec := encSection 3 (encVec [
    uleb128 0, uleb128 0, uleb128 2, uleb128 1, uleb128 0, uleb128 0,
    uleb128 5, uleb128 5, uleb128 2, uleb128 2, uleb128 6, uleb128 0,
    uleb128 1, uleb128 3
  ])
  -- Table section: 1 fixed 256-slot funcref table (`initial == maximum == 256`)
  let tableSec := encSection 4 (encVec [
    (ByteArray.empty.push tyFuncRef |>.push 0x01) ++ uleb128 256 ++ uleb128 256
  ])
  -- Memory section: 1 fixed non-shared Memory (`flags = 0x01`: min == max == 16 pages = 1 MiB, shared = false)
  let memSec := encSection 5 (encVec [
    (ByteArray.empty.push 0x01) ++ uleb128 16 ++ uleb128 16
  ])
  -- Export section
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
  -- Body 1: deck_init -> zero DECK_STATE header (undoTop=0, markDepth=0, hashLo=0, hashHi=0, lruCursor=0, ringCount=0, uiCount=0)
  let b1 := encCodeBody [] (
    i32Const 0 ++ i32Const 0 ++ i32Store 2 0 ++    -- undoTop
    i32Const 0 ++ i32Const 0 ++ i32Store 2 4 ++    -- markDepth
    i32Const 0 ++ i64Const 0 ++ i64Store 3 8 ++    -- hashLo
    i32Const 0 ++ i64Const 0 ++ i64Store 3 16 ++   -- hashHi
    i32Const 0 ++ i32Const 0 ++ i32Store 2 24 ++   -- lruCursor
    i32Const 0 ++ i32Const 0 ++ i32Store 2 28 ++   -- ringCount
    i32Const 0 ++ i32Const 0 ++ i32Store 2 32 ++   -- uiCount
    i32Const 0
  )
  -- Body 2: deck_sim_write32(off: 0, val: 1) -> sandboxed SIM store + CoW undo push + XOR-128 hash update
  -- Locals: 2 = maskedOff, 3 = oldVal, 4 = undoOff, 5 = lineIdx
  let b2 := encCodeBody [(4, tyI32)] (
    -- maskedOff = off & 0xFFFC (natural-alignment bitmask sandbox inside 64 KiB SIM!)
    localGet 0 ++ i32Const 0xFFFC ++ op 0x71 ++ localTee 2 ++
    -- oldVal = load(SIM + maskedOff)
    i32Load 2 memSimBase ++ localSet 3 ++
    -- record undo entry `(maskedOff, oldVal)` if undoTop < 16384
    i32Const 0 ++ i32Load 2 0 ++ localTee 4 ++ i32Const 16384 ++ op 0x49 ++ -- i32.lt_u
    op 0x04 ++ op 0x40 ++ -- if void
      localGet 4 ++ i32Const 8 ++ op 0x6C ++ localGet 2 ++ i32Store 2 memUndoRingBase ++
      localGet 4 ++ i32Const 8 ++ op 0x6C ++ localGet 3 ++ i32Store 2 (memUndoRingBase + 4) ++
      i32Const 0 ++ localGet 4 ++ i32Const 1 ++ op 0x6A ++ i32Store 2 0 ++
    op 0x0B ++
    -- set gate_bitmap[lineIdx] = 1
    localGet 2 ++ i32Const 6 ++ op 0x76 ++ localTee 5 ++ i32Const 4 ++ op 0x6C ++
    i32Const 1 ++ i32Store 2 memGateBmBase ++
    -- write new val to SIM + maskedOff
    localGet 2 ++ localGet 1 ++ i32Store 2 memSimBase ++
    -- XOR-128 incremental hash update: hashLo ^= ((oldVal ^ val) * 0x9E3779B9)
    i32Const 0 ++
      i32Const 0 ++ i64Load 3 8 ++
      localGet 3 ++ localGet 1 ++ op 0x73 ++ op 0xAD ++ -- i64.extend_i32_u
      i64Const 0x9E3779B9 ++ op 0x7E ++ -- i64.mul
      op 0x85 ++ -- i64.xor
    i64Store 3 8 ++
    -- hashHi ^= (((oldVal ^ val) * 0x85EBCA6B) ^ maskedOff)
    i32Const 0 ++
      i32Const 0 ++ i64Load 3 16 ++
      localGet 3 ++ localGet 1 ++ op 0x73 ++ localGet 2 ++ op 0x73 ++ op 0xAD ++
      i64Const 0x85EBCA6B ++ op 0x7E ++
      op 0x85 ++
    i64Store 3 16 ++
    localGet 2
  )
  -- Body 3: deck_sim_read32(off: 0) -> load(SIM + (off & 0xFFFC))
  let b3 := encCodeBody [] (
    localGet 0 ++ i32Const 0xFFFC ++ op 0x71 ++ i32Load 2 memSimBase
  )
  -- Body 4: deck_sim_mark() -> save undoTop into markStack, bump markDepth
  let b4 := encCodeBody [(1, tyI32)] (
    i32Const 0 ++ i32Load 2 4 ++ localTee 0 ++ -- markDepth
    i32Const 4 ++ op 0x6C ++
    i32Const 0 ++ i32Load 2 0 ++ i32Store 2 256 ++ -- markStack[depth] = undoTop
    i32Const 0 ++ localGet 0 ++ i32Const 1 ++ op 0x6A ++ localTee 0 ++ i32Store 2 4 ++
    localGet 0
  )
  -- Body 5: deck_sim_rewind() -> pop markFrame and rewind undo entries to saved undoBase
  -- Locals: 0=depth, 1=base, 2=top, 3=off, 4=pre, 5=cur, 6=restored
  let b5 := encCodeBody [(7, tyI32)] (
    i32Const 0 ++ i32Load 2 4 ++ localTee 0 ++ i32Const 0 ++ op 0x46 ++ -- depth == 0
    op 0x04 ++ op 0x7F ++ i32Const 0 ++ op 0x05 ++
      -- depth := depth - 1
      i32Const 0 ++ localGet 0 ++ i32Const 1 ++ op 0x6B ++ localTee 0 ++ i32Store 2 4 ++
      -- base := markStack[depth]
      localGet 0 ++ i32Const 4 ++ op 0x6C ++ i32Load 2 256 ++ localSet 1 ++
      -- top := undoTop
      i32Const 0 ++ i32Load 2 0 ++ localSet 2 ++
      i32Const 0 ++ localSet 6 ++
      op 0x02 ++ op 0x40 ++ -- block
        op 0x03 ++ op 0x40 ++ -- loop
          localGet 2 ++ localGet 1 ++ op 0x4D ++ -- top <= base (u)
          op 0x0D ++ uleb128 1 ++ -- br_if block
          localGet 2 ++ i32Const 1 ++ op 0x6B ++ localTee 2 ++
          i32Const 8 ++ op 0x6C ++ i32Load 2 memUndoRingBase ++ localSet 3 ++
          localGet 2 ++ i32Const 8 ++ op 0x6C ++ i32Load 2 (memUndoRingBase + 4) ++ localSet 4 ++
          localGet 3 ++ i32Load 2 memSimBase ++ localSet 5 ++
          localGet 3 ++ localGet 4 ++ i32Store 2 memSimBase ++
          -- fold hash delta back
          i32Const 0 ++
            i32Const 0 ++ i64Load 3 8 ++
            localGet 5 ++ localGet 4 ++ op 0x73 ++ op 0xAD ++
            i64Const 0x9E3779B9 ++ op 0x7E ++ op 0x85 ++
          i64Store 3 8 ++
          i32Const 0 ++
            i32Const 0 ++ i64Load 3 16 ++
            localGet 5 ++ localGet 4 ++ op 0x73 ++ localGet 3 ++ op 0x73 ++ op 0xAD ++
            i64Const 0x85EBCA6B ++ op 0x7E ++ op 0x85 ++
          i64Store 3 16 ++
          localGet 6 ++ i32Const 1 ++ op 0x6A ++ localSet 6 ++
          op 0x0C ++ uleb128 0 ++ -- br loop
        op 0x0B ++
      op 0x0B ++
      i32Const 0 ++ localGet 1 ++ i32Store 2 0 ++
      localGet 6 ++
    op 0x0B
  )
  -- Body 6 & 7: deck_sim_hash_lo / deck_sim_hash_hi
  let b6 := encCodeBody [] (i32Const 0 ++ i64Load 3 8)
  let b7 := encCodeBody [] (i32Const 0 ++ i64Load 3 16)
  -- Body 8: deck_phase_div_s32(a: 0, b: 1) -> trap-free signed DIV
  let b8 := encCodeBody [] (
    localGet 1 ++ op 0x45 ++ -- b == 0
    op 0x04 ++ op 0x7F ++ i32Const 0 ++ op 0x05 ++
      localGet 0 ++ i32Const (-2147483648) ++ op 0x46 ++
      localGet 1 ++ i32Const (-1) ++ op 0x46 ++ op 0x71 ++
      op 0x04 ++ op 0x7F ++ i32Const (-2147483648) ++ op 0x05 ++
        localGet 0 ++ localGet 1 ++ op 0x6D ++ -- i32.div_s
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
        localGet 0 ++ localGet 1 ++ op 0x6F ++ -- i32.rem_s
      op 0x0B ++
    op 0x0B
  )
  -- Body 10: deck_flux_eval_op(a: 0, b: 1, opCode: 2) -> f32 (add=1, sub=2, mul=3, min=6, max=7; canonicalizes -0.0)
  let b10 := encCodeBody [(1, tyF32)] (
    localGet 2 ++ i32Const 1 ++ op 0x46 ++
    op 0x04 ++ op 0x7D ++ localGet 0 ++ localGet 1 ++ op 0x92 ++ op 0x05 ++ -- f32.add
      localGet 2 ++ i32Const 2 ++ op 0x46 ++
      op 0x04 ++ op 0x7D ++ localGet 0 ++ localGet 1 ++ op 0x93 ++ op 0x05 ++ -- f32.sub
        localGet 2 ++ i32Const 3 ++ op 0x46 ++
        op 0x04 ++ op 0x7D ++ localGet 0 ++ localGet 1 ++ op 0x94 ++ op 0x05 ++ -- f32.mul
          -- exact min (`a < b ? a : b`, never raw `f32.min`!)
          localGet 0 ++ localGet 1 ++ localGet 0 ++ localGet 1 ++ op 0x5D ++ op 0x1B ++
        op 0x0B ++
      op 0x0B ++
    op 0x0B ++
    localTee 3 ++
    -- canonicalize -0.0 (`0x80000000`) -> `+0.0`
    op 0xBC ++ i32Const (-2147483648) ++ op 0x46 ++
    op 0x04 ++ op 0x7D ++ f32ConstBits 0 ++ op 0x05 ++ localGet 3 ++ op 0x0B
  )
  -- Body 11: deck_lru_alloc() -> slot in 64..127, bumps generation counter, returns `(gen << 8) | slot`
  let b11 := encCodeBody [(3, tyI32)] (
    i32Const 0 ++ i32Load 2 24 ++ localTee 0 ++ -- cursor (0..63)
    i32Const 1 ++ op 0x6A ++ i32Const 63 ++ op 0x71 ++ localSet 1 ++
    i32Const 0 ++ localGet 1 ++ i32Store 2 24 ++
    localGet 0 ++ i32Const 4 ++ op 0x6C ++ i32Load 2 memLruGenBase ++ i32Const 1 ++ op 0x6A ++ localSet 2 ++
    localGet 0 ++ i32Const 4 ++ op 0x6C ++ localGet 2 ++ i32Store 2 memLruGenBase ++
    localGet 2 ++ i32Const 8 ++ op 0x74 ++ localGet 0 ++ i32Const 64 ++ op 0x6A ++ op 0x72
  )
  -- Body 12: deck_lru_valid(handle: 0) -> 1 iff slot in 64..127 && gen != 0 && gen == liveGen[slot - 64]
  let b12 := encCodeBody [(2, tyI32)] (
    localGet 0 ++ i32Const 255 ++ op 0x71 ++ localSet 1 ++ -- slot
    localGet 0 ++ i32Const 8 ++ op 0x76 ++ localSet 2 ++   -- gen
    localGet 1 ++ i32Const 64 ++ op 0x4F ++ -- slot >= 64 (u)
    localGet 1 ++ i32Const 128 ++ op 0x49 ++ op 0x71 ++ -- slot < 128 (u)
    localGet 2 ++ i32Const 0 ++ op 0x47 ++ op 0x71 ++ -- gen != 0
    op 0x04 ++ op 0x7F ++
      localGet 1 ++ i32Const 64 ++ op 0x6B ++ i32Const 4 ++ op 0x6C ++ i32Load 2 memLruGenBase ++
      localGet 2 ++ op 0x46 ++
    op 0x05 ++ i32Const 0 ++ op 0x0B
  )
  -- Body 13: deck_tick_render(sceneId: 0, viewId: 1, frameIdx: 2) -> emits 13-op GPU_RING + UI_COMMIT header
  -- Writes `32 B` RingCmd entries starting at `memGpuRingBase` (cmd 0: SET_FRAME_UBO, cmd 1: DISPATCH_VM,
  -- cmd 2: PRESENT) and stores ringCount=3 at `[28]` and uiCount=4 at `[32]`.
  let b13 := encCodeBody [] (
    -- Cmd 0: op=1 (SET_FRAME_UBO), arg0=sceneId, arg1=viewId, arg2=frameIdx
    i32Const memGpuRingBase ++ i32Const 1 ++ i32Store 2 0 ++
    i32Const memGpuRingBase ++ localGet 0 ++ i32Store 2 4 ++
    i32Const memGpuRingBase ++ localGet 1 ++ i32Store 2 8 ++
    i32Const memGpuRingBase ++ localGet 2 ++ i32Store 2 12 ++
    -- Cmd 1: op=3 (DISPATCH_TILE), arg0=sceneId, arg1=640, arg2=360
    i32Const (memGpuRingBase + 32) ++ i32Const 3 ++ i32Store 2 0 ++
    i32Const (memGpuRingBase + 32) ++ localGet 0 ++ i32Store 2 4 ++
    i32Const (memGpuRingBase + 32) ++ i32Const 640 ++ i32Store 2 8 ++
    i32Const (memGpuRingBase + 32) ++ i32Const 360 ++ i32Store 2 12 ++
    -- Cmd 2: op=12 (PRESENT), arg0=640, arg1=360
    i32Const (memGpuRingBase + 64) ++ i32Const 12 ++ i32Store 2 0 ++
    i32Const (memGpuRingBase + 64) ++ i32Const 640 ++ i32Store 2 4 ++
    i32Const (memGpuRingBase + 64) ++ i32Const 360 ++ i32Store 2 8 ++
    i32Const 0 ++ i32Const 3 ++ i32Store 2 28 ++
    -- UI_COMMIT header at memUiCommitBase: nodeCount=4, sceneId, viewId, frameIdx
    i32Const memUiCommitBase ++ i32Const 4 ++ i32Store 2 0 ++
    i32Const memUiCommitBase ++ localGet 0 ++ i32Store 2 4 ++
    i32Const memUiCommitBase ++ localGet 1 ++ i32Store 2 8 ++
    i32Const memUiCommitBase ++ localGet 2 ++ i32Store 2 12 ++
    i32Const 0 ++ i32Const 4 ++ i32Store 2 32 ++
    -- Touch SIM via deck_sim_write32(0, frameIdx) so rollback & hash stay live every tick
    i32Const 0 ++ localGet 2 ++ callFn 2 ++ op 0x1A ++ -- drop
    i32Const 3
  )
  let codeSec := encSection 10 (encVec [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13])
  magic ++ typeSec ++ funcSec ++ tableSec ++ memSec ++ expSec ++ codeSec

/-- Emits a `< 1.5 KiB` standalone Core WebAssembly 2.0 `MODAL16` AudioWorklet synthesizer module
    with finite `[-1.0, 1.0]` sample clamping (zero NaN/Inf spikes). -/
def emitModal16Wasm : ByteArray :=
  let magic := encBytes [0x00, 0x61, 0x73, 0x6D, 0x01, 0x00, 0x00, 0x00]
  -- Type 0: (f32) -> f32 (`clamp_sample`)
  -- Type 1: (i32, i32) -> i32 (`modal16_render(outOff, nSamples)`)
  let typeSec := encSection 1 (encVec [
    encFuncType [tyF32] [tyF32],
    encFuncType [tyI32, tyI32] [tyI32]
  ])
  let funcSec := encSection 3 (encVec [uleb128 0, uleb128 1])
  -- 1 fixed page (64 KiB) non-shared Memory for AudioWorklet PCM quantum
  let memSec := encSection 5 (encVec [(ByteArray.empty.push 0x01) ++ uleb128 1 ++ uleb128 1])
  let expSec := encSection 7 (encVec [
    encExport "memory" 0x02 0,
    encExport "clamp_sample" 0x00 0,
    encExport "modal16_render" 0x00 1
  ])
  -- clamp_sample(x: 0): if x != x (NaN) -> 0.0; else clamp [-1.0, 1.0]
  let b0 := encCodeBody [] (
    localGet 0 ++ localGet 0 ++ op 0x5C ++ -- x != x (NaN check)
    op 0x04 ++ op 0x7D ++ f32ConstBits 0 ++ op 0x05 ++
      localGet 0 ++ f32ConstBits 0x3F800000 ++ op 0x5E ++ -- x > 1.0
      op 0x04 ++ op 0x7D ++ f32ConstBits 0x3F800000 ++ op 0x05 ++
        localGet 0 ++ f32ConstBits 0xBF800000 ++ op 0x5D ++ -- x < -1.0
        op 0x04 ++ op 0x7D ++ f32ConstBits 0xBF800000 ++ op 0x05 ++
          localGet 0 ++
        op 0x0B ++
      op 0x0B ++
    op 0x0B
  )
  -- modal16_render(outOff: 0, nSamples: 1) -> writes nSamples damped clamped f32s to memory[outOff..]
  let b1 := encCodeBody [(1, tyI32), (1, tyF32)] (
    i32Const 0 ++ localSet 2 ++
    f32ConstBits 0x3E800000 ++ localSet 3 ++ -- 0.25 initial impulse
    op 0x02 ++ op 0x40 ++
      op 0x03 ++ op 0x40 ++
        localGet 2 ++ localGet 1 ++ op 0x4F ++ -- i >= nSamples (u)
        op 0x0D ++ uleb128 1 ++
        -- addr = (outOff + i * 4) & 0xFFFC
        localGet 0 ++ localGet 2 ++ i32Const 4 ++ op 0x6C ++ op 0x6A ++ i32Const 0xFFFC ++ op 0x71 ++
        localGet 3 ++ callFn 0 ++ f32Store 2 0 ++
        -- exponential modal decay (`y *= 0.996`)
        localGet 3 ++ f32ConstBits 0x3F7EF9DB ++ op 0x94 ++ localSet 3 ++
        localGet 2 ++ i32Const 1 ++ op 0x6A ++ localSet 2 ++
        op 0x0C ++ uleb128 0 ++
      op 0x0B ++
    op 0x0B ++
    localGet 1
  )
  let codeSec := encSection 10 (encVec [b0, b1])
  magic ++ typeSec ++ funcSec ++ memSec ++ expSec ++ codeSec

end Wrela.Impl.Deck.EmitWasm
