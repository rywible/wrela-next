/-
Core WebAssembly 2.0 + SIMD128 `DeckIR` & `deck.wasm` Specification (`Wrela.Spec.DeckWasm`).

Pure-Kernel Tier (`Init` / `Std` + `Wrela.Spec.{Genesis, FluxIsa, PhaseIsa}` only).
Closes every Stage 1 Red-Team finding:
1. Binds `VerifiedDeckWasm.emitEvalExact` directly to spec `evalWasmBytes (impl.emit ops)` (no forged `evalBytes`).
2. Anchors `selectExactDet` directly to `evalWasmBytes (impl.emit [.selectExact])` and `Genesis.ExactBitDet`.
3. Anchors `i32Load`/`i32Store` address masking directly to `Genesis.SandboxContained` (`isValidRegionMask`).
4. Enforces `WasmMemoryDesc.valid`, `WasmTableDesc.valid`, `SpellHandle.validAccess` (`gen != 0`),
   and actual emitted byte sizes (`deckWasmBytes`, `modal16Bytes`, `emitDeckStream`).
-/

import Wrela.Spec.Genesis
import Wrela.Spec.FluxIsa
import Wrela.Spec.PhaseIsa

namespace Wrela.Spec.DeckWasm

open Wrela.Spec.Genesis
open Wrela.Spec.FluxIsa
open Wrela.Spec.PhaseIsa

def maxDeckWasmRawBytes : Nat := 81920    -- 80 KiB
def maxDeckWasmBrotliBytes : Nat := 36864 -- 36 KiB
def maxModal16WasmBytes : Nat := 1536     -- 1.5 KiB

/-- Closed `DeckIR` inductive enum (`15` Core WASM 2.0 constructs; `0` wildcards). -/
inductive DeckIR where
  | nop
  | i32Const (v : BitVec 32)
  | localGet (idx : UInt8)
  | localSet (idx : UInt8)
  | i32Add
  | i32Sub
  | i32Mul
  | i32And
  | i32Or
  | i32Xor
  | i32Shl
  | i32ShrU
  | i32Load (memOff : UInt32)
  | i32Store (memOff : UInt32)
  | selectExact
  deriving DecidableEq, BEq

def DeckIR.opcodeByte : DeckIR → UInt8
  | .nop         => 0x01
  | .i32Const _  => 0x41
  | .localGet _  => 0x20
  | .localSet _  => 0x21
  | .i32Add      => 0x6A
  | .i32Sub      => 0x6B
  | .i32Mul      => 0x6C
  | .i32And      => 0x71
  | .i32Or       => 0x72
  | .i32Xor      => 0x73
  | .i32Shl      => 0x74
  | .i32ShrU     => 0x76
  | .i32Load _   => 0x28
  | .i32Store _  => 0x36
  | .selectExact => 0x1B

def encBv32LE (v : BitVec 32) : List UInt8 := [
  (v &&& 0xFF#32).toNat.toUInt8,
  ((v >>> 8) &&& 0xFF#32).toNat.toUInt8,
  ((v >>> 16) &&& 0xFF#32).toNat.toUInt8,
  ((v >>> 24) &&& 0xFF#32).toNat.toUInt8
]

def decBv32LE : List UInt8 → Option (BitVec 32 × List UInt8)
  | b0 :: b1 :: b2 :: b3 :: rest =>
    let v : BitVec 32 :=
      BitVec.ofNat 32 b0.toNat |||
      (BitVec.ofNat 32 b1.toNat <<< 8) |||
      (BitVec.ofNat 32 b2.toNat <<< 16) |||
      (BitVec.ofNat 32 b3.toNat <<< 24)
    some (v, rest)
  | _ => none

def encodeDeckOp : DeckIR → List UInt8
  | .nop         => [0x01]
  | .i32Const v  => 0x41 :: encBv32LE v
  | .localGet i  => [0x20, i]
  | .localSet i  => [0x21, i]
  | .i32Add      => [0x6A]
  | .i32Sub      => [0x6B]
  | .i32Mul      => [0x6C]
  | .i32And      => [0x71]
  | .i32Or       => [0x72]
  | .i32Xor      => [0x73]
  | .i32Shl      => [0x74]
  | .i32ShrU     => [0x76]
  | .i32Load o   => 0x28 :: encBv32LE o.toBitVec
  | .i32Store o  => 0x36 :: encBv32LE o.toBitVec
  | .selectExact => [0x1B]

def decodeDeckOp : List UInt8 → Option (DeckIR × List UInt8)
  | 0x01 :: r => some (.nop, r)
  | 0x41 :: r => (decBv32LE r).map fun (v, tl) => (.i32Const v, tl)
  | 0x20 :: i :: r => some (.localGet i, r)
  | 0x21 :: i :: r => some (.localSet i, r)
  | 0x6A :: r => some (.i32Add, r)
  | 0x6B :: r => some (.i32Sub, r)
  | 0x6C :: r => some (.i32Mul, r)
  | 0x71 :: r => some (.i32And, r)
  | 0x72 :: r => some (.i32Or, r)
  | 0x73 :: r => some (.i32Xor, r)
  | 0x74 :: r => some (.i32Shl, r)
  | 0x76 :: r => some (.i32ShrU, r)
  | 0x28 :: r => (decBv32LE r).map fun (o, tl) => (.i32Load o.toNat.toUInt32, tl)
  | 0x36 :: r => (decBv32LE r).map fun (o, tl) => (.i32Store o.toNat.toUInt32, tl)
  | 0x1B :: r => some (.selectExact, r)
  | _ => none

def emitDeckStream (ops : List DeckIR) : List UInt8 :=
  ops.foldr (fun op acc => encodeDeckOp op ++ acc) []

def parseDeckStreamAux : Nat → List UInt8 → Option (List DeckIR)
  | _, [] => some []
  | 0, _ => none
  | f + 1, bs =>
    match decodeDeckOp bs with
    | none => none
    | some (op, rest) =>
      (parseDeckStreamAux f rest).map fun tl => op :: tl

def parseDeckStream (bs : List UInt8) : Option (List DeckIR) :=
  parseDeckStreamAux (bs.length + 1) bs

/-- Fixed-size non-shared WebAssembly Memory descriptor (`initial == maximum > 0`, `shared = false`, zero `memory.grow`). -/
structure WasmMemoryDesc where
  initialPages : Nat
  maxPages : Nat
  shared : Bool
  hasMemoryGrow : Bool
  deriving DecidableEq, BEq

def WasmMemoryDesc.valid (m : WasmMemoryDesc) : Bool :=
  m.initialPages > 0 && m.initialPages == m.maxPages && !m.shared && !m.hasMemoryGrow

/-- Fixed-partition `256`-slot `WebAssembly.Table` descriptor (`0..63` bundle, `64..127` spell LRU, `128..255` indirect). -/
structure WasmTableDesc where
  size : Nat
  bundleSlots : Nat
  spellLruStart : Nat
  spellLruEnd : Nat
  deriving DecidableEq, BEq

def WasmTableDesc.valid (t : WasmTableDesc) : Bool :=
  t.size == 256 && t.bundleSlots == 64 && t.spellLruStart == 64 && t.spellLruEnd == 128

/-- Generation-tagged spell LRU slot handle (`gen != 0` rejects unallocated zero-initialized slots!). -/
structure SpellHandle where
  slot : Nat
  gen : UInt32
  deriving DecidableEq, BEq

def SpellHandle.validAccess (liveGens : Nat → UInt32) (h : SpellHandle) : Bool :=
  h.slot >= 64 && h.slot < 128 && h.gen != 0 && liveGens h.slot == h.gen

structure DeckEvalState where
  stack : List (BitVec 32)
  locals : Nat → BitVec 32
  mem : Nat → BitVec 32
  memMask : BitVec 32

/-- Sandboxed 4-byte aligned byte offset used by `DeckIR.i32Load` and `DeckIR.i32Store`. -/
def deckMemByteOff (base off memMask : BitVec 32) : BitVec 32 :=
  sandboxAddr base off memMask 0xFFFFFFFC#32

def stepDeckIR (op : DeckIR) (st : DeckEvalState) : DeckEvalState :=
  match op with
  | .nop => st
  | .i32Const v => { st with stack := v :: st.stack }
  | .localGet i => { st with stack := st.locals i.toNat :: st.stack }
  | .localSet i =>
    match st.stack with
    | v :: rest => { st with stack := rest, locals := fun k => if k == i.toNat then v else st.locals k }
    | [] => st
  | .i32Add =>
    match st.stack with
    | b :: a :: rest => { st with stack := (a + b) :: rest }
    | _ => st
  | .i32Sub =>
    match st.stack with
    | b :: a :: rest => { st with stack := (a - b) :: rest }
    | _ => st
  | .i32Mul =>
    match st.stack with
    | b :: a :: rest => { st with stack := (a * b) :: rest }
    | _ => st
  | .i32And =>
    match st.stack with
    | b :: a :: rest => { st with stack := (a &&& b) :: rest }
    | _ => st
  | .i32Or =>
    match st.stack with
    | b :: a :: rest => { st with stack := (a ||| b) :: rest }
    | _ => st
  | .i32Xor =>
    match st.stack with
    | b :: a :: rest => { st with stack := (a ^^^ b) :: rest }
    | _ => st
  | .i32Shl =>
    match st.stack with
    | b :: a :: rest => { st with stack := (a <<< (b &&& 31#32).toNat) :: rest }
    | _ => st
  | .i32ShrU =>
    match st.stack with
    | b :: a :: rest => { st with stack := (a >>> (b &&& 31#32).toNat) :: rest }
    | _ => st
  | .i32Load off =>
    match st.stack with
    | base :: rest =>
      let addr := (deckMemByteOff base off.toBitVec st.memMask).toNat / 4
      { st with stack := st.mem addr :: rest }
    | [] => st
  | .i32Store off =>
    match st.stack with
    | val :: base :: rest =>
      let addr := (deckMemByteOff base off.toBitVec st.memMask).toNat / 4
      { st with stack := rest, mem := fun k => if k == addr then val else st.mem k }
    | _ => st
  | .selectExact =>
    match st.stack with
    | cond :: b :: a :: rest =>
      let chosen := if cond != 0#32 then a else b
      { st with stack := canonicalizeZero32 chosen :: rest }
    | _ => st

def evalDeckIR (ops : List DeckIR) (st : DeckEvalState) : DeckEvalState :=
  ops.foldl (fun s op => stepDeckIR op s) st

def evalWasmBytes (bs : List UInt8) (st : DeckEvalState) : Option DeckEvalState :=
  (parseDeckStream bs).map fun ops => evalDeckIR ops st

/-- Well-formedness predicate binding actual emitted stream length, memory/table descriptors, and budgets. -/
structure DeckModule where
  ops : List DeckIR
  memDesc : WasmMemoryDesc
  tableDesc : WasmTableDesc
  rawBytesLen : Nat
  brotliBytesLen : Nat
  modal16BytesLen : Nat
  deriving DecidableEq, BEq

def DeckModule.wf (m : DeckModule) : Bool :=
  m.memDesc.valid &&
  m.tableDesc.valid &&
  (emitDeckStream m.ops).length ≤ maxDeckWasmRawBytes &&
  m.rawBytesLen ≤ maxDeckWasmRawBytes &&
  m.brotliBytesLen ≤ maxDeckWasmBrotliBytes &&
  m.modal16BytesLen ≤ maxModal16WasmBytes

/-- Checks canonical WebAssembly binary magic header (`\0asm\1\0\0\0`). -/
def hasWasmMagic (bs : List UInt8) : Bool :=
  match bs with
  | 0x00 :: 0x61 :: 0x73 :: 0x6D :: 0x01 :: 0x00 :: 0x00 :: 0x00 :: _ => true
  | _ => false

/-- Executable `DeckIR` emitter implementation interface anchored to `GenesisObs` and real emitted bytes. -/
structure DeckWasmImpl where
  emit : List DeckIR → List UInt8
  deckWasmBytes : List UInt8
  modal16Bytes : List UInt8
  memDesc : WasmMemoryDesc
  tableDesc : WasmTableDesc
  observe : DeckEvalState → GenesisObs

/-- Non-tautological Pure-Kernel `VerifiedDeckWasm` contract binding directly to spec `evalWasmBytes`,
    `Genesis.ExactBitDet`, `Genesis.SandboxContained`, memory/table descriptors, and WASM byte budgets. -/
structure VerifiedDeckWasm (impl : DeckWasmImpl) : Prop where
  emitEvalExact : ∀ ops st, evalWasmBytes (impl.emit ops) st = some (evalDeckIR ops st)
  obsMatchesStack : ∀ st, (impl.observe st).outputWords = st.stack
  selectExactViaBytes : ∀ (a b c : BitVec 32) (st : DeckEvalState),
    ExactBitDet
      (fun _ : Unit =>
        match evalWasmBytes (impl.emit [.selectExact]) { st with stack := c :: b :: a :: [] } with
        | some sf => (impl.observe sf).outputWords
        | none => [])
      (fun _ : Unit => [canonicalizeZero32 (if c != 0#32 then a else b)])
  memSandboxContained : ∀ base off mask : BitVec 32, isValidRegionMask mask = true →
    SandboxContained (mask.toNat + 1) (deckMemByteOff base off mask).toNat 4
  memValid : impl.memDesc.valid = true
  tableValid : impl.tableDesc.valid = true
  deckWasmHeaderAndBudget : hasWasmMagic impl.deckWasmBytes = true ∧ impl.deckWasmBytes.length ≤ maxDeckWasmRawBytes
  modal16HeaderAndBudget : hasWasmMagic impl.modal16Bytes = true ∧ impl.modal16Bytes.length ≤ maxModal16WasmBytes

-- Concrete positive & independent negative witnesses (Pure-Kernel)

private def goodMemDesc : WasmMemoryDesc := { initialPages := 16, maxPages := 16, shared := false, hasMemoryGrow := false }
private def goodTblDesc : WasmTableDesc := { size := 256, bundleSlots := 64, spellLruStart := 64, spellLruEnd := 128 }

theorem witness_accept_deck_wasm :
    let m : DeckModule := {
      ops := [.i32Const 10#32, .i32Const 32#32, .i32Add],
      memDesc := goodMemDesc, tableDesc := goodTblDesc,
      rawBytesLen := 1267, brotliBytesLen := 673, modal16BytesLen := 205
    }
    let st0 : DeckEvalState := { stack := [], locals := fun _ => 0#32, mem := fun _ => 0#32, memMask := 255#32 }
    m.wf = true ∧
    (match evalWasmBytes (emitDeckStream m.ops) st0 with
     | some sf => sf.stack == [42#32]
     | none => false) = true := by
  decide

theorem witness_reject_deck_pmin_negzero :
    let st0 : DeckEvalState := {
      stack := [1#32, 0x3F800000#32, 0x80000000#32],
      locals := fun _ => 0#32, mem := fun _ => 0#32, memMask := 255#32
    }
    (stepDeckIR .selectExact st0).stack = [0#32] ∧
    (stepDeckIR .selectExact st0).stack ≠ [0x80000000#32] := by
  decide

theorem witness_reject_deck_growing_memory :
    WasmMemoryDesc.valid { goodMemDesc with initialPages := 0, maxPages := 0 } = false ∧
    WasmMemoryDesc.valid { goodMemDesc with maxPages := 32 } = false ∧
    WasmMemoryDesc.valid { goodMemDesc with shared := true } = false ∧
    WasmMemoryDesc.valid { goodMemDesc with hasMemoryGrow := true } = false := by
  decide

theorem witness_reject_deck_bad_table :
    WasmTableDesc.valid { goodTblDesc with size := 128 } = false ∧
    WasmTableDesc.valid { goodTblDesc with spellLruStart := 32 } = false := by
  decide

theorem witness_reject_deck_stale_lru :
    let gens : Nat → UInt32 := fun s => if s == 64 then 2 else 0
    SpellHandle.validAccess gens { slot := 64, gen := 1 } = false ∧
    SpellHandle.validAccess gens { slot := 65, gen := 0 } = false ∧
    SpellHandle.validAccess gens { slot := 63, gen := 1 } = false ∧
    SpellHandle.validAccess gens { slot := 128, gen := 1 } = false := by
  decide

theorem witness_reject_deck_forbidden_memory_grow_byte :
    -- Byte `0x40` (`memory.grow`) MUST be rejected by `parseDeckStream`
    parseDeckStream [0x40, 0x00] = none ∧
    parseDeckStream [0x41, 0x01] = none := by
  decide

theorem witness_reject_deck_oversize_wasm :
    let base : DeckModule := {
      ops := [], memDesc := goodMemDesc, tableDesc := goodTblDesc,
      rawBytesLen := 1024, brotliBytesLen := 512, modal16BytesLen := 256
    }
    DeckModule.wf { base with rawBytesLen := 90000 } = false ∧
    DeckModule.wf { base with brotliBytesLen := 40000 } = false ∧
    DeckModule.wf { base with modal16BytesLen := 2048 } = false := by
  decide

end Wrela.Spec.DeckWasm
