/-
Stage D Formal Core WebAssembly 2.0 Subset Operational Semantics & VM-Emitter Refinement
Specification (`Wrela.Spec.WasmSemantics`).

Pure-Kernel Tier (`Init` / `Std` + locked `Wrela.Spec.*` only; zero `Lean.*`, zero `Mathlib.*`,
zero `Float`/`Float32` `@[extern]` ops, zero `bv_decide`, zero `partial`, zero `unsafe`,
zero wildcards on closed enums).

Addresses every Stage D Red-Team Audit finding:
- Exact WASM 2.0 `u32` LEB128 32-bit overflow rejection (`shift == 28 && low >= 16`).
- Module validation: `memMinPages == memMaxPages ∈ [1, 65536]`, `flags == 0x01`, unique ASCII
  export names, bounds-checked export indices, natural load/store alignment (`align ≤ 2/3`),
  `bt == .empty` for else-less `if`, and rejection of `0x40`/`0x3F`/`0xFC`/`0xFE`.
- Exact WASM 2.0 §4.4.8 block framing & `br` unwinding: `block`/`loop`/`ifElse` execute on an
  isolated inner stack `[]`, check `WasmBlockType` arity/types on normal exit, unwind on `br 0`,
  re-enter `loop` with empty stack, enforce exact stack height on normal function exit, and
  bounds- and type-check all `local.get`/`set`/`tee`.
- Satisfiable `PhaseMemRel` (`st.pc < 2^32`) and `phaseRunRefines` (`steps : BitVec 32`),
  non-stubbable `specFluxEvalOp`, multi-offset/nested-rollback/order-independent `SIM_HASH`,
  full cursor/wrap/eviction `LRU`, full `6 x 32 B` `GpuRing.decodeWireRingCmd` + `runRing` and
  `5 x 12 B` `UiA11y.decodeUiCommitWire` checks, `"memory"`/`"tbl"` exports, `deck_abi_version`,
  `deck_init`, `modal16_render`, and `2^32` bit-exact `clamp_sample`.
-/

import Wrela.Spec.Genesis
import Wrela.Spec.PhaseIsa
import Wrela.Spec.FluxIsa
import Wrela.Spec.DeckWasm
import Wrela.Spec.SimRollback
import Wrela.Spec.GpuRing
import Wrela.Spec.UiA11y
import Wrela.Spec.AudioRing
import Wrela.Spec.LowerRefinement

namespace Wrela.Spec.WasmSemantics

open Wrela.Spec.Genesis
open Wrela.Spec.PhaseIsa
open Wrela.Spec.FluxIsa
open Wrela.Spec.DeckWasm
open Wrela.Spec.SimRollback
open Wrela.Spec.GpuRing
open Wrela.Spec.UiA11y
open Wrela.Spec.AudioRing
open Wrela.Spec.LowerRefinement

-- ============================================================================
-- Section 1: Closed Core WebAssembly 2.0 Subset AST & Memory Layout Constants
-- ============================================================================

/-- Fixed `1 MiB` (`16` pages) `deck.wasm` linear memory partition addresses. -/
def wasmMemLruGenBase     : Nat := 0x01000
def wasmMemGateBmBase     : Nat := 0x02000
def wasmMemUndoRingBase   : Nat := 0x04000
def wasmMemUndoRingCap    : Nat := 14336
def wasmMemMarkStackCap   : Nat := 4
def wasmMemSimBase        : Nat := 0x20000
def wasmMemSnapBase       : Nat := 0x30000
def wasmMemPhaseProgBase  : Nat := 0x40000 -- 4096 x u32 = 16 KiB inside SCRATCH (0x40000..0x4FFFF)
def wasmMemPhaseReg32Base : Nat := 0x44000 -- 64 x u32 = 256 B
def wasmMemPhaseReg64Base : Nat := 0x44100 -- 64 x u64 = 512 B
def wasmMemPhaseStateBase : Nat := 0x44300 -- [pc@+0, halted@+4, trapped@+8]
def wasmMemGpuRingBase    : Nat := 0xA0000
def wasmMemUiCommitBase   : Nat := 0xC0000

/-- Closed Core WASM 2.0 scalar value types (`0` wildcards). -/
inductive WasmValType where
  | i32
  | i64
  | f32
  deriving DecidableEq, BEq

/-- Closed Core WASM 2.0 structured block result types (`0` wildcards). -/
inductive WasmBlockType where
  | empty
  | val (ty : WasmValType)
  deriving DecidableEq, BEq

def WasmBlockType.resultTypes : WasmBlockType → List WasmValType
  | .empty => []
  | .val t => [t]

/-- Closed Core WASM 2.0 runtime scalar values (`f32` stored as exact 32-bit IEEE-754 pattern). -/
inductive WasmVal where
  | vI32 (v : BitVec 32)
  | vI64 (v : BitVec 64)
  | vF32 (bits : BitVec 32)
  deriving DecidableEq, BEq

def WasmVal.valType : WasmVal → WasmValType
  | .vI32 _ => .i32
  | .vI64 _ => .i64
  | .vF32 _ => .f32

def WasmValType.zeroVal : WasmValType → WasmVal
  | .i32 => .vI32 0#32
  | .i64 => .vI64 0#64
  | .f32 => .vF32 0#32

structure WasmFuncType where
  params  : List WasmValType
  results : List WasmValType
  deriving DecidableEq, BEq

/-- Closed Core WASM 2.0 export kinds (`0` wildcards). -/
inductive WasmExportKind where
  | func
  | table
  | mem
  deriving DecidableEq, BEq

structure WasmExport where
  name : String
  kind : WasmExportKind
  idx  : Nat
  deriving DecidableEq, BEq

/-- Closed Core WebAssembly 2.0 instruction subset (`0` wildcards; forbids `memory.grow`,
    `memory.size`, bulk memory `0xFC`, and threads/atomics `0xFE` by construction). -/
inductive WasmInst where
  -- Structured control flow
  | nop
  | drop
  | select
  | block (bt : WasmBlockType) (body : List WasmInst)
  | loop (bt : WasmBlockType) (body : List WasmInst)
  | ifElse (bt : WasmBlockType) (thenB elseB : List WasmInst)
  | br (depth : Nat)
  | brIf (depth : Nat)
  | ret
  | call (fnIdx : Nat)
  -- Locals
  | localGet (idx : Nat)
  | localSet (idx : Nat)
  | localTee (idx : Nat)
  -- Linear memory (little-endian, strictly bounds-checked)
  | i32Load (align off : Nat)
  | i64Load (align off : Nat)
  | i32Store (align off : Nat)
  | i64Store (align off : Nat)
  | f32Store (align off : Nat)
  -- Constants
  | i32Const (v : Int)
  | i64Const (v : Int)
  | f32Const (bits : BitVec 32)
  -- i32 comparisons & ALU
  | i32Eqz
  | i32Eq
  | i32Ne
  | i32LtS
  | i32LtU
  | i32GtS
  | i32LeU
  | i32GeU
  | i32Add
  | i32Sub
  | i32Mul
  | i32DivS
  | i32DivU
  | i32RemS
  | i32RemU
  | i32And
  | i32Or
  | i32Xor
  | i32Shl
  | i32ShrS
  | i32ShrU
  -- i64 comparisons, ALU & conversions
  | i64Eqz
  | i64Eq
  | i64LtS
  | i64Add
  | i64Sub
  | i64Mul
  | i64DivS
  | i64DivU
  | i64RemS
  | i64RemU
  | i64And
  | i64Or
  | i64Xor
  | i64Shl
  | i64ShrS
  | i64ShrU
  | i32WrapI64
  | i64ExtendI32S
  | i64ExtendI32U
  -- f32 IEEE-754 comparisons, bit ops, arithmetic & reinterprets
  | f32Eq
  | f32Lt
  | f32Gt
  | f32Abs
  | f32Neg
  | f32Sqrt
  | f32Add
  | f32Sub
  | f32Mul
  | f32Div
  | i32ReinterpretF32
  | f32ReinterpretI32

structure WasmFunc where
  typeIdx : Nat
  locals  : List WasmValType
  body    : List WasmInst

structure WasmModule where
  types        : List WasmFuncType
  funcs        : List WasmFunc
  hasTable     : Bool
  tableMin     : Nat
  tableMax     : Nat
  memMinPages  : Nat
  memMaxPages  : Nat
  exports      : List WasmExport

-- ============================================================================
-- Section 2: Core WASM 2.0 LEB128 & Binary Encoder / Decoder
-- ============================================================================

def encUleb128 (n : Nat) : List UInt8 :=
  let rec go (fuel : Nat) (v : Nat) (acc : List UInt8) : List UInt8 :=
    match fuel with
    | 0 => acc.reverse
    | f + 1 =>
      let b : UInt8 := UInt8.ofNat (v &&& 0x7F)
      let v' := v >>> 7
      if v' == 0 then (b :: acc).reverse
      else go f v' ((b ||| 0x80) :: acc)
  go 10 n []

/-- Strict WebAssembly 2.0 §5.2.2 `u32` LEB128 decoder:
    at most 5 bytes, and on the 5th byte (`shift == 28`), `low < 16` (`acc' < 2^32`). -/
def decUleb128Aux : Nat → Nat → Nat → List UInt8 → Option (Nat × List UInt8)
  | 0, _, _, _ => none
  | _, _, _, [] => none
  | f + 1, shift, acc, b :: rest =>
    let low : Nat := (b &&& 0x7F).toNat
    if (b &&& 0x80) == 0 then
      if (shift == 28 && low ≥ 16) || shift ≥ 32 then none
      else some (acc ||| (low <<< shift), rest)
    else
      if shift ≥ 28 then none
      else decUleb128Aux f (shift + 7) (acc ||| (low <<< shift)) rest

def decUleb128 (bs : List UInt8) : Option (Nat × List UInt8) :=
  decUleb128Aux 5 0 0 bs

def encSleb128 (n : Int) : List UInt8 :=
  let rec go (fuel : Nat) (v : Int) (acc : List UInt8) : List UInt8 :=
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

def decSleb128Aux (maxBits : Nat) : Nat → Nat → Int → List UInt8 → Option (Int × List UInt8)
  | 0, _, _, _ => none
  | _, _, _, [] => none
  | f + 1, shift, acc, b :: rest =>
    let low : Int := Int.ofNat (b &&& 0x7F).toNat
    let acc' : Int := acc + low * Int.ofNat (2 ^ shift)
    if (b &&& 0x80) == 0 then
      let signBit := (b &&& 0x40) != 0
      let signed := if signBit then acc' - Int.ofNat (2 ^ (shift + 7)) else acc'
      let lo : Int := -(Int.ofNat (2 ^ (maxBits - 1)))
      let hi : Int := Int.ofNat (2 ^ (maxBits - 1)) - 1
      if decide (lo ≤ signed ∧ signed ≤ hi) then some (signed, rest) else none
    else
      decSleb128Aux maxBits f (shift + 7) acc' rest

def decSleb32 (bs : List UInt8) : Option (Int × List UInt8) :=
  decSleb128Aux 32 5 0 0 bs

def decSleb64 (bs : List UInt8) : Option (Int × List UInt8) :=
  decSleb128Aux 64 10 0 0 bs

def encValType : WasmValType → UInt8
  | .i32 => 0x7F
  | .i64 => 0x7E
  | .f32 => 0x7D

def decValType : UInt8 → Option WasmValType
  | 0x7F => some .i32
  | 0x7E => some .i64
  | 0x7D => some .f32
  | _    => none

def encBlockType : WasmBlockType → UInt8
  | .empty => 0x40
  | .val t => encValType t

def decBlockType : UInt8 → Option WasmBlockType
  | 0x40 => some .empty
  | 0x7F => some (.val .i32)
  | 0x7E => some (.val .i64)
  | 0x7D => some (.val .f32)
  | _    => none

def encExportKind : WasmExportKind → UInt8
  | .func  => 0x00
  | .table => 0x01
  | .mem   => 0x02

def decExportKind : UInt8 → Option WasmExportKind
  | 0x00 => some .func
  | 0x01 => some .table
  | 0x02 => some .mem
  | _    => none

def encWasmStr (s : String) : List UInt8 :=
  let utf := s.toList.map (fun c => UInt8.ofNat (c.toNat &&& 0x7F))
  encUleb128 utf.length ++ utf

/-- Strict ASCII/UTF-8 WASM name decoder (rejects raw bytes `>= 0x80`). -/
def decWasmStr (bs : List UInt8) : Option (String × List UInt8) :=
  match decUleb128 bs with
  | none => none
  | some (len, rest) =>
    if rest.length < len then none
    else
      let raw := rest.take len
      if raw.all (fun b => decide (b.toNat < 128)) then
        let s := String.ofList (raw.map (fun b => Char.ofNat b.toNat))
        some (s, rest.drop len)
      else none

def encWasmVec (items : List (List UInt8)) : List UInt8 :=
  encUleb128 items.length ++ items.flatten

def encWasmSection (secId : UInt8) (payload : List UInt8) : List UInt8 :=
  secId :: (encUleb128 payload.length ++ payload)

mutual
def encWasmInst : WasmInst → List UInt8
  | .nop                => [0x01]
  | .drop               => [0x1A]
  | .select             => [0x1B]
  | .block bt body      => 0x02 :: encBlockType bt :: encWasmInsts body ++ [0x0B]
  | .loop bt body       => 0x03 :: encBlockType bt :: encWasmInsts body ++ [0x0B]
  | .ifElse bt tb eb    =>
    if eb.isEmpty then
      0x04 :: encBlockType bt :: encWasmInsts tb ++ [0x0B]
    else
      0x04 :: encBlockType bt :: encWasmInsts tb ++ [0x05] ++ encWasmInsts eb ++ [0x0B]
  | .br d               => 0x0C :: encUleb128 d
  | .brIf d             => 0x0D :: encUleb128 d
  | .ret                => [0x0F]
  | .call idx           => 0x10 :: encUleb128 idx
  | .localGet i         => 0x20 :: encUleb128 i
  | .localSet i         => 0x21 :: encUleb128 i
  | .localTee i         => 0x22 :: encUleb128 i
  | .i32Load al off     => 0x28 :: (encUleb128 al ++ encUleb128 off)
  | .i64Load al off     => 0x29 :: (encUleb128 al ++ encUleb128 off)
  | .i32Store al off    => 0x36 :: (encUleb128 al ++ encUleb128 off)
  | .i64Store al off    => 0x37 :: (encUleb128 al ++ encUleb128 off)
  | .f32Store al off    => 0x38 :: (encUleb128 al ++ encUleb128 off)
  | .i32Const v         => 0x41 :: encSleb128 v
  | .i64Const v         => 0x42 :: encSleb128 v
  | .f32Const bits      => 0x43 :: encBv32LE bits
  | .i32Eqz             => [0x45]
  | .i32Eq              => [0x46]
  | .i32Ne              => [0x47]
  | .i32LtS             => [0x48]
  | .i32LtU             => [0x49]
  | .i32GtS             => [0x4A]
  | .i32LeU             => [0x4D]
  | .i32GeU             => [0x4F]
  | .i64Eqz             => [0x50]
  | .i64Eq              => [0x51]
  | .i64LtS             => [0x53]
  | .f32Eq              => [0x5B]
  | .f32Lt              => [0x5D]
  | .f32Gt              => [0x5E]
  | .i32Add             => [0x6A]
  | .i32Sub             => [0x6B]
  | .i32Mul             => [0x6C]
  | .i32DivS            => [0x6D]
  | .i32DivU            => [0x6E]
  | .i32RemS            => [0x6F]
  | .i32RemU            => [0x70]
  | .i32And             => [0x71]
  | .i32Or              => [0x72]
  | .i32Xor             => [0x73]
  | .i32Shl             => [0x74]
  | .i32ShrS            => [0x75]
  | .i32ShrU            => [0x76]
  | .i64Add             => [0x7C]
  | .i64Sub             => [0x7D]
  | .i64Mul             => [0x7E]
  | .i64DivS            => [0x7F]
  | .i64DivU            => [0x80]
  | .i64RemS            => [0x81]
  | .i64RemU            => [0x82]
  | .i64And             => [0x83]
  | .i64Or              => [0x84]
  | .i64Xor             => [0x85]
  | .i64Shl             => [0x86]
  | .i64ShrS            => [0x87]
  | .i64ShrU            => [0x88]
  | .f32Abs             => [0x8B]
  | .f32Neg             => [0x8C]
  | .f32Sqrt            => [0x91]
  | .f32Add             => [0x92]
  | .f32Sub             => [0x93]
  | .f32Mul             => [0x94]
  | .f32Div             => [0x95]
  | .i32WrapI64         => [0xA7]
  | .i64ExtendI32S      => [0xAC]
  | .i64ExtendI32U      => [0xAD]
  | .i32ReinterpretF32  => [0xBC]
  | .f32ReinterpretI32  => [0xBE]

def encWasmInsts : List WasmInst → List UInt8
  | [] => []
  | i :: rest => encWasmInst i ++ encWasmInsts rest
end

def compressLocals : List WasmValType → List (Nat × WasmValType)
  | [] => []
  | t :: rest =>
    match compressLocals rest with
    | (n, t') :: tl => if t == t' then (n + 1, t) :: tl else (1, t) :: (n, t') :: tl
    | [] => [(1, t)]

/-- Encodes a complete Core WebAssembly 2.0 `WasmModule` into canonical binary bytes. -/
def encodeWasmModule (m : WasmModule) : List UInt8 :=
  let magic : List UInt8 := [0x00, 0x61, 0x73, 0x6D, 0x01, 0x00, 0x00, 0x00]
  let typeSec := encWasmSection 1 (encWasmVec (m.types.map fun ft =>
    0x60 :: (encUleb128 ft.params.length ++ ft.params.map encValType ++
             encUleb128 ft.results.length ++ ft.results.map encValType)))
  let funcSec := encWasmSection 3 (encWasmVec (m.funcs.map fun f => encUleb128 f.typeIdx))
  let tableSec :=
    if m.hasTable then
      encWasmSection 4 (encWasmVec [[0x70, 0x01] ++ encUleb128 m.tableMin ++ encUleb128 m.tableMax])
    else []
  let memSec := encWasmSection 5 (encWasmVec [[0x01] ++ encUleb128 m.memMinPages ++ encUleb128 m.memMaxPages])
  let expSec := encWasmSection 7 (encWasmVec (m.exports.map fun e =>
    encWasmStr e.name ++ [encExportKind e.kind] ++ encUleb128 e.idx))
  let codeSec := encWasmSection 10 (encWasmVec (m.funcs.map fun f =>
    let locGroups := compressLocals f.locals
    let locVec := encWasmVec (locGroups.map fun (cnt, ty) => encUleb128 cnt ++ [encValType ty])
    let full := locVec ++ encWasmInsts f.body ++ [0x0B]
    encUleb128 full.length ++ full))
  magic ++ typeSec ++ funcSec ++ tableSec ++ memSec ++ expSec ++ codeSec

/-- Decodes Core WASM 2.0 instructions until `0x0B` (`end`) or `0x05` (`else`).
    Enforces WASM 2.0 §3.3.5 natural alignment (`align ≤ 2` for 32-bit, `align ≤ 3` for 64-bit),
    WASM 2.0 §3.3.8 (`bt == .empty` on else-less `if`), and rejects `0x40`/`0x3F`/`0xFC`/`0xFE`. -/
def decWasmExprAux : Nat → List UInt8 → List WasmInst → Option (List WasmInst × Bool × List UInt8)
  | 0, _, _ => none
  | _, [], _ => none
  | f + 1, b :: rest, acc =>
    if b == 0x0B then some (acc.reverse, false, rest)
    else if b == 0x05 then some (acc.reverse, true, rest)
    else if b == 0x02 then
      match rest with
      | btB :: r1 =>
        match decBlockType btB with
        | none => none
        | some bt =>
          match decWasmExprAux f r1 [] with
          | some (body, false, r2) => decWasmExprAux f r2 (.block bt body :: acc)
          | some (_, true, _) | none => none
      | [] => none
    else if b == 0x03 then
      match rest with
      | btB :: r1 =>
        match decBlockType btB with
        | none => none
        | some bt =>
          match decWasmExprAux f r1 [] with
          | some (body, false, r2) => decWasmExprAux f r2 (.loop bt body :: acc)
          | some (_, true, _) | none => none
      | [] => none
    else if b == 0x04 then
      match rest with
      | btB :: r1 =>
        match decBlockType btB with
        | none => none
        | some bt =>
          match decWasmExprAux f r1 [] with
          | none => none
          | some (tb, false, r2) =>
            match bt with
            | .empty => decWasmExprAux f r2 (.ifElse .empty tb [] :: acc)
            | .val _ => none -- WASM 2.0 §3.3.8: valued `if` MUST have an `else` branch!
          | some (tb, true, r2) =>
            match decWasmExprAux f r2 [] with
            | some (eb, false, r3) => decWasmExprAux f r3 (.ifElse bt tb eb :: acc)
            | some (_, true, _) | none => none
      | [] => none
    else
      let single : Option (WasmInst × List UInt8) :=
        match b with
        | 0x01 => some (.nop, rest)
        | 0x1A => some (.drop, rest)
        | 0x1B => some (.select, rest)
        | 0x0C => (decUleb128 rest).map fun (d, r) => (.br d, r)
        | 0x0D => (decUleb128 rest).map fun (d, r) => (.brIf d, r)
        | 0x0F => some (.ret, rest)
        | 0x10 => (decUleb128 rest).map fun (idx, r) => (.call idx, r)
        | 0x20 => (decUleb128 rest).map fun (i, r) => (.localGet i, r)
        | 0x21 => (decUleb128 rest).map fun (i, r) => (.localSet i, r)
        | 0x22 => (decUleb128 rest).map fun (i, r) => (.localTee i, r)
        | 0x28 =>
          match decUleb128 rest with
          | some (al, r1) => if al ≤ 2 then (decUleb128 r1).map fun (off, r2) => (.i32Load al off, r2) else none
          | none => none
        | 0x29 =>
          match decUleb128 rest with
          | some (al, r1) => if al ≤ 3 then (decUleb128 r1).map fun (off, r2) => (.i64Load al off, r2) else none
          | none => none
        | 0x36 =>
          match decUleb128 rest with
          | some (al, r1) => if al ≤ 2 then (decUleb128 r1).map fun (off, r2) => (.i32Store al off, r2) else none
          | none => none
        | 0x37 =>
          match decUleb128 rest with
          | some (al, r1) => if al ≤ 3 then (decUleb128 r1).map fun (off, r2) => (.i64Store al off, r2) else none
          | none => none
        | 0x38 =>
          match decUleb128 rest with
          | some (al, r1) => if al ≤ 2 then (decUleb128 r1).map fun (off, r2) => (.f32Store al off, r2) else none
          | none => none
        | 0x41 => (decSleb32 rest).map fun (v, r) => (.i32Const v, r)
        | 0x42 => (decSleb64 rest).map fun (v, r) => (.i64Const v, r)
        | 0x43 => (decBv32LE rest).map fun (bits, r) => (.f32Const bits, r)
        | 0x45 => some (.i32Eqz, rest)
        | 0x46 => some (.i32Eq, rest)
        | 0x47 => some (.i32Ne, rest)
        | 0x48 => some (.i32LtS, rest)
        | 0x49 => some (.i32LtU, rest)
        | 0x4A => some (.i32GtS, rest)
        | 0x4D => some (.i32LeU, rest)
        | 0x4F => some (.i32GeU, rest)
        | 0x50 => some (.i64Eqz, rest)
        | 0x51 => some (.i64Eq, rest)
        | 0x53 => some (.i64LtS, rest)
        | 0x5B => some (.f32Eq, rest)
        | 0x5D => some (.f32Lt, rest)
        | 0x5E => some (.f32Gt, rest)
        | 0x6A => some (.i32Add, rest)
        | 0x6B => some (.i32Sub, rest)
        | 0x6C => some (.i32Mul, rest)
        | 0x6D => some (.i32DivS, rest)
        | 0x6E => some (.i32DivU, rest)
        | 0x6F => some (.i32RemS, rest)
        | 0x70 => some (.i32RemU, rest)
        | 0x71 => some (.i32And, rest)
        | 0x72 => some (.i32Or, rest)
        | 0x73 => some (.i32Xor, rest)
        | 0x74 => some (.i32Shl, rest)
        | 0x75 => some (.i32ShrS, rest)
        | 0x76 => some (.i32ShrU, rest)
        | 0x7C => some (.i64Add, rest)
        | 0x7D => some (.i64Sub, rest)
        | 0x7E => some (.i64Mul, rest)
        | 0x7F => some (.i64DivS, rest)
        | 0x80 => some (.i64DivU, rest)
        | 0x81 => some (.i64RemS, rest)
        | 0x82 => some (.i64RemU, rest)
        | 0x83 => some (.i64And, rest)
        | 0x84 => some (.i64Or, rest)
        | 0x85 => some (.i64Xor, rest)
        | 0x86 => some (.i64Shl, rest)
        | 0x87 => some (.i64ShrS, rest)
        | 0x88 => some (.i64ShrU, rest)
        | 0x8B => some (.f32Abs, rest)
        | 0x8C => some (.f32Neg, rest)
        | 0x91 => some (.f32Sqrt, rest)
        | 0x92 => some (.f32Add, rest)
        | 0x93 => some (.f32Sub, rest)
        | 0x94 => some (.f32Mul, rest)
        | 0x95 => some (.f32Div, rest)
        | 0xA7 => some (.i32WrapI64, rest)
        | 0xAC => some (.i64ExtendI32S, rest)
        | 0xAD => some (.i64ExtendI32U, rest)
        | 0xBC => some (.i32ReinterpretF32, rest)
        | 0xBE => some (.f32ReinterpretI32, rest)
        | _ => none
      match single with
      | none => none
      | some (inst, r1) => decWasmExprAux f r1 (inst :: acc)

def decExactList {α : Type} (dec : List UInt8 → Option (α × List UInt8)) :
    Nat → List UInt8 → Option (List α × List UInt8)
  | 0, bs => some ([], bs)
  | n + 1, bs =>
    match dec bs with
    | none => none
    | some (x, r1) =>
      match decExactList dec n r1 with
      | none => none
      | some (xs, r2) => some (x :: xs, r2)

def decVec {α : Type} (dec : List UInt8 → Option (α × List UInt8)) (bs : List UInt8) :
    Option (List α × List UInt8) :=
  match decUleb128 bs with
  | none => none
  | some (n, rest) => decExactList dec n rest

def decValTypeItem : List UInt8 → Option (WasmValType × List UInt8)
  | b :: rest => (decValType b).map fun t => (t, rest)
  | [] => none

def decFuncTypeItem : List UInt8 → Option (WasmFuncType × List UInt8)
  | 0x60 :: r0 =>
    match decVec decValTypeItem r0 with
    | none => none
    | some (ps, r1) =>
      match decVec decValTypeItem r1 with
      | none => none
      | some (rs, r2) => some ({ params := ps, results := rs }, r2)
  | _ => none

def decExportItem (bs : List UInt8) : Option (WasmExport × List UInt8) :=
  match decWasmStr bs with
  | none => none
  | some (nm, r1) =>
    match r1 with
    | kB :: r2 =>
      match decExportKind kB with
      | none => none
      | some kind =>
        match decUleb128 r2 with
        | none => none
        | some (idx, r3) => some ({ name := nm, kind := kind, idx := idx }, r3)
    | [] => none

def decLocalGroup (bs : List UInt8) : Option (List WasmValType × List UInt8) :=
  match decUleb128 bs with
  | none => none
  | some (cnt, r1) =>
    if cnt > 256 then none
    else
      match r1 with
      | tB :: r2 => (decValType tB).map fun t => (List.replicate cnt t, r2)
      | [] => none

def decCodeBodyItem (bs : List UInt8) : Option ((List WasmValType × List WasmInst) × List UInt8) :=
  match decUleb128 bs with
  | none => none
  | some (sz, rest) =>
    if rest.length < sz then none
    else
      let bodyBytes := rest.take sz
      let after := rest.drop sz
      match decVec decLocalGroup bodyBytes with
      | none => none
      | some (locGroups, r1) =>
        match decWasmExprAux (r1.length + 1) r1 [] with
        | some (insts, false, []) => some ((locGroups.flatten, insts), after)
        | some (_, false, _ :: _) | some (_, true, _) | none => none

def decSectionWithId (expectedId : UInt8) (bs : List UInt8) : Option (List UInt8 × List UInt8) :=
  match bs with
  | sid :: r0 =>
    if sid != expectedId then none
    else
      match decUleb128 r0 with
      | none => none
      | some (len, r1) =>
        if r1.length < len then none
        else some (r1.take len, r1.drop len)
  | [] => none

def wasmExportsValid (exports : List WasmExport) (numFuncs : Nat) (hasTbl : Bool) : Bool :=
  let rec noDupNames : List String → Bool
    | [] => true
    | n :: ns => !ns.contains n && noDupNames ns
  let idxOk (e : WasmExport) : Bool :=
    match e.kind with
    | .func  => decide (e.idx < numFuncs)
    | .table => hasTbl && e.idx == 0
    | .mem   => e.idx == 0
  noDupNames (exports.map WasmExport.name) && exports.all idxOk

/-- Complete Core WebAssembly 2.0 binary module decoder enforcing:
    - Exact `\0asm\1\0\0\0` magic header & canonical section order
    - Fixed non-shared Memory (`flags = 0x01`, `1 ≤ minPages == maxPages ≤ 65536`)
    - Fixed-size funcref Table when present (`elemType = 0x70`, `flags = 0x01`, `0 < min == max`)
    - Unique ASCII export names & bounds-checked export indices (`§3.4.10`)
    - Exact `funcs.length == bodies.length`, valid `typeIdx`, zero trailing bytes, zero forbidden ops. -/
def decodeWasmModule (bs : List UInt8) : Option WasmModule :=
  match bs with
  | 0x00 :: 0x61 :: 0x73 :: 0x6D :: 0x01 :: 0x00 :: 0x00 :: 0x00 :: r0 =>
    match decSectionWithId 1 r0 with
    | none => none
    | some (typePay, r1) =>
      match decVec decFuncTypeItem typePay with
      | some (types, []) =>
        match decSectionWithId 3 r1 with
        | none => none
        | some (funcPay, r2) =>
          match decVec decUleb128 funcPay with
          | some (typeIdxs, []) =>
            let tblParse : Option (Bool × Nat × Nat × List UInt8) :=
              match r2 with
              | 4 :: _ =>
                match decSectionWithId 4 r2 with
                | none => none
                | some (tblPay, r3) =>
                  match tblPay with
                  | 0x01 :: 0x70 :: 0x01 :: rT =>
                    match decUleb128 rT with
                    | some (tMin, rT1) =>
                      match decUleb128 rT1 with
                      | some (tMax, []) =>
                        if tMin > 0 && tMin == tMax then some (true, tMin, tMax, r3) else none
                      | some (_, _ :: _) | none => none
                    | none => none
                  | _ => none
              | _ => some (false, 0, 0, r2)
            match tblParse with
            | none => none
            | some (hasTbl, tMin, tMax, r3) =>
              match decSectionWithId 5 r3 with
              | none => none
              | some (memPay, r4) =>
                match memPay with
                | 0x01 :: 0x01 :: rM =>
                  match decUleb128 rM with
                  | some (mMin, rM1) =>
                    match decUleb128 rM1 with
                    | some (mMax, []) =>
                      if mMin == 0 || mMin != mMax || mMin > 65536 then none
                      else
                        match decSectionWithId 7 r4 with
                        | none => none
                        | some (expPay, r5) =>
                          match decVec decExportItem expPay with
                          | some (exports, []) =>
                            match decSectionWithId 10 r5 with
                            | none => none
                            | some (codePay, []) =>
                              match decVec decCodeBodyItem codePay with
                              | some (bodies, []) =>
                                if typeIdxs.length != bodies.length then none
                                else if !typeIdxs.all (fun ti => decide (ti < types.length)) then none
                                else if !wasmExportsValid exports typeIdxs.length hasTbl then none
                                else
                                  let funcs := (typeIdxs.zip bodies).map fun (ti, (locs, body)) =>
                                    { typeIdx := ti, locals := locs, body := body : WasmFunc }
                                  some {
                                    types := types, funcs := funcs,
                                    hasTable := hasTbl, tableMin := tMin, tableMax := tMax,
                                    memMinPages := mMin, memMaxPages := mMax,
                                    exports := exports
                                  }
                              | some (_, _ :: _) | none => none
                            | some (_, _ :: _) => none
                          | some (_, _ :: _) | none => none
                    | some (_, _ :: _) | none => none
                  | none => none
                | _ => none
          | some (_, _ :: _) | none => none
      | some (_, _ :: _) | none => none
  | _ => none

-- ============================================================================
-- Section 2b: Core WebAssembly 2.0 §3.3 / Appendix A.2 Static Validator
-- ============================================================================

/-- Pops expected type `ty` from static stack (`none` = WASM 2.0 Appendix A.2 `Unknown`). -/
def popStaticTy (ty : WasmValType) (st : List (Option WasmValType)) (unr : Bool) :
    Option (List (Option WasmValType)) :=
  match st with
  | some t :: rest => if t == ty then some rest else none
  | none :: rest => some rest
  | [] => if unr then some [] else none

def popStaticTysAux : List WasmValType → List (Option WasmValType) → Bool →
    Option (List (Option WasmValType))
  | [], st, _ => some st
  | t :: rest, st, unr =>
    match popStaticTy t st unr with
    | none => none
    | some st' => popStaticTysAux rest st' unr

def popStaticTys (tys : List WasmValType) (st : List (Option WasmValType)) (unr : Bool) :
    Option (List (Option WasmValType)) :=
  popStaticTysAux tys.reverse st unr

/-- WASM 2.0 Appendix A.2 `pop_ctrl`: leftover concrete/Unknown values at block end are ALWAYS
    invalid (`rem.isEmpty`, even when `unr == true`, matching V8 `WebAssembly.validate`). -/
def checkStaticEnd (expected : List WasmValType) (st : List (Option WasmValType)) (unr : Bool) : Bool :=
  match popStaticTys expected st unr with
  | none => false
  | some rem => rem.isEmpty

def blockResultTys : WasmBlockType → List WasmValType
  | .empty => []
  | .val t => [t]

def pushConcreteTys (tys : List WasmValType) (st : List (Option WasmValType)) :
    List (Option WasmValType) :=
  tys.reverse.map some ++ st

/-- Exact static operand signature `(poppedParams, pushedResults)` for non-control/non-indexed `WasmInst`. -/
def wasmSimpleOpSig (hasMem : Bool) : WasmInst → Option (List WasmValType × List WasmValType)
  | .nop => some ([], [])
  | .i32Load _ _ => if hasMem then some ([.i32], [.i32]) else none
  | .i64Load _ _ => if hasMem then some ([.i32], [.i64]) else none
  | .i32Store _ _ => if hasMem then some ([.i32, .i32], []) else none
  | .i64Store _ _ => if hasMem then some ([.i32, .i64], []) else none
  | .f32Store _ _ => if hasMem then some ([.i32, .f32], []) else none
  | .i32Const _ => some ([], [.i32])
  | .i64Const _ => some ([], [.i64])
  | .f32Const _ => some ([], [.f32])
  | .i32Eqz => some ([.i32], [.i32])
  | .i32Eq | .i32Ne | .i32LtS | .i32LtU | .i32GtS | .i32LeU | .i32GeU =>
    some ([.i32, .i32], [.i32])
  | .i64Eqz => some ([.i64], [.i32])
  | .i64Eq | .i64LtS => some ([.i64, .i64], [.i32])
  | .f32Eq | .f32Lt | .f32Gt => some ([.f32, .f32], [.i32])
  | .i32Add | .i32Sub | .i32Mul | .i32DivS | .i32DivU | .i32RemS | .i32RemU
  | .i32And | .i32Or | .i32Xor | .i32Shl | .i32ShrS | .i32ShrU => some ([.i32, .i32], [.i32])
  | .i64Add | .i64Sub | .i64Mul | .i64DivS | .i64DivU | .i64RemS | .i64RemU
  | .i64And | .i64Or | .i64Xor | .i64Shl | .i64ShrS | .i64ShrU => some ([.i64, .i64], [.i64])
  | .f32Abs | .f32Neg | .f32Sqrt => some ([.f32], [.f32])
  | .f32Add | .f32Sub | .f32Mul | .f32Div => some ([.f32, .f32], [.f32])
  | .i32WrapI64 => some ([.i64], [.i32])
  | .i64ExtendI32S | .i64ExtendI32U => some ([.i32], [.i64])
  | .i32ReinterpretF32 => some ([.f32], [.i32])
  | .f32ReinterpretI32 => some ([.i32], [.f32])
  | .block _ _ | .loop _ _ | .ifElse _ _ _
  | .br _ | .brIf _ | .ret | .call _ | .drop | .select
  | .localGet _ | .localSet _ | .localTee _ => none

mutual
/-- Structurally recursive Core WASM 2.0 §3.3 / Appendix A.2 instruction validator across ALL live & dead branches. -/
def checkWasmInstStatic (types : List WasmFuncType) (funcs : List WasmFunc)
    (localTys : List WasmValType) (retTys : List WasmValType) (hasMem : Bool)
    (labels : List (List WasmValType)) (st : List (Option WasmValType)) (unr : Bool)
    (inst : WasmInst) : Option (List (Option WasmValType) × Bool) :=
  match inst with
  | .block bt body =>
    let res := blockResultTys bt
    match checkWasmInstsStatic types funcs localTys retTys hasMem (res :: labels) [] false body with
    | none => none
    | some (endSt, endUnr) =>
      if checkStaticEnd res endSt endUnr then some (pushConcreteTys res st, unr) else none
  | .loop bt body =>
    let res := blockResultTys bt
    match checkWasmInstsStatic types funcs localTys retTys hasMem ([] :: labels) [] false body with
    | none => none
    | some (endSt, endUnr) =>
      if checkStaticEnd res endSt endUnr then some (pushConcreteTys res st, unr) else none
  | .ifElse bt tb eb =>
    match popStaticTy .i32 st unr with
    | none => none
    | some st1 =>
      let res := blockResultTys bt
      match checkWasmInstsStatic types funcs localTys retTys hasMem (res :: labels) [] false tb,
            checkWasmInstsStatic types funcs localTys retTys hasMem (res :: labels) [] false eb with
      | some (tSt, tUnr), some (eSt, eUnr) =>
        if checkStaticEnd res tSt tUnr && checkStaticEnd res eSt eUnr then
          some (pushConcreteTys res st1, unr)
        else none
      | none, none | none, some _ | some _, none => none
  | .br d =>
    match labels[d]? with
    | none => none
    | some lTys =>
      match popStaticTys lTys st unr with
      | none => none
      | some _ => some ([], true)
  | .brIf d =>
    match popStaticTy .i32 st unr with
    | none => none
    | some st1 =>
      match labels[d]? with
      | none => none
      | some lTys =>
        match popStaticTys lTys st1 unr with
        | none => none
        | some st2 => some (pushConcreteTys lTys st2, unr)
  | .ret =>
    match popStaticTys retTys st unr with
    | none => none
    | some _ => some ([], true)
  | .call fnIdx =>
    match funcs[fnIdx]? with
    | none => none
    | some fn =>
      match types[fn.typeIdx]? with
      | none => none
      | some ft =>
        match popStaticTys ft.params st unr with
        | none => none
        | some st1 => some (pushConcreteTys ft.results st1, unr)
  | .drop =>
    match st with
    | _ :: rest => some (rest, unr)
    | [] => if unr then some ([], true) else none
  | .select =>
    match popStaticTy .i32 st unr with
    | none => none
    | some st1 =>
      match st1 with
      | some t2 :: some t1 :: rest => if t1 == t2 then some (some t1 :: rest, unr) else none
      | some t2 :: none :: rest => some (some t2 :: rest, unr)
      | none :: some t1 :: rest => some (some t1 :: rest, unr)
      | none :: none :: rest => some (none :: rest, unr)
      | [ot] => if unr then some ([ot], true) else none
      | [] => if unr then some ([none], true) else none
  | .localGet i =>
    match localTys[i]? with
    | none => none
    | some t => some (some t :: st, unr)
  | .localSet i =>
    match localTys[i]? with
    | none => none
    | some t =>
      match popStaticTy t st unr with
      | none => none
      | some st1 => some (st1, unr)
  | .localTee i =>
    match localTys[i]? with
    | none => none
    | some t =>
      match popStaticTy t st unr with
      | none => none
      | some st1 => some (some t :: st1, unr)
  | .nop | .i32Load _ _ | .i64Load _ _
  | .i32Store _ _ | .i64Store _ _ | .f32Store _ _
  | .i32Const _ | .i64Const _ | .f32Const _
  | .i32Eqz | .i32Eq | .i32Ne | .i32LtS | .i32LtU | .i32GtS | .i32LeU | .i32GeU
  | .i64Eqz | .i64Eq | .i64LtS
  | .f32Eq | .f32Lt | .f32Gt
  | .i32Add | .i32Sub | .i32Mul | .i32DivS | .i32DivU | .i32RemS | .i32RemU
  | .i32And | .i32Or | .i32Xor | .i32Shl | .i32ShrS | .i32ShrU
  | .i64Add | .i64Sub | .i64Mul | .i64DivS | .i64DivU | .i64RemS | .i64RemU
  | .i64And | .i64Or | .i64Xor | .i64Shl | .i64ShrS | .i64ShrU
  | .f32Abs | .f32Neg | .f32Sqrt | .f32Add | .f32Sub | .f32Mul | .f32Div
  | .i32WrapI64 | .i64ExtendI32S | .i64ExtendI32U
  | .i32ReinterpretF32 | .f32ReinterpretI32 =>
    match wasmSimpleOpSig hasMem inst with
    | none => none
    | some (ps, rs) =>
      match popStaticTys ps st unr with
      | none => none
      | some st1 => some (pushConcreteTys rs st1, unr)

def checkWasmInstsStatic (types : List WasmFuncType) (funcs : List WasmFunc)
    (localTys : List WasmValType) (retTys : List WasmValType) (hasMem : Bool)
    (labels : List (List WasmValType)) (st : List (Option WasmValType)) (unr : Bool) :
    List WasmInst → Option (List (Option WasmValType) × Bool)
  | [] => some (st, unr)
  | i :: rest =>
    match checkWasmInstStatic types funcs localTys retTys hasMem labels st unr i with
    | none => none
    | some (st', unr') =>
      checkWasmInstsStatic types funcs localTys retTys hasMem labels st' unr' rest
end

/-- Core WebAssembly 2.0 §3.3/§3.4 static module validator: validates EVERY function (including
    uncalled functions and dead branches) for local bounds, call bounds, branch label bounds,
    and operand stack typing! -/
def validateWasmModule (mod : WasmModule) : Bool :=
  let hasMem := mod.memMinPages > 0
  wasmExportsValid mod.exports mod.funcs.length mod.hasTable &&
  mod.funcs.all fun fn =>
    match mod.types[fn.typeIdx]? with
    | none => false
    | some ft =>
      let locTys := ft.params ++ fn.locals
      match checkWasmInstsStatic mod.types mod.funcs locTys ft.results hasMem [ft.results] [] false fn.body with
      | none => false
      | some (endSt, endUnr) => checkStaticEnd ft.results endSt endUnr

-- ============================================================================
-- Section 3: Exact IEEE-754 `f32` Bit Predicates, `specFluxEvalOp`, & Linear Memory
-- ============================================================================

def f32IsNaNBits (b : BitVec 32) : Bool :=
  ((b >>> 23) &&& 0xFF#32) == 0xFF#32 && (b &&& 0x7FFFFF#32) != 0#32

def f32IsZeroBits (b : BitVec 32) : Bool :=
  (b &&& 0x7FFFFFFF#32) == 0#32

def f32OrderKey (b : BitVec 32) : Int :=
  if f32IsZeroBits b then 0
  else
    let mag : Int := Int.ofNat (b &&& 0x7FFFFFFF#32).toNat
    if (b >>> 31) == 1#32 then -mag else mag

def f32EqBits (a b : BitVec 32) : Bool :=
  !f32IsNaNBits a && !f32IsNaNBits b && (a == b || (f32IsZeroBits a && f32IsZeroBits b))

def f32LtBits (a b : BitVec 32) : Bool :=
  !f32IsNaNBits a && !f32IsNaNBits b && decide (f32OrderKey a < f32OrderKey b)

def f32GtBits (a b : BitVec 32) : Bool :=
  !f32IsNaNBits a && !f32IsNaNBits b && decide (f32OrderKey a > f32OrderKey b)

def f32AbsBits (a : BitVec 32) : BitVec 32 := a &&& 0x7FFFFFFF#32
def f32NegBits (a : BitVec 32) : BitVec 32 := a ^^^ 0x80000000#32

/-- Exact IEEE-754 `f32` NaN/±Inf/`-0.0` sanitizer matching `deck.wasm` `deck_flux_eval_op`. -/
def wasmSanitizeF32 (bits : BitVec 32) : BitVec 32 :=
  let absBits := bits &&& 0x7FFFFFFF#32
  if absBits ≥ 0x7F800000#32 || absBits == 0#32 then 0#32 else bits

/-- Exact IEEE-754 `f32` `[-1.0, 1.0]` finite sample clamp matching `AudioRing` & `modal16.wasm`. -/
def clampAudioSampleF32 (bits : BitVec 32) : BitVec 32 :=
  let absBits := bits &&& 0x7FFFFFFF#32
  if absBits ≥ 0x7F800000#32 || absBits == 0#32 then 0#32
  else if f32GtBits bits 0x3F800000#32 then 0x3F800000#32
  else if f32LtBits bits 0xBF800000#32 then 0xBF800000#32
  else bits

/-- Closed enum for parameterized `f32` arithmetic ops (keeps spec 100% Pure-Kernel, zero `Float`). -/
inductive WasmF32ArithOp where
  | add
  | sub
  | mul
  | div
  | sqrt
  deriving DecidableEq, BEq

abbrev F32ArithOracle := WasmF32ArithOp → BitVec 32 → BitVec 32 → BitVec 32

def defaultF32Oracle : F32ArithOracle := fun op _ _ =>
  match op with | .add | .sub | .mul | .div | .sqrt => 0#32

/-- Exact functional specification of `deck_flux_eval_op(a, b, opCode)` across all `9` modeled
    opcodes (`1..4, 6..10`) + default passthrough + NaN/±Inf/`-0.0` canonicalization. -/
def specFluxEvalOp (f32Op : F32ArithOracle) (a b opCode : BitVec 32) : BitVec 32 :=
  let raw : BitVec 32 :=
    if opCode == 1#32 then f32Op .add a b
    else if opCode == 2#32 then f32Op .sub a b
    else if opCode == 3#32 then f32Op .mul a b
    else if opCode == 4#32 then if f32EqBits b 0#32 then 0#32 else f32Op .div a b
    else if opCode == 6#32 then if f32LtBits a b then a else b
    else if opCode == 7#32 then if f32GtBits a b then a else b
    else if opCode == 8#32 then f32AbsBits a
    else if opCode == 9#32 then f32NegBits a
    else if opCode == 10#32 then f32Op .sqrt (if f32GtBits a 0#32 then a else 0#32) 0#32
    else a
  wasmSanitizeF32 raw

/-- Bounded byte-addressable Core WASM 2.0 linear memory (`pages * 65536` bytes). -/
structure WasmMem where
  pages : Nat
  bytes : Nat → UInt8

def emptyWasmMem (pages : Nat) : WasmMem :=
  { pages := pages, bytes := fun _ => 0 }

def wasmMemByteSize (m : WasmMem) : Nat := m.pages * 65536

def wasmReadBytes (m : WasmMem) (base len : Nat) : List UInt8 :=
  (List.range len).map fun i => m.bytes (base + i)

def wasmReadU32LE (m : WasmMem) (addr : Nat) : Option (BitVec 32) :=
  if addr + 4 ≤ wasmMemByteSize m then
    let b0 := BitVec.ofNat 32 (m.bytes addr).toNat
    let b1 := BitVec.ofNat 32 (m.bytes (addr + 1)).toNat
    let b2 := BitVec.ofNat 32 (m.bytes (addr + 2)).toNat
    let b3 := BitVec.ofNat 32 (m.bytes (addr + 3)).toNat
    some (b0 ||| (b1 <<< 8) ||| (b2 <<< 16) ||| (b3 <<< 24))
  else none

def wasmWriteU32LE (m : WasmMem) (addr : Nat) (v : BitVec 32) : Option WasmMem :=
  if addr + 4 ≤ wasmMemByteSize m then
    let b0 : UInt8 := (v &&& 0xFF#32).toNat.toUInt8
    let b1 : UInt8 := ((v >>> 8) &&& 0xFF#32).toNat.toUInt8
    let b2 : UInt8 := ((v >>> 16) &&& 0xFF#32).toNat.toUInt8
    let b3 : UInt8 := ((v >>> 24) &&& 0xFF#32).toNat.toUInt8
    some {
      pages := m.pages,
      bytes := fun i =>
        if i == addr then b0
        else if i == addr + 1 then b1
        else if i == addr + 2 then b2
        else if i == addr + 3 then b3
        else m.bytes i
    }
  else none

def wasmReadU64LE (m : WasmMem) (addr : Nat) : Option (BitVec 64) :=
  if addr + 8 ≤ wasmMemByteSize m then
    match wasmReadU32LE m addr, wasmReadU32LE m (addr + 4) with
    | some lo, some hi => some (lo.zeroExtend 64 ||| (hi.zeroExtend 64 <<< 32))
    | _, _ => none
  else none

def wasmWriteU64LE (m : WasmMem) (addr : Nat) (v : BitVec 64) : Option WasmMem :=
  if addr + 8 ≤ wasmMemByteSize m then
    let lo : BitVec 32 := v.truncate 32
    let hi : BitVec 32 := (v >>> 32).truncate 32
    match wasmWriteU32LE m addr lo with
    | some m1 => wasmWriteU32LE m1 (addr + 4) hi
    | none => none
  else none

-- ============================================================================
-- Section 4: Core WASM 2.0 Fuel-Indexed Operational Semantics (Exact Framing)
-- ============================================================================

inductive WasmExecOutcome where
  | ok (stack : List WasmVal) (locals : List WasmVal) (mem : WasmMem)
  | br (depth : Nat) (stack : List WasmVal) (locals : List WasmVal) (mem : WasmMem)
  | ret (stack : List WasmVal) (mem : WasmMem)
  | trap
  | outOfFuel

inductive WasmCallRes where
  | ok (results : List WasmVal) (mem : WasmMem)
  | trap
  | outOfFuel

def popArgs : Nat → List WasmVal → Option (List WasmVal × List WasmVal)
  | 0, st => some ([], st)
  | n + 1, v :: rest =>
    match popArgs n rest with
    | some (xs, rem) => some (xs ++ [v], rem)
    | none => none
  | _ + 1, [] => none

def checkValTypes : List WasmVal → List WasmValType → Bool
  | [], [] => true
  | v :: vs, t :: ts => (v.valType == t) && checkValTypes vs ts
  | [], _ :: _ | _ :: _, [] => false

def popI32 : List WasmVal → Option (BitVec 32 × List WasmVal)
  | .vI32 v :: rest => some (v, rest)
  | .vI64 _ :: _ | .vF32 _ :: _ | [] => none

def popI64 : List WasmVal → Option (BitVec 64 × List WasmVal)
  | .vI64 v :: rest => some (v, rest)
  | .vI32 _ :: _ | .vF32 _ :: _ | [] => none

def popF32 : List WasmVal → Option (BitVec 32 × List WasmVal)
  | .vF32 v :: rest => some (v, rest)
  | .vI32 _ :: _ | .vI64 _ :: _ | [] => none

/-- Checks exact inner stack match against `WasmBlockType` on normal block/loop/if fallthrough. -/
def checkBlockExitExact (bt : WasmBlockType) (innerStack : List WasmVal) : Option (List WasmVal) :=
  match bt with
  | .empty =>
    match innerStack with
    | [] => some []
    | _ :: _ => none
  | .val t =>
    match innerStack with
    | [v] => if v.valType == t then some [v] else none
    | [] | _ :: _ :: _ => none

/-- Unwinds inner stack to `WasmBlockType` arity on `br 0` targeting `block` or `ifElse`. -/
def unwindBlockTarget (bt : WasmBlockType) (innerStack : List WasmVal) : Option (List WasmVal) :=
  match bt with
  | .empty => some []
  | .val t =>
    match innerStack with
    | v :: _ => if v.valType == t then some [v] else none
    | [] => none

def wasmStepInst (mod : WasmModule) (f32Op : F32ArithOracle) (localTys : List WasmValType) :
    Nat → WasmInst → List WasmVal → List WasmVal → WasmMem → WasmExecOutcome
  | 0, _, _, _, _ => .outOfFuel
  | fuel + 1, inst, stack, locals, mem =>
    match inst with
    | .nop => .ok stack locals mem
    | .drop =>
      match stack with
      | _ :: rest => .ok rest locals mem
      | [] => .trap
    | .select =>
      match popI32 stack with
      | some (c, v2 :: v1 :: rest) =>
        if v1.valType == v2.valType then
          .ok ((if c != 0#32 then v1 else v2) :: rest) locals mem
        else .trap
      | some (_, []) | some (_, [_]) | none => .trap
    | .block bt body =>
      -- WASM 2.0 §4.4.8: isolated inner stack `[]`; exact check on `.ok`, unwind on `.br 0`
      match wasmEvalInsts mod f32Op localTys fuel body [] locals mem with
      | .ok s' l' m' =>
        match checkBlockExitExact bt s' with
        | some outV => .ok (outV ++ stack) l' m'
        | none => .trap
      | .br 0 s' l' m' =>
        match unwindBlockTarget bt s' with
        | some outV => .ok (outV ++ stack) l' m'
        | none => .trap
      | .br (d + 1) s' l' m' => .br d s' l' m'
      | .ret s' m' => .ret s' m'
      | .trap => .trap
      | .outOfFuel => .outOfFuel
    | .loop bt body =>
      -- WASM 2.0 §4.4.8: isolated inner stack `[]`; `.br 0` unwinds to loop arity `0` and re-enters!
      match wasmEvalInsts mod f32Op localTys fuel body [] locals mem with
      | .ok s' l' m' =>
        match checkBlockExitExact bt s' with
        | some outV => .ok (outV ++ stack) l' m'
        | none => .trap
      | .br 0 _ l' m' => wasmStepInst mod f32Op localTys fuel (.loop bt body) stack l' m'
      | .br (d + 1) s' l' m' => .br d s' l' m'
      | .ret s' m' => .ret s' m'
      | .trap => .trap
      | .outOfFuel => .outOfFuel
    | .ifElse bt tb eb =>
      match popI32 stack with
      | none => .trap
      | some (c, rest) =>
        let branch := if c != 0#32 then tb else eb
        match wasmEvalInsts mod f32Op localTys fuel branch [] locals mem with
        | .ok s' l' m' =>
          match checkBlockExitExact bt s' with
          | some outV => .ok (outV ++ rest) l' m'
          | none => .trap
        | .br 0 s' l' m' =>
          match unwindBlockTarget bt s' with
          | some outV => .ok (outV ++ rest) l' m'
          | none => .trap
        | .br (d + 1) s' l' m' => .br d s' l' m'
        | .ret s' m' => .ret s' m'
        | .trap => .trap
        | .outOfFuel => .outOfFuel
    | .br d => .br d stack locals mem
    | .brIf d =>
      match popI32 stack with
      | some (c, rest) => if c != 0#32 then .br d rest locals mem else .ok rest locals mem
      | none => .trap
    | .ret => .ret stack mem
    | .call fnIdx =>
      match mod.funcs[fnIdx]? with
      | none => .trap
      | some fn =>
        match mod.types[fn.typeIdx]? with
        | none => .trap
        | some ft =>
          match popArgs ft.params.length stack with
          | none => .trap
          | some (args, remStack) =>
            if !checkValTypes args ft.params then .trap
            else
              let calleeLocTys := ft.params ++ fn.locals
              let calleeLocs := args ++ fn.locals.map WasmValType.zeroVal
              let finishExact (outSt : List WasmVal) (m' : WasmMem) : WasmExecOutcome :=
                if outSt.length == ft.results.length && checkValTypes outSt.reverse ft.results then
                  .ok (outSt ++ remStack) locals m'
                else .trap
              let finishUnwind (outSt : List WasmVal) (m' : WasmMem) : WasmExecOutcome :=
                match popArgs ft.results.length outSt with
                | none => .trap
                | some (resVals, _) =>
                  if checkValTypes resVals ft.results then
                    .ok (resVals.reverse ++ remStack) locals m'
                  else .trap
              match wasmEvalInsts mod f32Op calleeLocTys fuel fn.body [] calleeLocs mem with
              | .ok s' _ m' => finishExact s' m'
              | .br 0 s' _ m' => finishUnwind s' m'
              | .br (_ + 1) _ _ _ => .trap
              | .ret s' m' => finishUnwind s' m'
              | .trap => .trap
              | .outOfFuel => .outOfFuel
    | .localGet i =>
      match locals[i]? with
      | some v => .ok (v :: stack) locals mem
      | none => .trap
    | .localSet i =>
      match stack, localTys[i]? with
      | v :: rest, some ty =>
        if v.valType == ty then .ok rest (locals.set i v) mem else .trap
      | _, _ => .trap
    | .localTee i =>
      match stack, localTys[i]? with
      | v :: rest, some ty =>
        if v.valType == ty then .ok (v :: rest) (locals.set i v) mem else .trap
      | _, _ => .trap
    | .i32Load _ off =>
      match popI32 stack with
      | some (base, rest) =>
        match wasmReadU32LE mem (base.toNat + off) with
        | some v => .ok (.vI32 v :: rest) locals mem
        | none => .trap
      | none => .trap
    | .i64Load _ off =>
      match popI32 stack with
      | some (base, rest) =>
        match wasmReadU64LE mem (base.toNat + off) with
        | some v => .ok (.vI64 v :: rest) locals mem
        | none => .trap
      | none => .trap
    | .i32Store _ off =>
      match popI32 stack with
      | some (v, r1) =>
        match popI32 r1 with
        | some (base, rest) =>
          match wasmWriteU32LE mem (base.toNat + off) v with
          | some m' => .ok rest locals m'
          | none => .trap
        | none => .trap
      | none => .trap
    | .i64Store _ off =>
      match popI64 stack with
      | some (v, r1) =>
        match popI32 r1 with
        | some (base, rest) =>
          match wasmWriteU64LE mem (base.toNat + off) v with
          | some m' => .ok rest locals m'
          | none => .trap
        | none => .trap
      | none => .trap
    | .f32Store _ off =>
      match popF32 stack with
      | some (v, r1) =>
        match popI32 r1 with
        | some (base, rest) =>
          match wasmWriteU32LE mem (base.toNat + off) v with
          | some m' => .ok rest locals m'
          | none => .trap
        | none => .trap
      | none => .trap
    | .i32Const v => .ok (.vI32 (BitVec.ofInt 32 v) :: stack) locals mem
    | .i64Const v => .ok (.vI64 (BitVec.ofInt 64 v) :: stack) locals mem
    | .f32Const bits => .ok (.vF32 bits :: stack) locals mem
    | .i32Eqz =>
      match popI32 stack with
      | some (a, rest) => .ok (.vI32 (if a == 0#32 then 1#32 else 0#32) :: rest) locals mem
      | none => .trap
    | .i32Eq =>
      match popI32 stack with
      | some (b, r1) => match popI32 r1 with | some (a, rest) => .ok (.vI32 (if a == b then 1#32 else 0#32) :: rest) locals mem | none => .trap
      | none => .trap
    | .i32Ne =>
      match popI32 stack with
      | some (b, r1) => match popI32 r1 with | some (a, rest) => .ok (.vI32 (if a != b then 1#32 else 0#32) :: rest) locals mem | none => .trap
      | none => .trap
    | .i32LtS =>
      match popI32 stack with
      | some (b, r1) => match popI32 r1 with | some (a, rest) => .ok (.vI32 (if BitVec.slt a b then 1#32 else 0#32) :: rest) locals mem | none => .trap
      | none => .trap
    | .i32LtU =>
      match popI32 stack with
      | some (b, r1) => match popI32 r1 with | some (a, rest) => .ok (.vI32 (if a < b then 1#32 else 0#32) :: rest) locals mem | none => .trap
      | none => .trap
    | .i32GtS =>
      match popI32 stack with
      | some (b, r1) => match popI32 r1 with | some (a, rest) => .ok (.vI32 (if BitVec.slt b a then 1#32 else 0#32) :: rest) locals mem | none => .trap
      | none => .trap
    | .i32LeU =>
      match popI32 stack with
      | some (b, r1) => match popI32 r1 with | some (a, rest) => .ok (.vI32 (if a ≤ b then 1#32 else 0#32) :: rest) locals mem | none => .trap
      | none => .trap
    | .i32GeU =>
      match popI32 stack with
      | some (b, r1) => match popI32 r1 with | some (a, rest) => .ok (.vI32 (if b ≤ a then 1#32 else 0#32) :: rest) locals mem | none => .trap
      | none => .trap
    | .i32Add =>
      match popI32 stack with
      | some (b, r1) => match popI32 r1 with | some (a, rest) => .ok (.vI32 (a + b) :: rest) locals mem | none => .trap
      | none => .trap
    | .i32Sub =>
      match popI32 stack with
      | some (b, r1) => match popI32 r1 with | some (a, rest) => .ok (.vI32 (a - b) :: rest) locals mem | none => .trap
      | none => .trap
    | .i32Mul =>
      match popI32 stack with
      | some (b, r1) => match popI32 r1 with | some (a, rest) => .ok (.vI32 (a * b) :: rest) locals mem | none => .trap
      | none => .trap
    | .i32DivS =>
      match popI32 stack with
      | some (b, r1) =>
        match popI32 r1 with
        | some (a, rest) =>
          if b == 0#32 || (a == 0x80000000#32 && b == 0xFFFFFFFF#32) then .trap
          else .ok (.vI32 (BitVec.sdiv a b) :: rest) locals mem
        | none => .trap
      | none => .trap
    | .i32DivU =>
      match popI32 stack with
      | some (b, r1) =>
        match popI32 r1 with
        | some (a, rest) => if b == 0#32 then .trap else .ok (.vI32 (a / b) :: rest) locals mem
        | none => .trap
      | none => .trap
    | .i32RemS =>
      match popI32 stack with
      | some (b, r1) =>
        match popI32 r1 with
        | some (a, rest) =>
          if b == 0#32 then .trap
          else if a == 0x80000000#32 && b == 0xFFFFFFFF#32 then .ok (.vI32 0#32 :: rest) locals mem
          else .ok (.vI32 (BitVec.srem a b) :: rest) locals mem
        | none => .trap
      | none => .trap
    | .i32RemU =>
      match popI32 stack with
      | some (b, r1) =>
        match popI32 r1 with
        | some (a, rest) => if b == 0#32 then .trap else .ok (.vI32 (a % b) :: rest) locals mem
        | none => .trap
      | none => .trap
    | .i32And =>
      match popI32 stack with
      | some (b, r1) => match popI32 r1 with | some (a, rest) => .ok (.vI32 (a &&& b) :: rest) locals mem | none => .trap
      | none => .trap
    | .i32Or =>
      match popI32 stack with
      | some (b, r1) => match popI32 r1 with | some (a, rest) => .ok (.vI32 (a ||| b) :: rest) locals mem | none => .trap
      | none => .trap
    | .i32Xor =>
      match popI32 stack with
      | some (b, r1) => match popI32 r1 with | some (a, rest) => .ok (.vI32 (a ^^^ b) :: rest) locals mem | none => .trap
      | none => .trap
    | .i32Shl =>
      match popI32 stack with
      | some (b, r1) => match popI32 r1 with | some (a, rest) => .ok (.vI32 (a <<< (b.toNat % 32)) :: rest) locals mem | none => .trap
      | none => .trap
    | .i32ShrS =>
      match popI32 stack with
      | some (b, r1) => match popI32 r1 with | some (a, rest) => .ok (.vI32 (BitVec.sshiftRight a (b.toNat % 32)) :: rest) locals mem | none => .trap
      | none => .trap
    | .i32ShrU =>
      match popI32 stack with
      | some (b, r1) => match popI32 r1 with | some (a, rest) => .ok (.vI32 (a >>> (b.toNat % 32)) :: rest) locals mem | none => .trap
      | none => .trap
    | .i64Eqz =>
      match popI64 stack with
      | some (a, rest) => .ok (.vI32 (if a == 0#64 then 1#32 else 0#32) :: rest) locals mem
      | none => .trap
    | .i64Eq =>
      match popI64 stack with
      | some (b, r1) => match popI64 r1 with | some (a, rest) => .ok (.vI32 (if a == b then 1#32 else 0#32) :: rest) locals mem | none => .trap
      | none => .trap
    | .i64LtS =>
      match popI64 stack with
      | some (b, r1) => match popI64 r1 with | some (a, rest) => .ok (.vI32 (if BitVec.slt a b then 1#32 else 0#32) :: rest) locals mem | none => .trap
      | none => .trap
    | .i64Add =>
      match popI64 stack with
      | some (b, r1) => match popI64 r1 with | some (a, rest) => .ok (.vI64 (a + b) :: rest) locals mem | none => .trap
      | none => .trap
    | .i64Sub =>
      match popI64 stack with
      | some (b, r1) => match popI64 r1 with | some (a, rest) => .ok (.vI64 (a - b) :: rest) locals mem | none => .trap
      | none => .trap
    | .i64Mul =>
      match popI64 stack with
      | some (b, r1) => match popI64 r1 with | some (a, rest) => .ok (.vI64 (a * b) :: rest) locals mem | none => .trap
      | none => .trap
    | .i64DivS =>
      match popI64 stack with
      | some (b, r1) =>
        match popI64 r1 with
        | some (a, rest) =>
          if b == 0#64 || (a == 0x8000000000000000#64 && b == 0xFFFFFFFFFFFFFFFF#64) then .trap
          else .ok (.vI64 (BitVec.sdiv a b) :: rest) locals mem
        | none => .trap
      | none => .trap
    | .i64DivU =>
      match popI64 stack with
      | some (b, r1) =>
        match popI64 r1 with
        | some (a, rest) => if b == 0#64 then .trap else .ok (.vI64 (a / b) :: rest) locals mem
        | none => .trap
      | none => .trap
    | .i64RemS =>
      match popI64 stack with
      | some (b, r1) =>
        match popI64 r1 with
        | some (a, rest) =>
          if b == 0#64 then .trap
          else if a == 0x8000000000000000#64 && b == 0xFFFFFFFFFFFFFFFF#64 then .ok (.vI64 0#64 :: rest) locals mem
          else .ok (.vI64 (BitVec.srem a b) :: rest) locals mem
        | none => .trap
      | none => .trap
    | .i64RemU =>
      match popI64 stack with
      | some (b, r1) =>
        match popI64 r1 with
        | some (a, rest) => if b == 0#64 then .trap else .ok (.vI64 (a % b) :: rest) locals mem
        | none => .trap
      | none => .trap
    | .i64And =>
      match popI64 stack with
      | some (b, r1) => match popI64 r1 with | some (a, rest) => .ok (.vI64 (a &&& b) :: rest) locals mem | none => .trap
      | none => .trap
    | .i64Or =>
      match popI64 stack with
      | some (b, r1) => match popI64 r1 with | some (a, rest) => .ok (.vI64 (a ||| b) :: rest) locals mem | none => .trap
      | none => .trap
    | .i64Xor =>
      match popI64 stack with
      | some (b, r1) => match popI64 r1 with | some (a, rest) => .ok (.vI64 (a ^^^ b) :: rest) locals mem | none => .trap
      | none => .trap
    | .i64Shl =>
      match popI64 stack with
      | some (b, r1) => match popI64 r1 with | some (a, rest) => .ok (.vI64 (a <<< (b.toNat % 64)) :: rest) locals mem | none => .trap
      | none => .trap
    | .i64ShrS =>
      match popI64 stack with
      | some (b, r1) => match popI64 r1 with | some (a, rest) => .ok (.vI64 (BitVec.sshiftRight a (b.toNat % 64)) :: rest) locals mem | none => .trap
      | none => .trap
    | .i64ShrU =>
      match popI64 stack with
      | some (b, r1) => match popI64 r1 with | some (a, rest) => .ok (.vI64 (a >>> (b.toNat % 64)) :: rest) locals mem | none => .trap
      | none => .trap
    | .i32WrapI64 =>
      match popI64 stack with
      | some (a, rest) => .ok (.vI32 (a.truncate 32) :: rest) locals mem
      | none => .trap
    | .i64ExtendI32S =>
      match popI32 stack with
      | some (a, rest) => .ok (.vI64 (BitVec.signExtend 64 a) :: rest) locals mem
      | none => .trap
    | .i64ExtendI32U =>
      match popI32 stack with
      | some (a, rest) => .ok (.vI64 (a.zeroExtend 64) :: rest) locals mem
      | none => .trap
    | .f32Eq =>
      match popF32 stack with
      | some (b, r1) => match popF32 r1 with | some (a, rest) => .ok (.vI32 (if f32EqBits a b then 1#32 else 0#32) :: rest) locals mem | none => .trap
      | none => .trap
    | .f32Lt =>
      match popF32 stack with
      | some (b, r1) => match popF32 r1 with | some (a, rest) => .ok (.vI32 (if f32LtBits a b then 1#32 else 0#32) :: rest) locals mem | none => .trap
      | none => .trap
    | .f32Gt =>
      match popF32 stack with
      | some (b, r1) => match popF32 r1 with | some (a, rest) => .ok (.vI32 (if f32GtBits a b then 1#32 else 0#32) :: rest) locals mem | none => .trap
      | none => .trap
    | .f32Abs =>
      match popF32 stack with
      | some (a, rest) => .ok (.vF32 (f32AbsBits a) :: rest) locals mem
      | none => .trap
    | .f32Neg =>
      match popF32 stack with
      | some (a, rest) => .ok (.vF32 (f32NegBits a) :: rest) locals mem
      | none => .trap
    | .f32Sqrt =>
      match popF32 stack with
      | some (a, rest) => .ok (.vF32 (f32Op .sqrt a 0#32) :: rest) locals mem
      | none => .trap
    | .f32Add =>
      match popF32 stack with
      | some (b, r1) => match popF32 r1 with | some (a, rest) => .ok (.vF32 (f32Op .add a b) :: rest) locals mem | none => .trap
      | none => .trap
    | .f32Sub =>
      match popF32 stack with
      | some (b, r1) => match popF32 r1 with | some (a, rest) => .ok (.vF32 (f32Op .sub a b) :: rest) locals mem | none => .trap
      | none => .trap
    | .f32Mul =>
      match popF32 stack with
      | some (b, r1) => match popF32 r1 with | some (a, rest) => .ok (.vF32 (f32Op .mul a b) :: rest) locals mem | none => .trap
      | none => .trap
    | .f32Div =>
      match popF32 stack with
      | some (b, r1) => match popF32 r1 with | some (a, rest) => .ok (.vF32 (f32Op .div a b) :: rest) locals mem | none => .trap
      | none => .trap
    | .i32ReinterpretF32 =>
      match popF32 stack with
      | some (a, rest) => .ok (.vI32 a :: rest) locals mem
      | none => .trap
    | .f32ReinterpretI32 =>
      match popI32 stack with
      | some (a, rest) => .ok (.vF32 a :: rest) locals mem
      | none => .trap

where
  wasmEvalInsts (mod : WasmModule) (f32Op : F32ArithOracle) (localTys : List WasmValType) :
      Nat → List WasmInst → List WasmVal → List WasmVal → WasmMem → WasmExecOutcome
    | _, [], stack, locals, mem => .ok stack locals mem
    | 0, _ :: _, _, _, _ => .outOfFuel
    | fuel + 1, i :: rest, stack, locals, mem =>
      match wasmStepInst mod f32Op localTys fuel i stack locals mem with
      | .ok s' l' m' => wasmEvalInsts mod f32Op localTys fuel rest s' l' m'
      | .br d s' l' m' => .br d s' l' m'
      | .ret s' m' => .ret s' m'
      | .trap => .trap
      | .outOfFuel => .outOfFuel

def findExportFunc (mod : WasmModule) (name : String) : Option Nat :=
  match mod.exports.find? (fun e => e.kind == .func && e.name == name) with
  | some e => some e.idx
  | none => none

def hasExport (mod : WasmModule) (name : String) (kind : WasmExportKind) (idx : Nat) : Bool :=
  mod.exports.any (fun e => e.name == name && e.kind == kind && e.idx == idx)

/-- Calls an exported function by name on a decoded `WasmModule` with exact WASM 2.0 framing. -/
def evalWasmCall (mod : WasmModule) (fnName : String) (args : List WasmVal) (mem : WasmMem)
    (fuel : Nat) (f32Op : F32ArithOracle := defaultF32Oracle) : WasmCallRes :=
  match findExportFunc mod fnName with
  | none => .trap
  | some fnIdx =>
    match mod.funcs[fnIdx]? with
    | none => .trap
    | some fn =>
      match mod.types[fn.typeIdx]? with
      | none => .trap
      | some ft =>
        if !checkValTypes args ft.params then .trap
        else
          let locTys := ft.params ++ fn.locals
          let locs := args ++ fn.locals.map WasmValType.zeroVal
          let finishExact (outSt : List WasmVal) (m' : WasmMem) : WasmCallRes :=
            if outSt.length == ft.results.length && checkValTypes outSt.reverse ft.results then
              .ok outSt.reverse m'
            else .trap
          let finishUnwind (outSt : List WasmVal) (m' : WasmMem) : WasmCallRes :=
            match popArgs ft.results.length outSt with
            | none => .trap
            | some (resVals, _) =>
              if checkValTypes resVals ft.results then .ok resVals m' else .trap
          match wasmStepInst.wasmEvalInsts mod f32Op locTys fuel fn.body [] locs mem with
          | .ok s' _ m' => finishExact s' m'
          | .br 0 s' _ m' => finishUnwind s' m'
          | .br (_ + 1) _ _ _ => .trap
          | .ret s' m' => finishUnwind s' m'
          | .trap => .trap
          | .outOfFuel => .outOfFuel

/-- Calls an exported function directly on raw WebAssembly 2.0 binary bytes via `decodeWasmModule`. -/
def evalWasmBytesCall (bs : List UInt8) (fnName : String) (args : List WasmVal) (mem : WasmMem)
    (fuel : Nat) (f32Op : F32ArithOracle := defaultF32Oracle) : WasmCallRes :=
  match decodeWasmModule bs with
  | none => .trap
  | some mod => evalWasmCall mod fnName args mem fuel f32Op

-- ============================================================================
-- Section 5: `PhaseIsa` ↔ `deck.wasm` Relation & Non-Stubbable `VerifiedWasmSemantics`
-- ============================================================================

/-- Memory relation binding a `PhaseIsa` stream `words` + `PhaseExecState` `st` inside
    `deck.wasm`'s `SCRATCH` partition (`0x40000..0x4430C`), with `st.pc < 2^32`. -/
def PhaseMemRel (mem : WasmMem) (words : List (BitVec 32)) (st : PhaseExecState) : Prop :=
  mem.pages = 16 ∧
  words.length ≤ 4096 ∧
  st.pc < 4294967296 ∧
  st.regs32.length = 64 ∧
  st.regs64.length = 64 ∧
  (∀ i, i < words.length → wasmReadU32LE mem (wasmMemPhaseProgBase + i * 4) = some (words.getD i 0#32)) ∧
  (∀ r, r < 64 → wasmReadU32LE mem (wasmMemPhaseReg32Base + r * 4) = some (reg32Get st.regs32 r)) ∧
  (∀ r, r < 64 → wasmReadU64LE mem (wasmMemPhaseReg64Base + r * 8) = some (reg64Get st.regs64 r)) ∧
  wasmReadU32LE mem wasmMemPhaseStateBase = some (BitVec.ofNat 32 st.pc) ∧
  wasmReadU32LE mem (wasmMemPhaseStateBase + 4) = some (if st.halted then 1#32 else 0#32) ∧
  wasmReadU32LE mem (wasmMemPhaseStateBase + 8) = some (if st.trapped then 1#32 else 0#32)

/-- Decodes all `6 x 32 B` `WireRingCmd` records emitted by `deck_tick_render` into `MEM_GPU_RING_BASE`. -/
def decodeSixGpuRingCmds (m : WasmMem) : Option (List (RingOp × WireRingCmd)) :=
  let rec go : Nat → Option (List (RingOp × WireRingCmd))
    | 0 => some []
    | k + 1 =>
      match go k, decodeWireRingCmd (wasmReadBytes m (wasmMemGpuRingBase + k * 32) 32) with
      | some prev, some pair => some (prev ++ [pair])
      | none, none | none, some _ | some _, none => none
  go 6

/-- Decodes all `5 x 12 B` `UI_COMMIT` ARIA records emitted by `deck_tick_render` into `MEM_UI_COMMIT_BASE + 16`. -/
def decodeFiveUiCommits (m : WasmMem) : Option (List (UiOp × WireUiCommit)) :=
  let rec go : Nat → Option (List (UiOp × WireUiCommit))
    | 0 => some []
    | k + 1 =>
      match go k, decodeUiCommitWire (wasmReadBytes m (wasmMemUiCommitBase + 16 + k * 12) 12) with
      | some prev, some pair => some (prev ++ [pair])
      | none, none | none, some _ | some _, none => none
  go 5

def distinctNonZeroNodeIds : List UInt32 → Bool
  | [] => true
  | id :: rest => (id != 0) && !rest.contains id && distinctNonZeroNodeIds rest

/-- Production WASM VM emitter implementation interface bound directly to emitted bytes & AST. -/
structure WasmEmitterImpl where
  deckAst          : WasmModule
  modal16Ast       : WasmModule
  deckWasmBytes    : List UInt8
  modal16WasmBytes : List UInt8

/-- Non-vacuous, non-stubbable Stage D Pure-Kernel WASM VM-Emitter Refinement contract (`0` wildcards). -/
structure VerifiedWasmSemantics (impl : WasmEmitterImpl) : Prop where
  /-- 1. Both `web/deck.wasm` and `web/modal16.wasm` are genuinely compiled from structured AST. -/
  deckBuiltFromAst    : impl.deckWasmBytes = encodeWasmModule impl.deckAst
  modal16BuiltFromAst : impl.modal16WasmBytes = encodeWasmModule impl.modal16Ast
  /-- 2. Both emitted binaries decode cleanly within budgets with required `"memory"`/`"tbl"` exports. -/
  deckDecodesClean :
    decodeWasmModule impl.deckWasmBytes = some impl.deckAst ∧
    validateWasmModule impl.deckAst = true ∧
    impl.deckAst.memMinPages = 16 ∧ impl.deckAst.memMaxPages = 16 ∧
    impl.deckAst.hasTable = true ∧ impl.deckAst.tableMin = 256 ∧ impl.deckAst.tableMax = 256 ∧
    hasExport impl.deckAst "memory" .mem 0 = true ∧
    hasExport impl.deckAst "tbl" .table 0 = true ∧
    impl.deckWasmBytes.length ≤ maxDeckWasmRawBytes
  modal16DecodesClean :
    decodeWasmModule impl.modal16WasmBytes = some impl.modal16Ast ∧
    validateWasmModule impl.modal16Ast = true ∧
    impl.modal16Ast.memMinPages = 1 ∧ impl.modal16Ast.memMaxPages = 1 ∧
    hasExport impl.modal16Ast "memory" .mem 0 = true ∧
    impl.modal16WasmBytes.length ≤ maxModal16WasmBytes
  /-- 3. ABI version & universally quantified clean re-initialization across ALL `SIM` offsets
         (zeroes every `SIM` slot, `SIM_HASH`, `undoTop`, `markDepth`, `lruCursor`, `ringCount`,
         `uiCount`, `snapSaved`). -/
  abiVersionAndInit :
    ∀ (off val : BitVec 32),
      ∃ fuel mD1 mD2 mD3 mD4 mInit hTmp,
        evalWasmBytesCall impl.deckWasmBytes "deck_abi_version" [] (emptyWasmMem 16) fuel =
          .ok [.vI32 1#32] (emptyWasmMem 16) ∧
        evalWasmBytesCall impl.deckWasmBytes "deck_sim_write32" [.vI32 off, .vI32 val] (emptyWasmMem 16) fuel =
          .ok [.vI32 (off &&& 0xFFFC#32)] mD1 ∧
        evalWasmBytesCall impl.deckWasmBytes "deck_sim_mark" [] mD1 fuel = .ok [.vI32 1#32] mD2 ∧
        evalWasmBytesCall impl.deckWasmBytes "deck_lru_alloc" [] mD2 fuel = .ok [.vI32 hTmp] mD3 ∧
        evalWasmBytesCall impl.deckWasmBytes "deck_tick_render" [.vI32 21#32, .vI32 0#32, .vI32 1#32] mD3 fuel =
          .ok [.vI32 6#32] mD4 ∧
        evalWasmBytesCall impl.deckWasmBytes "deck_init" [] mD4 fuel = .ok [.vI32 0#32] mInit ∧
        evalWasmBytesCall impl.deckWasmBytes "deck_sim_read32" [.vI32 off] mInit fuel = .ok [.vI32 0#32] mInit ∧
        evalWasmBytesCall impl.deckWasmBytes "deck_sim_read32" [.vI32 0#32] mInit fuel = .ok [.vI32 0#32] mInit ∧
        evalWasmBytesCall impl.deckWasmBytes "deck_sim_hash_lo" [] mInit fuel = .ok [.vI64 0#64] mInit ∧
        evalWasmBytesCall impl.deckWasmBytes "deck_sim_hash_hi" [] mInit fuel = .ok [.vI64 0#64] mInit ∧
        wasmReadU32LE mInit 0 = some 0#32 ∧
        wasmReadU32LE mInit 4 = some 0#32 ∧
        wasmReadU64LE mInit 8 = some 0#64 ∧
        wasmReadU64LE mInit 16 = some 0#64 ∧
        wasmReadU32LE mInit 24 = some 0#32 ∧
        wasmReadU32LE mInit 28 = some 0#32 ∧
        wasmReadU32LE mInit 32 = some 0#32 ∧
        wasmReadU32LE mInit 36 = some 0#32
  /-- 4. Full `PhaseIsa` VM Refinement (`deck_phase_run`) over `steps : BitVec 32` (`< 2^32`,
         satisfiable!) and any `words` (`length ≤ 4096`) + `PhaseExecState` in `SCRATCH`. -/
  phaseRunRefines :
    ∀ (words : List (BitVec 32)) (st : PhaseExecState) (mem : WasmMem) (steps : BitVec 32),
      PhaseMemRel mem words st →
      ∃ fuel mem',
        evalWasmBytesCall impl.deckWasmBytes "deck_phase_run"
          [.vI32 (BitVec.ofNat 32 words.length), .vI32 steps] mem fuel =
          .ok [.vI32 (if (evalPhaseStream words steps.toNat st).halted && !(evalPhaseStream words steps.toNat st).trapped then 1#32 else 0#32)] mem' ∧
        PhaseMemRel mem' words (evalPhaseStream words steps.toNat st) ∧
        (∀ addr, addr < wasmMemPhaseReg32Base ∨ addr ≥ wasmMemPhaseStateBase + 12 →
          mem'.bytes addr = mem.bytes addr)
  /-- 5. Exhaustive `2^64` trap-free signed division & remainder refinement. -/
  phaseDivRemExact :
    ∀ (a b : BitVec 32) (mem : WasmMem),
      mem.pages = 16 →
      ∃ fuel,
        evalWasmBytesCall impl.deckWasmBytes "deck_phase_div_s32" [.vI32 a, .vI32 b] mem fuel =
          .ok [.vI32 (trapFreeDivS32 a b)] mem ∧
        evalWasmBytesCall impl.deckWasmBytes "deck_phase_rem_s32" [.vI32 a, .vI32 b] mem fuel =
          .ok [.vI32 (trapFreeRemS32 a b)] mem
  /-- 6. Non-stubbable `SIM` sandboxing, multi-offset isolation, canonical order-independent XOR-128
         `SIM_HASH`, overwrite idempotence, and full out-of-partition memory preservation. -/
  simMultiOffsetAndCanonicalHash :
    ∀ (off1 off2 val1 val2 : BitVec 32),
      (off1 &&& 0xFFFC#32) ≠ (off2 &&& 0xFFFC#32) →
      SandboxContained 65536 (off1 &&& 0xFFFC#32).toNat 4 ∧
      ∃ fuel mA1 mA2 mB1 mB2 mOv1 mOv2 mDir hLoA hHiA hLoOv hHiOv,
        -- Path A: write(off1, val1) then write(off2, val2)
        evalWasmBytesCall impl.deckWasmBytes "deck_sim_write32" [.vI32 off1, .vI32 val1] (emptyWasmMem 16) fuel =
          .ok [.vI32 (off1 &&& 0xFFFC#32)] mA1 ∧
        evalWasmBytesCall impl.deckWasmBytes "deck_sim_write32" [.vI32 off2, .vI32 val2] mA1 fuel =
          .ok [.vI32 (off2 &&& 0xFFFC#32)] mA2 ∧
        evalWasmBytesCall impl.deckWasmBytes "deck_sim_read32" [.vI32 off1] mA2 fuel = .ok [.vI32 val1] mA2 ∧
        evalWasmBytesCall impl.deckWasmBytes "deck_sim_read32" [.vI32 off2] mA2 fuel = .ok [.vI32 val2] mA2 ∧
        evalWasmBytesCall impl.deckWasmBytes "deck_sim_hash_lo" [] mA2 fuel = .ok [.vI64 hLoA] mA2 ∧
        evalWasmBytesCall impl.deckWasmBytes "deck_sim_hash_hi" [] mA2 fuel = .ok [.vI64 hHiA] mA2 ∧
        -- Path B: reversed write order produces IDENTICAL 128-bit SIM_HASH!
        evalWasmBytesCall impl.deckWasmBytes "deck_sim_write32" [.vI32 off2, .vI32 val2] (emptyWasmMem 16) fuel =
          .ok [.vI32 (off2 &&& 0xFFFC#32)] mB1 ∧
        evalWasmBytesCall impl.deckWasmBytes "deck_sim_write32" [.vI32 off1, .vI32 val1] mB1 fuel =
          .ok [.vI32 (off1 &&& 0xFFFC#32)] mB2 ∧
        evalWasmBytesCall impl.deckWasmBytes "deck_sim_hash_lo" [] mB2 fuel = .ok [.vI64 hLoA] mB2 ∧
        evalWasmBytesCall impl.deckWasmBytes "deck_sim_hash_hi" [] mB2 fuel = .ok [.vI64 hHiA] mB2 ∧
        -- Overwrite idempotence: write(off1, val1); write(off1, val2) == write(off1, val2) hash
        evalWasmBytesCall impl.deckWasmBytes "deck_sim_write32" [.vI32 off1, .vI32 val1] (emptyWasmMem 16) fuel =
          .ok [.vI32 (off1 &&& 0xFFFC#32)] mOv1 ∧
        evalWasmBytesCall impl.deckWasmBytes "deck_sim_write32" [.vI32 off1, .vI32 val2] mOv1 fuel =
          .ok [.vI32 (off1 &&& 0xFFFC#32)] mOv2 ∧
        evalWasmBytesCall impl.deckWasmBytes "deck_sim_write32" [.vI32 off1, .vI32 val2] (emptyWasmMem 16) fuel =
          .ok [.vI32 (off1 &&& 0xFFFC#32)] mDir ∧
        evalWasmBytesCall impl.deckWasmBytes "deck_sim_hash_lo" [] mOv2 fuel = .ok [.vI64 hLoOv] mOv2 ∧
        evalWasmBytesCall impl.deckWasmBytes "deck_sim_hash_hi" [] mOv2 fuel = .ok [.vI64 hHiOv] mOv2 ∧
        evalWasmBytesCall impl.deckWasmBytes "deck_sim_hash_lo" [] mDir fuel = .ok [.vI64 hLoOv] mDir ∧
        evalWasmBytesCall impl.deckWasmBytes "deck_sim_hash_hi" [] mDir fuel = .ok [.vI64 hHiOv] mDir ∧
        -- Out-of-partition isolation (`LRU_GEN_TABLE`, `SCRATCH`/`GPU_RING`, `UI_COMMIT` untouched!)
        (∀ addr,
          (wasmMemLruGenBase ≤ addr ∧ addr < wasmMemLruGenBase + 4096) ∨
          (wasmMemPhaseProgBase ≤ addr ∧ addr < 16 * 65536) →
          mA2.bytes addr = 0)
  /-- 6b. Non-stubbable 128-bit `SIM_HASH` sensitivity (kills constant, 64-bit-only, single-offset,
          and 1-bit dirty-flag stubs):
          - Empty memory hashes to `(0, 0)`.
          - For EVERY offset `off` and ANY `val1 ≠ val2`, BOTH `hLo` AND `hHi` strictly change!
          - Zeroing back (`write(off, val); write(off, 0)`) restores `(0, 0)`.
          - Distinct offsets `(0, 1)` vs `(4, 1)` produce distinct `hLo` AND distinct `hHi`! -/
  simHashNonTrivial :
    (∃ fuel,
      evalWasmBytesCall impl.deckWasmBytes "deck_sim_hash_lo" [] (emptyWasmMem 16) fuel = .ok [.vI64 0#64] (emptyWasmMem 16) ∧
      evalWasmBytesCall impl.deckWasmBytes "deck_sim_hash_hi" [] (emptyWasmMem 16) fuel = .ok [.vI64 0#64] (emptyWasmMem 16)) ∧
    (∀ (off val1 val2 : BitVec 32),
      val1 ≠ val2 →
      ∃ fuel m1 m2 mZ hLo1 hHi1 hLo2 hHi2,
        evalWasmBytesCall impl.deckWasmBytes "deck_sim_write32" [.vI32 off, .vI32 val1] (emptyWasmMem 16) fuel =
          .ok [.vI32 (off &&& 0xFFFC#32)] m1 ∧
        evalWasmBytesCall impl.deckWasmBytes "deck_sim_write32" [.vI32 off, .vI32 val2] (emptyWasmMem 16) fuel =
          .ok [.vI32 (off &&& 0xFFFC#32)] m2 ∧
        evalWasmBytesCall impl.deckWasmBytes "deck_sim_hash_lo" [] m1 fuel = .ok [.vI64 hLo1] m1 ∧
        evalWasmBytesCall impl.deckWasmBytes "deck_sim_hash_hi" [] m1 fuel = .ok [.vI64 hHi1] m1 ∧
        evalWasmBytesCall impl.deckWasmBytes "deck_sim_hash_lo" [] m2 fuel = .ok [.vI64 hLo2] m2 ∧
        evalWasmBytesCall impl.deckWasmBytes "deck_sim_hash_hi" [] m2 fuel = .ok [.vI64 hHi2] m2 ∧
        hLo1 ≠ hLo2 ∧ hHi1 ≠ hHi2 ∧
        evalWasmBytesCall impl.deckWasmBytes "deck_sim_write32" [.vI32 off, .vI32 0#32] m1 fuel =
          .ok [.vI32 (off &&& 0xFFFC#32)] mZ ∧
        evalWasmBytesCall impl.deckWasmBytes "deck_sim_hash_lo" [] mZ fuel = .ok [.vI64 0#64] mZ ∧
        evalWasmBytesCall impl.deckWasmBytes "deck_sim_hash_hi" [] mZ fuel = .ok [.vI64 0#64] mZ) ∧
    (∀ (off1 off2 val : BitVec 32),
      (off1 &&& 0xFFFC#32) ≠ (off2 &&& 0xFFFC#32) →
      val ≠ 0#32 →
      ∃ fuel mA mC hLoA hHiA hLoC hHiC,
        evalWasmBytesCall impl.deckWasmBytes "deck_sim_write32" [.vI32 off1, .vI32 val] (emptyWasmMem 16) fuel =
          .ok [.vI32 (off1 &&& 0xFFFC#32)] mA ∧
        evalWasmBytesCall impl.deckWasmBytes "deck_sim_write32" [.vI32 off2, .vI32 val] (emptyWasmMem 16) fuel =
          .ok [.vI32 (off2 &&& 0xFFFC#32)] mC ∧
        evalWasmBytesCall impl.deckWasmBytes "deck_sim_hash_lo" [] mA fuel = .ok [.vI64 hLoA] mA ∧
        evalWasmBytesCall impl.deckWasmBytes "deck_sim_hash_hi" [] mA fuel = .ok [.vI64 hHiA] mA ∧
        evalWasmBytesCall impl.deckWasmBytes "deck_sim_hash_lo" [] mC fuel = .ok [.vI64 hLoC] mC ∧
        evalWasmBytesCall impl.deckWasmBytes "deck_sim_hash_hi" [] mC fuel = .ok [.vI64 hHiC] mC ∧
        hLoA ≠ hLoC ∧ hHiA ≠ hHiC)
  /-- 7. Multi-offset + double-overwrite + nested depth-2 rollback + markDepth==0 underflow safety:
         restores ALL written slots AND exact 128-bit `SIM_HASH` at every rewind level. -/
  simNestedRollbackRestores :
    ∀ (off1 off2 pre1 pre2 a1 a2 a1b b1 b2 : BitVec 32),
      (off1 &&& 0xFFFC#32) ≠ (off2 &&& 0xFFFC#32) →
      ∃ fuel m0a m0 mUnder m1 m2a m2b m2 m3 m4a m4 m5 m6 hLo0 hHi0 hLo1 hHi1,
        -- Pre-mark writes to two distinct offsets
        evalWasmBytesCall impl.deckWasmBytes "deck_sim_write32" [.vI32 off1, .vI32 pre1] (emptyWasmMem 16) fuel =
          .ok [.vI32 (off1 &&& 0xFFFC#32)] m0a ∧
        evalWasmBytesCall impl.deckWasmBytes "deck_sim_write32" [.vI32 off2, .vI32 pre2] m0a fuel =
          .ok [.vI32 (off2 &&& 0xFFFC#32)] m0 ∧
        evalWasmBytesCall impl.deckWasmBytes "deck_sim_hash_lo" [] m0 fuel = .ok [.vI64 hLo0] m0 ∧
        evalWasmBytesCall impl.deckWasmBytes "deck_sim_hash_hi" [] m0 fuel = .ok [.vI64 hHi0] m0 ∧
        -- Rewind at markDepth==0 is a safe no-op returning 0 and preserving SIM
        evalWasmBytesCall impl.deckWasmBytes "deck_sim_rewind" [] m0 fuel = .ok [.vI32 0#32] mUnder ∧
        evalWasmBytesCall impl.deckWasmBytes "deck_sim_read32" [.vI32 off1] mUnder fuel = .ok [.vI32 pre1] mUnder ∧
        evalWasmBytesCall impl.deckWasmBytes "deck_sim_read32" [.vI32 off2] mUnder fuel = .ok [.vI32 pre2] mUnder ∧
        -- Mark depth 1: 3 writes (2 distinct offsets + double overwrite of off1)
        evalWasmBytesCall impl.deckWasmBytes "deck_sim_mark" [] mUnder fuel = .ok [.vI32 1#32] m1 ∧
        evalWasmBytesCall impl.deckWasmBytes "deck_sim_write32" [.vI32 off1, .vI32 a1] m1 fuel =
          .ok [.vI32 (off1 &&& 0xFFFC#32)] m2a ∧
        evalWasmBytesCall impl.deckWasmBytes "deck_sim_write32" [.vI32 off2, .vI32 a2] m2a fuel =
          .ok [.vI32 (off2 &&& 0xFFFC#32)] m2b ∧
        evalWasmBytesCall impl.deckWasmBytes "deck_sim_write32" [.vI32 off1, .vI32 a1b] m2b fuel =
          .ok [.vI32 (off1 &&& 0xFFFC#32)] m2 ∧
        evalWasmBytesCall impl.deckWasmBytes "deck_sim_hash_lo" [] m2 fuel = .ok [.vI64 hLo1] m2 ∧
        evalWasmBytesCall impl.deckWasmBytes "deck_sim_hash_hi" [] m2 fuel = .ok [.vI64 hHi1] m2 ∧
        -- Mark depth 2: 2 writes to both offsets
        evalWasmBytesCall impl.deckWasmBytes "deck_sim_mark" [] m2 fuel = .ok [.vI32 2#32] m3 ∧
        evalWasmBytesCall impl.deckWasmBytes "deck_sim_write32" [.vI32 off1, .vI32 b1] m3 fuel =
          .ok [.vI32 (off1 &&& 0xFFFC#32)] m4a ∧
        evalWasmBytesCall impl.deckWasmBytes "deck_sim_write32" [.vI32 off2, .vI32 b2] m4a fuel =
          .ok [.vI32 (off2 &&& 0xFFFC#32)] m4 ∧
        -- Inner rewind restores both offsets AND exact depth-1 128-bit SIM_HASH
        evalWasmBytesCall impl.deckWasmBytes "deck_sim_rewind" [] m4 fuel = .ok [.vI32 2#32] m5 ∧
        evalWasmBytesCall impl.deckWasmBytes "deck_sim_read32" [.vI32 off1] m5 fuel = .ok [.vI32 a1b] m5 ∧
        evalWasmBytesCall impl.deckWasmBytes "deck_sim_read32" [.vI32 off2] m5 fuel = .ok [.vI32 a2] m5 ∧
        evalWasmBytesCall impl.deckWasmBytes "deck_sim_hash_lo" [] m5 fuel = .ok [.vI64 hLo1] m5 ∧
        evalWasmBytesCall impl.deckWasmBytes "deck_sim_hash_hi" [] m5 fuel = .ok [.vI64 hHi1] m5 ∧
        -- Outer rewind restores pre-mark values of both offsets AND exact depth-0 128-bit SIM_HASH
        evalWasmBytesCall impl.deckWasmBytes "deck_sim_rewind" [] m5 fuel = .ok [.vI32 3#32] m6 ∧
        evalWasmBytesCall impl.deckWasmBytes "deck_sim_read32" [.vI32 off1] m6 fuel = .ok [.vI32 pre1] m6 ∧
        evalWasmBytesCall impl.deckWasmBytes "deck_sim_read32" [.vI32 off2] m6 fuel = .ok [.vI32 pre2] m6 ∧
        evalWasmBytesCall impl.deckWasmBytes "deck_sim_hash_lo" [] m6 fuel = .ok [.vI64 hLo0] m6 ∧
        evalWasmBytesCall impl.deckWasmBytes "deck_sim_hash_hi" [] m6 fuel = .ok [.vI64 hHi0] m6
  /-- 7b. `UNDO_RING` overflow snapshot fallback (`undoTop == 14336`) AND `markStack` overflow
          (`markDepth == 4` returning `-1` without trapping or clobbering `SIM`). -/
  simOverflowAndMarkCapSafe :
    ∃ fuel mPre mMk mFull mWr mRew hLo0 hHi0 mCap0 mCap1 mCapRes,
      -- UNDO_RING overflow: seed undoTop == wasmMemUndoRingCap after mark; write must not clobber SIM[0],
      -- and rewind must restore exact pre-mark SIM + 128-bit SIM_HASH via 64 KiB snapshot fallback!
      evalWasmBytesCall impl.deckWasmBytes "deck_sim_write32" [.vI32 0#32, .vI32 0x11223344#32] (emptyWasmMem 16) fuel =
        .ok [.vI32 0#32] mPre ∧
      evalWasmBytesCall impl.deckWasmBytes "deck_sim_hash_lo" [] mPre fuel = .ok [.vI64 hLo0] mPre ∧
      evalWasmBytesCall impl.deckWasmBytes "deck_sim_hash_hi" [] mPre fuel = .ok [.vI64 hHi0] mPre ∧
      evalWasmBytesCall impl.deckWasmBytes "deck_sim_mark" [] mPre fuel = .ok [.vI32 1#32] mMk ∧
      wasmWriteU32LE mMk 0 (BitVec.ofNat 32 wasmMemUndoRingCap) = some mFull ∧
      evalWasmBytesCall impl.deckWasmBytes "deck_sim_write32" [.vI32 4#32, .vI32 0x55667788#32] mFull fuel =
        .ok [.vI32 4#32] mWr ∧
      evalWasmBytesCall impl.deckWasmBytes "deck_sim_read32" [.vI32 0#32] mWr fuel = .ok [.vI32 0x11223344#32] mWr ∧
      evalWasmBytesCall impl.deckWasmBytes "deck_sim_rewind" [] mWr fuel = .ok [.vI32 16384#32] mRew ∧
      evalWasmBytesCall impl.deckWasmBytes "deck_sim_read32" [.vI32 0#32] mRew fuel = .ok [.vI32 0x11223344#32] mRew ∧
      evalWasmBytesCall impl.deckWasmBytes "deck_sim_read32" [.vI32 4#32] mRew fuel = .ok [.vI32 0#32] mRew ∧
      evalWasmBytesCall impl.deckWasmBytes "deck_sim_hash_lo" [] mRew fuel = .ok [.vI64 hLo0] mRew ∧
      evalWasmBytesCall impl.deckWasmBytes "deck_sim_hash_hi" [] mRew fuel = .ok [.vI64 hHi0] mRew ∧
      -- markStack overflow: seed markDepth == wasmMemMarkStackCap (4); mark returns -1 without trapping!
      evalWasmBytesCall impl.deckWasmBytes "deck_sim_write32" [.vI32 0#32, .vI32 0xCAFEBABE#32] (emptyWasmMem 16) fuel =
        .ok [.vI32 0#32] mCap0 ∧
      wasmWriteU32LE mCap0 4 (BitVec.ofNat 32 wasmMemMarkStackCap) = some mCap1 ∧
      evalWasmBytesCall impl.deckWasmBytes "deck_sim_mark" [] mCap1 fuel = .ok [.vI32 0xFFFFFFFF#32] mCapRes ∧
      evalWasmBytesCall impl.deckWasmBytes "deck_sim_read32" [.vI32 0#32] mCapRes fuel = .ok [.vI32 0xCAFEBABE#32] mCapRes
  /-- 8. Non-stubbable generation-tagged spell LRU allocator/validator (cursor advance, distinct slots,
         64-slot cursor wraparound `63 -> 0` evicting stale handle, 24-bit gen wrap `0xFFFFFF -> 1`). -/
  lruAllocWrapAndEvict :
    ∃ fuel h1 h2 m1 m2 hWrap mWrap0 mWrap1 mCur0 mCur1 mCur2 mCur3 hLast hEvict,
      -- Unallocated handle is invalid on empty memory
      evalWasmBytesCall impl.deckWasmBytes "deck_lru_valid" [.vI32 0x140#32] (emptyWasmMem 16) fuel = .ok [.vI32 0#32] (emptyWasmMem 16) ∧
      -- Two consecutive allocations return distinct valid slots in [64, 128) with gen != 0
      evalWasmBytesCall impl.deckWasmBytes "deck_lru_alloc" [] (emptyWasmMem 16) fuel = .ok [.vI32 h1] m1 ∧
      evalWasmBytesCall impl.deckWasmBytes "deck_lru_alloc" [] m1 fuel = .ok [.vI32 h2] m2 ∧
      (h1 &&& 0xFF#32) ≠ (h2 &&& 0xFF#32) ∧
      64 ≤ (h1 &&& 0xFF#32).toNat ∧ (h1 &&& 0xFF#32).toNat < 128 ∧ (h1 >>> 8) ≠ 0#32 ∧
      64 ≤ (h2 &&& 0xFF#32).toNat ∧ (h2 &&& 0xFF#32).toNat < 128 ∧ (h2 >>> 8) ≠ 0#32 ∧
      evalWasmBytesCall impl.deckWasmBytes "deck_lru_valid" [.vI32 h1] m2 fuel = .ok [.vI32 1#32] m2 ∧
      evalWasmBytesCall impl.deckWasmBytes "deck_lru_valid" [.vI32 h2] m2 fuel = .ok [.vI32 1#32] m2 ∧
      -- Reject gen=0, slot 63 (< 64), and slot 128 (>= 128)
      evalWasmBytesCall impl.deckWasmBytes "deck_lru_valid" [.vI32 64#32] m2 fuel = .ok [.vI32 0#32] m2 ∧
      evalWasmBytesCall impl.deckWasmBytes "deck_lru_valid" [.vI32 0x13F#32] m2 fuel = .ok [.vI32 0#32] m2 ∧
      evalWasmBytesCall impl.deckWasmBytes "deck_lru_valid" [.vI32 0x180#32] m2 fuel = .ok [.vI32 0#32] m2 ∧
      -- 24-bit generation wrap at slot 64 (`0x00FFFFFF -> 1`, never `0`) invalidates stale handle!
      wasmWriteU32LE (emptyWasmMem 16) wasmMemLruGenBase 0x00FFFFFF#32 = some mWrap0 ∧
      evalWasmBytesCall impl.deckWasmBytes "deck_lru_alloc" [] mWrap0 fuel = .ok [.vI32 hWrap] mWrap1 ∧
      hWrap = 0x140#32 ∧
      evalWasmBytesCall impl.deckWasmBytes "deck_lru_valid" [.vI32 hWrap] mWrap1 fuel = .ok [.vI32 1#32] mWrap1 ∧
      evalWasmBytesCall impl.deckWasmBytes "deck_lru_valid" [.vI32 0xFFFFFF40#32] mWrap1 fuel = .ok [.vI32 0#32] mWrap1 ∧
      -- 64-slot cursor wraparound (`cursor 63 -> slot 127`, then wrap `-> slot 64` evicting stale gen 1 -> gen 2)!
      wasmWriteU32LE (emptyWasmMem 16) 24 63#32 = some mCur0 ∧
      wasmWriteU32LE mCur0 wasmMemLruGenBase 1#32 = some mCur1 ∧
      evalWasmBytesCall impl.deckWasmBytes "deck_lru_alloc" [] mCur1 fuel = .ok [.vI32 hLast] mCur2 ∧
      (hLast &&& 0xFF#32) = 127#32 ∧
      evalWasmBytesCall impl.deckWasmBytes "deck_lru_alloc" [] mCur2 fuel = .ok [.vI32 hEvict] mCur3 ∧
      hEvict = 0x240#32 ∧
      evalWasmBytesCall impl.deckWasmBytes "deck_lru_valid" [.vI32 0x140#32] mCur3 fuel = .ok [.vI32 0#32] mCur3 ∧
      evalWasmBytesCall impl.deckWasmBytes "deck_lru_valid" [.vI32 0x240#32] mCur3 fuel = .ok [.vI32 1#32] mCur3
  /-- 9. Full `6 x 32 B` `GpuRing.decodeWireRingCmd` + `GpuRing.runRing` AND full `5 x 12 B`
         `UiA11y.decodeUiCommitWire` refinement for `deck_tick_render`. -/
  tickRenderGpuAndUi :
    ∀ (sceneId viewId frameIdx : BitVec 32),
      ∃ fuel m1 gpuPairs uiPairs,
        evalWasmBytesCall impl.deckWasmBytes "deck_tick_render"
          [.vI32 sceneId, .vI32 viewId, .vI32 frameIdx] (emptyWasmMem 16) fuel = .ok [.vI32 6#32] m1 ∧
        wasmReadU32LE m1 28 = some 6#32 ∧
        wasmReadU32LE m1 32 = some 5#32 ∧
        decodeSixGpuRingCmds m1 = some gpuPairs ∧
        gpuPairs.map Prod.fst = [.setFrameUbo, .dispatchTile, .dispatchTrace, .renderVisbuf, .readbackAsync, .present] ∧
        (match gpuPairs with
         | [(_, w0), (_, w1), (_, w2), (_, w3), _, (_, w5)] =>
           w0.arg0.toBitVec = sceneId ∧ w0.arg1.toBitVec = viewId ∧
           0 < w1.arg0.toNat ∧ 0 < w1.arg1.toNat ∧
           0 < w2.arg0.toNat ∧ 0 < w2.arg1.toNat ∧
           0 < w3.arg0.toNat ∧ 0 < w3.arg1.toNat ∧
           0 < w5.arg0.toNat ∧ 0 < w5.arg1.toNat
         | _ => False) ∧
        (gpuPairs.all fun (_, w) =>
          (w.readMask &&& w.writeMask) == 0 &&
          w.uboOffset.toNat % 256 == 0 &&
          w.bytesPerRow.toNat % 256 == 0) = true ∧
        (GpuRing.runRing GpuRing.initRingState (gpuPairs.map fun (op, w) => GpuRing.wireToRingCmd op w)).isSome = true ∧
        wasmReadU32LE m1 wasmMemUiCommitBase = some 5#32 ∧
        wasmReadU32LE m1 (wasmMemUiCommitBase + 4) = some sceneId ∧
        wasmReadU32LE m1 (wasmMemUiCommitBase + 8) = some viewId ∧
        wasmReadU32LE m1 (wasmMemUiCommitBase + 12) = some frameIdx ∧
        decodeFiveUiCommits m1 = some uiPairs ∧
        distinctNonZeroNodeIds (uiPairs.map fun (_, w) => w.nodeId) = true
  /-- 10. Exact functional refinement of `deck_flux_eval_op` across all 9 ops + NaN/±Inf/`-0.0` flush! -/
  fluxEvalOpExact :
    ∀ (a b opCode : BitVec 32) (f32Op : F32ArithOracle) (mem : WasmMem),
      mem.pages = 16 →
      ∃ fuel,
        evalWasmBytesCall impl.deckWasmBytes "deck_flux_eval_op"
          [.vF32 a, .vF32 b, .vI32 opCode] mem fuel f32Op =
          .ok [.vF32 (specFluxEvalOp f32Op a b opCode)] mem ∧
        isF32Finite (specFluxEvalOp f32Op a b opCode) = true ∧
        specFluxEvalOp f32Op a b opCode ≠ 0x80000000#32
  /-- 11. `modal16.wasm` `clamp_sample` (`2^32` inputs!) AND universally quantified `modal16_render`:
          for EVERY `f32Op : F32ArithOracle` and EVERY `ptr : BitVec 32` (including wraparound
          `ptr = 0xFFFC#32` and high OOB addresses):
          - `count = 0` returns `0#32` leaving memory untouched.
          - `count = 2` on NaN-seeded memory at `a0 = (ptr & 0xFFFC)` and `a1 = ((ptr + 4) & 0xFFFC)`
            overwrites BOTH NaNs with `s0 = 0x3E800000#32` (`0.25f`) and
            `s1 = clampAudioSampleF32 (f32Op .mul 0x3E800000#32 0x3F7EF9DB#32)` (both finite, clamped)!
          - `count = 4` returns `4#32` and overwrites 4 NaN-seeded slots (kills hardcoded `count = 2` stub)! -/
  modal16ClampAndRender :
    (∀ (bits : BitVec 32) (mem : WasmMem),
      mem.pages = 1 →
      ∃ fuel,
        evalWasmBytesCall impl.modal16WasmBytes "clamp_sample" [.vF32 bits] mem fuel =
          .ok [.vF32 (clampAudioSampleF32 bits)] mem) ∧
    (∀ (f32Op : F32ArithOracle) (ptr : BitVec 32),
      let a0 := (ptr &&& 0xFFFC#32).toNat
      let a1 := ((ptr + 4#32) &&& 0xFFFC#32).toNat
      let a2 := ((ptr + 8#32) &&& 0xFFFC#32).toNat
      let a3 := ((ptr + 12#32) &&& 0xFFFC#32).toNat
      let raw1 := f32Op .mul 0x3E800000#32 0x3F7EF9DB#32
      let raw2 := f32Op .mul raw1 0x3F7EF9DB#32
      let raw3 := f32Op .mul raw2 0x3F7EF9DB#32
      ∃ fuel mN0 mN1 mN2 mDirty mOut2 mOut4 s0 s1 u2 u3,
        wasmWriteU32LE (emptyWasmMem 1) a0 0x7FC00000#32 = some mN0 ∧
        wasmWriteU32LE mN0 a1 0x7FC00000#32 = some mN1 ∧
        wasmWriteU32LE mN1 a2 0x7FC00000#32 = some mN2 ∧
        wasmWriteU32LE mN2 a3 0x7FC00000#32 = some mDirty ∧
        evalWasmBytesCall impl.modal16WasmBytes "modal16_render" [.vI32 ptr, .vI32 0#32] mDirty fuel f32Op =
          .ok [.vI32 0#32] mDirty ∧
        evalWasmBytesCall impl.modal16WasmBytes "modal16_render" [.vI32 ptr, .vI32 2#32] mDirty fuel f32Op =
          .ok [.vI32 2#32] mOut2 ∧
        wasmReadU32LE mOut2 a0 = some s0 ∧ wasmReadU32LE mOut2 a1 = some s1 ∧
        s0 = 0x3E800000#32 ∧ s1 = clampAudioSampleF32 raw1 ∧
        isF32Finite s0 = true ∧ isF32Finite s1 = true ∧
        evalWasmBytesCall impl.modal16WasmBytes "modal16_render" [.vI32 ptr, .vI32 4#32] mDirty fuel f32Op =
          .ok [.vI32 4#32] mOut4 ∧
        wasmReadU32LE mOut4 a2 = some u2 ∧ wasmReadU32LE mOut4 a3 = some u3 ∧
        u2 = clampAudioSampleF32 raw2 ∧ u3 = clampAudioSampleF32 raw3 ∧
        isF32Finite u2 = true ∧ isF32Finite u3 = true)

-- ============================================================================
-- Section 6: Concrete Positive & Comprehensive Independent Negative Witnesses
-- ============================================================================

private def toyValidMod : WasmModule := {
  types := [{ params := [.i32, .i32], results := [.i32] }],
  funcs := [{ typeIdx := 0, locals := [], body := [.localGet 0, .localGet 1, .i32Add] }],
  hasTable := true, tableMin := 256, tableMax := 256,
  memMinPages := 1, memMaxPages := 1,
  exports := [
    { name := "memory", kind := .mem, idx := 0 },
    { name := "add", kind := .func, idx := 0 }
  ]
}

theorem witness_accept_wasm_semantics_roundtrip :
    decodeWasmModule (encodeWasmModule toyValidMod) = some toyValidMod ∧
    (match evalWasmBytesCall (encodeWasmModule toyValidMod) "add" [.vI32 19#32, .vI32 23#32] (emptyWasmMem 1) 16 with
     | .ok [.vI32 v] _ => v == 42#32
     | .ok _ _ | .trap | .outOfFuel => false) = true :=
  ⟨rfl, by decide⟩

theorem witness_accept_wasm_block_br_unwinds_exact :
    -- `(block (result i32) (i32.const 99) (i32.const 42) (br 0))` MUST unwind `99` and return `[42]`!
    let m : WasmModule := {
      types := [{ params := [], results := [.i32] }],
      funcs := [{ typeIdx := 0, locals := [], body := [.block (.val .i32) [.i32Const 99, .i32Const 42, .br 0]] }],
      hasTable := false, tableMin := 0, tableMax := 0,
      memMinPages := 1, memMaxPages := 1,
      exports := [{ name := "f", kind := .func, idx := 0 }]
    }
    (match evalWasmCall m "f" [] (emptyWasmMem 1) 16 with
     | .ok [.vI32 v] _ => v == 42#32
     | .ok _ _ | .trap | .outOfFuel => false) = true := by
  decide

theorem witness_reject_wasm_bad_magic :
    decodeWasmModule [0x00, 0x61, 0x73, 0x6D, 0x02, 0x00, 0x00, 0x00] = none ∧
    decodeWasmModule [0x7F, 0x45, 0x4C, 0x46, 0x00, 0x00, 0x00, 0x00] = none := by
  decide

theorem witness_reject_wasm_uleb32_overflow :
    -- WASM 2.0 §5.2.2: 5th byte of u32 LEB128 with bit 4+ set (`>= 16`) MUST be rejected!
    decUleb128 [0x80, 0x80, 0x80, 0x80, 0x10] = none ∧
    decUleb128 [0x80, 0x80, 0x80, 0x80, 0x7F] = none := by
  decide

theorem witness_reject_wasm_forbidden_memory_grow :
    decWasmExprAux 16 [0x41, 0x01, 0x40, 0x00, 0x0B] [] = none ∧
    decWasmExprAux 16 [0x3F, 0x00, 0x0B] [] = none := by
  decide

theorem witness_reject_wasm_forbidden_atomics_and_bulk :
    decWasmExprAux 16 [0xFE, 0x00, 0x0B] [] = none ∧
    decWasmExprAux 16 [0xFC, 0x0A, 0x00, 0x00, 0x0B] [] = none := by
  decide

theorem witness_reject_wasm_bad_alignment_and_elseless_valued_if :
    -- `i32.load align=3` (exceeds natural align 2) and `if (result i32) ... end` without `else` MUST be rejected!
    decWasmExprAux 16 [0x28, 0x03, 0x00, 0x0B] [] = none ∧
    decWasmExprAux 16 [0x29, 0x04, 0x00, 0x0B] [] = none ∧
    decWasmExprAux 16 [0x04, 0x7F, 0x41, 0x01, 0x0B, 0x0B] [] = none := by
  decide

theorem witness_reject_wasm_shared_growing_or_huge_memory :
    let mkBad (memPay : List UInt8) : List UInt8 :=
      [0x00, 0x61, 0x73, 0x6D, 0x01, 0x00, 0x00, 0x00] ++
      encWasmSection 1 (encWasmVec [[0x60, 0x00, 0x00]]) ++
      encWasmSection 3 (encWasmVec [[0x00]]) ++
      encWasmSection 5 memPay ++
      encWasmSection 7 (encWasmVec []) ++
      encWasmSection 10 (encWasmVec [[0x02, 0x00, 0x0B]])
    decodeWasmModule (mkBad [0x01, 0x03, 0x01, 0x01]) = none ∧
    decodeWasmModule (mkBad [0x01, 0x00, 0x01]) = none ∧
    decodeWasmModule (mkBad [0x01, 0x01, 0x01, 0x02]) = none ∧
    decodeWasmModule (mkBad [0x01, 0x01, 0x00, 0x00]) = none ∧
    decodeWasmModule (mkBad ([0x01, 0x01] ++ encUleb128 65537 ++ encUleb128 65537)) = none := by
  decide

theorem witness_reject_wasm_dup_or_oob_export :
    let dupMod : WasmModule := { toyValidMod with
      exports := [{ name := "add", kind := .func, idx := 0 }, { name := "add", kind := .func, idx := 0 }] }
    let oobMod : WasmModule := { toyValidMod with
      exports := [{ name := "bad", kind := .func, idx := 5 }] }
    decodeWasmModule (encodeWasmModule dupMod) = none ∧
    decodeWasmModule (encodeWasmModule oobMod) = none := by
  decide

theorem witness_reject_wasm_trailing_garbage :
    decodeWasmModule (encodeWasmModule toyValidMod ++ [0x00]) = none := by
  decide

theorem witness_reject_wasm_block_stack_isolation_and_local_bounds :
    -- Block popping outer stack, extra stack value on normal fallthrough, and OOB local MUST trap!
    let popOuter : WasmModule := {
      types := [{ params := [], results := [.i32] }],
      funcs := [{ typeIdx := 0, locals := [], body := [.i32Const 1, .i32Const 2, .block (.val .i32) [.i32Add]] }],
      hasTable := false, tableMin := 0, tableMax := 0, memMinPages := 1, memMaxPages := 1,
      exports := [{ name := "f", kind := .func, idx := 0 }]
    }
    let extraFall : WasmModule := {
      types := [{ params := [], results := [.i32] }],
      funcs := [{ typeIdx := 0, locals := [], body := [.i32Const 1, .i32Const 2] }],
      hasTable := false, tableMin := 0, tableMax := 0, memMinPages := 1, memMaxPages := 1,
      exports := [{ name := "f", kind := .func, idx := 0 }]
    }
    let oobLocal : WasmModule := {
      types := [{ params := [], results := [.i32] }],
      funcs := [{ typeIdx := 0, locals := [], body := [.localGet 5] }],
      hasTable := false, tableMin := 0, tableMax := 0, memMinPages := 1, memMaxPages := 1,
      exports := [{ name := "f", kind := .func, idx := 0 }]
    }
    (match evalWasmCall popOuter "f" [] (emptyWasmMem 1) 16 with | .trap => true | .ok _ _ | .outOfFuel => false) = true ∧
    (match evalWasmCall extraFall "f" [] (emptyWasmMem 1) 16 with | .trap => true | .ok _ _ | .outOfFuel => false) = true ∧
    (match evalWasmCall oobLocal "f" [] (emptyWasmMem 1) 16 with | .trap => true | .ok _ _ | .outOfFuel => false) = true := by
  decide

theorem witness_reject_wasm_oob_memory_trap :
    let oobMod : WasmModule := {
      types := [{ params := [], results := [.i32] }],
      funcs := [{ typeIdx := 0, locals := [], body := [.i32Const 65536, .i32Load 2 0] }],
      hasTable := false, tableMin := 0, tableMax := 0, memMinPages := 1, memMaxPages := 1,
      exports := [{ name := "oob", kind := .func, idx := 0 }]
    }
    (match evalWasmCall oobMod "oob" [] (emptyWasmMem 1) 16 with | .trap => true | .ok _ _ | .outOfFuel => false) = true := by
  decide

theorem witness_reject_wasm_div0_and_intmin_trap :
    let divMod : WasmModule := {
      types := [{ params := [.i32, .i32], results := [.i32] }],
      funcs := [{ typeIdx := 0, locals := [], body := [.localGet 0, .localGet 1, .i32DivS] }],
      hasTable := false, tableMin := 0, tableMax := 0, memMinPages := 1, memMaxPages := 1,
      exports := [{ name := "div", kind := .func, idx := 0 }]
    }
    (match evalWasmCall divMod "div" [.vI32 10#32, .vI32 0#32] (emptyWasmMem 1) 16 with | .trap => true | .ok _ _ | .outOfFuel => false) = true ∧
    (match evalWasmCall divMod "div" [.vI32 0x80000000#32, .vI32 0xFFFFFFFF#32] (emptyWasmMem 1) 16 with | .trap => true | .ok _ _ | .outOfFuel => false) = true := by
  decide

private def stubFluxDeck : WasmModule := {
  types := [{ params := [.f32, .f32, .i32], results := [.f32] }],
  funcs := [{ typeIdx := 0, locals := [], body := [.f32Const 0#32] }],
  hasTable := true, tableMin := 256, tableMax := 256, memMinPages := 16, memMaxPages := 16,
  exports := [
    { name := "memory", kind := .mem, idx := 0 },
    { name := "tbl", kind := .table, idx := 0 },
    { name := "deck_flux_eval_op", kind := .func, idx := 0 }
  ]
}

theorem witness_reject_wasm_const_zero_flux_stub :
    -- Proves a cheating `deck_flux_eval_op := [f32.const 0.0]` stub FAILS `VerifiedWasmSemantics`!
    let badImpl : WasmEmitterImpl := {
      deckAst := stubFluxDeck, modal16Ast := toyValidMod,
      deckWasmBytes := encodeWasmModule stubFluxDeck, modal16WasmBytes := encodeWasmModule toyValidMod
    }
    ¬ VerifiedWasmSemantics badImpl := by
  dsimp only; intro h
  rcases h.fluxEvalOpExact 0x3F800000#32 0x40000000#32 6#32 defaultF32Oracle (emptyWasmMem 16) rfl with ⟨fuel, hEv, _, _⟩
  have hSpec : specFluxEvalOp defaultF32Oracle 0x3F800000#32 0x40000000#32 6#32 = 0x3F800000#32 := by decide
  rw [hSpec] at hEv
  have hDec : decodeWasmModule (encodeWasmModule stubFluxDeck) = some stubFluxDeck := rfl
  simp only [evalWasmBytesCall, hDec] at hEv
  cases fuel with
  | zero =>
    have h0 : evalWasmCall stubFluxDeck "deck_flux_eval_op"
        [.vF32 0x3F800000#32, .vF32 0x40000000#32, .vI32 6#32] (emptyWasmMem 16) 0 defaultF32Oracle = .outOfFuel := rfl
    rw [h0] at hEv; cases hEv
  | succ f1 =>
    cases f1 with
    | zero =>
      have h1 : evalWasmCall stubFluxDeck "deck_flux_eval_op"
          [.vF32 0x3F800000#32, .vF32 0x40000000#32, .vI32 6#32] (emptyWasmMem 16) 1 defaultF32Oracle = .outOfFuel := rfl
      rw [h1] at hEv; cases hEv
    | succ f2 =>
      have hWasm : wasmStepInst.wasmEvalInsts stubFluxDeck defaultF32Oracle [.f32, .f32, .i32] (f2 + 2)
          [.f32Const 0#32] [] [.vF32 0x3F800000#32, .vF32 0x40000000#32, .vI32 6#32] (emptyWasmMem 16) =
          .ok [.vF32 0#32] [.vF32 0x3F800000#32, .vF32 0x40000000#32, .vI32 6#32] (emptyWasmMem 16) := by
        rw [wasmStepInst.wasmEvalInsts.eq_def]
        dsimp only
        rw [wasmStepInst.eq_def]
        dsimp only
        rw [wasmStepInst.wasmEvalInsts.eq_def]
      have hStep : evalWasmCall stubFluxDeck "deck_flux_eval_op"
          [.vF32 0x3F800000#32, .vF32 0x40000000#32, .vI32 6#32] (emptyWasmMem 16) (f2 + 2) defaultF32Oracle =
          .ok [.vF32 0#32] (emptyWasmMem 16) := by
        unfold evalWasmCall
        have hFind : findExportFunc stubFluxDeck "deck_flux_eval_op" = some 0 := by decide
        rw [hFind]
        dsimp only [stubFluxDeck]
        have hChk : checkValTypes [.vF32 0x3F800000#32, .vF32 0x40000000#32, .vI32 6#32] [.f32, .f32, .i32] = true := by decide
        simp only [List.getElem?_cons_zero, hChk, List.append_nil, List.map_nil]
        change (match wasmStepInst.wasmEvalInsts stubFluxDeck defaultF32Oracle [.f32, .f32, .i32] (f2 + 2)
            [.f32Const 0#32] [] [.vF32 0x3F800000#32, .vF32 0x40000000#32, .vI32 6#32] (emptyWasmMem 16) with
          | .ok s' _ m' =>
            if s'.length == 1 && checkValTypes s'.reverse [.f32] then WasmCallRes.ok s'.reverse m' else WasmCallRes.trap
          | .br 0 s' _ m' =>
            match popArgs 1 s' with
            | none => WasmCallRes.trap
            | some (resVals, _) => if checkValTypes resVals [.f32] then WasmCallRes.ok resVals m' else WasmCallRes.trap
          | .br (_ + 1) _ _ _ => WasmCallRes.trap
          | .ret s' m' =>
            match popArgs 1 s' with
            | none => WasmCallRes.trap
            | some (resVals, _) => if checkValTypes resVals [.f32] then WasmCallRes.ok resVals m' else WasmCallRes.trap
          | .trap => WasmCallRes.trap
          | .outOfFuel => WasmCallRes.outOfFuel) = WasmCallRes.ok [.vF32 0#32] (emptyWasmMem 16)
        rw [hWasm]
        rfl
      rw [hStep] at hEv
      injection hEv with hVs _
      injection hVs with hV _
      injection hV with hB
      exact absurd hB (by decide)

private def stubConstHashDeck : WasmModule := {
  types := [{ params := [], results := [.i64] }],
  funcs := [
    { typeIdx := 0, locals := [], body := [.i64Const 1] },
    { typeIdx := 0, locals := [], body := [.i64Const 0] }
  ],
  hasTable := true, tableMin := 256, tableMax := 256, memMinPages := 16, memMaxPages := 16,
  exports := [
    { name := "memory", kind := .mem, idx := 0 },
    { name := "tbl", kind := .table, idx := 0 },
    { name := "deck_sim_hash_lo", kind := .func, idx := 0 },
    { name := "deck_sim_hash_hi", kind := .func, idx := 1 }
  ]
}

theorem witness_reject_wasm_const_hash_stub :
    -- Proves a cheating `deck_sim_hash_lo := [i64.const 1], deck_sim_hash_hi := [i64.const 0]` stub FAILS `VerifiedWasmSemantics`!
    let badImpl : WasmEmitterImpl := {
      deckAst := stubConstHashDeck, modal16Ast := toyValidMod,
      deckWasmBytes := encodeWasmModule stubConstHashDeck, modal16WasmBytes := encodeWasmModule toyValidMod
    }
    ¬ VerifiedWasmSemantics badImpl := by
  dsimp only; intro h
  rcases h.simHashNonTrivial.1 with ⟨fuel, hLo, _⟩
  have hDec : decodeWasmModule (encodeWasmModule stubConstHashDeck) = some stubConstHashDeck := rfl
  simp only [evalWasmBytesCall, hDec] at hLo
  cases fuel with
  | zero =>
    have h0 : evalWasmCall stubConstHashDeck "deck_sim_hash_lo" [] (emptyWasmMem 16) 0 = .outOfFuel := rfl
    rw [h0] at hLo; cases hLo
  | succ f1 =>
    cases f1 with
    | zero =>
      have h1 : evalWasmCall stubConstHashDeck "deck_sim_hash_lo" [] (emptyWasmMem 16) 1 = .outOfFuel := rfl
      rw [h1] at hLo; cases hLo
    | succ f2 =>
      have hWasm : wasmStepInst.wasmEvalInsts stubConstHashDeck defaultF32Oracle [] (f2 + 2)
          [.i64Const 1] [] [] (emptyWasmMem 16) =
          .ok [.vI64 1#64] [] (emptyWasmMem 16) := by
        rw [wasmStepInst.wasmEvalInsts.eq_def]; dsimp only
        rw [wasmStepInst.eq_def]; dsimp only
        rw [wasmStepInst.wasmEvalInsts.eq_def]; rfl
      have hStep : evalWasmCall stubConstHashDeck "deck_sim_hash_lo" [] (emptyWasmMem 16) (f2 + 2) =
          .ok [.vI64 1#64] (emptyWasmMem 16) := by
        unfold evalWasmCall
        have hFind : findExportFunc stubConstHashDeck "deck_sim_hash_lo" = some 0 := by decide
        rw [hFind]; dsimp only [stubConstHashDeck]
        have hChk : checkValTypes [] [] = true := rfl
        simp only [List.getElem?_cons_zero, hChk, List.append_nil, List.map_nil]
        change (match wasmStepInst.wasmEvalInsts stubConstHashDeck defaultF32Oracle [] (f2 + 2)
            [.i64Const 1] [] [] (emptyWasmMem 16) with
          | .ok s' _ m' =>
            if s'.length == 1 && checkValTypes s'.reverse [.i64] then WasmCallRes.ok s'.reverse m' else WasmCallRes.trap
          | .br 0 s' _ m' =>
            match popArgs 1 s' with
            | none => WasmCallRes.trap
            | some (resVals, _) => if checkValTypes resVals [.i64] then WasmCallRes.ok resVals m' else WasmCallRes.trap
          | .br (_ + 1) _ _ _ => WasmCallRes.trap
          | .ret s' m' =>
            match popArgs 1 s' with
            | none => WasmCallRes.trap
            | some (resVals, _) => if checkValTypes resVals [.i64] then WasmCallRes.ok resVals m' else WasmCallRes.trap
          | .trap => WasmCallRes.trap
          | .outOfFuel => WasmCallRes.outOfFuel) = WasmCallRes.ok [.vI64 1#64] (emptyWasmMem 16)
        rw [hWasm]; rfl
      rw [hStep] at hLo
      injection hLo with hVs _
      injection hVs with hV _
      injection hV with hB
      exact absurd hB (by decide)

private def stubNoopModal16 : WasmModule := {
  types := [{ params := [.i32, .i32], results := [.i32] }],
  funcs := [{ typeIdx := 0, locals := [], body := [.i32Const 2] }],
  hasTable := false, tableMin := 0, tableMax := 0, memMinPages := 1, memMaxPages := 1,
  exports := [
    { name := "memory", kind := .mem, idx := 0 },
    { name := "modal16_render", kind := .func, idx := 0 }
  ]
}

theorem witness_reject_wasm_dead_branch_invalid_bytecode :
    -- Proves Core WASM 2.0 §3.3 / Appendix A.2 static validation rejects dead-branch, uncalled-function,
    -- post-`ret` stack pollution (`[i32.const 1, ret, i64.const 99, i32.const 42]`), AND post-`ret`
    -- polymorphic `select` stack pollution (`[i32.const 1, ret, select, i32.const 42]`)!
    let badDeadBranch : WasmModule := {
      types := [{ params := [], results := [.i32] }],
      funcs := [{
        typeIdx := 0, locals := [],
        body := [.i32Const 0, .ifElse .empty [.i32Add, .localGet 999, .call 999, .br 999] [], .i32Const 1]
      }],
      hasTable := false, tableMin := 0, tableMax := 0, memMinPages := 1, memMaxPages := 1,
      exports := [{ name := "memory", kind := .mem, idx := 0 }, { name := "f", kind := .func, idx := 0 }]
    }
    let badUncalled : WasmModule := {
      types := [{ params := [], results := [.i32] }],
      funcs := [
        { typeIdx := 0, locals := [], body := [.i32Const 1] },
        { typeIdx := 0, locals := [], body := [.i64Const 7] }
      ],
      hasTable := false, tableMin := 0, tableMax := 0, memMinPages := 1, memMaxPages := 1,
      exports := [{ name := "memory", kind := .mem, idx := 0 }, { name := "f", kind := .func, idx := 0 }]
    }
    let badPostRetStack : WasmModule := {
      types := [{ params := [], results := [.i32] }],
      funcs := [{ typeIdx := 0, locals := [], body := [.i32Const 1, .ret, .i64Const 99, .i32Const 42] }],
      hasTable := false, tableMin := 0, tableMax := 0, memMinPages := 1, memMaxPages := 1,
      exports := [{ name := "memory", kind := .mem, idx := 0 }, { name := "f", kind := .func, idx := 0 }]
    }
    let badPostRetSelect : WasmModule := {
      types := [{ params := [], results := [.i32] }],
      funcs := [{ typeIdx := 0, locals := [], body := [.i32Const 1, .ret, .select, .i32Const 42] }],
      hasTable := false, tableMin := 0, tableMax := 0, memMinPages := 1, memMaxPages := 1,
      exports := [{ name := "memory", kind := .mem, idx := 0 }, { name := "f", kind := .func, idx := 0 }]
    }
    validateWasmModule badDeadBranch = false ∧
    validateWasmModule badUncalled = false ∧
    validateWasmModule badPostRetStack = false ∧
    validateWasmModule badPostRetSelect = false := by
  decide

theorem witness_reject_wasm_noop_modal16_render_stub :
    -- Proves a cheating `modal16_render := [i32.const 2]` no-op stub FAILS `VerifiedWasmSemantics`
    -- because `count = 0` must return `0#32` (and `count = 2` leaves pre-seeded NaN untouched)!
    let badImpl : WasmEmitterImpl := {
      deckAst := stubFluxDeck, modal16Ast := stubNoopModal16,
      deckWasmBytes := encodeWasmModule stubFluxDeck, modal16WasmBytes := encodeWasmModule stubNoopModal16
    }
    ¬ VerifiedWasmSemantics badImpl := by
  dsimp only; intro h
  rcases h.modal16ClampAndRender.2 defaultF32Oracle 0#32 with
    ⟨fuel, mN0, mN1, mN2, mDirty, mOut2, _, s0, _, _, _, hW0, hW1, hW2, hW3, _, hEv, hR0, _, _, _, hFin0, _⟩
  have hDec : decodeWasmModule (encodeWasmModule stubNoopModal16) = some stubNoopModal16 := rfl
  simp only [evalWasmBytesCall, hDec] at hEv
  have hSameMem : mOut2 = mDirty := by
    cases fuel with
    | zero =>
      unfold evalWasmCall at hEv
      have hFind : findExportFunc stubNoopModal16 "modal16_render" = some 0 := by decide
      rw [hFind] at hEv; dsimp only [stubNoopModal16] at hEv
      have hChk : checkValTypes [.vI32 0#32, .vI32 2#32] [.i32, .i32] = true := by decide
      simp only [List.getElem?_cons_zero, hChk, List.append_nil, List.map_nil] at hEv
      rw [wasmStepInst.wasmEvalInsts.eq_def] at hEv
      cases hEv
    | succ f1 =>
      cases f1 with
      | zero =>
        unfold evalWasmCall at hEv
        have hFind : findExportFunc stubNoopModal16 "modal16_render" = some 0 := by decide
        rw [hFind] at hEv; dsimp only [stubNoopModal16] at hEv
        have hChk : checkValTypes [.vI32 0#32, .vI32 2#32] [.i32, .i32] = true := by decide
        simp only [List.getElem?_cons_zero, hChk, List.append_nil, List.map_nil] at hEv
        rw [wasmStepInst.wasmEvalInsts.eq_def] at hEv; dsimp only at hEv
        rw [wasmStepInst.eq_def] at hEv; dsimp only at hEv
        cases hEv
      | succ f2 =>
        unfold evalWasmCall at hEv
        have hFind : findExportFunc stubNoopModal16 "modal16_render" = some 0 := by decide
        rw [hFind] at hEv; dsimp only [stubNoopModal16] at hEv
        have hChk : checkValTypes [.vI32 0#32, .vI32 2#32] [.i32, .i32] = true := by decide
        simp only [List.getElem?_cons_zero, hChk, List.append_nil, List.map_nil] at hEv
        rw [wasmStepInst.wasmEvalInsts.eq_def] at hEv; dsimp only at hEv
        rw [wasmStepInst.eq_def] at hEv; dsimp only at hEv
        rw [wasmStepInst.wasmEvalInsts.eq_def] at hEv; dsimp only at hEv
        have hBit : BitVec.ofInt 32 2 = 2#32 := by decide
        simp only [hBit, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hEv
        simp only [List.reverse_cons, List.reverse_nil, List.nil_append] at hEv
        cases hEv
        rfl
  rw [hSameMem] at hR0
  have hMem : wasmReadU32LE mDirty 0 = some 0x7FC00000#32 := by
    have hPipe : (do
      let m0 ← wasmWriteU32LE (emptyWasmMem 1) (0#32 &&& 0xFFFC#32).toNat 0x7FC00000#32
      let m1 ← wasmWriteU32LE m0 ((0#32 + 4#32) &&& 0xFFFC#32).toNat 0x7FC00000#32
      let m2 ← wasmWriteU32LE m1 ((0#32 + 8#32) &&& 0xFFFC#32).toNat 0x7FC00000#32
      let m3 ← wasmWriteU32LE m2 ((0#32 + 12#32) &&& 0xFFFC#32).toNat 0x7FC00000#32
      wasmReadU32LE m3 0) = some 0x7FC00000#32 := by
      set_option maxRecDepth 4096 in decide
    simp only [Bind.bind, Option.bind, hW0, hW1, hW2, hW3] at hPipe
    exact hPipe
  have hZ : (0#32 &&& 0xFFFC#32).toNat = 0 := rfl
  rw [hZ] at hR0
  rw [hMem] at hR0
  injection hR0 with hS0
  subst hS0
  exact absurd hFin0 (by decide)

theorem witness_reject_wasm_fake_emitter_stub :
    let badImpl : WasmEmitterImpl := {
      deckAst := toyValidMod, modal16Ast := toyValidMod,
      deckWasmBytes := encodeWasmModule toyValidMod, modal16WasmBytes := encodeWasmModule toyValidMod
    }
    ¬ VerifiedWasmSemantics badImpl := by
  dsimp only; intro h
  have h16 := h.deckDecodesClean.2.2.1
  simp [toyValidMod] at h16

end Wrela.Spec.WasmSemantics
