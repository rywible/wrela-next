/-
PHASE Transactional Control ISA Specification (`Wrela.Spec.PhaseIsa`).

Pure-Kernel Tier (`Init` / `Std` + `Wrela.Spec.Genesis` only).
Defines the closed `PhaseOp` enum (`0` wildcards, `LD_VEC3`/`ST_VEC3` DELETED per Rule 10 —
lowered to `3 × LD_32`/`ST_32`), `code >> 3` zero-overlap format bands, natural-alignment
bitmask sandbox (`W ∈ {1, 2, 4, 8, 16}`), trap-free `DIV`/`REM`, and branchless `MEM_COPY_R` clamp.
-/

import Wrela.Spec.Genesis

namespace Wrela.Spec.PhaseIsa

open Wrela.Spec.Genesis

/-- Closed PHASE instruction format enum (`7` formats). -/
inductive PhaseFormat where
  | fmtR
  | fmtI
  | fmtM
  | fmtMIdx
  | fmtB
  | fmtC
  | fmtE
  deriving DecidableEq, BEq

/-- Closed 4-region memory enum (`DATA` is strictly read-only). -/
inductive PhaseRegion where
  | scratch
  | sim
  | persist
  | data
  deriving DecidableEq, BEq

def PhaseRegion.code : PhaseRegion → BitVec 2
  | .scratch => 0#2
  | .sim     => 1#2
  | .persist => 2#2
  | .data    => 3#2

def PhaseRegion.ofCode (c : BitVec 2) : PhaseRegion :=
  if c == 0#2 then .scratch
  else if c == 1#2 then .sim
  else if c == 2#2 then .persist
  else .data

def PhaseRegion.writable : PhaseRegion → Bool
  | .scratch => true
  | .sim     => true
  | .persist => true
  | .data    => false

/-- Closed `PhaseOp` enum (`117` opcodes; `LD_VEC3` and `ST_VEC3` DELETED per Rule 10; `0` wildcards). -/
inductive PhaseOp where
  -- Band 0..1 (Format R, 0..15)
  | nop | trap | mov | select | convert | memCopyR | memFillR
  | i32Add | i32Sub | i32Mul | i32DivS | i32DivU | i32RemS | i32RemU | i32And | i32Or
  -- Band 2..3 (Format R, 16..31)
  | i32Xor | i32Shl | i32ShrS | i32ShrU | i32Unary | i32Cmp
  | i64Add | i64Sub | i64Mul | i64DivS | i64DivU | i64RemS | i64RemU | i64And | i64Or | i64Xor
  -- Band 4..5 (Format R, 32..47)
  | i64Shl | i64ShrS | i64ShrU | i64Cmp
  | f32Add | f32Sub | f32Mul | f32Div | f32Min | f32Max | f32Unary | f32Cmp
  | f64Add | f64Sub | f64Mul | f64Div
  -- Band 6..7 (Format R + CAP_MATH, 48..63)
  | f64Min | f64Max | f64Unary | f64Cmp
  | v128F32x4Add | v128F32x4Sub | v128F32x4Mul | v128F32x4Div
  | v128F32x4Misc | v128I32x4Bit | v128Lane
  | q32Alu | motorOp | vec3Op | strictMath | hashPrng
  -- Band 8..9 (Format I, 64..79)
  | constI13 | constPool | i32Addi | i32Andi | i32Ori | i32Xori
  | i32Shli | i32ShriS | i32ShriU | i32CmpiEq | i32CmpiLtS | i32CmpiLtU
  | scratchAlloc | scratchReset | fluxRef | regionSize
  -- Band 10..11 (Format M / M-Idx, 80..95; slots 86 & 92 reserved after deleting LD_VEC3/ST_VEC3)
  | ldU8 | ldI8 | ldU16 | ldI16 | ld32 | ld64 | ld128
  | st8 | st16 | st32 | st64 | st128
  | ldIdx | stIdx
  -- Band 12..13 (Format B, 96..104)
  | block | loop | elseOp | endOp | retOp | ifOp | br | brIf | brIfZ
  -- Band 14 (Format C, 112..119)
  | call | callIndirect | tailCall | tailCallIndirect
  | capSimOp | capFluxOp | capGraphSpatialOp | capIoOp
  -- Band 15 (Format E, 2-word, 120..127)
  | const64 | constV128 | brTable | brFar | ldWide | stWide | graphPassDesc | opExt
  deriving DecidableEq, BEq

/-- Exhaustive list of all `119` `PhaseOp` constructors (`0` stubs, `N/N` coverage target). -/
def allPhaseOps : List PhaseOp := [
  .nop, .trap, .mov, .select, .convert, .memCopyR, .memFillR,
  .i32Add, .i32Sub, .i32Mul, .i32DivS, .i32DivU, .i32RemS, .i32RemU, .i32And, .i32Or,
  .i32Xor, .i32Shl, .i32ShrS, .i32ShrU, .i32Unary, .i32Cmp,
  .i64Add, .i64Sub, .i64Mul, .i64DivS, .i64DivU, .i64RemS, .i64RemU, .i64And, .i64Or, .i64Xor,
  .i64Shl, .i64ShrS, .i64ShrU, .i64Cmp,
  .f32Add, .f32Sub, .f32Mul, .f32Div, .f32Min, .f32Max, .f32Unary, .f32Cmp,
  .f64Add, .f64Sub, .f64Mul, .f64Div,
  .f64Min, .f64Max, .f64Unary, .f64Cmp,
  .v128F32x4Add, .v128F32x4Sub, .v128F32x4Mul, .v128F32x4Div,
  .v128F32x4Misc, .v128I32x4Bit, .v128Lane,
  .q32Alu, .motorOp, .vec3Op, .strictMath, .hashPrng,
  .constI13, .constPool, .i32Addi, .i32Andi, .i32Ori, .i32Xori,
  .i32Shli, .i32ShriS, .i32ShriU, .i32CmpiEq, .i32CmpiLtS, .i32CmpiLtU,
  .scratchAlloc, .scratchReset, .fluxRef, .regionSize,
  .ldU8, .ldI8, .ldU16, .ldI16, .ld32, .ld64, .ld128,
  .st8, .st16, .st32, .st64, .st128, .ldIdx, .stIdx,
  .block, .loop, .elseOp, .endOp, .retOp, .ifOp, .br, .brIf, .brIfZ,
  .call, .callIndirect, .tailCall, .tailCallIndirect,
  .capSimOp, .capFluxOp, .capGraphSpatialOp, .capIoOp,
  .const64, .constV128, .brTable, .brFar, .ldWide, .stWide, .graphPassDesc, .opExt
]

/-- Maps every `PhaseOp` to its canonical 7-bit opcode (`0..127`). -/
def PhaseOp.code : PhaseOp → BitVec 7
  | .nop => 0#7 | .trap => 1#7 | .mov => 2#7 | .select => 3#7
  | .convert => 4#7 | .memCopyR => 5#7 | .memFillR => 6#7
  | .i32Add => 7#7 | .i32Sub => 8#7 | .i32Mul => 9#7
  | .i32DivS => 10#7 | .i32DivU => 11#7 | .i32RemS => 12#7 | .i32RemU => 13#7
  | .i32And => 14#7 | .i32Or => 15#7
  | .i32Xor => 16#7 | .i32Shl => 17#7 | .i32ShrS => 18#7 | .i32ShrU => 19#7
  | .i32Unary => 20#7 | .i32Cmp => 21#7
  | .i64Add => 22#7 | .i64Sub => 23#7 | .i64Mul => 24#7
  | .i64DivS => 25#7 | .i64DivU => 26#7 | .i64RemS => 27#7 | .i64RemU => 28#7
  | .i64And => 29#7 | .i64Or => 30#7 | .i64Xor => 31#7
  | .i64Shl => 32#7 | .i64ShrS => 33#7 | .i64ShrU => 34#7 | .i64Cmp => 35#7
  | .f32Add => 36#7 | .f32Sub => 37#7 | .f32Mul => 38#7 | .f32Div => 39#7
  | .f32Min => 40#7 | .f32Max => 41#7 | .f32Unary => 42#7 | .f32Cmp => 43#7
  | .f64Add => 44#7 | .f64Sub => 45#7 | .f64Mul => 46#7 | .f64Div => 47#7
  | .f64Min => 48#7 | .f64Max => 49#7 | .f64Unary => 50#7 | .f64Cmp => 51#7
  | .v128F32x4Add => 52#7 | .v128F32x4Sub => 53#7 | .v128F32x4Mul => 54#7 | .v128F32x4Div => 55#7
  | .v128F32x4Misc => 56#7 | .v128I32x4Bit => 57#7 | .v128Lane => 58#7
  | .q32Alu => 59#7 | .motorOp => 60#7 | .vec3Op => 61#7 | .strictMath => 62#7 | .hashPrng => 63#7
  | .constI13 => 64#7 | .constPool => 65#7 | .i32Addi => 66#7 | .i32Andi => 67#7
  | .i32Ori => 68#7 | .i32Xori => 69#7 | .i32Shli => 70#7 | .i32ShriS => 71#7
  | .i32ShriU => 72#7 | .i32CmpiEq => 73#7 | .i32CmpiLtS => 74#7 | .i32CmpiLtU => 75#7
  | .scratchAlloc => 76#7 | .scratchReset => 77#7 | .fluxRef => 78#7 | .regionSize => 79#7
  | .ldU8 => 80#7 | .ldI8 => 81#7 | .ldU16 => 82#7 | .ldI16 => 83#7
  | .ld32 => 84#7 | .ld64 => 85#7 | .ld128 => 87#7
  | .st8 => 88#7 | .st16 => 89#7 | .st32 => 90#7 | .st64 => 91#7 | .st128 => 93#7
  | .ldIdx => 94#7 | .stIdx => 95#7
  | .block => 96#7 | .loop => 97#7 | .elseOp => 98#7 | .endOp => 99#7
  | .retOp => 100#7 | .ifOp => 101#7 | .br => 102#7 | .brIf => 103#7 | .brIfZ => 104#7
  | .call => 112#7 | .callIndirect => 113#7 | .tailCall => 114#7 | .tailCallIndirect => 115#7
  | .capSimOp => 116#7 | .capFluxOp => 117#7 | .capGraphSpatialOp => 118#7 | .capIoOp => 119#7
  | .const64 => 120#7 | .constV128 => 121#7 | .brTable => 122#7 | .brFar => 123#7
  | .ldWide => 124#7 | .stWide => 125#7 | .graphPassDesc => 126#7 | .opExt => 127#7

/-- Determines format purely from `code >> 3` (`0..15`, zero overlap). -/
def formatOfCode (c : BitVec 7) : PhaseFormat :=
  let band := (c >>> 3).toNat
  if band ≤ 7 then .fmtR
  else if band ≤ 9 then .fmtI
  else if band ≤ 11 then
    if c == 94#7 || c == 95#7 then .fmtMIdx else .fmtM
  else if band ≤ 13 then .fmtB
  else if band == 14 then .fmtC
  else .fmtE

/-- Word length (`2` for Band 15 Format E, `1` for all other ops). -/
def wordLenOfCode (c : BitVec 7) : Nat :=
  if formatOfCode c == .fmtE then 2 else 1

/-- Total `PhaseOp` format classifier (`0` wildcards). -/
def PhaseOp.format : PhaseOp → PhaseFormat
  | .nop | .trap | .mov | .select | .convert | .memCopyR | .memFillR
  | .i32Add | .i32Sub | .i32Mul | .i32DivS | .i32DivU | .i32RemS | .i32RemU | .i32And | .i32Or
  | .i32Xor | .i32Shl | .i32ShrS | .i32ShrU | .i32Unary | .i32Cmp
  | .i64Add | .i64Sub | .i64Mul | .i64DivS | .i64DivU | .i64RemS | .i64RemU | .i64And | .i64Or | .i64Xor
  | .i64Shl | .i64ShrS | .i64ShrU | .i64Cmp
  | .f32Add | .f32Sub | .f32Mul | .f32Div | .f32Min | .f32Max | .f32Unary | .f32Cmp
  | .f64Add | .f64Sub | .f64Mul | .f64Div
  | .f64Min | .f64Max | .f64Unary | .f64Cmp
  | .v128F32x4Add | .v128F32x4Sub | .v128F32x4Mul | .v128F32x4Div
  | .v128F32x4Misc | .v128I32x4Bit | .v128Lane
  | .q32Alu | .motorOp | .vec3Op | .strictMath | .hashPrng => .fmtR
  | .constI13 | .constPool | .i32Addi | .i32Andi | .i32Ori | .i32Xori
  | .i32Shli | .i32ShriS | .i32ShriU | .i32CmpiEq | .i32CmpiLtS | .i32CmpiLtU
  | .scratchAlloc | .scratchReset | .fluxRef | .regionSize => .fmtI
  | .ldU8 | .ldI8 | .ldU16 | .ldI16 | .ld32 | .ld64 | .ld128
  | .st8 | .st16 | .st32 | .st64 | .st128 => .fmtM
  | .ldIdx | .stIdx => .fmtMIdx
  | .block | .loop | .elseOp | .endOp | .retOp | .ifOp | .br | .brIf | .brIfZ => .fmtB
  | .call | .callIndirect | .tailCall | .tailCallIndirect
  | .capSimOp | .capFluxOp | .capGraphSpatialOp | .capIoOp => .fmtC
  | .const64 | .constV128 | .brTable | .brFar | .ldWide | .stWide | .graphPassDesc | .opExt => .fmtE

/-- Decodes a 7-bit opcode (`86` and `92` are permanently unassigned after deleting `LD_VEC3`/`ST_VEC3`). -/
def PhaseOp.ofCode (c : BitVec 7) : Option PhaseOp :=
  allPhaseOps.find? (fun op => op.code == c)

/-- Valid power-of-2 region mask `regionMask = 2^k - 1` for `6 <= k <= 28` (`64 B .. 256 MiB`). -/
def isValidRegionMask (m : BitVec 32) : Bool :=
  (m >= 63#32) && (m <= 0x0FFFFFFF#32) && (((m + 1#32) &&& m) == 0#32)

/-- Natural-alignment bitmask sandbox (`W ∈ {1, 2, 4, 8, 16}` -> `alignMask = !(W - 1)`). -/
def sandboxAddr (base off regionMask alignMask : BitVec 32) : BitVec 32 :=
  (base + off) &&& (regionMask &&& alignMask)

/-- Trap-free signed 32-bit division (`b == 0 -> 0`, `INT_MIN / -1 -> INT_MIN`). -/
def trapFreeDivS32 (a b : BitVec 32) : BitVec 32 :=
  if b == 0#32 then 0#32
  else if a == 0x80000000#32 && b == 0xFFFFFFFF#32 then 0x80000000#32
  else BitVec.sdiv a b

/-- Trap-free signed 32-bit remainder (`b == 0 || (INT_MIN, -1) -> 0`). -/
def trapFreeRemS32 (a b : BitVec 32) : BitVec 32 :=
  if b == 0#32 || (a == 0x80000000#32 && b == 0xFFFFFFFF#32) then 0#32
  else BitVec.srem a b

/-- Trap-free unsigned 32-bit division (`b == 0 -> 0`). -/
def trapFreeDivU32 (a b : BitVec 32) : BitVec 32 :=
  if b == 0#32 then 0#32 else a / b

/-- Trap-free unsigned 32-bit remainder (`b == 0 -> 0`). -/
def trapFreeRemU32 (a b : BitVec 32) : BitVec 32 :=
  if b == 0#32 then 0#32 else a % b

/-- Underflow-safe branchless `MEM_COPY_R` length clamp:
    computes `min(len, min(satSub(dstSz, dstOff), satSub(srcSz, srcOff)))`. -/
def memCopyClampLen (len dstSz dstOff srcSz srcOff : BitVec 32) : BitVec 32 :=
  let remDst := if dstOff ≤ dstSz then dstSz - dstOff else 0#32
  let remSrc := if srcOff ≤ srcSz then srcSz - srcOff else 0#32
  let cap := if remDst ≤ remSrc then remDst else remSrc
  if len ≤ cap then len else cap

/-- Static check rejecting stores to read-only `DATA` region (`region == .data`). -/
def phaseStoreAllowed (region : PhaseRegion) : Bool :=
  region.writable

/-- Pure-Kernel band consistency theorem: `formatOfCode op.code = op.format` for all `119` ops. -/
theorem phaseOp_format_consistent (op : PhaseOp) : formatOfCode op.code = op.format := by
  cases op <;> rfl

/-- Pure-Kernel proof that deleted opcodes `86` (`LD_VEC3`) and `92` (`ST_VEC3`) do not decode. -/
theorem vec3_opcodes_deleted :
    PhaseOp.ofCode 86#7 = none ∧ PhaseOp.ofCode 92#7 = none := by
  decide

/-- Locked Pure-Kernel `VerifiedPhaseIsa` contract. -/
structure VerifiedPhaseIsa where
  u8Safe : ∀ base off mask : BitVec 32, isValidRegionMask mask = true →
    sandboxAddr base off mask 0xFFFFFFFF#32 ≤ mask
  u16Safe : ∀ base off mask : BitVec 32, isValidRegionMask mask = true →
    let a := sandboxAddr base off mask 0xFFFFFFFE#32
    a + 1#32 ≤ mask ∧ (a >>> 6) = ((a + 1#32) >>> 6)
  u32Safe : ∀ base off mask : BitVec 32, isValidRegionMask mask = true →
    let a := sandboxAddr base off mask 0xFFFFFFFC#32
    a + 3#32 ≤ mask ∧ (a >>> 6) = ((a + 3#32) >>> 6)
  u64Safe : ∀ base off mask : BitVec 32, isValidRegionMask mask = true →
    let a := sandboxAddr base off mask 0xFFFFFFF8#32
    a + 7#32 ≤ mask ∧ (a >>> 6) = ((a + 7#32) >>> 6)
  v128Safe : ∀ base off mask : BitVec 32, isValidRegionMask mask = true →
    let a := sandboxAddr base off mask 0xFFFFFFF0#32
    a + 15#32 ≤ mask ∧ (a >>> 6) = ((a + 15#32) >>> 6)
  clampSafe : ∀ len dstSz dstOff srcSz srcOff : BitVec 32,
    let n := memCopyClampLen len dstSz dstOff srcSz srcOff
    n ≤ len ∧ (dstOff ≤ dstSz → n ≤ dstSz - dstOff) ∧ (srcOff ≤ srcSz → n ≤ srcSz - srcOff)

-- Concrete positive & negative witnesses (Pure-Kernel)

theorem witness_accept_phase_isa :
    PhaseOp.ofCode PhaseOp.st32.code = some .st32 ∧
    phaseStoreAllowed .sim = true ∧
    memCopyClampLen 32#32 64#32 48#32 64#32 40#32 = 16#32 := by
  decide

theorem witness_reject_phase_data_write :
    phaseStoreAllowed .data = false := by
  decide

theorem witness_reject_phase_clamp_underflow :
    -- When `dstOff > dstSz`, clamp MUST yield `0` (not wrapped `u32` underflow `0xFFFF_FFF0`)
    memCopyClampLen 32#32 64#32 80#32 64#32 0#32 = 0#32 ∧
    memCopyClampLen 32#32 64#32 80#32 64#32 0#32 ≠ 32#32 := by
  decide

end Wrela.Spec.PhaseIsa
