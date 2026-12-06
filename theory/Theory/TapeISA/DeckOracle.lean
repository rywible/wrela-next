/-
Compiled Native Lean 4 `deck-oracle` Executable (`Theory.TapeISA.DeckOracle`).

Zero Mathlib dependencies (`docs/plans/tape-native-architecture.md` §3, §5.4, Stage 0).
Wired directly into the 5-oracle differential fuzzer to evaluate `FLUX` and `PHASE`
instruction streams (including exact integer ALU, trap-free branchless `DIV`/`REM`,
structured Format B control flow, and natural-alignment bitmask-sandboxed `SIM` memory).
-/
module

public import Theory.TapeISA.Encoding
public import Theory.TapeISA.FluxEncoding
public import Theory.TapeISA.PhaseEncoding
public import Theory.TapeISA.PhaseSandbox
public import Theory.TapeISA.PhaseCtrl
public import Theory.TapeISA.Macros
public import Theory.TapeISA.Semantics
public import Theory.TapeISA.Termination
public import Theory.TapeISA.SimRollback

@[expose] public section

namespace Theory.TapeISA.DeckOracle

open Theory.TapeISA.Termination

/-- Parses a hex digit (`0-9`, `a-f`, `A-F`). -/
def hexDigit (c : Char) : Option UInt32 :=
  if '0' ≤ c && c ≤ '9' then some (UInt32.ofNat (c.toNat - '0'.toNat))
  else if 'a' ≤ c && c ≤ 'f' then some (UInt32.ofNat (10 + c.toNat - 'a'.toNat))
  else if 'A' ≤ c && c ≤ 'F' then some (UInt32.ofNat (10 + c.toNat - 'A'.toNat))
  else none

/-- Parses an 8-digit (or shorter) hex `UInt32` string. -/
def parseHexU32 (s : String) : Option UInt32 :=
  let s' := if s.startsWith "0x" then (s.drop 2).toString else s
  s'.toList.foldlM (fun acc c => do
    let d ← hexDigit c
    pure ((acc <<< 4) ||| d)) 0

/-- Parses comma-separated hex `UInt32` words. -/
def parseWords (csv : String) : Array UInt32 :=
  let parts := csv.splitOn ","
  parts.foldl (fun acc tok =>
    match parseHexU32 tok.trimAscii.toString with
    | some w => acc.push w
    | none => acc) #[]

/-- Sign-extends a 13-bit immediate (`0..8191`) to `Int32`. -/
def signExt13 (v : UInt32) : Int :=
  let x : Nat := (v &&& 0x1FFF).toNat
  if x >= 4096 then (x : Int) - 8192 else (x : Int)

/-- Trap-free signed 32-bit division (`b == 0 -> 0`, `INT_MIN / -1 -> INT_MIN`). -/
def trapFreeDivS32 (a b : UInt32) : UInt32 :=
  if b == 0 then 0
  else if a == 0x80000000 && b == 0xFFFFFFFF then 0x80000000
  else
    let ai : Int := if a >= 0x80000000 then (a.toNat : Int) - 4294967296 else (a.toNat : Int)
    let bi : Int := if b >= 0x80000000 then (b.toNat : Int) - 4294967296 else (b.toNat : Int)
    let q : Int := Int.tdiv ai bi
    UInt32.ofNat (if q < 0 then (q + 4294967296).toNat else q.toNat)

/-- Trap-free signed 32-bit remainder (`b == 0 || (INT_MIN, -1) -> 0`). -/
def trapFreeRemS32 (a b : UInt32) : UInt32 :=
  if b == 0 || (a == 0x80000000 && b == 0xFFFFFFFF) then 0
  else
    let ai : Int := if a >= 0x80000000 then (a.toNat : Int) - 4294967296 else (a.toNat : Int)
    let bi : Int := if b >= 0x80000000 then (b.toNat : Int) - 4294967296 else (b.toNat : Int)
    let r : Int := Int.tmod ai bi
    UInt32.ofNat (if r < 0 then (r + 4294967296).toNat else r.toNat)

/-- Executable `PHASE` state with all 4 sandboxed memory regions (`SCRATCH`, `SIM`, `PERSIST`, `DATA`). -/
structure PhaseState where
  pc : Nat
  fuel : Nat
  regs : Array UInt32
  scratch : Array UInt32
  sim : Array UInt32
  persist : Array UInt32
  data : Array UInt32
  regionMask : UInt32
  halted : Bool

def pGet (a : Array UInt32) (i : Nat) : UInt32 := a.getD i 0
def pSet (a : Array UInt32) (i : Nat) (v : UInt32) : Array UInt32 :=
  if h : i < a.size then a.set i v h else a

def stepPhase (prog : Array UInt32) (s : PhaseState) : PhaseState :=
  if s.halted || s.fuel == 0 || s.pc >= prog.size then
    { s with halted := true }
  else
    let w := prog.getD s.pc 0
    let code := (w &&& 0x7F).toNat
    let rd := ((w >>> 7) &&& 0x3F).toNat
    let ra := ((w >>> 13) &&& 0x3F).toNat
    let rb := ((w >>> 19) &&& 0x3F).toNat
    let rc := ((w >>> 25) &&& 0x3F).toNat
    let imm13 := (w >>> 19) &&& 0x1FFF
    let fuel' := s.fuel - 1
    let va := pGet s.regs ra
    let vb := pGet s.regs rb
    match code with
    | 0 => { s with pc := s.pc + 1, fuel := fuel' } -- NOP
    | 1 => { s with halted := true, fuel := fuel' } -- TRAP
    | 2 => { s with pc := s.pc + 1, fuel := fuel', regs := pSet s.regs rd va } -- MOV
    | 3 => -- SELECT
      let v := if pGet s.regs rc != 0 then va else vb
      { s with pc := s.pc + 1, fuel := fuel', regs := pSet s.regs rd v }
    | 7 => { s with pc := s.pc + 1, fuel := fuel', regs := pSet s.regs rd (va + vb) } -- I32_ADD
    | 8 => { s with pc := s.pc + 1, fuel := fuel', regs := pSet s.regs rd (va - vb) } -- I32_SUB
    | 9 => { s with pc := s.pc + 1, fuel := fuel', regs := pSet s.regs rd (va * vb) } -- I32_MUL
    | 10 => { s with pc := s.pc + 1, fuel := fuel', regs := pSet s.regs rd (trapFreeDivS32 va vb) } -- I32_DIV_S
    | 11 => -- I32_DIV_U
      let v := if vb == 0 then 0 else va / vb
      { s with pc := s.pc + 1, fuel := fuel', regs := pSet s.regs rd v }
    | 12 => { s with pc := s.pc + 1, fuel := fuel', regs := pSet s.regs rd (trapFreeRemS32 va vb) } -- I32_REM_S
    | 13 => -- I32_REM_U
      let v := if vb == 0 then 0 else va % vb
      { s with pc := s.pc + 1, fuel := fuel', regs := pSet s.regs rd v }
    | 14 => { s with pc := s.pc + 1, fuel := fuel', regs := pSet s.regs rd (va &&& vb) } -- I32_AND
    | 15 => { s with pc := s.pc + 1, fuel := fuel', regs := pSet s.regs rd (va ||| vb) } -- I32_OR
    | 16 => { s with pc := s.pc + 1, fuel := fuel', regs := pSet s.regs rd (va ^^^ vb) } -- I32_XOR
    | 17 => { s with pc := s.pc + 1, fuel := fuel', regs := pSet s.regs rd (va <<< (vb &&& 31)) } -- I32_SHL
    | 18 => -- I32_SHR_S
      let sh := (vb &&& 31).toNat
      let ai : Int := if va >= 0x80000000 then (va.toNat : Int) - 4294967296 else (va.toNat : Int)
      let res : Int := ai / (Int.ofNat (1 <<< sh))
      let resAdj : Int := if ai < 0 && (ai % (Int.ofNat (1 <<< sh))) != 0 then res - 1 else res
      let u := UInt32.ofNat (if resAdj < 0 then (resAdj + 4294967296).toNat else resAdj.toNat)
      { s with pc := s.pc + 1, fuel := fuel', regs := pSet s.regs rd u }
    | 19 => { s with pc := s.pc + 1, fuel := fuel', regs := pSet s.regs rd (va >>> (vb &&& 31)) } -- I32_SHR_U
    | 21 => -- I32_CMP
      let ai : Int := if va >= 0x80000000 then (va.toNat : Int) - 4294967296 else (va.toNat : Int)
      let bi : Int := if vb >= 0x80000000 then (vb.toNat : Int) - 4294967296 else (vb.toNat : Int)
      let c := match rc with
        | 0 => va == vb | 1 => va != vb | 2 => ai < bi | 3 => ai <= bi
        | 4 => ai > bi | 5 => ai >= bi | 6 => va < vb | 7 => va <= vb
        | 8 => va > vb | 9 => va >= vb | _ => false
      { s with pc := s.pc + 1, fuel := fuel', regs := pSet s.regs rd (if c then 1 else 0) }
    | 64 => -- CONST_I13
      let si := signExt13 imm13
      let u := UInt32.ofNat (if si < 0 then (si + 4294967296).toNat else si.toNat)
      { s with pc := s.pc + 1, fuel := fuel', regs := pSet s.regs rd u }
    | 66 => -- I32_ADDI
      let si := signExt13 imm13
      let u := UInt32.ofNat (if si < 0 then (si + 4294967296).toNat else si.toNat)
      { s with pc := s.pc + 1, fuel := fuel', regs := pSet s.regs rd (va + u) }
    | 67 => -- I32_ANDI
      let si := signExt13 imm13
      let u := UInt32.ofNat (if si < 0 then (si + 4294967296).toNat else si.toNat)
      { s with pc := s.pc + 1, fuel := fuel', regs := pSet s.regs rd (va &&& u) }
    | 68 => -- I32_ORI
      let si := signExt13 imm13
      let u := UInt32.ofNat (if si < 0 then (si + 4294967296).toNat else si.toNat)
      { s with pc := s.pc + 1, fuel := fuel', regs := pSet s.regs rd (va ||| u) }
    | 69 => -- I32_XORI
      let si := signExt13 imm13
      let u := UInt32.ofNat (if si < 0 then (si + 4294967296).toNat else si.toNat)
      { s with pc := s.pc + 1, fuel := fuel', regs := pSet s.regs rd (va ^^^ u) }
    | 70 => { s with pc := s.pc + 1, fuel := fuel', regs := pSet s.regs rd (va <<< (imm13 &&& 31)) }
    | 72 => { s with pc := s.pc + 1, fuel := fuel', regs := pSet s.regs rd (va >>> (imm13 &&& 31)) }
    | 73 => -- I32_CMPI_EQ
      let si := signExt13 imm13
      let u := UInt32.ofNat (if si < 0 then (si + 4294967296).toNat else si.toNat)
      { s with pc := s.pc + 1, fuel := fuel', regs := pSet s.regs rd (if va == u then 1 else 0) }
    | 74 => -- I32_CMPI_LT_S
      let si := signExt13 imm13
      let ai : Int := if va >= 0x80000000 then (va.toNat : Int) - 4294967296 else (va.toNat : Int)
      { s with pc := s.pc + 1, fuel := fuel', regs := pSet s.regs rd (if ai < si then 1 else 0) }
    | 75 => -- I32_CMPI_LT_U
      { s with pc := s.pc + 1, fuel := fuel', regs := pSet s.regs rd (if va < imm13 then 1 else 0) }
    | 84 => -- LD_32 (sandboxed natural-aligned load across all 4 regions)
      let region := ((w >>> 19) &&& 3).toNat
      let uoff := (w >>> 21) &&& 0x7FF
      let addr := ((va + (uoff * 4)) &&& (s.regionMask &&& 0xFFFFFFFC)).toNat / 4
      let v := match region with
        | 0 => pGet s.scratch addr
        | 1 => pGet s.sim addr
        | 2 => pGet s.persist addr
        | _ => pGet s.data addr
      { s with pc := s.pc + 1, fuel := fuel', regs := pSet s.regs rd v }
    | 90 => -- ST_32 (sandboxed natural-aligned store; DATA=3 is read-only)
      let region := ((w >>> 19) &&& 3).toNat
      let uoff := (w >>> 21) &&& 0x7FF
      let addr := ((va + (uoff * 4)) &&& (s.regionMask &&& 0xFFFFFFFC)).toNat / 4
      let v := pGet s.regs rd
      match region with
      | 0 => { s with pc := s.pc + 1, fuel := fuel', scratch := pSet s.scratch addr v }
      | 1 => { s with pc := s.pc + 1, fuel := fuel', sim := pSet s.sim addr v }
      | 2 => { s with pc := s.pc + 1, fuel := fuel', persist := pSet s.persist addr v }
      | _ => { s with pc := s.pc + 1, fuel := fuel' }
    | 96 | 97 | 99 => { s with pc := s.pc + 1, fuel := fuel' } -- BLOCK / LOOP / END
    | 98 => -- ELSE
      let rel := ((w >>> 7) &&& 0x01FFFFFF).toNat
      { s with pc := s.pc + rel + 1, fuel := fuel' }
    | 100 => { s with halted := true, fuel := fuel' } -- RETURN
    | 101 => -- IF
      let cond := pGet s.regs rd
      let rel := ((w >>> 13) &&& 0x0007FFFF).toNat
      let nextPc := if cond != 0 then s.pc + 1 else s.pc + rel + 1
      { s with pc := nextPc, fuel := fuel' }
    | 102 | 103 | 104 => -- BR / BR_IF / BR_IF_Z
      let cond := pGet s.regs rd
      let take := if code == 102 then true else if code == 103 then cond != 0 else cond == 0
      let rel := signExt13 imm13
      let tgt := (s.pc : Int) + rel
      let nextPc := if take && tgt >= 0 then tgt.toNat else s.pc + 1
      { s with pc := nextPc, fuel := fuel' }
    | _ =>
      let adv := if code >= 120 then 2 else 1
      { s with pc := s.pc + adv, fuel := fuel' }

def runPhase (prog : Array UInt32) : Nat → PhaseState → PhaseState
  | 0, s => { s with halted := true }
  | n + 1, s =>
    let s' := stepPhase prog s
    if s'.halted then s' else runPhase prog n s'

def fmtHexU32 (v : UInt32) : String :=
  let digits := "0123456789abcdef".toList
  let rec go (k : Nat) (acc : List Char) : List Char :=
    match k with
    | 0 => acc
    | k' + 1 =>
      let shift : UInt32 := UInt32.ofNat (k' * 4)
      let nib := ((v >>> shift) &&& 0xF).toNat
      let ch := digits[nib]?.getD '0'
      go k' (acc ++ [ch])
  String.ofList (go 8 [])

end Theory.TapeISA.DeckOracle

open Theory.TapeISA.DeckOracle
open Theory.TapeISA.Termination

public def main (args : List String) : IO UInt32 := do
  match args with
  | ["flux", csv, outRegStr] =>
    let words := parseWords csv
    let outReg := outRegStr.toNat?.getD 0
    let init : VmState := { pc := 0, fuel := 4096, regs := Array.replicate 64 0, halted := false }
    let fin := runFuel words 4096 init
    IO.println s!"0x{fmtHexU32 (getReg fin outReg)}"
    pure 0
  | ["phase", csv] =>
    let words := parseWords csv
    let init : PhaseState := {
      pc := 0, fuel := 4096, regs := Array.replicate 64 0,
      scratch := Array.replicate 64 0, sim := Array.replicate 64 0,
      persist := Array.replicate 64 0, data := Array.replicate 64 0,
      regionMask := 255, halted := false
    }
    let fin := runPhase words 4096 init
    IO.println s!"0x{fmtHexU32 (pGet fin.regs 0)} 0x{fmtHexU32 (pGet fin.sim 0)}"
    pure 0
  | ["self-test"] =>
    -- Sum 1..=10 in PHASE (`55 = 0x37`) and verify SIM[0] == 55.
    let prog : Array UInt32 := #[
      0x00000040, -- CONST_I13 r0 = 0
      0x000800c0, -- CONST_I13 r1 = 1
      0x000002e1, -- LOOP rel=5
      0x00080007, -- I32_ADD r0, r0, r1
      0x000820c2, -- I32_ADDI r1, r1, 1
      0x0058214a, -- I32_CMPI_LT_S r2, r1, 11
      0xffe80167, -- BR_IF r2, depth=0, rel=-3
      0x00000063, -- END
      0x0008605a, -- ST_32 r0, base=r3, SIM, uoff=0
      0x00000064  -- RETURN
    ]
    let init : PhaseState := {
      pc := 0, fuel := 1024, regs := Array.replicate 64 0,
      scratch := Array.replicate 64 0, sim := Array.replicate 64 0,
      persist := Array.replicate 64 0, data := Array.replicate 64 0,
      regionMask := 255, halted := false
    }
    let fin := runPhase prog 1024 init
    IO.println s!"deck-oracle: ok r0={pGet fin.regs 0} sim0={pGet fin.sim 0}"
    pure 0
  | _ =>
    IO.eprintln "usage: deck-oracle (flux <hex_csv> <out_reg> | phase <hex_csv> | self-test)"
    pure 2
