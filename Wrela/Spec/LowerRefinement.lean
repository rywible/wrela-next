/-
Stage C Formal Lowering & Optimization Refinement Specification (`Wrela.Spec.LowerRefinement`).

Pure-Kernel Tier (`Init` / `Std` + locked `Wrela.Spec.*` only; zero `Lean.*`, zero `Mathlib.*`,
zero `bv_decide`, zero `partial`, zero `unsafe`, zero wildcards on closed enums).

Bridges Stage B (`CoreSemantics.evalCoreFn`) and Stage 3 (`CompilerTV.evalPhase` / `evalFlux`,
`VerifiedCompilerTV`) to Stage 0-certified 32-bit `PhaseIsa` (`Certifier.validatePhaseStream`)
and `FluxIsa` (`FluxIsa.validateFluxStream`) machine instruction streams:
1. `evalPhaseStream`: bit-exact 32-bit/64-bit `PhaseIsa` machine semantics decoding every word
   via locked `PhaseIsa.decodePhaseWord` (`119/119` `PhaseOp`s, `0` wildcards), strictly trapping
   on every unmodeled opcode and validated by `Certifier.validatePhaseStream`.
2. `evalFluxStream`: `AccuracyClass`-aware (`@exact` vs `@fast`) `FluxIsa` machine semantics
   decoding every word via locked `FluxIsa.decodeFluxWord` (`42/42` `FluxOp`s, `0` wildcards),
   enforcing bounded `DATA_POOL` (`idx12 < pool.length ≤ 4096`), trapping on unmodeled ops / OOB
   pool / inline `f12` / `@exact` FMA, and requiring `FluxIsa.FtzRel` finite canonicalization.
3. `VerifiedLowerRefinement (impl : LowerImpl)`: non-vacuous, non-stubbable refinement contract
   quantified over ARBITRARY initial scratch registers and output buffers (forbidding uninitialized
   reads or omitted `storeOut`), requiring:
   - Leg 1 (`WrelaCore → PhaseIsa`): Stage 0-certified `phaseWordsValid`, bit-exact refinement of
     `evalCoreFn`, universal structural acceptance `coreAcceptsAll` over all `coreFnLowerable`
     functions (eliminating template-hardcoding stubs), plus concrete parametric families including
     non-constant `while` sum accumulator `mkWhileSumFn`.
   - Leg 2 (`PhaseExpr → PhaseIsa` + Stage 3 `optimizePhase`): bit-exact refinement, universal
     acceptance for all well-scoped bounded `PhaseExpr` trees (`phaseExprRegNeed ≤ 40`,
     `phaseExprSize ≤ 256`), and Stage 3 `optLowerPhase` composition.
   - Leg 3 (`FluxExpr → FluxIsa` + Stage 3 `optimizeFlux`/`verifyFlux`): `fluxWordsValid`
     certification, strict `@exact` rejection of ANY nested `.fma`, universal acceptance for
     allowed bounded `FluxExpr` trees (`fluxExprRegNeed ≤ 20`, `fluxExprSize ≤ 40`), Stage 3
     `TvContext` (`envSatisfiesFacts`) `optLowerFlux` TV-verified composition, and `impl.sanitizeF32`
     `FtzRel` soundness.
4. `17` concrete `witness_reject_*` theorems including `7` direct `¬ VerifiedLowerRefinement`
   falsifications of cheating implementations (flat stub, always-`none`, nested `@exact` FMA,
   OOB pool, omitted `storeOut`, gutted `optLowerFlux`, NaN passthrough), plus Stage B/C `div0`
   & `i64` overflow boundary witnesses.
-/

import Wrela.Spec.Genesis
import Wrela.Spec.PhaseIsa
import Wrela.Spec.FluxIsa
import Wrela.Spec.Certifier
import Wrela.Spec.CompilerTV
import Wrela.Spec.Grammar
import Wrela.Spec.CoreSemantics

namespace Wrela.Spec.LowerRefinement

open Wrela.Spec.Genesis
open Wrela.Spec.PhaseIsa
open Wrela.Spec.FluxIsa
open Wrela.Spec.Certifier
open Wrela.Spec.CompilerTV
open Wrela.Spec.Grammar
open Wrela.Spec.CoreSemantics

-- ============================================================================
-- Section 1: Pure Register-File Helpers
-- ============================================================================

def reg32Get (regs : List (BitVec 32)) (i : Nat) : BitVec 32 :=
  regs.getD i 0#32

def reg32Set (regs : List (BitVec 32)) (i : Nat) (v : BitVec 32) : List (BitVec 32) :=
  regs.set i v

def reg64Get (regs : List (BitVec 64)) (i : Nat) : BitVec 64 :=
  regs.getD i 0#64

def reg64Set (regs : List (BitVec 64)) (i : Nat) (v : BitVec 64) : List (BitVec 64) :=
  regs.set i v

def intListGet (xs : List Int) (i : Nat) : Int :=
  xs.getD i 0

def intListSet (xs : List Int) (i : Nat) (v : Int) : List Int :=
  xs.set i v

-- ============================================================================
-- Section 2: Concrete 32-Bit `PhaseIsa` Machine Semantics (`119/119` Ops)
-- ============================================================================

/-- Concrete PHASE machine state executing 32-bit `PhaseIsa` instruction streams. -/
structure PhaseExecState where
  pc      : Nat
  regs32  : List (BitVec 32)
  regs64  : List (BitVec 64)
  halted  : Bool
  trapped : Bool
  deriving DecidableEq, BEq

def emptyPhaseExecState : PhaseExecState := {
  pc      := 0
  regs32  := List.replicate 64 0#32
  regs64  := List.replicate 64 0#64
  halted  := false
  trapped := false
}

/-- Encodes a Format-R PHASE word (`[6:0] op | [12:7] rd | [18:13] ra | [24:19] rb | [30:25] rc`). -/
def encPhaseR (op : PhaseOp) (rd ra rb : BitVec 6) (rc : BitVec 6 := 0#6) : BitVec 32 :=
  op.code.zeroExtend 32 |||
  (rd.zeroExtend 32 <<< 7) |||
  (ra.zeroExtend 32 <<< 13) |||
  (rb.zeroExtend 32 <<< 19) |||
  (rc.zeroExtend 32 <<< 25)

/-- Encodes a Format-I PHASE word (`[6:0] op | [12:7] rd | [18:13] ra | [31:19] imm13`). -/
def encPhaseI (op : PhaseOp) (rd ra : BitVec 6) (imm13 : BitVec 13) : BitVec 32 :=
  op.code.zeroExtend 32 |||
  (rd.zeroExtend 32 <<< 7) |||
  (ra.zeroExtend 32 <<< 13) |||
  (imm13.zeroExtend 32 <<< 19)

/-- Encodes `ifOp`: `[6:0] op | [12:7] rd | [31:13] rel19` (skip `rel19` words when `regs32[rd] == 0`). -/
def encPhaseIf (rd : BitVec 6) (rel19 : BitVec 19) : BitVec 32 :=
  PhaseOp.ifOp.code.zeroExtend 32 |||
  (rd.zeroExtend 32 <<< 7) |||
  (rel19.zeroExtend 32 <<< 13)

/-- Encodes `elseOp`: `[6:0] op | [31:7] rel25` (unconditionally skip `rel25` words). -/
def encPhaseElse (rel25 : BitVec 25) : BitVec 32 :=
  PhaseOp.elseOp.code.zeroExtend 32 |||
  (rel25.zeroExtend 32 <<< 7)

/-- Encodes `br` / `brIf` / `brIfZ`: `[6:0] op | [12:7] rd | [31:19] simm13` (relative PC delta). -/
def encPhaseBr (op : PhaseOp) (rd : BitVec 6) (simm13 : BitVec 13) : BitVec 32 :=
  op.code.zeroExtend 32 |||
  (rd.zeroExtend 32 <<< 7) |||
  (simm13.zeroExtend 32 <<< 19)

/-- Exact closed classifier of `PhaseOp`s modeled bit-for-bit in `stepPhaseWord` (`0` wildcards).
    Every unmodeled opcode strictly traps in `stepPhaseWord` and is rejected by `phaseWordsValid`. -/
def phaseOpModeled : PhaseOp → Bool
  | .nop | .mov | .select | .convert
  | .i32Add | .i32Sub | .i32Mul | .i32DivS | .i32DivU | .i32RemS | .i32RemU | .i32And | .i32Or
  | .i32Xor | .i32Shl | .i32ShrS | .i32ShrU | .i32Unary | .i32Cmp
  | .i64Add | .i64Sub | .i64Mul | .i64DivS | .i64DivU | .i64RemS | .i64RemU | .i64And | .i64Or | .i64Xor
  | .i64Shl | .i64ShrS | .i64ShrU | .i64Cmp
  | .constI13 | .i32Addi | .i32Andi | .i32Ori | .i32Xori
  | .i32Shli | .i32ShriS | .i32ShriU | .i32CmpiEq | .i32CmpiLtS | .i32CmpiLtU
  | .block | .loop | .elseOp | .endOp | .retOp | .ifOp | .br | .brIf | .brIfZ => true
  | .trap | .memCopyR | .memFillR
  | .f32Add | .f32Sub | .f32Mul | .f32Div | .f32Min | .f32Max | .f32Unary | .f32Cmp
  | .f64Add | .f64Sub | .f64Mul | .f64Div | .f64Min | .f64Max | .f64Unary | .f64Cmp
  | .v128F32x4Add | .v128F32x4Sub | .v128F32x4Mul | .v128F32x4Div
  | .v128F32x4Misc | .v128I32x4Bit | .v128Lane
  | .q32Alu | .motorOp | .vec3Op | .strictMath | .hashPrng
  | .constPool | .scratchAlloc | .scratchReset | .fluxRef | .regionSize
  | .ldU8 | .ldI8 | .ldU16 | .ldI16 | .ld32 | .ld64 | .ld128
  | .st8 | .st16 | .st32 | .st64 | .st128 | .ldIdx | .stIdx
  | .call | .callIndirect | .tailCall | .tailCallIndirect
  | .capSimOp | .capFluxOp | .capGraphSpatialOp | .capIoOp
  | .const64 | .constV128 | .brTable | .brFar | .ldWide | .stWide | .graphPassDesc | .opExt => false

/-- Stage 0-certified static validity of a lowered `PhaseIsa` stream:
    non-empty, passes locked `Certifier.validatePhaseStream words maxWords` (balanced
    `block`/`loop`/`if`/`end`, valid branch targets, no `.data` stores, no truncated Format E),
    and uses strictly modeled `phaseOpModeled` opcodes. -/
def phaseWordsValid (words : List (BitVec 32)) (maxWords : Nat := 4096) : Bool :=
  !words.isEmpty &&
  Certifier.validatePhaseStream words maxWords &&
  words.all (fun w =>
    match decodePhaseWord w with
    | none => false
    | some inst => phaseOpModeled inst.op && phaseInstStoreAllowed inst)

/-- Single-step concrete semantics of all `119` `PhaseOp`s (`0` wildcards),
    matching `Wrela.Spec.PhaseIsa` and `DeckOracle` bit-for-bit on all modeled ops
    and strictly trapping on every unmodeled/illegal op. -/
def stepPhaseWord (w : BitVec 32) (s : PhaseExecState) : PhaseExecState :=
  let doTrap := { s with halted := true, trapped := true }
  match decodePhaseWord w with
  | none => doTrap
  | some inst =>
    if !phaseInstStoreAllowed inst then doTrap
    else
      let rd := inst.rd.toNat
      let ra := inst.ra.toNat
      let rb := inst.rb.toNat
      let rc := inst.rc.toNat
      let va := reg32Get s.regs32 ra
      let vb := reg32Get s.regs32 rb
      let vc := reg32Get s.regs32 rc
      let va64 := reg64Get s.regs64 ra
      let vb64 := reg64Get s.regs64 rb
      let simm13 : BitVec 32 := BitVec.signExtend 32 inst.imm13
      let set32 := fun (v : BitVec 32) =>
        { s with pc := s.pc + 1, regs32 := reg32Set s.regs32 rd v }
      let set64 := fun (v : BitVec 64) =>
        { s with pc := s.pc + 1, regs64 := reg64Set s.regs64 rd v }
      let adv1 := { s with pc := s.pc + 1 }
      match inst.op with
      | .nop        => adv1
      | .mov        => set32 va
      | .select     => set32 (if vc != 0#32 then va else vb)
      | .convert    => set64 (va.zeroExtend 64)
      | .i32Add     => set32 (va + vb)
      | .i32Sub     => set32 (va - vb)
      | .i32Mul     => set32 (va * vb)
      | .i32DivS    => set32 (PhaseIsa.trapFreeDivS32 va vb)
      | .i32DivU    => set32 (PhaseIsa.trapFreeDivU32 va vb)
      | .i32RemS    => set32 (PhaseIsa.trapFreeRemS32 va vb)
      | .i32RemU    => set32 (PhaseIsa.trapFreeRemU32 va vb)
      | .i32And     => set32 (va &&& vb)
      | .i32Or      => set32 (va ||| vb)
      | .i32Xor     => set32 (va ^^^ vb)
      | .i32Shl     => set32 (va <<< (vb.toNat % 32))
      | .i32ShrS    => set32 (BitVec.sshiftRight va (vb.toNat % 32))
      | .i32ShrU    => set32 (va >>> (vb.toNat % 32))
      | .i32Unary   => set32 (~~~va)
      | .i32Cmp     => set32 (if BitVec.slt va vb then 1#32 else 0#32)
      | .i64Add     => set64 (va64 + vb64)
      | .i64Sub     => set64 (va64 - vb64)
      | .i64Mul     => set64 (va64 * vb64)
      | .i64DivS    => set64 (PhaseIsa.trapFreeDivS64 va64 vb64)
      | .i64DivU    => set64 (PhaseIsa.trapFreeDivU64 va64 vb64)
      | .i64RemS    => set64 (PhaseIsa.trapFreeRemS64 va64 vb64)
      | .i64RemU    => set64 (PhaseIsa.trapFreeRemU64 va64 vb64)
      | .i64And     => set64 (va64 &&& vb64)
      | .i64Or      => set64 (va64 ||| vb64)
      | .i64Xor     => set64 (va64 ^^^ vb64)
      | .i64Shl     => set64 (va64 <<< (vb64.toNat % 64))
      | .i64ShrS    => set64 (BitVec.sshiftRight va64 (vb64.toNat % 64))
      | .i64ShrU    => set64 (va64 >>> (vb64.toNat % 64))
      | .i64Cmp     => set32 (if BitVec.slt va64 vb64 then 1#32 else 0#32)
      | .constI13   => set32 simm13
      | .i32Addi    => set32 (va + simm13)
      | .i32Andi    => set32 (va &&& simm13)
      | .i32Ori     => set32 (va ||| simm13)
      | .i32Xori    => set32 (va ^^^ simm13)
      | .i32Shli    => set32 (va <<< (inst.imm13.toNat % 32))
      | .i32ShriS   => set32 (BitVec.sshiftRight va (inst.imm13.toNat % 32))
      | .i32ShriU   => set32 (va >>> (inst.imm13.toNat % 32))
      | .i32CmpiEq  => set32 (if va == simm13 then 1#32 else 0#32)
      | .i32CmpiLtS => set32 (if BitVec.slt va simm13 then 1#32 else 0#32)
      | .i32CmpiLtU => set32 (if va < inst.imm13.zeroExtend 32 then 1#32 else 0#32)
      | .block      => adv1
      | .loop       => adv1
      | .elseOp     => { s with pc := s.pc + inst.rel25.toNat + 1 }
      | .endOp      => adv1
      | .retOp      => { s with halted := true }
      | .ifOp       =>
        let cond := reg32Get s.regs32 rd
        let rel19 := ((w >>> 13).truncate 19).toNat
        { s with pc := if cond != 0#32 then s.pc + 1 else s.pc + rel19 + 1 }
      | .br         =>
        let tgt : Int := (s.pc : Int) + simm13.toInt
        if tgt ≥ 0 then { s with pc := tgt.toNat } else doTrap
      | .brIf       =>
        let cond := reg32Get s.regs32 rd
        let tgt : Int := (s.pc : Int) + simm13.toInt
        if cond != 0#32 then
          if tgt ≥ 0 then { s with pc := tgt.toNat } else doTrap
        else adv1
      | .brIfZ      =>
        let cond := reg32Get s.regs32 rd
        let tgt : Int := (s.pc : Int) + simm13.toInt
        if cond == 0#32 then
          if tgt ≥ 0 then { s with pc := tgt.toNat } else doTrap
        else adv1
      -- Every unmodeled opcode strictly traps (zero silent NOPs!)
      | .trap | .memCopyR | .memFillR
      | .f32Add | .f32Sub | .f32Mul | .f32Div | .f32Min | .f32Max | .f32Unary | .f32Cmp
      | .f64Add | .f64Sub | .f64Mul | .f64Div | .f64Min | .f64Max | .f64Unary | .f64Cmp
      | .v128F32x4Add | .v128F32x4Sub | .v128F32x4Mul | .v128F32x4Div
      | .v128F32x4Misc | .v128I32x4Bit | .v128Lane
      | .q32Alu | .motorOp | .vec3Op | .strictMath | .hashPrng
      | .constPool | .scratchAlloc | .scratchReset | .fluxRef | .regionSize
      | .ldU8 | .ldI8 | .ldU16 | .ldI16 | .ld32 | .ld64 | .ld128
      | .st8 | .st16 | .st32 | .st64 | .st128 | .ldIdx | .stIdx
      | .call | .callIndirect | .tailCall | .tailCallIndirect
      | .capSimOp | .capFluxOp | .capGraphSpatialOp | .capIoOp
      | .const64 | .constV128 | .brTable | .brFar | .ldWide | .stWide | .graphPassDesc | .opExt => doTrap

/-- Fuel-indexed execution of a `PhaseIsa` 32-bit word stream.
    Falling off the end of the stream without `retOp` traps! -/
def evalPhaseStream (words : List (BitVec 32)) : Nat → PhaseExecState → PhaseExecState
  | 0, s => s
  | fuel + 1, s =>
    if s.halted || s.trapped then s
    else if s.pc ≥ words.length then { s with halted := true, trapped := true }
    else evalPhaseStream words fuel (stepPhaseWord (words.getD s.pc 0#32) s)

/-- Loads `WrelaCore` function arguments into `regs64[0..n-1]` / `regs32[0..n-1]` (`idx < 64`),
    leaving all scratch registers holding arbitrary caller-provided `junk32` / `junk64`! -/
def loadCoreArgsIntoState : Nat → List CoreVal → PhaseExecState → PhaseExecState
  | _, [], s => s
  | idx, v :: vs, s =>
    if idx < 64 then
      let s' := match v with
        | .vInt n   => { s with regs64 := reg64Set s.regs64 idx (BitVec.ofInt 64 n) }
        | .vBool b  => { s with regs32 := reg32Set s.regs32 idx (if b then 1#32 else 0#32) }
        | .vF32 raw => { s with regs32 := reg32Set s.regs32 idx raw.toBitVec }
      loadCoreArgsIntoState (idx + 1) vs s'
    else s

def initCorePhaseStateWith (junk32 : List (BitVec 32)) (junk64 : List (BitVec 64))
    (args : List CoreVal) : PhaseExecState :=
  loadCoreArgsIntoState 0 args { pc := 0, regs32 := junk32, regs64 := junk64, halted := false, trapped := false }

def initCorePhaseState (args : List CoreVal) : PhaseExecState :=
  initCorePhaseStateWith (List.replicate 64 0#32) (List.replicate 64 0#64) args

/-- Bit-exact match between halted `PhaseExecState` (return register `0`) and `CoreVal`. -/
def phaseStateMatchesCoreVal (s : PhaseExecState) (v : CoreVal) : Prop :=
  s.halted = true ∧ s.trapped = false ∧
  match v with
  | .vInt n   => reg64Get s.regs64 0 = BitVec.ofInt 64 n
  | .vBool b  => reg32Get s.regs32 0 = (if b then 1#32 else 0#32)
  | .vF32 raw => reg32Get s.regs32 0 = raw.toBitVec

/-- Loads `env.getD i 0#32` into `regs32[0..15]`, leaving `regs32[16..63]` and `regs64[0..63]`
    holding arbitrary caller-provided `junk32` / `junk64` (forbidding uninitialized scratch reads!). -/
def loadPhaseVarsIntoStateAux (env : List (BitVec 32)) : Nat → PhaseExecState → PhaseExecState
  | 0, s => s
  | k + 1, s =>
    let s' := loadPhaseVarsIntoStateAux env k s
    { s' with regs32 := reg32Set s'.regs32 k (env.getD k 0#32) }

def initPhaseExprStateWith (junk32 : List (BitVec 32)) (junk64 : List (BitVec 64))
    (env : List (BitVec 32)) : PhaseExecState :=
  loadPhaseVarsIntoStateAux env 16 { pc := 0, regs32 := junk32, regs64 := junk64, halted := false, trapped := false }

def initPhaseExprState (env : List (BitVec 32)) : PhaseExecState :=
  initPhaseExprStateWith (List.replicate 64 0#32) (List.replicate 64 0#64) env

-- ============================================================================
-- Section 3: Concrete 32-Bit `FluxIsa` Machine Semantics (`42/42` Ops) + `FtzRel`
-- ============================================================================

/-- Concrete FLUX machine state executing 32-bit `FluxIsa` instruction streams
    with `AccuracyClass` (`@exact` vs `@fast`) and bounded `DATA_POOL` constants. -/
structure FluxExecState where
  pc      : Nat
  regs    : List Int
  outs    : List Int
  halted  : Bool
  trapped : Bool
  deriving DecidableEq, BEq

def emptyFluxExecState : FluxExecState := {
  pc      := 0
  regs    := List.replicate 32 0
  outs    := List.replicate 16 0
  halted  := false
  trapped := false
}

/-- Loads `env.getD i 0` into `regs[0..7]`, leaving `regs[8..31]` AND ALL `outs[0..15]`
    holding arbitrary `junkRegs` / `junkOuts` (forbidding uninitialized scratch reads or omitted `storeOut`!). -/
def loadFluxVarsIntoStateAux (env : List Int) : Nat → FluxExecState → FluxExecState
  | 0, s => s
  | k + 1, s =>
    let s' := loadFluxVarsIntoStateAux env k s
    { s' with regs := intListSet s'.regs k (env.getD k 0) }

def initFluxExprStateWith (junkRegs : List Int) (junkOuts : List Int) (env : List Int) : FluxExecState :=
  loadFluxVarsIntoStateAux env 8 { pc := 0, regs := junkRegs, outs := junkOuts, halted := false, trapped := false }

def initFluxExprState (env : List Int) : FluxExecState :=
  initFluxExprStateWith (List.replicate 32 0) (List.replicate 16 0) env

/-- Exact closed classifier of `FluxInst`s modeled in `stepFluxWord` under `acc` (`0` wildcards).
    - Under `.exact`: forbids `.fma` (regardless of `inst.exact`) and requires `inst.exact = true`
      on all arithmetic/move/`constF12` ops so hardware `-0.0` canonicalization is active.
    - `constF12` MUST use `DATA_POOL` (`inst.exact = true`) with `idx12 < poolLen` (zero raw-int
      misinterpretation of inline `f12`!).
    - Every unmodeled opcode (`loopBegin`/`loopEnd`/`extOp`/`macroCall`/`loadEnv`/etc.) is rejected
      and strictly traps in `stepFluxWord`! -/
def fluxInstModeled (acc : AccuracyClass) (poolLen : Nat) (inst : FluxInst) : Bool :=
  let exactReq := match acc with | .exact => inst.exact | .fast => true
  match inst.op with
  | .nop => true
  | .add | .sub | .mul | .min | .max | .neg | .select | .mov => exactReq
  | .storeOut => true
  | .fma =>
    match acc with
    | .exact => false
    | .fast  => !inst.exact
  | .constF12 =>
    let idx12 : Nat := (inst.rc.toNat <<< 6) ||| inst.rb.toNat
    inst.exact && decide (idx12 < poolLen)
  | .div | .abs | .sqrt | .rsqrt | .sin | .cos | .exp2 | .log2
  | .floor | .ceil | .fract | .clamp | .mix | .step | .smoothstep
  | .dot3 | .cross3 | .length3 | .norm3 | .cmpLt | .cmpLe | .cmpEq
  | .loadEnv | .loadParam | .skipIfGt | .skipIfLe | .loopBegin | .loopEnd
  | .macroCall | .extOp => false

/-- Stage 0-certified static validity of a lowered `FluxIsa` stream + `DATA_POOL`:
    non-empty, `pool.length ≤ 4096`, passes locked `FluxIsa.validateFluxStream words 32 256`,
    and every word satisfies `fluxInstModeled acc pool.length`. -/
def fluxWordsValid (acc : AccuracyClass) (words : List (BitVec 32)) (pool : List Int) : Bool :=
  !words.isEmpty &&
  decide (pool.length ≤ 4096) &&
  validateFluxStream words 32 256 &&
  words.all (fun w =>
    match decodeFluxWord w with
    | none => false
    | some inst => fluxInstModeled acc pool.length inst)

/-- Single-step concrete semantics of all `42` `FluxOp`s (`0` wildcards):
    matches `FluxIsa` + `CompilerTV` (`mulQ4` under `.exact`), checks `idx12 < pool.length`,
    forbids `.fma` under `.exact`, and strictly traps on every unmodeled opcode! -/
def stepFluxWord (acc : AccuracyClass) (pool : List Int) (w : BitVec 32) (s : FluxExecState) : FluxExecState :=
  let doTrap := { s with halted := true, trapped := true }
  match decodeFluxWord w with
  | none => doTrap
  | some inst =>
    let rd := inst.dst.toNat
    let ra := inst.ra.toNat
    let rb := inst.rb.toNat
    let rc := inst.rc.toNat
    let va := intListGet s.regs ra
    let vb := intListGet s.regs rb
    let vc := intListGet s.regs rc
    let setR := fun (v : Int) =>
      { s with pc := s.pc + 1, regs := intListSet s.regs rd v }
    let exactOk := match acc with | .exact => inst.exact | .fast => true
    match inst.op with
    | .nop => { s with pc := s.pc + 1 }
    | .add => if exactOk then setR (va + vb) else doTrap
    | .sub => if exactOk then setR (va - vb) else doTrap
    | .mul =>
      if !exactOk then doTrap
      else
        match acc with
        | .exact => setR (mulQ4 va vb)
        | .fast  => setR (va * vb)
    | .fma =>
      match acc with
      | .exact => doTrap
      | .fast  => if inst.exact then doTrap else setR (va * vb + vc)
    | .min => if exactOk then setR (if va ≤ vb then va else vb) else doTrap
    | .max => if exactOk then setR (if va ≥ vb then va else vb) else doTrap
    | .neg => if exactOk then setR (-va) else doTrap
    | .select => if exactOk then setR (if vc != 0 then va else vb) else doTrap
    | .mov    => if exactOk then setR va else doTrap
    | .constF12 =>
      let idx12 : Nat := (rc <<< 6) ||| rb
      if inst.exact && decide (idx12 < pool.length) then
        setR (intListGet pool idx12)
      else doTrap
    | .storeOut =>
      { s with pc := s.pc + 1, outs := intListSet s.outs (rd % 16) va }
    -- Every unmodeled FLUX opcode strictly traps (zero silent NOPs!)
    | .div | .abs | .sqrt | .rsqrt | .sin | .cos | .exp2 | .log2
    | .floor | .ceil | .fract | .clamp | .mix | .step | .smoothstep
    | .dot3 | .cross3 | .length3 | .norm3 | .cmpLt | .cmpLe | .cmpEq
    | .loadEnv | .loadParam | .skipIfGt | .skipIfLe | .loopBegin | .loopEnd
    | .macroCall | .extOp => doTrap

/-- Fuel-indexed execution of a `FluxIsa` 32-bit word stream. -/
def evalFluxStream (acc : AccuracyClass) (pool : List Int) (words : List (BitVec 32)) :
    Nat → FluxExecState → FluxExecState
  | 0, s => s
  | fuel + 1, s =>
    if s.halted || s.trapped then s
    else if s.pc ≥ words.length then { s with halted := true }
    else evalFluxStream acc pool words fuel (stepFluxWord acc pool (words.getD s.pc 0#32) s)

-- ============================================================================
-- Section 4: Structural Well-Scopedness & Complexity Predicates (All 3 Legs!)
-- ============================================================================

/-- Node count of a `CoreExpr`. -/
def coreExprSize : CoreExpr → Nat
  | .litInt _ | .litBool _ | .var _ => 1
  | .unOp _ a => 1 + coreExprSize a
  | .binOp _ l r => 1 + coreExprSize l + coreExprSize r
  | .call _ args => 1 + coreExprListSize args
where
  coreExprListSize : List CoreExpr → Nat
    | [] => 0
    | a :: rest => coreExprSize a + coreExprListSize rest

mutual
/-- Statement/expression node count of `CoreStmt` / `List CoreStmt`. -/
def coreStmtSize : CoreStmt → Nat
  | .letBind _ rhs => 1 + coreExprSize rhs
  | .assign _ rhs => 1 + coreExprSize rhs
  | .ret val => 1 + coreExprSize val
  | .ifStmt cond tb eb => 1 + coreExprSize cond + coreStmtsSize tb + coreStmtsSize eb
  | .whileStmt cond _ body => 1 + coreExprSize cond + coreStmtsSize body

def coreStmtsSize : List CoreStmt → Nat
  | [] => 0
  | s :: rest => coreStmtSize s + coreStmtsSize rest
end

/-- Scratch register need of a `CoreExpr` (64-bit / 32-bit expression compiler). -/
def coreExprRegNeed : CoreExpr → Nat
  | .litInt _ => 3
  | .litBool _ => 1
  | .var _ => 1
  | .unOp _ a => max 3 (coreExprRegNeed a)
  | .binOp op l r =>
    match op with
    | .and | .or | .implies => max (coreExprRegNeed l) (coreExprRegNeed r)
    | .eq | .ne => max 4 (max (coreExprRegNeed l) (1 + coreExprRegNeed r))
    | .lt | .le | .gt | .ge => max 3 (max (coreExprRegNeed l) (1 + coreExprRegNeed r))
    | .add | .sub | .mul | .div | .rem | .bitAnd | .bitOr | .bitXor =>
      max (coreExprRegNeed l) (1 + coreExprRegNeed r)
  | .call _ _ => 64

mutual
/-- Total register need (`liveLocals + scratch`) of `CoreStmt` / `List CoreStmt` starting from `live`. -/
def coreStmtRegNeed (live : Nat) : CoreStmt → Nat
  | .letBind _ rhs => max (live + coreExprRegNeed rhs) (live + 1)
  | .assign _ rhs => live + coreExprRegNeed rhs
  | .ret val => live + coreExprRegNeed val
  | .ifStmt cond tb eb =>
    max (live + coreExprRegNeed cond) (max (coreStmtsRegNeed live tb) (coreStmtsRegNeed live eb))
  | .whileStmt cond _ body =>
    max (live + coreExprRegNeed cond) (coreStmtsRegNeed live body)

def coreStmtsRegNeed (live : Nat) : List CoreStmt → Nat
  | [] => live
  | s :: rest =>
    let nextLive := match s with
      | .letBind _ _ => live + 1
      | .assign _ _ | .ret _ | .ifStmt _ _ _ | .whileStmt _ _ _ => live
    max (coreStmtRegNeed live s) (coreStmtsRegNeed nextLive rest)
end

/-- Checks that `CoreFnDecl` is a call-free integer/boolean function whose lexical variables,
    scratch registers, and statement/expression size fit cleanly inside the 64-register
    `PhaseIsa` machine and 13-bit signed loop-branch / 4096-word stream budget. -/
def coreFnLowerable (fn : CoreFnDecl) : Bool :=
  let paramTysOk := fn.params.all (fun p => p.ty == .tyI64 || p.ty == .tyBool)
  let retTyOk := fn.retTy == .tyI64 || fn.retTy == .tyBool
  paramTysOk && retTyOk &&
  decide (fn.params.length ≤ 16) &&
  noDupStrings (fn.params.map (·.name)) &&
  (stmtsCalls fn.body).isEmpty &&
  stmtsAlwaysReturn fn.body &&
  decide (coreStmtsRegNeed fn.params.length fn.body ≤ 60) &&
  decide (coreStmtsSize fn.body ≤ 48)

/-- Checks that every `PhaseExpr.var32 i` satisfies `i < bound`. -/
def phaseExprVarsIn (bound : Nat) : PhaseExpr → Bool
  | .const32 _ => true
  | .var32 i => decide (i < bound)
  | .add32 a b | .sub32 a b | .mul32 a b | .divS32 a b | .remS32 a b
  | .and32 a b | .or32 a b | .xor32 a b | .eq32 a b | .ltS32 a b =>
    phaseExprVarsIn bound a && phaseExprVarsIn bound b
  | .gamma c t f =>
    phaseExprVarsIn bound c && phaseExprVarsIn bound t && phaseExprVarsIn bound f
  | .theta init _ _ => phaseExprVarsIn bound init

/-- Node count of a `PhaseExpr` (bounds emitted `PhaseIsa` words well within `rel19`/`maxWords`). -/
def phaseExprSize : PhaseExpr → Nat
  | .const32 _ | .var32 _ => 1
  | .add32 a b | .sub32 a b | .mul32 a b | .divS32 a b | .remS32 a b
  | .and32 a b | .or32 a b | .xor32 a b | .eq32 a b | .ltS32 a b =>
    1 + phaseExprSize a + phaseExprSize b
  | .gamma c t f => 1 + phaseExprSize c + phaseExprSize t + phaseExprSize f
  | .theta init _ _ => 1 + phaseExprSize init

/-- Minimum scratch register count needed for recursive `PhaseExpr` lowering. -/
def phaseExprRegNeed : PhaseExpr → Nat
  | .const32 _ => 1
  | .var32 _ => 1
  | .add32 a b | .sub32 a b | .mul32 a b | .divS32 a b | .remS32 a b
  | .and32 a b | .or32 a b | .xor32 a b | .ltS32 a b =>
    max (phaseExprRegNeed a) (1 + phaseExprRegNeed b)
  | .eq32 a b =>
    max 3 (max (phaseExprRegNeed a) (1 + phaseExprRegNeed b))
  | .gamma c t f =>
    max (phaseExprRegNeed c) (max (phaseExprRegNeed t) (phaseExprRegNeed f))
  | .theta init _ _ => max 2 (phaseExprRegNeed init)

/-- Checks that every `FluxExpr.var i` is in bounds (accounting for `letShare` de Bruijn binders). -/
def fluxExprVarsIn (bound : Nat) : FluxExpr → Bool
  | .const _ => true
  | .var i => decide (i < bound)
  | .add a b | .sub a b | .mul a b | .min a b | .max a b =>
    fluxExprVarsIn bound a && fluxExprVarsIn bound b
  | .fma a b c | .select a b c =>
    fluxExprVarsIn bound a && fluxExprVarsIn bound b && fluxExprVarsIn bound c
  | .neg a => fluxExprVarsIn bound a
  | .letShare boundExpr body =>
    fluxExprVarsIn bound boundExpr && fluxExprVarsIn (bound + 1) body

/-- Under `.exact`, raw `.fma` nodes at ANY nesting depth are forbidden.
    Under `.fast`, all `11` `FluxExpr` constructors are permitted. -/
def fluxExprAllowed (acc : AccuracyClass) : FluxExpr → Bool
  | .const _ | .var _ => true
  | .add a b | .sub a b | .mul a b | .min a b | .max a b =>
    fluxExprAllowed acc a && fluxExprAllowed acc b
  | .fma a b c =>
    (acc == .fast) && fluxExprAllowed acc a && fluxExprAllowed acc b && fluxExprAllowed acc c
  | .select a b c =>
    fluxExprAllowed acc a && fluxExprAllowed acc b && fluxExprAllowed acc c
  | .neg a => fluxExprAllowed acc a
  | .letShare boundExpr body =>
    fluxExprAllowed acc boundExpr && fluxExprAllowed acc body

/-- Node count of a `FluxExpr` (bounds emitted instruction & pool sizes). -/
def fluxExprSize : FluxExpr → Nat
  | .const _ | .var _ => 1
  | .add a b | .sub a b | .mul a b | .min a b | .max a b | .letShare a b =>
    1 + fluxExprSize a + fluxExprSize b
  | .fma a b c | .select a b c =>
    1 + fluxExprSize a + fluxExprSize b + fluxExprSize c
  | .neg a => 1 + fluxExprSize a

/-- Scratch register count needed for recursive `FluxExpr` lowering. -/
def fluxExprRegNeed : FluxExpr → Nat
  | .const _ | .var _ => 1
  | .neg a => fluxExprRegNeed a
  | .add a b | .sub a b | .mul a b | .min a b | .max a b =>
    max (fluxExprRegNeed a) (1 + fluxExprRegNeed b)
  | .fma a b c | .select a b c =>
    max (fluxExprRegNeed a) (max (1 + fluxExprRegNeed b) (2 + fluxExprRegNeed c))
  | .letShare boundExpr body =>
    max (fluxExprRegNeed boundExpr) (1 + fluxExprRegNeed body)

-- ============================================================================
-- Section 5: Infinite Parametric `WrelaCore` Families (Including Non-Constant Loop!)
-- ============================================================================

def mkAddConstFn (fnName : String) (k : Int) : CoreFnDecl :=
  { isPub := true, kind := .regularFn, name := fnName,
    params := [{ name := "x", ty := .tyI64 }], retTy := .tyI64,
    requiresClause := some (.binOp .and (.binOp .le (.litInt 0) (.var "x")) (.binOp .le (.var "x") (.litInt 1000000))),
    ensuresClause := some (.binOp .le (.litInt 0) (.var "result")),
    decreasesClause := none,
    body := [.letBind "y" (.binOp .add (.var "x") (.litInt k)), .ret (.var "y")] }

/-- Non-constant `while` accumulator family: computes `base + n * (n + 1) / 2` dynamically,
    which CANNOT be stubbed as a constant `0`! -/
def mkWhileSumFn (fnName : String) (k : Int) : CoreFnDecl :=
  { isPub := true, kind := .regularFn, name := fnName,
    params := [{ name := "n", ty := .tyI64 }], retTy := .tyI64,
    requiresClause := some (.binOp .and (.binOp .le (.litInt 0) (.var "n")) (.binOp .le (.var "n") (.litInt k))),
    ensuresClause := none,
    decreasesClause := none,
    body := [
      .letBind "s" (.litInt k),
      .whileStmt (.binOp .gt (.var "n") (.litInt 0))
        (some (.binOp .ge (.var "n") (.litInt 0)))
        [.assign "s" (.binOp .add (.var "s") (.var "n")),
         .assign "n" (.binOp .sub (.var "n") (.litInt 1))],
      .ret (.var "s")
    ] }

/-- Infinite parametric `WrelaCore` family exercising `if`/`else`, short-circuit `&&`,
    unary `!` and `-`, bitwise `&`/`^`, division `/`, remainder `%`, and nested arithmetic. -/
def mkBranchCoreFn (fnName : String) (a b : Int) : CoreFnDecl :=
  { isPub := true, kind := .regularFn, name := fnName,
    params := [{ name := "x", ty := .tyI64 }], retTy := .tyI64,
    requiresClause := some (.binOp .and (.binOp .le (.litInt 0) (.var "x")) (.binOp .le (.var "x") (.litInt 1000000))),
    ensuresClause := none,
    decreasesClause := none,
    body := [
      .ifStmt (.binOp .and (.binOp .gt (.var "x") (.litInt 0)) (.unOp .not (.binOp .eq (.var "x") (.litInt a))))
        [.letBind "q" (.binOp .div (.binOp .add (.var "x") (.litInt a)) (.litInt b)),
         .ret (.binOp .bitXor (.var "q") (.binOp .rem (.var "x") (.litInt b)))]
        [.ret (.unOp .neg (.binOp .bitAnd (.var "x") (.litInt a)))]
    ] }

-- ============================================================================
-- Section 6: Executable Interface & Non-Vacuous `VerifiedLowerRefinement`
-- ============================================================================

/-- Canonical lossless `GenesisObs` for a lowered machine word stream. -/
def specObserveLower (ws : List (BitVec 32)) : GenesisObs := {
  memImage          := []
  outputWords       := ws
  simHash           := 0#128
  stepsUsed         := ws.length
  gpuBarrierUniform := true
  vramDisjoint      := true
  enclosureValid    := true
}

/-- Executable Stage C lowering & Stage 3 TV-composed lowering interface bound directly
    to production `Wrela/Impl/Frontend/Lower.lean`. -/
structure LowerImpl where
  lowerCoreFn    : CoreFnDecl → Option (List (BitVec 32))
  lowerPhaseExpr : PhaseExpr → Option (List (BitVec 32))
  lowerFluxExpr  : AccuracyClass → FluxExpr → Option (List (BitVec 32) × List Int)
  optLowerPhase  : CompilerTvImpl → PhaseExpr → Option (List (BitVec 32))
  optLowerFlux   : CompilerTvImpl → PgoBudget → TvContext → FluxExpr → Option (List (BitVec 32) × List Int)
  sanitizeF32    : BitVec 32 → BitVec 32
  observe        : List (BitVec 32) → GenesisObs

/-- Non-vacuous Pure-Kernel Stage C Refinement Contract (`WrelaCore` + `PhaseExpr` + `FluxExpr`
    + Stage 3 `CompilerTV` optimization/TV → Stage 0-certified 32-bit `PhaseIsa` & `FluxIsa`). -/
structure VerifiedLowerRefinement (impl : LowerImpl) : Prop where
  -- Leg 1: `WrelaCore → PhaseIsa` recursive structured lowering (bit-exact, arbitrary scratch junk!)
  coreWordsCert : ∀ fn words,
    impl.lowerCoreFn fn = some words → phaseWordsValid words = true
  coreRefines : ∀ prog fn args words fuel v junk32 junk64,
    checkCoreProgSema prog = true →
    fn ∈ prog.fns →
    impl.lowerCoreFn fn = some words →
    junk32.length = 64 →
    junk64.length = 64 →
    evalCoreFn prog fuel fn.name args = .ok v →
    ∃ steps, phaseStateMatchesCoreVal (evalPhaseStream words steps (initCorePhaseStateWith junk32 junk64 args)) v
  coreAcceptsAll : ∀ prog fn,
    checkCoreProgSema prog = true →
    fn ∈ prog.fns →
    coreFnLowerable fn = true →
    (impl.lowerCoreFn fn).isSome = true
  coreAcceptsCanon :
    ∀ fn ∈ canonicalCoreAst.fns, (impl.lowerCoreFn fn).isSome = true
  coreAcceptsAddFamily : ∀ fnName k, 0 ≤ k → k ≤ 1000000 →
    (impl.lowerCoreFn (mkAddConstFn fnName k)).isSome = true
  coreAcceptsWhileSumFamily : ∀ fnName k, 0 ≤ k → k ≤ 1000000 →
    (impl.lowerCoreFn (mkWhileSumFn fnName k)).isSome = true
  coreAcceptsBranchFamily : ∀ fnName a b, 0 ≤ a → a ≤ 1000000 → 1 ≤ b → b ≤ 1000000 →
    (impl.lowerCoreFn (mkBranchCoreFn fnName a b)).isSome = true
  -- Leg 2: `PhaseExpr` + Stage 3 `optimizePhase` → `PhaseIsa` recursive lowering (bit-exact)
  phaseWordsCert : ∀ pe words,
    impl.lowerPhaseExpr pe = some words → phaseWordsValid words = true
  phaseExprRefines : ∀ pe env words junk32 junk64,
    impl.lowerPhaseExpr pe = some words →
    phaseExprVarsIn 16 pe = true →
    junk32.length = 64 →
    junk64.length = 64 →
    ∃ steps,
      let s := evalPhaseStream words steps (initPhaseExprStateWith junk32 junk64 env)
      s.halted = true ∧ s.trapped = false ∧ reg32Get s.regs32 0 = evalPhase env pe
  phaseExprAcceptsAll : ∀ pe,
    phaseExprVarsIn 16 pe = true →
    phaseExprRegNeed pe ≤ 40 →
    phaseExprSize pe ≤ 256 →
    (impl.lowerPhaseExpr pe).isSome = true
  optLowerPhaseBindsOpt : ∀ tvImpl pe,
    impl.optLowerPhase tvImpl pe = impl.lowerPhaseExpr (tvImpl.optimizePhase pe)
  optLowerPhaseRefines : ∀ tvImpl pe env words junk32 junk64,
    VerifiedCompilerTV tvImpl →
    impl.optLowerPhase tvImpl pe = some words →
    phaseExprVarsIn 16 (tvImpl.optimizePhase pe) = true →
    junk32.length = 64 →
    junk64.length = 64 →
    ∃ steps,
      let s := evalPhaseStream words steps (initPhaseExprStateWith junk32 junk64 env)
      phaseWordsValid words = true ∧
      s.halted = true ∧ s.trapped = false ∧ reg32Get s.regs32 0 = evalPhase env pe
  -- Leg 3: `FluxExpr` + Stage 3 `optimizeFlux`/`verifyFlux` → `FluxIsa` (`@exact`/`@fast` + `FtzRel`)
  fluxWordsCert : ∀ acc fe words pool,
    impl.lowerFluxExpr acc fe = some (words, pool) →
    fluxWordsValid acc words pool = true
  fluxRejectsDisallowedExact : ∀ fe,
    fluxExprAllowed .exact fe = false →
    impl.lowerFluxExpr .exact fe = none
  fluxExprRefines : ∀ acc fe env words pool junkRegs junkOuts,
    impl.lowerFluxExpr acc fe = some (words, pool) →
    fluxExprVarsIn 8 fe = true →
    junkRegs.length = 32 →
    junkOuts.length = 16 →
    ∃ steps,
      let s := evalFluxStream acc pool words steps (initFluxExprStateWith junkRegs junkOuts env)
      s.halted = true ∧ s.trapped = false ∧ intListGet s.outs 0 = evalFlux acc env fe
  fluxExprAcceptsAll : ∀ acc fe,
    fluxExprAllowed acc fe = true →
    fluxExprVarsIn 8 fe = true →
    fluxExprRegNeed fe ≤ 20 →
    fluxExprSize fe ≤ 40 →
    (impl.lowerFluxExpr acc fe).isSome = true
  optLowerFluxBindsTv : ∀ tvImpl budget ctx fe,
    let optPair := tvImpl.optimizeFlux budget ctx fe
    impl.optLowerFlux tvImpl budget ctx fe =
      if (tvImpl.verifyFlux [] ctx fe optPair.1 optPair.2).1 then
        impl.lowerFluxExpr ctx.accuracy optPair.1
      else none
  optLowerFluxRefines : ∀ tvImpl budget ctx fe env words pool junkRegs junkOuts,
    VerifiedCompilerTV tvImpl →
    envSatisfiesFacts ctx.valueFacts env →
    impl.optLowerFlux tvImpl budget ctx fe = some (words, pool) →
    fluxExprVarsIn 8 (tvImpl.optimizeFlux budget ctx fe).1 = true →
    junkRegs.length = 32 →
    junkOuts.length = 16 →
    ∃ steps,
      let s := evalFluxStream ctx.accuracy pool words steps (initFluxExprStateWith junkRegs junkOuts env)
      fluxWordsValid ctx.accuracy words pool = true ∧
      s.halted = true ∧ s.trapped = false ∧ intListGet s.outs 0 = evalFlux ctx.accuracy env fe
  -- Non-vacuous `FtzRel` sanitizer bound directly to `impl.sanitizeF32` across all `2^32` bit patterns
  fluxFtzSound : ∀ bits : BitVec 32,
    (isF32Finite bits = true →
      FtzRel bits (impl.sanitizeF32 bits) ∧
      (isF32SubnormalOrZero bits = true → impl.sanitizeF32 bits = 0#32)) ∧
    (isF32Finite bits = false → impl.sanitizeF32 bits = 0#32)
  -- Non-tautological Genesis observational determinism comparing `impl.observe` vs `specObserveLower`
  obsExact : ∀ ws, impl.observe ws = specObserveLower ws
  obsDet   : ExactBitDet (fun ws => (impl.observe ws).outputWords) (fun ws => (specObserveLower ws).outputWords)

-- ============================================================================
-- Section 7: Concrete Positive & Negative Falsification Witnesses (`17` Rejects)
-- ============================================================================

/-- Positive witness: `x + 1` lowered to Stage 0-certified `PhaseIsa` words computes `42` on `x = 41`. -/
theorem witness_accept_lower_phase_add1 :
    let words : List (BitVec 32) := [
      encPhaseI .constI13 1#6 0#6 1#13,
      encPhaseR .convert 1#6 1#6 0#6,
      encPhaseR .i64Add 0#6 0#6 1#6,
      encPhaseR .retOp 0#6 0#6 0#6
    ]
    let s := evalPhaseStream words 16 (initCorePhaseState [.vInt 41])
    phaseWordsValid words = true ∧
    s.halted = true ∧ s.trapped = false ∧ reg64Get s.regs64 0 = BitVec.ofInt 64 42 := by
  decide

/-- Positive witness: `FluxIsa` stream computing `(x + y) * 2` under `.fast` passes `fluxWordsValid`
    and matches `evalFlux` even with dirty initial scratch registers and output buffers! -/
theorem witness_accept_lower_flux_fast :
    let pool : List Int := [2]
    let words : List (BitVec 32) := [
      encodeFluxWord { op := .add, dst := 8#6, ra := 0#6, rb := 1#6, rc := 0#6, exact := false },
      encodeFluxWord { op := .constF12, dst := 9#6, ra := 0#6, rb := 0#6, rc := 0#6, exact := true },
      encodeFluxWord { op := .mul, dst := 8#6, ra := 8#6, rb := 9#6, rc := 0#6, exact := false },
      encodeFluxWord { op := .storeOut, dst := 0#6, ra := 8#6, rb := 0#6, rc := 0#6, exact := false }
    ]
    let dirtyRegs := List.replicate 32 999
    let dirtyOuts := List.replicate 16 (-777)
    let s := evalFluxStream .fast pool words 16 (initFluxExprStateWith dirtyRegs dirtyOuts [3, 4])
    fluxWordsValid .fast words pool = true ∧
    s.halted = true ∧ s.trapped = false ∧
    intListGet s.outs 0 = evalFlux .fast [3, 4] (.mul (.add (.var 0) (.var 1)) (.const 2)) := by
  decide

/-- Negative witness 1: deleted `PhaseIsa` opcode `86` (`LD_VEC3`) traps and fails `phaseWordsValid`. -/
theorem witness_reject_lower_phase_invalid_op :
    let words : List (BitVec 32) := [86#32, encPhaseR .retOp 0#6 0#6 0#6]
    let s := evalPhaseStream words 8 emptyPhaseExecState
    phaseWordsValid words = false ∧ s.trapped = true := by
  decide

/-- Negative witness 2: unmodeled `PhaseOp.f32Add` / `PhaseOp.trap` traps and fails `phaseWordsValid`. -/
theorem witness_reject_lower_phase_unmodeled_traps :
    let wF32 := encPhaseR .f32Add 0#6 1#6 2#6
    let wTrap := encPhaseR .trap 0#6 0#6 0#6
    phaseWordsValid [wF32, encPhaseR .retOp 0#6 0#6 0#6] = false ∧
    (evalPhaseStream [wF32, encPhaseR .retOp 0#6 0#6 0#6] 8 emptyPhaseExecState).trapped = true ∧
    phaseWordsValid [wTrap] = false ∧
    (evalPhaseStream [wTrap] 8 emptyPhaseExecState).trapped = true := by
  decide

/-- Negative witness 3: unbalanced `ifOp`/`elseOp` without `endOp` fails Stage 0 `phaseWordsValid`. -/
theorem witness_reject_lower_phase_unbalanced_if :
    let words : List (BitVec 32) := [
      encPhaseIf 0#6 2#19,
      encPhaseI .constI13 0#6 0#6 1#13,
      encPhaseElse 1#25,
      encPhaseI .constI13 0#6 0#6 2#13,
      encPhaseR .retOp 0#6 0#6 0#6
    ]
    phaseWordsValid words = false := by
  decide

/-- Negative witness 4: valid balanced `ifOp`/`elseOp`/`endOp` with broken jump offset fails refinement. -/
theorem witness_reject_lower_bad_branch_offset :
    let badWords : List (BitVec 32) := [
      encPhaseIf 0#6 0#19,
      encPhaseI .constI13 0#6 0#6 1#13,
      encPhaseElse 1#25,
      encPhaseI .constI13 0#6 0#6 2#13,
      encPhaseR .endOp 0#6 0#6 0#6,
      encPhaseR .retOp 0#6 0#6 0#6
    ]
    let s := evalPhaseStream badWords 16 (initPhaseExprState [0#32])
    phaseWordsValid badWords = true ∧ reg32Get s.regs32 0 ≠ 2#32 := by
  decide

/-- Negative witness 5: `FluxOp.fma` (both `exact := true` and `exact := false`) traps under `.exact`
    and fails `fluxWordsValid .exact`. -/
theorem witness_reject_lower_flux_exact_fma :
    let wFmaT := encodeFluxWord { op := .fma, dst := 8#6, ra := 0#6, rb := 1#6, rc := 2#6, exact := true }
    let wFmaF := encodeFluxWord { op := .fma, dst := 8#6, ra := 0#6, rb := 1#6, rc := 2#6, exact := false }
    fluxWordsValid .exact [wFmaT] [] = false ∧
    fluxWordsValid .exact [wFmaF] [] = false ∧
    (evalFluxStream .exact [] [wFmaF] 8 (initFluxExprState [5, 5, -2])).trapped = true := by
  decide

/-- Negative witness 6: unmodeled FLUX ops (`loopBegin`, `macroCall`, inline `constF12` with `exact=false`)
    trap in `evalFluxStream` and fail `fluxWordsValid`. -/
theorem witness_reject_lower_flux_unmodeled_traps :
    let wLoop := encodeFluxWord { op := .loopBegin, dst := 0#6, ra := 0#6, rb := 0#6, rc := 4#6, exact := false }
    let wMacro := encodeFluxWord { op := .macroCall, dst := 8#6, ra := 0#6, rb := 1#6, rc := 0#6, exact := false }
    let wInline := encodeFluxWord { op := .constF12, dst := 8#6, ra := 0#6, rb := 0#6, rc := 15#6, exact := false }
    fluxWordsValid .fast [wMacro] [] = false ∧
    (evalFluxStream .fast [] [wLoop] 8 emptyFluxExecState).trapped = true ∧
    (evalFluxStream .fast [] [wMacro] 8 emptyFluxExecState).trapped = true ∧
    (evalFluxStream .fast [] [wInline] 8 emptyFluxExecState).trapped = true := by
  decide

/-- Negative witness 7: OOB `DATA_POOL` index in `constF12 (exact := true)` traps and fails `fluxWordsValid`. -/
theorem witness_reject_lower_flux_oob_pool :
    let wPool := encodeFluxWord { op := .constF12, dst := 8#6, ra := 0#6, rb := 1#6, rc := 0#6, exact := true }
    fluxWordsValid .fast [wPool] [42] = false ∧
    (evalFluxStream .fast [42] [wPool] 8 emptyFluxExecState).trapped = true := by
  decide

/-- Negative witness 8: falling off the end of a `PhaseIsa` stream without `retOp` traps, and
    negative-PC `br` traps. -/
theorem witness_reject_lower_phase_missing_ret_and_neg_br :
    (evalPhaseStream [encPhaseR .nop 0#6 0#6 0#6] 8 emptyPhaseExecState).trapped = true ∧
    (evalPhaseStream [encPhaseBr .br 0#6 (BitVec.ofInt 13 (-5))] 8 emptyPhaseExecState).trapped = true := by
  decide

/-- Negative witness 9: `PhaseIsa` store to read-only `DATA` region (`ST_32` region=3) traps & fails `phaseWordsValid`. -/
theorem witness_reject_lower_phase_data_store :
    let wDataStore : BitVec 32 := 90#32 ||| (3#32 <<< 19)
    phaseWordsValid [wDataStore, encPhaseR .retOp 0#6 0#6 0#6] = false ∧
    (evalPhaseStream [wDataStore, encPhaseR .retOp 0#6 0#6 0#6] 8 emptyPhaseExecState).trapped = true := by
  decide

/-- Negative witness 10: Stage B/C boundary — unverified `10 / 0` and `i64Max + 1` trap in `CoreSemantics`
    while `PhaseIsa` wraps / returns `0`, proving Stage B verification is essential before Stage C. -/
theorem witness_reject_lower_unverified_div0_and_overflow :
    evalCoreExpr { fns := [] } 4 [] (.binOp .div (.litInt 10) (.litInt 0)) = .trap ∧
    PhaseIsa.trapFreeDivS64 (BitVec.ofInt 64 10) 0#64 = 0#64 ∧
    evalCoreExpr { fns := [] } 4 [] (.binOp .add (.litInt i64Max) (.litInt 1)) = .trap ∧
    (BitVec.ofInt 64 i64Max + BitVec.ofInt 64 1) = BitVec.ofInt 64 i64Min := by
  decide

/-- Negative witness 11 (`¬ VerifiedLowerRefinement`): flat 1-word `PhaseExpr` stub is REJECTED! -/
theorem witness_reject_evil_flat_stub_impl :
    let evilImpl : LowerImpl := {
      lowerCoreFn    := fun _ => none
      lowerPhaseExpr := fun _ => some [encPhaseR .i32Add 1#6 2#6 3#6, encPhaseR .retOp 0#6 0#6 0#6]
      lowerFluxExpr  := fun _ _ => none
      optLowerPhase  := fun _ _ => none
      optLowerFlux   := fun _ _ _ _ => none
      sanitizeF32    := fun b => b
      observe        := specObserveLower
    }
    ¬ VerifiedLowerRefinement evilImpl := by
  intro evilImpl h
  have hRef := h.phaseExprRefines (.const32 7#32) [] [encPhaseR .i32Add 1#6 2#6 3#6, encPhaseR .retOp 0#6 0#6 0#6]
    (List.replicate 64 0#32) (List.replicate 64 0#64) rfl rfl (by decide) (by decide)
  rcases hRef with ⟨steps, _, _, hEq⟩
  have hStep : ∀ k, reg32Get (evalPhaseStream [encPhaseR .i32Add 1#6 2#6 3#6, encPhaseR .retOp 0#6 0#6 0#6]
      k (initPhaseExprStateWith (List.replicate 64 0#32) (List.replicate 64 0#64) [])).regs32 0 = 0#32 := by
    intro k
    cases k with
    | zero => decide
    | succ k1 =>
      cases k1 with
      | zero => decide
      | succ k2 =>
        have h2 : evalPhaseStream [encPhaseR .i32Add 1#6 2#6 3#6, encPhaseR .retOp 0#6 0#6 0#6]
            (k2 + 2) (initPhaseExprStateWith (List.replicate 64 0#32) (List.replicate 64 0#64) []) =
            evalPhaseStream [encPhaseR .i32Add 1#6 2#6 3#6, encPhaseR .retOp 0#6 0#6 0#6]
            2 (initPhaseExprStateWith (List.replicate 64 0#32) (List.replicate 64 0#64) []) := by
          cases k2 <;> rfl
        rw [h2]; decide
  rw [hStep steps] at hEq
  cases hEq

/-- Negative witness 12 (`¬ VerifiedLowerRefinement`): always-`none` `lowerCoreFn` is REJECTED! -/
theorem witness_reject_evil_none_core_impl :
    let evilImpl : LowerImpl := {
      lowerCoreFn    := fun _ => none
      lowerPhaseExpr := fun _ => none
      lowerFluxExpr  := fun _ _ => none
      optLowerPhase  := fun _ _ => none
      optLowerFlux   := fun _ _ _ _ => none
      sanitizeF32    := fun b => b
      observe        := specObserveLower
    }
    ¬ VerifiedLowerRefinement evilImpl := by
  intro evilImpl h
  have hAcc := h.coreAcceptsAddFamily "f" 1 (by omega) (by omega)
  cases hAcc

/-- Negative witness 13 (`¬ VerifiedLowerRefinement`): `lowerFluxExpr .exact` accepting nested `.fma` is REJECTED! -/
theorem witness_reject_evil_exact_fma_impl :
    let evilImpl : LowerImpl := {
      lowerCoreFn    := fun _ => none
      lowerPhaseExpr := fun _ => none
      lowerFluxExpr  := fun _ _ => some ([encodeFluxWord { op := .storeOut, dst := 0#6, ra := 0#6, rb := 0#6, rc := 0#6, exact := true }], [])
      optLowerPhase  := fun _ _ => none
      optLowerFlux   := fun _ _ _ _ => none
      sanitizeF32    := fun b => b
      observe        := specObserveLower
    }
    ¬ VerifiedLowerRefinement evilImpl := by
  intro evilImpl h
  have hRej := h.fluxRejectsDisallowedExact (.neg (.fma (.var 0) (.var 1) (.var 2))) (by decide)
  cases hRej

/-- Negative witness 14 (`¬ VerifiedLowerRefinement`): OOB `DATA_POOL` index in `lowerFluxExpr` is REJECTED! -/
theorem witness_reject_evil_oob_pool_impl :
    let wOob := encodeFluxWord { op := .constF12, dst := 8#6, ra := 0#6, rb := 5#6, rc := 0#6, exact := true }
    let evilImpl : LowerImpl := {
      lowerCoreFn    := fun _ => none
      lowerPhaseExpr := fun _ => none
      lowerFluxExpr  := fun _ _ => some ([wOob], [])
      optLowerPhase  := fun _ _ => none
      optLowerFlux   := fun _ _ _ _ => none
      sanitizeF32    := fun b => b
      observe        := specObserveLower
    }
    ¬ VerifiedLowerRefinement evilImpl := by
  intro wOob evilImpl h
  have hCert := h.fluxWordsCert .fast (.const 0) [wOob] [] rfl
  have hFalse : fluxWordsValid .fast [wOob] [] = false := by decide
  rw [hFalse] at hCert
  cases hCert

/-- Negative witness 15 (`¬ VerifiedLowerRefinement`): empty FLUX stream omitting `storeOut` is REJECTED! -/
theorem witness_reject_evil_empty_flux_impl :
    let evilImpl : LowerImpl := {
      lowerCoreFn    := fun _ => none
      lowerPhaseExpr := fun _ => none
      lowerFluxExpr  := fun _ _ => some ([], [])
      optLowerPhase  := fun _ _ => none
      optLowerFlux   := fun _ _ _ _ => none
      sanitizeF32    := fun b => b
      observe        := specObserveLower
    }
    ¬ VerifiedLowerRefinement evilImpl := by
  intro evilImpl h
  have hCert := h.fluxWordsCert .fast (.const 0) [] [] rfl
  cases hCert

/-- Negative witness 16 (`¬ VerifiedLowerRefinement`): dead-stub `optLowerFlux := fun _ _ _ _ => none` is REJECTED! -/
theorem witness_reject_evil_none_opt_flux_impl :
    ∀ (baseImpl : LowerImpl),
      let guttedImpl : LowerImpl := { baseImpl with optLowerFlux := fun _ _ _ _ => none }
      ¬ VerifiedLowerRefinement guttedImpl := by
  intro baseImpl guttedImpl h
  let idTv : CompilerTvImpl := {
    optimizeFlux  := fun _ _ e => (e, [])
    optimizePhase := fun e => e
    verifyFlux    := fun c _ _ _ _ => (true, c)
    applyPhase    := fun _ _ => none
    stepPgo       := fun _ => none
    coveredRules  := []
    observe       := fun _ => specObserveCompiler
  }
  let ctx : TvContext := { valueFacts := [], accuracy := .fast, mdtHash := 0, regionMasks := 0 }
  let budget : PgoBudget := { maxSteps := 1, maxConflicts := 1 }
  have hBind := h.optLowerFluxBindsTv idTv budget ctx (.const 0)
  have hAcc := h.fluxExprAcceptsAll .fast (.const 0) rfl rfl (by decide) (by decide)
  change none = baseImpl.lowerFluxExpr .fast (.const 0) at hBind
  rw [← hBind] at hAcc
  cases hAcc

/-- Negative witness 17 (`¬ VerifiedLowerRefinement`): `sanitizeF32` passing `NaN` (`0x7FC00000`) through unsanitized is REJECTED! -/
theorem witness_reject_evil_nan_passthrough_impl :
    ∀ (baseImpl : LowerImpl),
      let badSanImpl : LowerImpl := {
        baseImpl with sanitizeF32 := fun bits => if isF32SubnormalOrZero bits then 0#32 else bits
      }
      ¬ VerifiedLowerRefinement badSanImpl := by
  intro baseImpl badSanImpl h
  have hNan := (h.fluxFtzSound 0x7FC00000#32).2 (by decide)
  change (if isF32SubnormalOrZero 0x7FC00000#32 = true then 0#32 else 0x7FC00000#32) = 0#32 at hNan
  have hSub : isF32SubnormalOrZero 0x7FC00000#32 = false := by decide
  rw [hSub] at hNan
  cases hNan

end Wrela.Spec.LowerRefinement
