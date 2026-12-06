/-
FLUX 4D Spacetime Math ISA Specification (`Wrela.Spec.FluxIsa`).

Pure-Kernel Tier (`Init` / `Std` + `Wrela.Spec.Genesis` only).
Defines the closed `FluxOp` enum (`42` opcodes, `0` wildcards), Formats R/M/I/S/P/C/E,
`f12` normal/zero validity, 2-word `OP_EXT` even-PC alignment & `W1` skip, `FtzRel`,
`@exact` bit laws, stream validation, and non-tautological `VerifiedFluxIsa` anchored to
`Wrela.Spec.Genesis` (`WcetHalts`, `ExactBitDet`, `GenesisObs`).
-/

import Wrela.Spec.Genesis

namespace Wrela.Spec.FluxIsa

open Wrela.Spec.Genesis

/-- Closed FLUX instruction format enum (`7` formats). -/
inductive FluxFormat where
  | fmtR
  | fmtM
  | fmtI
  | fmtS
  | fmtP
  | fmtC
  | fmtE
  deriving DecidableEq, BEq

/-- Closed `FluxOp` enum (`42` opcodes covering all `7` formats; `0` wildcard arms permitted). -/
inductive FluxOp where
  | nop
  | add
  | sub
  | mul
  | div
  | fma
  | min
  | max
  | abs
  | neg
  | sqrt
  | rsqrt
  | sin
  | cos
  | exp2
  | log2
  | floor
  | ceil
  | fract
  | clamp
  | mix
  | step
  | smoothstep
  | dot3
  | cross3
  | length3
  | norm3
  | select
  | cmpLt
  | cmpLe
  | cmpEq
  | mov
  | constF12
  | loadEnv
  | loadParam
  | storeOut
  | skipIfGt
  | skipIfLe
  | loopBegin
  | loopEnd
  | macroCall
  | extOp
  deriving DecidableEq, BEq

/-- Exhaustive list of all `42` `FluxOp` constructors (used for `N/N` coverage checks). -/
def allFluxOps : List FluxOp := [
  .nop, .add, .sub, .mul, .div, .fma, .min, .max,
  .abs, .neg, .sqrt, .rsqrt, .sin, .cos, .exp2, .log2,
  .floor, .ceil, .fract, .clamp, .mix, .step, .smoothstep, .dot3,
  .cross3, .length3, .norm3, .select, .cmpLt, .cmpLe, .cmpEq, .mov,
  .constF12, .loadEnv, .loadParam, .storeOut, .skipIfGt, .skipIfLe,
  .loopBegin, .loopEnd, .macroCall, .extOp
]

/-- Maps every `FluxOp` to its canonical 7-bit opcode (`0..127`). -/
def FluxOp.code : FluxOp → BitVec 7
  | .nop        => 0#7
  | .add        => 1#7
  | .sub        => 2#7
  | .mul        => 3#7
  | .div        => 4#7
  | .fma        => 5#7
  | .min        => 6#7
  | .max        => 7#7
  | .abs        => 8#7
  | .neg        => 9#7
  | .sqrt       => 10#7
  | .rsqrt      => 11#7
  | .sin        => 12#7
  | .cos        => 13#7
  | .exp2       => 14#7
  | .log2       => 15#7
  | .floor      => 16#7
  | .ceil       => 17#7
  | .fract      => 18#7
  | .clamp      => 19#7
  | .mix        => 20#7
  | .step       => 21#7
  | .smoothstep => 22#7
  | .dot3       => 23#7
  | .cross3     => 24#7
  | .length3    => 25#7
  | .norm3      => 26#7
  | .select     => 27#7
  | .cmpLt      => 28#7
  | .cmpLe      => 29#7
  | .cmpEq      => 30#7
  | .mov        => 31#7
  | .constF12   => 32#7
  | .loadEnv    => 48#7
  | .loadParam  => 49#7
  | .storeOut   => 50#7
  | .skipIfGt   => 64#7
  | .skipIfLe   => 65#7
  | .loopBegin  => 80#7
  | .loopEnd    => 81#7
  | .macroCall  => 96#7
  | .extOp      => 127#7

/-- Decodes a 7-bit opcode to `Option FluxOp` (`none` for all unassigned codes). -/
def FluxOp.ofCode (c : BitVec 7) : Option FluxOp :=
  if c == 0#7 then some .nop
  else if c == 1#7 then some .add
  else if c == 2#7 then some .sub
  else if c == 3#7 then some .mul
  else if c == 4#7 then some .div
  else if c == 5#7 then some .fma
  else if c == 6#7 then some .min
  else if c == 7#7 then some .max
  else if c == 8#7 then some .abs
  else if c == 9#7 then some .neg
  else if c == 10#7 then some .sqrt
  else if c == 11#7 then some .rsqrt
  else if c == 12#7 then some .sin
  else if c == 13#7 then some .cos
  else if c == 14#7 then some .exp2
  else if c == 15#7 then some .log2
  else if c == 16#7 then some .floor
  else if c == 17#7 then some .ceil
  else if c == 18#7 then some .fract
  else if c == 19#7 then some .clamp
  else if c == 20#7 then some .mix
  else if c == 21#7 then some .step
  else if c == 22#7 then some .smoothstep
  else if c == 23#7 then some .dot3
  else if c == 24#7 then some .cross3
  else if c == 25#7 then some .length3
  else if c == 26#7 then some .norm3
  else if c == 27#7 then some .select
  else if c == 28#7 then some .cmpLt
  else if c == 29#7 then some .cmpLe
  else if c == 30#7 then some .cmpEq
  else if c == 31#7 then some .mov
  else if c == 32#7 then some .constF12
  else if c == 48#7 then some .loadEnv
  else if c == 49#7 then some .loadParam
  else if c == 50#7 then some .storeOut
  else if c == 64#7 then some .skipIfGt
  else if c == 65#7 then some .skipIfLe
  else if c == 80#7 then some .loopBegin
  else if c == 81#7 then some .loopEnd
  else if c == 96#7 then some .macroCall
  else if c == 127#7 then some .extOp
  else none

/-- Total format classification for every `FluxOp` (`0` wildcards). -/
def FluxOp.format : FluxOp → FluxFormat
  | .nop | .add | .sub | .mul | .div | .fma | .min | .max
  | .abs | .neg | .sqrt | .rsqrt | .sin | .cos | .exp2 | .log2
  | .floor | .ceil | .fract | .clamp | .mix | .step | .smoothstep
  | .dot3 | .cross3 | .length3 | .norm3 | .select | .cmpLt | .cmpLe
  | .cmpEq | .mov => .fmtR
  | .constF12 => .fmtI
  | .loadEnv | .loadParam | .storeOut => .fmtM
  | .skipIfGt | .skipIfLe => .fmtS
  | .loopBegin | .loopEnd => .fmtP
  | .macroCall => .fmtC
  | .extOp => .fmtE

/-- Word length of a `FluxOp` (`2` for Format E `extOp`, `1` for all other formats). -/
def FluxOp.wordLen (op : FluxOp) : Nat :=
  match op.format with
  | .fmtE => 2
  | .fmtR | .fmtM | .fmtI | .fmtS | .fmtP | .fmtC => 1

/-- Exact 12-bit mini-float (`1s | 5e | 6m`) validity: forbids NaN/Inf (`e == 31`) and non-zero subnormals (`e == 0 ∧ m ≠ 0`). -/
def isValidF12 (bits : BitVec 12) : Bool :=
  let exp := (bits >>> 6) &&& 0x1F#12
  let mant := bits &&& 0x3F#12
  if exp == 0x1F#12 then false
  else if exp == 0#12 then mant == 0#12
  else true

/-- `OP_EXT` (`code == 127`) requires even PC alignment (`pc % 2 == 0`) inside 4-op `vec4u` packets. -/
def extPcAligned (pc : Nat) : Bool :=
  pc % 2 == 0

/-- Flush-to-zero (`±2^-126`) equivalence relation on IEEE-754 `f32` bit patterns:
    two `BitVec 32` words are `FtzRel` iff both are finite and either bit-equal or both
    subnormal/zero (`exp == 0`). -/
def isF32SubnormalOrZero (bits : BitVec 32) : Bool :=
  ((bits >>> 23) &&& 0xFF#32) == 0#32

def isF32Finite (bits : BitVec 32) : Bool :=
  ((bits >>> 23) &&& 0xFF#32) != 0xFF#32

def FtzRel (a b : BitVec 32) : Prop :=
  isF32Finite a = true ∧ isF32Finite b = true ∧
  (a = b ∨ (isF32SubnormalOrZero a = true ∧ isF32SubnormalOrZero b = true))

/-- Canonical 32-bit `FLUX` instruction word layout:
    `[6:0] code | [12:7] dst | [18:13] ra | [24:19] rb | [30:25] rc | [31] exactFlag`
    (For Format I `constF12`, `exactFlag = true` selects `DATA_POOL` constant index `rb ++ rc`,
     otherwise `rb ++ rc` is an inline `f12` literal that MUST satisfy `isValidF12`). -/
structure FluxInst where
  op : FluxOp
  dst : BitVec 6
  ra : BitVec 6
  rb : BitVec 6
  rc : BitVec 6
  exact : Bool
  deriving DecidableEq, BEq

def encodeFluxWord (i : FluxInst) : BitVec 32 :=
  let c : BitVec 32 := i.op.code.zeroExtend 32
  let d : BitVec 32 := i.dst.zeroExtend 32 <<< 7
  let a : BitVec 32 := i.ra.zeroExtend 32 <<< 13
  let b : BitVec 32 := i.rb.zeroExtend 32 <<< 19
  let r : BitVec 32 := i.rc.zeroExtend 32 <<< 25
  let e : BitVec 32 := if i.exact then 0x80000000#32 else 0#32
  c ||| d ||| a ||| b ||| r ||| e

def decodeFluxWord (w : BitVec 32) : Option FluxInst :=
  let c : BitVec 7 := w.truncate 7
  match FluxOp.ofCode c with
  | none => none
  | some op =>
    some {
      op := op
      dst := (w >>> 7).truncate 6
      ra := (w >>> 13).truncate 6
      rb := (w >>> 19).truncate 6
      rc := (w >>> 25).truncate 6
      exact := ((w >>> 31) &&& 1#32) == 1#32
    }

/-- Static per-instruction validity at `pc` inside a stream of `totalWords` words with `tierRegCap`. -/
def fluxInstValidAt (pc totalWords tierRegCap : Nat) (i : FluxInst) : Bool :=
  let regsOk := i.dst.toNat < tierRegCap && i.ra.toNat < tierRegCap &&
                i.rb.toNat < tierRegCap && i.rc.toNat < tierRegCap
  match i.op with
  | .constF12 =>
    let f12 : BitVec 12 := (i.rc.zeroExtend 12 <<< 6) ||| i.rb.zeroExtend 12
    i.dst.toNat < tierRegCap && i.ra == 0#6 && (i.exact || isValidF12 f12)
  | .extOp =>
    regsOk && extPcAligned pc && (pc + 1 < totalWords)
  | .skipIfGt | .skipIfLe =>
    let target := pc + i.rc.toNat + 1
    i.ra.toNat < tierRegCap && i.rb.toNat < tierRegCap && target ≤ totalWords
  | .loopBegin =>
    -- Bounded static trip count `rc >= 1` (`0` infinite loops forbidden)
    i.rc.toNat >= 1
  | .loopEnd => true
  | .loadEnv | .loadParam | .storeOut =>
    i.dst.toNat < tierRegCap && i.ra.toNat < tierRegCap
  | .nop => true
  | .fma =>
    -- `@exact` forbids fused hardware FMA contraction (must use separate MUL + ADD under `@exact`)
    regsOk && !i.exact
  | .add | .sub | .mul | .div | .min | .max
  | .abs | .neg | .sqrt | .rsqrt | .sin | .cos | .exp2 | .log2
  | .floor | .ceil | .fract | .clamp | .mix | .step | .smoothstep
  | .dot3 | .cross3 | .length3 | .norm3 | .select | .cmpLt | .cmpLe
  | .cmpEq | .mov | .macroCall => regsOk

/-- Computes valid FLUX instruction-start PCs (skipping `W1` of 2-word `extOp`), returning `none`
    if any instruction is invalid, truncated (`extOp` at EOF), unbalanced `loopBegin`/`loopEnd`,
    or skips into a `W1` payload word. -/
def validateFluxStream (words : List (BitVec 32)) (tierRegCap tierWcetCap : Nat) : Bool :=
  if words.length > tierWcetCap then false
  else
    let total := words.length
    let rec scan (pc : Nat) (skipNext : Bool) (loopDepth : Nat) (wcet : Nat)
        (validPcs : List Nat) (skipTargets : List Nat) : List (BitVec 32) → Bool
      | [] =>
        !skipNext && loopDepth == 0 && wcet ≤ tierWcetCap &&
        skipTargets.all (fun t => t == total || validPcs.contains t)
      | w :: rest =>
        if skipNext then
          scan (pc + 1) false loopDepth wcet validPcs skipTargets rest
        else
          match decodeFluxWord w with
          | none => false
          | some inst =>
            if !fluxInstValidAt pc total tierRegCap inst then false
            else
              let validPcs' := pc :: validPcs
              let isWide := inst.op.wordLen == 2
              let skipTargets' :=
                match inst.op with
                | .skipIfGt | .skipIfLe => (pc + inst.rc.toNat + 1) :: skipTargets
                | .nop | .add | .sub | .mul | .div | .fma | .min | .max
                | .abs | .neg | .sqrt | .rsqrt | .sin | .cos | .exp2 | .log2
                | .floor | .ceil | .fract | .clamp | .mix | .step | .smoothstep
                | .dot3 | .cross3 | .length3 | .norm3 | .select | .cmpLt | .cmpLe
                | .cmpEq | .mov | .constF12 | .loadEnv | .loadParam | .storeOut
                | .loopBegin | .loopEnd | .macroCall | .extOp => skipTargets
              match inst.op with
              | .loopBegin =>
                scan (pc + 1) false (loopDepth + 1) (wcet + inst.rc.toNat + 1) validPcs' skipTargets' rest
              | .loopEnd =>
                if loopDepth == 0 then false
                else scan (pc + 1) false (loopDepth - 1) (wcet + 1) validPcs' skipTargets' rest
              | .nop | .add | .sub | .mul | .div | .fma | .min | .max
              | .abs | .neg | .sqrt | .rsqrt | .sin | .cos | .exp2 | .log2
              | .floor | .ceil | .fract | .clamp | .mix | .step | .smoothstep
              | .dot3 | .cross3 | .length3 | .norm3 | .select | .cmpLt | .cmpLe
              | .cmpEq | .mov | .constF12 | .loadEnv | .loadParam | .storeOut
              | .skipIfGt | .skipIfLe | .macroCall | .extOp =>
                scan (pc + 1) isWide loopDepth (wcet + 1) validPcs' skipTargets' rest
    scan 0 false 0 0 [] [] words

/-- Pure-Kernel round-trip theorem: `ofCode (code op) = some op` for all `42` `FluxOp`s. -/
theorem fluxOp_ofCode_code (op : FluxOp) : FluxOp.ofCode op.code = some op := by
  cases op <;> rfl

/-- Pure-Kernel completeness theorem: every `FluxOp` appears in `allFluxOps`. -/
theorem allFluxOps_complete (op : FluxOp) : op ∈ allFluxOps := by
  cases op <;> simp [allFluxOps]

theorem allFluxOps_nodup : allFluxOps.Nodup := by
  decide

/-- Executable FLUX machine implementation interface bound to concrete bytes and `GenesisObs`. -/
structure FluxMachineImpl where
  State : Type
  tierRegCap : Nat
  tierWcetCap : Nat
  decode : BitVec 32 → Option FluxInst
  initState : List (BitVec 32) → State
  step : List (BitVec 32) → State → Option State
  observe : State → GenesisObs

/-- Non-tautological Pure-Kernel contract `VerifiedFluxIsa` parameterized over `FluxMachineImpl`,
    anchoring directly to `Genesis.WcetHalts` and `Genesis.ExactBitDet`. -/
structure VerifiedFluxIsa (impl : FluxMachineImpl) : Prop where
  tierPositive : 0 < impl.tierRegCap ∧ 0 < impl.tierWcetCap
  decodeMatchesSpec : ∀ w, impl.decode w = decodeFluxWord w
  decodeRoundTrip : ∀ i : FluxInst, impl.decode (encodeFluxWord i) = some i
  certifiedHalts : ∀ prog, validateFluxStream prog impl.tierRegCap impl.tierWcetCap = true →
    WcetHalts (impl.step prog) impl.tierWcetCap (impl.initState prog)
  exactCanonical : ∀ s,
    ∀ w, w ∈ (impl.observe s).outputWords → canonicalizeZero32 w = w →
    ExactBitDet (fun _ : Unit => [canonicalizeZero32 w]) (fun _ : Unit => [w])

-- Concrete positive & negative witnesses (Pure-Kernel)

theorem witness_accept_flux_isa :
    let i : FluxInst := { op := .add, dst := 1#6, ra := 2#6, rb := 3#6, rc := 0#6, exact := true }
    let wExt := encodeFluxWord { op := .extOp, dst := 1#6, ra := 2#6, rb := 3#6, rc := 0#6, exact := false }
    decodeFluxWord (encodeFluxWord i) = some i ∧
    validateFluxStream [wExt, 0xDEADBEEF#32, encodeFluxWord i] 12 64 = true := by
  decide

theorem witness_reject_flux_odd_ext :
    let wNop := encodeFluxWord { op := .nop, dst := 0#6, ra := 0#6, rb := 0#6, rc := 0#6, exact := false }
    let wExt := encodeFluxWord { op := .extOp, dst := 0#6, ra := 0#6, rb := 0#6, rc := 0#6, exact := false }
    validateFluxStream [wNop, wExt, 0#32] 12 64 = false := by
  decide

theorem witness_reject_flux_truncated_ext :
    let wExt := encodeFluxWord { op := .extOp, dst := 0#6, ra := 0#6, rb := 0#6, rc := 0#6, exact := false }
    validateFluxStream [wExt] 12 64 = false := by
  decide

theorem witness_reject_flux_nan_f12 :
    let i : FluxInst := { op := .constF12, dst := 0#6, ra := 0#6, rb := 1#6, rc := 0x1F#6, exact := false }
    validateFluxStream [encodeFluxWord i] 12 64 = false := by
  decide

theorem witness_reject_flux_subnormal_f12 :
    let i : FluxInst := { op := .constF12, dst := 0#6, ra := 0#6, rb := 1#6, rc := 0#6, exact := false }
    validateFluxStream [encodeFluxWord i] 12 64 = false := by
  decide

theorem witness_reject_flux_exact_fma :
    let i : FluxInst := { op := .fma, dst := 1#6, ra := 2#6, rb := 3#6, rc := 4#6, exact := true }
    validateFluxStream [encodeFluxWord i] 12 64 = false := by
  decide

theorem witness_reject_flux_unassigned_op :
    FluxOp.ofCode 33#7 = none := by
  decide

theorem witness_reject_flux_nan_ftz :
    ¬ FtzRel 0x7FC00000#32 0x7FC00000#32 := by
  unfold FtzRel isF32Finite
  decide

end Wrela.Spec.FluxIsa
