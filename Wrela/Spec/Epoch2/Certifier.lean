/-
Epoch 2 Unified Pre-Load / Pre-Dispatch Safety Certifier Specification
(`Wrela.Spec.Epoch2.Certifier`).

Pure-Kernel Tier (`Init` / `Std` + `Wrela.Spec.{Genesis, Epoch2.*}` only).
Combines every Epoch 2 CPU, GPU, cryptographic, and resource gate into a single auditable
pre-load/pre-dispatch certificate check with strict cross-component coherence:
1. Signed `.wreel` v2 bundle (`parseWreelV2` + `verifySignedWreelV2` using FIPS 180-4 SHA-256
   and strict RFC 8032 Ed25519 with small-order torsion rejection).
2. Strict AOT Core WASM 2.0 + SIMD128 sandbox verification (`aotWasmSandboxValid`):
   - `decodeWasmModuleV2` + `checkStaticModuleV2`, ZERO private local memory/table, mandatory
     `deck.memory` (`64` pages) import, non-empty exported funcs.
   - Strict call-graph acyclicity (`call calleeIdx` requires `calleeIdx < curFnIdx`, zero recursion).
   - No unconditional infinite loops (`loop` body MUST contain a conditional `.brIf` exit!).
   - Abstract-stack `SIM` store sandbox (`checkWasmStoreSandbox`): every memory `store` MUST target
     `canonicalEpoch2Layout.simBase` (`0x040000`) with a statically proven `SIM`-bounded address
     (`const k ≤ 0x3FFF0` or masked `i32.and 0x3FFFC/0x3FFF8/0x3FFF0`) — mathematically impossible
     for AOT `.wreel` code to corrupt host kernel state, `undo_ring`, or `snap`!
3. Injective signed commitment of `inp.pass` (`bundle.flags`), CFG tree (`bundle.dataBytes`), and
   non-empty flat words (`bundle.fluxV2Bytes`), with `capMask` gating `raw`/`div`/`domainsValid`.
4. Per-slot independent `16 B` Ring 2 MDT validation + `macroMdtSlotsInBounds`, plus per-brick
   sub-tape validation (`0 < brickCount` on `.traceVm`).
5. ISA-derived fixed WGSL pass suite + phase-ordered, upload-disjoint, upload→dispatch slab-wired,
   `maxBufBytes`-bounded GPU command ring supporting coherent multi-pass pipelines (`traceVm → lightingVm → present`).
-/

import Wrela.Spec.Genesis
import Wrela.Spec.Epoch2.ApproxConst
import Wrela.Spec.Epoch2.FluxV2Isa
import Wrela.Spec.Epoch2.CryptoWreel
import Wrela.Spec.Epoch2.SimRollback
import Wrela.Spec.Epoch2.WasmSemantics
import Wrela.Spec.Epoch2.WgslVm
import Wrela.Spec.Epoch2.WgslSemantics
import Wrela.Spec.Epoch2.GpuRing
import Wrela.Spec.Epoch2.CompilerTV

namespace Wrela.Spec.Epoch2.Certifier

open Wrela.Spec.Genesis
open Wrela.Spec.Epoch2.ApproxConst
open Wrela.Spec.Epoch2.FluxV2Isa
open Wrela.Spec.Epoch2.CryptoWreel
open Wrela.Spec.Epoch2.SimRollback
open Wrela.Spec.Epoch2.WasmSemantics
open Wrela.Spec.Epoch2.WgslVm
open Wrela.Spec.Epoch2.WgslSemantics
open Wrela.Spec.Epoch2.GpuRing
open Wrela.Spec.Epoch2.CompilerTV

/-- Global per-frame WCET ceiling for certified `FluxV2` regions. -/
def maxCertWcet : Nat := 4096

/-- Capability mask bits in signed `WreelV2Bundle.capMask` gating `RawCert` privileges. -/
def capBitRawEnabled     : UInt32 := 1
def capBitDivEnabled     : UInt32 := 2
def capBitDomainsChecked : UInt32 := 4

/-- Static abstract value tag for AOT WASM `SIM` store-address sandboxing (`0` wildcards). -/
private inductive AbsAddrTag where
  | simSafe (maxBytes : Nat) -- statically guaranteed `0 ≤ v ≤ maxBytes` (so `v + simBase` stays strictly in `SIM`!)
  | simMask (maskVal : Nat)  -- literal `SIM` bitmask constant (`0x3FFFC`, `0x3FFF8`, `0x3FFF0`)
  | anyVal
  deriving DecidableEq, BEq

private def simMaxOffForWidth (width : Nat) : Nat :=
  canonicalEpoch2Layout.simBytes - width -- `262144 - width`

private def isSimSafeTag (width : Nat) : AbsAddrTag → Bool
  | .simSafe m => decide (m ≤ simMaxOffForWidth width)
  | .simMask m => decide (m ≤ simMaxOffForWidth width)
  | .anyVal    => false

private def isSimMaskConst (v : BitVec 32) : Bool :=
  v == 0x3FFFC#32 || v == 0x3FFF8#32 || v == 0x3FFF0#32

-- Exact reachable-branch control-flow summary `(condTargets, uncondTargets, fallsThrough)`
-- for WebAssembly structured control flow:
-- - `br d` -> `([], [d], false)`, `br_if d` -> `([d], [], true)`, `ret` -> `([], [], false)`
-- - `block`/`ifElse`: `ft' = ft || ct.contains 0 || ut.contains 0`; outer targets decrement by 1.
-- - `loop`: `ft' = ft` ONLY (never via target `0` which restarts the loop!); outer targets
--   decrement by 1; and EVERY `.loop` requires a reachable conditional exit (`ct.any (· > 0)`),
--   closing nested unconditional infinite loops while accepting legitimate bounded nested loops!
private def shiftOuterTargets (ts : List Nat) : List Nat :=
  (ts.filter (fun d => decide (d > 0))).map (fun d => d - 1)

mutual
private def analyzeInstFlow : WasmInst → List Nat × List Nat × Bool
  | .br d => ([], [d], false)
  | .brIf d => ([d], [], true)
  | .ret => ([], [], false)
  | .block _ body =>
    let (ct, ut, ft) := analyzeInstsFlow body
    let ft' := ft || ct.contains 0 || ut.contains 0
    (shiftOuterTargets ct, shiftOuterTargets ut, ft')
  | .loop _ body =>
    let (ct, ut, ft) := analyzeInstsFlow body
    (shiftOuterTargets ct, shiftOuterTargets ut, ft)
  | .ifElse _ t e =>
    let (ct1, ut1, ft1) := analyzeInstsFlow t
    let (ct2, ut2, ft2) := analyzeInstsFlow e
    let ct := ct1 ++ ct2
    let ut := ut1 ++ ut2
    let ft' := ft1 || ft2 || ct.contains 0 || ut.contains 0
    (shiftOuterTargets ct, shiftOuterTargets ut, ft')
  | .nop | .drop | .select | .call _
  | .localGet _ | .localSet _ | .localTee _
  | .i32Const _ | .i64Const _ | .f32Const _ | .f64Const _
  | .i32Load _ _ | .i64Load _ _ | .f32Load _ _ | .f64Load _ _
  | .i32Store _ _ | .i64Store _ _ | .f32Store _ _ | .f64Store _ _
  | .i32Eqz | .i32Eq | .i32Ne | .i32LtS | .i32LtU | .i32GtS | .i32LeU | .i32GeU
  | .i32Add | .i32Sub | .i32Mul | .i32DivS | .i32DivU | .i32RemS | .i32RemU
  | .i32And | .i32Or | .i32Xor | .i32Shl | .i32ShrS | .i32ShrU
  | .i64Eqz | .i64Eq | .i64LtS | .i64Add | .i64Sub | .i64Mul
  | .i64DivS | .i64DivU | .i64RemS | .i64RemU | .i64And | .i64Or | .i64Xor
  | .i64Shl | .i64ShrS | .i64ShrU | .i32WrapI64 | .i64ExtendI32S | .i64ExtendI32U
  | .f32Eq | .f32Lt | .f32Gt | .f32Abs | .f32Neg | .f32Sqrt
  | .f32Add | .f32Sub | .f32Mul | .f32Div | .i32ReinterpretF32 | .f32ReinterpretI32
  | .f64Eq | .f64Lt | .f64Gt | .f64Abs | .f64Neg | .f64Sqrt
  | .f64Add | .f64Sub | .f64Mul | .f64Div | .i64ReinterpretF64 | .f64ReinterpretI64
  | .simd _ => ([], [], true)

private def analyzeInstsFlow : List WasmInst → List Nat × List Nat × Bool
  | [] => ([], [], true)
  | i :: rest =>
    let (ct1, ut1, ft1) := analyzeInstFlow i
    if !ft1 then (ct1, ut1, false)
    else
      let (ct2, ut2, ft2) := analyzeInstsFlow rest
      (ct1 ++ ct2, ut1 ++ ut2, ft2)
end

private def loopHasReachableExit (body : List WasmInst) : Bool :=
  let (ct, _, _) := analyzeInstsFlow body
  ct.any (fun d => decide (d > 0))

private def blockPushTags (bt : WasmBlockType) (stk : List AbsAddrTag) : List AbsAddrTag :=
  match bt with
  | .empty => stk
  | .val _ => .anyVal :: stk

private def popNTags (n : Nat) (s : List AbsAddrTag) : Option (List AbsAddrTag) :=
  if decide (n ≤ s.length) then some (s.drop n) else none

private def checkStoreTag (width off : Nat) (stk : List AbsAddrTag) (unr : Bool) :
    Option (List AbsAddrTag × Bool) :=
  if unr then none
  else match stk with
    | _ :: addrTag :: rest =>
      if off == canonicalEpoch2Layout.simBase && isSimSafeTag width addrTag then some (rest, false)
      else none
    | _ => none

-- Arity-exact abstract-stack AOT WASM sandbox verifier enforcing:
-- 1. Strict topological call-graph acyclicity (`call callee` requires `callee < fnIdx`) with EXACT
--    parameter popping and result pushing from `types`/`funcs` (zero stack-arity desync!).
-- 2. Exact `WasmBlockType` arity (`.empty` pushes 0, `.val _` pushes 1) and unreachable-tail tracking
--    on `.br`/`.ret` (rejects ANY store in unreachable code and prevents stack desync!).
-- 3. Reachable conditional loop exit (`brIf d` with `d > loopDepth`) on every `.loop`.
-- 4. Strict `SIM`-region store containment: EVERY memory `store` MUST have `off == simBase` (`0x040000`)
--    AND a statically `simSafe` offset operand (`0 ≤ addr ≤ 262144 - width`).
mutual
private def checkWasmInstSandbox (types : List WasmFuncType) (funcs : List WasmFunc) (fnIdx : Nat)
    (stk : List AbsAddrTag) (unr : Bool) : WasmInst → Option (List AbsAddrTag × Bool)
  | .nop => some (stk, unr)
  | .br _ | .ret => some ([], true)
  | .drop | .brIf _ | .localSet _ =>
    if unr then some ([], true) else (popNTags 1 stk).map fun r => (r, false)
  | .select =>
    if unr then some ([], true) else (popNTags 3 stk).map fun r => (.anyVal :: r, false)
  | .localTee _ =>
    if unr then some ([], true) else if stk.isEmpty then none else some (stk, false)
  | .localGet _ =>
    if unr then some ([], true) else some (.anyVal :: stk, false)
  | .i32Const v =>
    if unr then some ([], true)
    else
      let tag :=
        if isSimMaskConst v then AbsAddrTag.simMask v.toNat
        else if v.toNat ≤ simMaxOffForWidth 4 then AbsAddrTag.simSafe v.toNat
        else AbsAddrTag.anyVal
      some (tag :: stk, false)
  | .i64Const _ | .f32Const _ | .f64Const _ =>
    if unr then some ([], true) else some (.anyVal :: stk, false)
  | .i32And =>
    if unr then some ([], true)
    else match stk with
      | .simMask m :: _ :: rest => some (.simSafe m :: rest, false)
      | _ :: .simMask m :: rest => some (.simSafe m :: rest, false)
      | _ :: _ :: rest => some (.anyVal :: rest, false)
      | _ => none
  | .i32Store _ off => checkStoreTag 4 off stk unr
  | .i64Store _ off => checkStoreTag 8 off stk unr
  | .f32Store _ off => checkStoreTag 4 off stk unr
  | .f64Store _ off => checkStoreTag 8 off stk unr
  | .simd sop =>
    match sop with
    | .v128Store _ off => checkStoreTag 16 off stk unr
    | .v128Load _ _ | .i16x8Splat | .i32x4Splat | .f32x4Splat
    | .i16x8ExtractLaneS _ | .f32x4ExtractLane _ | .f32x4Abs | .f32x4Neg | .f32x4Sqrt =>
      if unr then some ([], true) else (popNTags 1 stk).map fun r => (.anyVal :: r, false)
    | .i8x16Swizzle | .i16x8ReplaceLane _ | .f32x4ReplaceLane _
    | .v128And | .v128Or | .v128Xor | .i16x8ShrS
    | .i16x8Add | .i16x8AddSatS | .i16x8Sub | .i16x8SubSatS | .i16x8Mul
    | .i32x4Add | .i32x4Sub | .i32x4Mul
    | .f32x4Add | .f32x4Sub | .f32x4Mul | .f32x4Div | .f32x4Min | .f32x4Max =>
      if unr then some ([], true) else (popNTags 2 stk).map fun r => (.anyVal :: r, false)
  | .call callee =>
    if !decide (callee < fnIdx) then none
    else if unr then some ([], true)
    else match funcs[callee]? with
      | none => none
      | some cfn =>
        match types[cfn.typeIdx]? with
        | none => none
        | some ft =>
          (popNTags ft.params.length stk).map fun r =>
            (List.replicate ft.results.length .anyVal ++ r, false)
  | .block bt body =>
    if (checkWasmInstsSandbox types funcs fnIdx [] false body).isSome then
      if unr then some ([], true) else some (blockPushTags bt stk, false)
    else none
  | .loop bt body =>
    if loopHasReachableExit body &&
       (checkWasmInstsSandbox types funcs fnIdx [] false body).isSome then
      if unr then some ([], true) else some (blockPushTags bt stk, false)
    else none
  | .ifElse bt t e =>
    if (checkWasmInstsSandbox types funcs fnIdx [] false t).isSome &&
       (checkWasmInstsSandbox types funcs fnIdx [] false e).isSome then
      if unr then some ([], true)
      else (popNTags 1 stk).map fun stk' => (blockPushTags bt stk', false)
    else none
  | .i32Load _ _ | .i64Load _ _ | .f32Load _ _ | .f64Load _ _
  | .i32Eqz | .i64Eqz | .i32WrapI64 | .i64ExtendI32S | .i64ExtendI32U
  | .f32Abs | .f32Neg | .f32Sqrt | .i32ReinterpretF32 | .f32ReinterpretI32
  | .f64Abs | .f64Neg | .f64Sqrt | .i64ReinterpretF64 | .f64ReinterpretI64 =>
    if unr then some ([], true) else (popNTags 1 stk).map fun r => (.anyVal :: r, false)
  | .i32Eq | .i32Ne | .i32LtS | .i32LtU | .i32GtS | .i32LeU | .i32GeU
  | .i32Add | .i32Sub | .i32Mul | .i32DivS | .i32DivU | .i32RemS | .i32RemU
  | .i32Or | .i32Xor | .i32Shl | .i32ShrS | .i32ShrU
  | .i64Eq | .i64LtS | .i64Add | .i64Sub | .i64Mul
  | .i64DivS | .i64DivU | .i64RemS | .i64RemU | .i64And | .i64Or | .i64Xor
  | .i64Shl | .i64ShrS | .i64ShrU
  | .f32Eq | .f32Lt | .f32Gt | .f32Add | .f32Sub | .f32Mul | .f32Div
  | .f64Eq | .f64Lt | .f64Gt | .f64Add | .f64Sub | .f64Mul | .f64Div =>
    if unr then some ([], true) else (popNTags 2 stk).map fun r => (.anyVal :: r, false)

private def checkWasmInstsSandbox (types : List WasmFuncType) (funcs : List WasmFunc) (fnIdx : Nat)
    (stk : List AbsAddrTag) (unr : Bool) : List WasmInst → Option (List AbsAddrTag × Bool)
  | [] => some (stk, unr)
  | i :: rest =>
    match checkWasmInstSandbox types funcs fnIdx stk unr i with
    | none => none
    | some (stk', unr') => checkWasmInstsSandbox types funcs fnIdx stk' unr' rest
end

private def checkWasmFuncsSandboxAux (types : List WasmFuncType) (allFuncs : List WasmFunc)
    (idx : Nat) : List WasmFunc → Bool
  | [] => true
  | fn :: rest =>
    (checkWasmInstsSandbox types allFuncs idx [] false fn.body).isSome &&
    checkWasmFuncsSandboxAux types allFuncs (idx + 1) rest

/-- Strict AOT `.wreel` WASM sandbox check: passes `decodeWasmModuleV2` + `checkStaticModuleV2`,
    declares ZERO detached local memory/table, imports `deck.memory` (`64` pages = `4 MiB`),
    exports at least one real function, enforces acyclic call graph + reachable conditional loop
    exits, AND arity-exact abstract-stack `SIM`-only store containment (`[0x040000, 0x080000)`)! -/
def aotWasmSandboxValid (wasmBytes : List UInt8) : Bool :=
  match decodeWasmModuleV2 wasmBytes with
  | none => false
  | some m =>
    checkStaticModuleV2 m &&
    !m.hasLocalMem &&
    !m.hasTable &&
    !m.funcs.isEmpty &&
    m.exports.any (fun e => e.kind == .func) &&
    m.imports.any (fun imp =>
      imp.modName == "deck" && imp.fieldName == "memory" && imp.kind == .mem 64 64) &&
    checkWasmFuncsSandboxAux m.types m.funcs 0 m.funcs

/-- Deterministic linear flattening of a structured `FluxV2Region` into its `4 B` word stream. -/
def flattenFluxV2Region : FluxV2Region → List (BitVec 32)
  | .hyperblock ws => ws
  | .seq a b => flattenFluxV2Region a ++ flattenFluxV2Region b
  | .gamma _ t e => flattenFluxV2Region t ++ flattenFluxV2Region e
  | .theta _ b => flattenFluxV2Region b

/-- Prefix-free injective structural commitment of a `FluxV2Region` CFG tree stored in signed
    `bundle.dataBytes` (prevents signature-preserving `.gamma`/`.theta`/`.seq` CFG forgery!). -/
def encodeFluxV2RegionTag : FluxV2Region → List UInt8
  | .hyperblock ws => 0x01 :: encU32LE (UInt32.ofNat ws.length)
  | .seq a b => 0x02 :: encodeFluxV2RegionTag a ++ encodeFluxV2RegionTag b
  | .gamma u t e => 0x03 :: (if u then 0x01 else 0x00) :: encodeFluxV2RegionTag t ++ encodeFluxV2RegionTag e
  | .theta trips b => 0x04 :: encU32LE (UInt32.ofNat trips) ++ encodeFluxV2RegionTag b

/-- Little-endian byte serialization of a `4 B` `FluxV2` word stream. -/
def encodeWordsLE : List (BitVec 32) → List UInt8
  | [] => []
  | w :: rest => encU32LE (UInt32.ofNat w.toNat) ++ encodeWordsLE rest

/-- Tail-recursive little-endian decoder for `4 B` `FluxV2` word streams. -/
def decodeWordsLEAux : Nat → List UInt8 → List (BitVec 32) → Option (List (BitVec 32))
  | 0, [], acc => some acc.reverse
  | 0, _ :: _, _ => none
  | rem + 1, bs, acc =>
    match CryptoWreel.decU32LE bs with
    | none => none
    | some (w, rest) => decodeWordsLEAux rem rest (BitVec.ofNat 32 w.toNat :: acc)

def decodeWordsLE (bs : List UInt8) : Option (List (BitVec 32)) :=
  if bs.length % 4 != 0 then none
  else decodeWordsLEAux (bs.length / 4) bs []

/-- Gates ALL `RawCert` privilege flags (`hasExitNegZeroCan`, `hasDivOp`, `domainsValid`) against
    the Ed25519-signed `WreelV2Bundle.capMask` so unsigned raw/div/domain claims cannot be forged. -/
def rawCertMatchesCapMask (capMask : UInt32) (cert : RawCert) : Bool :=
  let rawAllowed := (capMask &&& capBitRawEnabled) != 0
  let divAllowed := (capMask &&& capBitDivEnabled) != 0
  let domAllowed := (capMask &&& capBitDomainsChecked) != 0
  (!cert.hasExitNegZeroCan || rawAllowed) &&
  (!cert.hasDivOp || divAllowed) &&
  (!cert.domainsValid || domAllowed)

/-- Validates EVERY per-brick `(wordOffset, wordLen)` sub-tape slice referenced by `brickHdrBytes`
    against `validateFluxV2Stream` and the pass-specific `sh_prog` ceiling (`pass.maxProgOps`). -/
def validateBrickSubTapesAux (pass : WgslPassTag) (cert : RawCert) (words : List (BitVec 32)) :
    Nat → List UInt8 → Bool
  | 0, [] => true
  | 0, _ :: _ => false
  | rem + 1, bs =>
    match CryptoWreel.decU32LE bs with
    | none => false
    | some (wOff, r1) =>
      match CryptoWreel.decU32LE r1 with
      | none => false
      | some (wLen, r2) =>
        let slice := (words.drop wOff.toNat).take wLen.toNat
        if decide (0 < wLen.toNat) &&
           decide (wLen.toNat ≤ pass.maxProgOps) &&
           slice.length == wLen.toNat &&
           validateFluxV2Stream pass cert slice then
          validateBrickSubTapesAux pass cert words rem r2
        else false

def validateBrickSubTapes (pass : WgslPassTag) (cert : RawCert) (words : List (BitVec 32))
    (brickCount : Nat) (hdrBytes : List UInt8) : Bool :=
  if pass == .traceVm && brickCount == 0 then false
  else if hdrBytes.length != brickCount * 8 then false
  else validateBrickSubTapesAux pass cert words brickCount hdrBytes

/-- Independently validates every `4`-word (`16 B`) Ring 2 MDT slot so one slot can NEVER clear
    another slot's leaked `rawDirty` / `-0.0` state! -/
def validateMdtSlots (pass : WgslPassTag) (cert : RawCert) : List (BitVec 32) → Bool
  | [] => true
  | w0 :: w1 :: w2 :: w3 :: rest =>
    let slot := [w0, w1, w2, w3]
    slot.all mdtWordSafe &&
    (validateFluxV2StreamState pass cert true 0#8 slot == some 0#8) &&
    validateMdtSlots pass cert rest
  | _ => false

/-- Validates the signed Ring 2 `mdtBytes` section: either empty, or `.macroMdt` is allowed in `pass`,
    `mdtBytes.length % 16 == 0`, and EVERY `4`-word slot passes independent `mdtWordSafe` +
    `validateFluxV2StreamState pass cert true 0#8 slot == some 0#8`. -/
def validateMdtBytes (pass : WgslPassTag) (cert : RawCert) (mdtBytes : List UInt8) : Bool :=
  if mdtBytes.isEmpty then true
  else if !FluxV2Op.macroMdt.allowedInPass pass || mdtBytes.length % 16 != 0 then false
  else match decodeWordsLE mdtBytes with
    | none => false
    | some ws => validateMdtSlots pass cert ws

/-- Ensures every `.macroMdt` instruction's `imm13` slot index in `ws` strictly references a defined
    `16 B` slot inside `bundle.mdtBytes` (`imm13 < numSlots`). -/
def macroMdtSlotsInBounds (numSlots : Nat) (ws : List (BitVec 32)) : Bool :=
  ws.all fun w =>
    match decodeFluxV2Word w with
    | none => false
    | some inst =>
      if inst.op == .macroMdt then decide (inst.imm13.toNat < numSlots)
      else true

/-- Monotonic execution phase for GPU ring commands (`0 = upload*`, `1 = dispatch*/copy*`, `2 = present`; `0` wildcards). -/
def ringOpPhase : RingOp → Nat
  | .uploadFluxV2Tape | .uploadMdtTable | .uploadBrickHeaders => 0
  | .dispatchPass | .dispatchIndirect | .copySlabToTex3d | .copySlabToTex2dArray => 1
  | .presentFrame => 2

/-- Closed predicate identifying GPU ring upload commands (`0` wildcards). -/
def isUploadRingOp : RingOp → Bool
  | .uploadFluxV2Tape | .uploadMdtTable | .uploadBrickHeaders => true
  | .dispatchPass | .dispatchIndirect | .copySlabToTex3d | .copySlabToTex2dArray | .presentFrame => false

/-- Enforces monotonic phase ordering: every `upload*` strictly precedes every `dispatch*`/`copy*`,
    which strictly precedes every `presentFrame`. -/
def ringPhaseOrderedAux (minPhase : Nat) : List RingCmd → Bool
  | [] => true
  | c :: rest =>
    let p := ringOpPhase c.op
    decide (minPhase ≤ p) && ringPhaseOrderedAux p rest

def ringPhaseOrdered (cmds : List RingCmd) : Bool :=
  ringPhaseOrderedAux 0 cmds

private def uploadPairDisjoint (c1 c2 : RingCmd) : Bool :=
  if !isUploadRingOp c1.op || !isUploadRingOp c2.op then true
  else if c1.dstSlab != c2.dstSlab then true
  else
    let s1 := c1.offset.toNat
    let e1 := s1 + c1.sizeOrX.toNat
    let s2 := c2.offset.toNat
    let e2 := s2 + c2.sizeOrX.toNat
    decide (e1 ≤ s2 || e2 ≤ s1)

/-- Enforces pairwise byte-range disjointness across all VRAM upload commands targeting the same
    `dstSlab` (prevents `uploadBrickHeaders` / `uploadMdtTable` from clobbering certified `FluxV2` bytecode!). -/
def uploadRangesDisjoint : List RingCmd → Bool
  | [] => true
  | c :: rest =>
    rest.all (uploadPairDisjoint c) && uploadRangesDisjoint rest

/-- Enforces strict GPU W^X and cross-pass isolation for uploaded bytecode/brick/MDT slabs:
    1. NO dispatch or present command may write to an uploaded slab (`c.dstSlab != u.dstSlab`).
    2. NO different VM pass (`c.pass != pass`) may execute `pass`'s uploaded bytecode slab (`c.srcSlab != u.dstSlab`).
    3. NO `presentFrame` may read an uploaded bytecode slab (`c.srcSlab != u.dstSlab`). (`0` wildcards!) -/
def uploadedSlabsIsolated (pass : WgslPassTag) (cmds : List RingCmd) : Bool :=
  cmds.all fun u =>
    if !isUploadRingOp u.op then true
    else cmds.all fun c =>
      match c.op with
      | .dispatchPass | .dispatchIndirect =>
        (c.dstSlab != u.dstSlab) && (c.pass == pass || c.srcSlab != u.dstSlab)
      | .presentFrame =>
        (c.dstSlab != u.dstSlab) && (c.srcSlab != u.dstSlab)
      | .copySlabToTex3d | .copySlabToTex2dArray =>
        c.dstSlab != u.dstSlab
      | .uploadFluxV2Tape | .uploadMdtTable | .uploadBrickHeaders => true

/-- Cross-component coherence check binding EVERY GPU ring command to declared WGSL module
    `readSlabs`/`writeSlabs`, declared `maxBufBytes` bounds, strict W^X upload-slab write-protection
    (`mods.all (fun m => !m.desc.writeSlabs.contains cmd.dstSlab.toNat)`), and `.wreel` section
    byte sizes, while allowing coherent multi-pass pipelines (`traceVm → lightingVm → present`; `0` wildcards). -/
def ringCmdCoherent (pass : WgslPassTag) (bundle : WreelV2Bundle)
    (mods : List WgslModuleAst) (cmd : RingCmd) : Bool :=
  match cmd.op with
  | .dispatchPass | .dispatchIndirect =>
    cmd.pass.isVmPass &&
    mods.any fun m =>
      m.desc.pass == cmd.pass &&
      m.desc.readSlabs.contains cmd.srcSlab.toNat &&
      m.desc.writeSlabs.contains cmd.dstSlab.toNat
  | .uploadFluxV2Tape =>
    cmd.pass == pass &&
    cmd.sizeOrX.toNat == bundle.fluxV2Bytes.length &&
    mods.all (fun m => !m.desc.writeSlabs.contains cmd.dstSlab.toNat) &&
    mods.any fun m =>
      m.desc.pass == pass &&
      m.desc.readSlabs.contains cmd.dstSlab.toNat &&
      decide (cmd.offset.toNat + cmd.slabAccessBytes ≤ m.desc.maxBufBytes)
  | .uploadMdtTable =>
    cmd.pass == pass &&
    cmd.sizeOrX.toNat == bundle.mdtBytes.length &&
    mods.all (fun m => !m.desc.writeSlabs.contains cmd.dstSlab.toNat) &&
    mods.any fun m =>
      m.desc.pass == pass &&
      m.desc.readSlabs.contains cmd.dstSlab.toNat &&
      decide (cmd.offset.toNat + cmd.slabAccessBytes ≤ m.desc.maxBufBytes)
  | .uploadBrickHeaders =>
    cmd.pass == pass &&
    cmd.sizeOrX.toNat == bundle.brickHdrBytes.length &&
    mods.all (fun m => !m.desc.writeSlabs.contains cmd.dstSlab.toNat) &&
    mods.any fun m =>
      m.desc.pass == pass &&
      m.desc.readSlabs.contains cmd.dstSlab.toNat &&
      decide (cmd.offset.toNat + cmd.slabAccessBytes ≤ m.desc.maxBufBytes)
  | .copySlabToTex3d | .copySlabToTex2dArray =>
    cmd.pass == pass &&
    mods.any fun m =>
      m.desc.pass == cmd.pass &&
      (m.desc.readSlabs.contains cmd.srcSlab.toNat || m.desc.writeSlabs.contains cmd.srcSlab.toNat) &&
      decide (cmd.offset.toNat + cmd.slabAccessBytes ≤ m.desc.maxBufBytes)
  | .presentFrame =>
    cmd.pass == .present &&
    mods.any fun m =>
      m.desc.pass == .present &&
      m.desc.readSlabs.contains cmd.srcSlab.toNat &&
      m.desc.writeSlabs.contains cmd.dstSlab.toNat

/-- Verifies EVERY dispatch of `inp.pass` receives ALL required uploads (`tape`, `bricks`, `MDT`)
    on its exact `srcSlab` (preventing multi-dispatch slab-split bypasses!). -/
def ringHasWiredUploadAndDispatch (pass : WgslPassTag) (bundle : WreelV2Bundle) (cmds : List RingCmd) : Bool :=
  let dispatchesForPass := cmds.filter fun c =>
    (c.op == .dispatchPass || c.op == .dispatchIndirect) && c.pass == pass
  !dispatchesForPass.isEmpty &&
  dispatchesForPass.all fun d =>
    cmds.any (fun u => u.op == .uploadFluxV2Tape && u.dstSlab == d.srcSlab) &&
    (bundle.brickCount.toNat == 0 || cmds.any (fun u => u.op == .uploadBrickHeaders && u.dstSlab == d.srcSlab)) &&
    (bundle.mdtBytes.isEmpty || cmds.any (fun u => u.op == .uploadMdtTable && u.dstSlab == d.srcSlab))

/-- Complete pre-load & pre-dispatch certification bundle for an Epoch 2 `.wreel` artifact. -/
structure Epoch2CertInput where
  pubKey      : List UInt8
  wreelBytes  : List UInt8
  pass        : WgslPassTag
  rawCert     : RawCert
  maxWcet     : Nat
  fluxRegion  : FluxV2Region
  wgslModules : List WgslModuleAst
  ringCmds    : List RingCmd

/-- Structural pre-dispatch check binding signed `.wreel` bytes to `inp.pass`, non-empty structured
    CFG `fluxRegion`, flat stream safety, per-brick sub-tapes, per-slot Ring 2 MDT + bounds,
    sandboxed AOT WASM (acyclic, conditional loop exits, strict `SIM`-only stores), WGSL pass suite,
    and phase-ordered upload-disjoint slab-wired GPU ring commands. -/
def certifyStructureOnly (inp : Epoch2CertInput) : Bool :=
  match parseWreelV2 inp.wreelBytes with
  | none => false
  | some bundle =>
    let regionWords := flattenFluxV2Region inp.fluxRegion
    inp.pass.isVmPass &&
    !regionWords.isEmpty &&
    (passOfWireCode (BitVec.ofNat 32 (bundle.flags.toNat &&& 0x7)) == some inp.pass) &&
    decide (inp.maxWcet ≤ maxCertWcet) &&
    rawCertMatchesCapMask bundle.capMask inp.rawCert &&
    aotWasmSandboxValid bundle.aotWasmBytes &&
    (bundle.fluxV2Bytes == encodeWordsLE regionWords) &&
    (bundle.dataBytes == encodeFluxV2RegionTag inp.fluxRegion) &&
    validateFluxV2Region inp.pass inp.rawCert inp.maxWcet inp.fluxRegion &&
    validateFluxV2Stream inp.pass inp.rawCert regionWords &&
    validateBrickSubTapes inp.pass inp.rawCert regionWords bundle.brickCount.toNat bundle.brickHdrBytes &&
    validateMdtBytes inp.pass inp.rawCert bundle.mdtBytes &&
    macroMdtSlotsInBounds (bundle.mdtBytes.length / 16) regionWords &&
    passSuiteValid (inp.wgslModules.map fun m => m.desc) &&
    inp.wgslModules.all WgslModuleAst.valid &&
    !inp.ringCmds.isEmpty &&
    ringStreamValid inp.ringCmds &&
    ringPhaseOrdered inp.ringCmds &&
    uploadRangesDisjoint inp.ringCmds &&
    uploadedSlabsIsolated inp.pass inp.ringCmds &&
    ringHasWiredUploadAndDispatch inp.pass bundle inp.ringCmds &&
    inp.ringCmds.all (ringCmdCoherent inp.pass bundle inp.wgslModules)

/-- Full Pure-Kernel certification gate checking cryptographic signature + all structural boundaries. -/
def certifyEpoch2 (crypto : CryptoWreelV2Impl) (inp : Epoch2CertInput) : Bool :=
  match parseWreelV2 inp.wreelBytes with
  | none => false
  | some bundle =>
    verifySignedWreelV2 crypto inp.pubKey bundle &&
    certifyStructureOnly inp

structure CertifierV2Impl where
  crypto        : CryptoWreelV2Impl
  certify       : Epoch2CertInput → Bool
  certifyStruct : Epoch2CertInput → Bool
  observe       : Epoch2CertInput → GenesisObs

/-- Non-tautological Pure-Kernel `VerifiedCertifierV2` contract anchored to `VerifiedCryptoWreelV2`,
    exact `fluxV2Bytes` + CFG `dataBytes` binding, per-brick/per-slot MDT safety, sandboxed AOT WASM
    (`deck.memory`, acyclic calls, conditional loops, strict `SIM`-only stores), phase-ordered
    upload-disjoint slab-wired `ringCmds`, `Genesis.UniformBarrier`, `Genesis.NoVramAlias`, and `GenesisObs`. -/
structure VerifiedCertifierV2 (impl : CertifierV2Impl) : Prop where
  cryptoVerified  : VerifiedCryptoWreelV2 impl.crypto
  certifyMatches  : ∀ inp, impl.certify inp = certifyEpoch2 impl.crypto inp
  structMatches   : ∀ inp, impl.certifyStruct inp = certifyStructureOnly inp
  certImpliesSafe : ∀ inp, impl.certify inp = true →
    ∃ bundle,
      parseWreelV2 inp.wreelBytes = some bundle ∧
      verifySignedWreelV2 impl.crypto inp.pubKey bundle = true ∧
      rawCertMatchesCapMask bundle.capMask inp.rawCert = true ∧
      aotWasmSandboxValid bundle.aotWasmBytes = true ∧
      bundle.fluxV2Bytes = encodeWordsLE (flattenFluxV2Region inp.fluxRegion) ∧
      bundle.dataBytes = encodeFluxV2RegionTag inp.fluxRegion ∧
      regionBarrierUniform false inp.fluxRegion = true ∧
      validateBrickSubTapes inp.pass inp.rawCert (flattenFluxV2Region inp.fluxRegion)
        bundle.brickCount.toNat bundle.brickHdrBytes = true ∧
      validateMdtBytes inp.pass inp.rawCert bundle.mdtBytes = true ∧
      macroMdtSlotsInBounds (bundle.mdtBytes.length / 16) (flattenFluxV2Region inp.fluxRegion) = true ∧
      ringStreamValid inp.ringCmds = true ∧
      ringPhaseOrdered inp.ringCmds = true ∧
      uploadRangesDisjoint inp.ringCmds = true ∧
      uploadedSlabsIsolated inp.pass inp.ringCmds = true ∧
      ringHasWiredUploadAndDispatch inp.pass bundle inp.ringCmds = true ∧
      (∀ m, m ∈ inp.wgslModules → m.hasTierBFpHelper = false ∧ NoVramAlias m.desc.readSlabs m.desc.writeSlabs)
  obsMatches      : ∀ inp, (impl.observe inp).enclosureValid = impl.certify inp

-- ---- Concrete Positive & Negative Witnesses ----

private def okRawCert : RawCert := {
  inputsFinite := true, domainsValid := true, outputsFinite := true, hasDivOp := false,
  divisorInterval := { lo := 1000, hi := 2000, finite := true },
  hasExitNegZeroCan := true
}

private def sampleStoreOutWord : BitVec 32 :=
  encodeFluxV2Word { op := .storeOut, rawBit := false, toAcc := true, dst := 0#3, ra := 0#3, rb := 0#3, bcastB := .xyzw, imm13 := 0#13 }

private def sampleFluxRegion : FluxV2Region := .hyperblock [sampleStoreOutWord]

private def sampleValidBundle : WreelV2Bundle := {
  sampleGoodWreelV2 with
  capMask := 5 -- capBitRawEnabled (1) | capBitDomainsChecked (4)
  flags := 1   -- passWireCode .traceVm == 1
  brickCount := 1
  aotWasmBytes := sampleGoodAotWasmBinary
  fluxV2Bytes := encodeWordsLE [sampleStoreOutWord]
  mdtBytes := []
  brickHdrBytes := encU32LE 0 ++ encU32LE 1
  dataBytes := encodeFluxV2RegionTag sampleFluxRegion
}

private def sampleCertInput : Epoch2CertInput := {
  pubKey := rfc8032Vec1Pub
  wreelBytes := serializeWreelV2 sampleValidBundle
  pass := .traceVm
  rawCert := okRawCert
  maxWcet := 64
  fluxRegion := sampleFluxRegion
  wgslModules := canonicalEpoch2PassSuite.map canonicalWgslAst
  ringCmds := [
    { op := .uploadFluxV2Tape, pass := .traceVm, srcSlab := 9#32, dstSlab := 0#32,
      offset := 0#32, sizeOrX := 4#32, dimY := 0#32, dimZ := 0#32 },
    { op := .uploadBrickHeaders, pass := .traceVm, srcSlab := 9#32, dstSlab := 0#32,
      offset := 64#32, sizeOrX := 8#32, dimY := 0#32, dimZ := 0#32 },
    { op := .dispatchIndirect, pass := .traceVm, srcSlab := 0#32, dstSlab := 2#32,
      offset := 0#32, sizeOrX := 0#32, dimY := 0#32, dimZ := 0#32 },
    { op := .dispatchIndirect, pass := .lightingVm, srcSlab := 2#32, dstSlab := 4#32,
      offset := 16#32, sizeOrX := 0#32, dimY := 0#32, dimZ := 0#32 },
    { op := .presentFrame, pass := .present, srcSlab := 4#32, dstSlab := 5#32,
      offset := 0#32, sizeOrX := 0#32, dimY := 0#32, dimZ := 0#32 }
  ]
}

private def dummyCryptoAccept : CryptoWreelV2Impl := {
  sha256 := fun _ => sampleValidBundle.sha256Digest
  ed25519Verify := fun _ _ _ => true
  serialize := serializeWreelV2
  parse := parseWreelV2
  observe := fun b => {
    memImage := serializeWreelV2 b, outputWords := [], simHash := 0#128, stepsUsed := 0,
    gpuBarrierUniform := true, vramDisjoint := true, enclosureValid := b.wellFormed
  }
}

private def dummyCryptoBadSig : CryptoWreelV2Impl := {
  dummyCryptoAccept with ed25519Verify := fun _ _ _ => false
}

/-- Detached 64-page private local memory WASM shell with 0 functions. -/
private def detachedLocalMemWasm : List UInt8 :=
  [0x00, 0x61, 0x73, 0x6D, 0x01, 0x00, 0x00, 0x00] ++
  [0x05, 0x04, 0x01, 0x01, 0x40, 0x40]

/-- Infinite `(loop (br 0))` AOT WASM binary (must be rejected!). -/
private def infiniteLoopWasm : List UInt8 :=
  [0x00, 0x61, 0x73, 0x6D, 0x01, 0x00, 0x00, 0x00] ++
  [0x01, 0x05, 0x01, 0x60, 0x00, 0x01, 0x7F] ++
  [0x02, 0x11, 0x01, 0x04, 0x64, 0x65, 0x63, 0x6B, 0x06, 0x6D, 0x65, 0x6D, 0x6F, 0x72, 0x79, 0x02, 0x01, 0x40, 0x40] ++
  [0x03, 0x02, 0x01, 0x00] ++
  [0x07, 0x08, 0x01, 0x04, 0x74, 0x69, 0x63, 0x6B, 0x00, 0x00] ++
  [0x0A, 0x0B, 0x01, 0x09, 0x00, 0x03, 0x40, 0x0C, 0x00, 0x0B, 0x41, 0x00, 0x0B]

/-- Self-recursive `(call 0)` AOT WASM binary (must be rejected!). -/
private def selfRecWasm : List UInt8 :=
  [0x00, 0x61, 0x73, 0x6D, 0x01, 0x00, 0x00, 0x00] ++
  [0x01, 0x05, 0x01, 0x60, 0x00, 0x01, 0x7F] ++
  [0x02, 0x11, 0x01, 0x04, 0x64, 0x65, 0x63, 0x6B, 0x06, 0x6D, 0x65, 0x6D, 0x6F, 0x72, 0x79, 0x02, 0x01, 0x40, 0x40] ++
  [0x03, 0x02, 0x01, 0x00] ++
  [0x07, 0x08, 0x01, 0x04, 0x74, 0x69, 0x63, 0x6B, 0x00, 0x00] ++
  [0x0A, 0x06, 0x01, 0x04, 0x00, 0x10, 0x00, 0x0B]

/-- Infinite `(loop (i32.const 1) (br_if 0))` backward-branch hang (must be rejected!). -/
private def infiniteBrIf0LoopWasm : List UInt8 :=
  [0x00, 0x61, 0x73, 0x6D, 0x01, 0x00, 0x00, 0x00] ++
  [0x01, 0x05, 0x01, 0x60, 0x00, 0x01, 0x7F] ++
  [0x02, 0x11, 0x01, 0x04, 0x64, 0x65, 0x63, 0x6B, 0x06, 0x6D, 0x65, 0x6D, 0x6F, 0x72, 0x79, 0x02, 0x01, 0x40, 0x40] ++
  [0x03, 0x02, 0x01, 0x00] ++
  [0x07, 0x08, 0x01, 0x04, 0x74, 0x69, 0x63, 0x6B, 0x00, 0x00] ++
  [0x0A, 0x0D, 0x01, 0x0B, 0x00, 0x03, 0x40, 0x41, 0x01, 0x0D, 0x00, 0x0B, 0x41, 0x00, 0x0B]

/-- Empty-block stack-arity desync attempting to overwrite `undo_ring` (`0x080000`, must be rejected!). -/
private def blockDesyncUndoRingWasm : List UInt8 :=
  [0x00, 0x61, 0x73, 0x6D, 0x01, 0x00, 0x00, 0x00] ++
  [0x01, 0x05, 0x01, 0x60, 0x00, 0x01, 0x7F] ++
  [0x02, 0x11, 0x01, 0x04, 0x64, 0x65, 0x63, 0x6B, 0x06, 0x6D, 0x65, 0x6D, 0x6F, 0x72, 0x79, 0x02, 0x01, 0x40, 0x40] ++
  [0x03, 0x02, 0x01, 0x00] ++
  [0x07, 0x08, 0x01, 0x04, 0x74, 0x69, 0x63, 0x6B, 0x00, 0x00] ++
  [0x0A, 0x14, 0x01, 0x12, 0x00, 0x41, 0x80, 0x80, 0x10, 0x41, 0x01, 0x02, 0x40, 0x0B, 0x36, 0x02, 0x80, 0x80, 0x10, 0x41, 0x00, 0x0B]

/-- Host-corrupting AOT WASM writing directly to `undo_ring` (`0x080000`, `off = 0`; must be rejected!). -/
private def corruptUndoRingWasm : List UInt8 :=
  [0x00, 0x61, 0x73, 0x6D, 0x01, 0x00, 0x00, 0x00] ++
  [0x01, 0x05, 0x01, 0x60, 0x00, 0x01, 0x7F] ++
  [0x02, 0x11, 0x01, 0x04, 0x64, 0x65, 0x63, 0x6B, 0x06, 0x6D, 0x65, 0x6D, 0x6F, 0x72, 0x79, 0x02, 0x01, 0x40, 0x40] ++
  [0x03, 0x02, 0x01, 0x00] ++
  [0x07, 0x08, 0x01, 0x04, 0x74, 0x69, 0x63, 0x6B, 0x00, 0x00] ++
  [0x0A, 0x0F, 0x01, 0x0D, 0x00, 0x41, 0x80, 0x80, 0x20, 0x41, 0x01, 0x36, 0x02, 0x00, 0x41, 0x00, 0x0B]

theorem witness_accept_certifier_v2 :
    certifyStructureOnly sampleCertInput = true ∧
    certifyEpoch2 dummyCryptoAccept sampleCertInput = true := by
  decide

theorem witness_reject_certifier_v2_wasm_sandbox :
    -- Forged Ed25519 signature, stack-desync store escape, active Data section, & detached local mem rejected!
    certifyEpoch2 dummyCryptoBadSig sampleCertInput = false ∧
    certifyStructureOnly { sampleCertInput with
      wreelBytes := serializeWreelV2 { sampleValidBundle with aotWasmBytes := blockDesyncUndoRingWasm } } = false ∧
    certifyStructureOnly { sampleCertInput with
      wreelBytes := serializeWreelV2 { sampleValidBundle with aotWasmBytes := sampleGoodAotWasmBinary ++ [0x0B, 0x01, 0x00] } } = false ∧
    aotWasmSandboxValid (sampleGoodAotWasmBinary ++ [0x0B, 0x01, 0x00]) = false ∧
    aotWasmSandboxValid detachedLocalMemWasm = false :=
  ⟨by decide, by decide, by decide, by decide, by decide⟩

theorem witness_reject_certifier_v2_wasm_loops :
    -- Infinite `(loop (br 0))`, `(loop (i32.const 1) (br_if 0))`, nested non-falling-through loop hang,
    -- & self-recursion `(call 0)` rejected!
    let nestedHangBody : List WasmInst := [
      .loop .empty [.i32Const 1#32, .brIf 1, .br 0],
      .i32Const 1#32, .brIf 1, .br 0
    ]
    aotWasmSandboxValid infiniteLoopWasm = false ∧
    aotWasmSandboxValid infiniteBrIf0LoopWasm = false ∧
    loopHasReachableExit nestedHangBody = false ∧
    aotWasmSandboxValid selfRecWasm = false :=
  ⟨by decide, by decide, by decide, by decide⟩

theorem witness_reject_certifier_v2_wasm_stores :
    -- Stack-desync `block` store escape & direct `undo_ring` store rejected!
    aotWasmSandboxValid blockDesyncUndoRingWasm = false ∧
    aotWasmSandboxValid corruptUndoRingWasm = false :=
  ⟨by decide, by decide⟩

theorem witness_reject_certifier_v2_flux_and_mdt :
    let wNop := encodeFluxV2Word { op := .nop, rawBit := false, toAcc := true, dst := 0#3, ra := 0#3, rb := 0#3, bcastB := .xyzw, imm13 := 0#13 }
    let wHint := encodeFluxV2Word { op := .hintWitness, rawBit := false, toAcc := false, dst := 1#3, ra := 0#3, rb := 0#3, bcastB := .xyzw, imm13 := 0#13 }
    let wCone := encodeFluxV2Word { op := .coneStep4D, rawBit := false, toAcc := true, dst := 0#3, ra := 0#3, rb := 1#3, bcastB := .xyzw, imm13 := 0#13 }
    let wAddRaw1 := encodeFluxV2Word { op := .add4, rawBit := true, toAcc := false, dst := 1#3, ra := 0#3, rb := 0#3, bcastB := .xyzw, imm13 := 0#13 }
    let wOut1 := encodeFluxV2Word { op := .storeOut, rawBit := false, toAcc := true, dst := 0#3, ra := 1#3, rb := 0#3, bcastB := .xyzw, imm13 := 0#13 }
    let wBitPop1 := encodeFluxV2Word { op := .bitShiftPop4, rawBit := false, toAcc := true, dst := 0#3, ra := 1#3, rb := 0#3, bcastB := .xyzw, imm13 := 0#13 }
    let wClean1 := encodeFluxV2Word { op := .i32Add4, rawBit := false, toAcc := false, dst := 1#3, ra := 0#3, rb := 0#3, bcastB := .xyzw, imm13 := 0#13 }
    let wMacro0 := encodeFluxV2Word { op := .macroMdt, rawBit := false, toAcc := true, dst := 0#3, ra := 0#3, rb := 0#3, bcastB := .xyzw, imm13 := 0#13 }
    let wMacro29 := encodeFluxV2Word { op := .macroMdt, rawBit := false, toAcc := true, dst := 0#3, ra := 0#3, rb := 0#3, bcastB := .xyzw, imm13 := 29#13 }
    -- Bait-and-switch `fluxV2Bytes`, CFG forgery, cross-slot `-0.0` MDT, OOB `macroMdt`, `maxWcet`, `capMask`, `flags`, & 0-brick rejected!
    certifyStructureOnly { sampleCertInput with
      wreelBytes := serializeWreelV2 { sampleValidBundle with fluxV2Bytes := encodeWordsLE [wHint] } } = false ∧
    certifyStructureOnly { sampleCertInput with fluxRegion := .theta 10 sampleFluxRegion } = false ∧
    certifyStructureOnly { sampleCertInput with
      wreelBytes := serializeWreelV2 {
        sampleValidBundle with
        fluxV2Bytes := encodeWordsLE [wAddRaw1, wOut1, wBitPop1]
        brickHdrBytes := encU32LE 0 ++ encU32LE 2
        dataBytes := encodeFluxV2RegionTag (.gamma true (.hyperblock [wAddRaw1, wOut1]) (.hyperblock [wBitPop1]))
      }
      fluxRegion := .gamma true (.hyperblock [wAddRaw1, wOut1]) (.hyperblock [wBitPop1]) } = false ∧
    certifyStructureOnly { sampleCertInput with
      wreelBytes := serializeWreelV2 {
        sampleValidBundle with
        mdtBytes := encodeWordsLE [wAddRaw1, wNop, wNop, wNop, wClean1, wNop, wNop, wNop]
        fluxV2Bytes := encodeWordsLE [wMacro0, wBitPop1, sampleStoreOutWord]
        brickHdrBytes := encU32LE 0 ++ encU32LE 3
        dataBytes := encodeFluxV2RegionTag (.hyperblock [wMacro0, wBitPop1, sampleStoreOutWord])
      }
      fluxRegion := .hyperblock [wMacro0, wBitPop1, sampleStoreOutWord] } = false ∧
    certifyStructureOnly { sampleCertInput with
      wreelBytes := serializeWreelV2 {
        sampleValidBundle with
        mdtBytes := []
        fluxV2Bytes := encodeWordsLE [wMacro29, sampleStoreOutWord]
        brickHdrBytes := encU32LE 0 ++ encU32LE 2
        dataBytes := encodeFluxV2RegionTag (.hyperblock [wMacro29, sampleStoreOutWord])
      }
      fluxRegion := .hyperblock [wMacro29, sampleStoreOutWord] } = false ∧
    certifyStructureOnly { sampleCertInput with
      wreelBytes := serializeWreelV2 { sampleValidBundle with mdtBytes := encodeWordsLE [wCone, wNop, wNop, wNop] } } = false ∧
    certifyStructureOnly { sampleCertInput with maxWcet := maxCertWcet + 1 } = false ∧
    certifyStructureOnly { sampleCertInput with
      wreelBytes := serializeWreelV2 { sampleValidBundle with capMask := 1 } } = false ∧
    certifyStructureOnly { sampleCertInput with
      wreelBytes := serializeWreelV2 { sampleValidBundle with flags := 2 } } = false ∧
    certifyStructureOnly { sampleCertInput with
      wreelBytes := serializeWreelV2 { sampleValidBundle with brickCount := 0, brickHdrBytes := [] } } = false :=
  ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩

theorem witness_reject_certifier_v2_ring_and_wgsl :
    -- Missing upload, disconnected upload→dispatch slab, overlapping upload, backwards order, `maxBufBytes`, & Tier B rejected!
    certifyStructureOnly { sampleCertInput with
      ringCmds := [{ op := .dispatchIndirect, pass := .traceVm, srcSlab := 0#32, dstSlab := 2#32,
                     offset := 0#32, sizeOrX := 0#32, dimY := 0#32, dimZ := 0#32 }] } = false ∧
    certifyStructureOnly { sampleCertInput with
      ringCmds := [
        { op := .uploadFluxV2Tape, pass := .traceVm, srcSlab := 9#32, dstSlab := 1#32,
          offset := 0#32, sizeOrX := 4#32, dimY := 0#32, dimZ := 0#32 },
        { op := .uploadBrickHeaders, pass := .traceVm, srcSlab := 9#32, dstSlab := 1#32,
          offset := 64#32, sizeOrX := 8#32, dimY := 0#32, dimZ := 0#32 },
        { op := .dispatchIndirect, pass := .traceVm, srcSlab := 0#32, dstSlab := 2#32,
          offset := 0#32, sizeOrX := 0#32, dimY := 0#32, dimZ := 0#32 }
      ] } = false ∧
    certifyStructureOnly { sampleCertInput with
      ringCmds := [
        { op := .uploadFluxV2Tape, pass := .traceVm, srcSlab := 9#32, dstSlab := 0#32,
          offset := 0#32, sizeOrX := 4#32, dimY := 0#32, dimZ := 0#32 },
        { op := .uploadBrickHeaders, pass := .traceVm, srcSlab := 9#32, dstSlab := 0#32,
          offset := 0#32, sizeOrX := 8#32, dimY := 0#32, dimZ := 0#32 },
        { op := .dispatchIndirect, pass := .traceVm, srcSlab := 0#32, dstSlab := 2#32,
          offset := 0#32, sizeOrX := 0#32, dimY := 0#32, dimZ := 0#32 }
      ] } = false ∧
    certifyStructureOnly { sampleCertInput with
      ringCmds := [
        { op := .dispatchIndirect, pass := .traceVm, srcSlab := 0#32, dstSlab := 2#32,
          offset := 0#32, sizeOrX := 0#32, dimY := 0#32, dimZ := 0#32 },
        { op := .uploadFluxV2Tape, pass := .traceVm, srcSlab := 9#32, dstSlab := 0#32,
          offset := 0#32, sizeOrX := 4#32, dimY := 0#32, dimZ := 0#32 }
      ] } = false ∧
    certifyStructureOnly { sampleCertInput with
      wgslModules := sampleCertInput.wgslModules.map fun m =>
        if m.desc.pass == .traceVm then { m with desc := { m.desc with maxBufBytes := 4 } } else m } = false ∧
    certifyStructureOnly { sampleCertInput with
      wgslModules := sampleCertInput.wgslModules.map fun m => { m with hasTierBFpHelper := true } } = false ∧
    -- GPU W^X violation (dispatch writing to uploaded bytecode slab 0) & cross-pass bytecode type-confusion rejected!
    uploadedSlabsIsolated .traceVm [
      { op := .uploadFluxV2Tape, pass := .traceVm, srcSlab := 9#32, dstSlab := 0#32, offset := 0#32, sizeOrX := 4#32, dimY := 0#32, dimZ := 0#32 },
      { op := .dispatchIndirect, pass := .lightingVm, srcSlab := 3#32, dstSlab := 0#32, offset := 0#32, sizeOrX := 0#32, dimY := 0#32, dimZ := 0#32 },
      { op := .dispatchIndirect, pass := .traceVm, srcSlab := 0#32, dstSlab := 2#32, offset := 16#32, sizeOrX := 0#32, dimY := 0#32, dimZ := 0#32 }
    ] = false ∧
    uploadedSlabsIsolated .traceVm [
      { op := .uploadFluxV2Tape, pass := .traceVm, srcSlab := 9#32, dstSlab := 0#32, offset := 0#32, sizeOrX := 4#32, dimY := 0#32, dimZ := 0#32 },
      { op := .dispatchIndirect, pass := .traceVm, srcSlab := 0#32, dstSlab := 2#32, offset := 0#32, sizeOrX := 0#32, dimY := 0#32, dimZ := 0#32 },
      { op := .dispatchIndirect, pass := .continuumVm, srcSlab := 0#32, dstSlab := 3#32, offset := 16#32, sizeOrX := 0#32, dimY := 0#32, dimZ := 0#32 }
    ] = false :=
  ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩

end Wrela.Spec.Epoch2.Certifier
