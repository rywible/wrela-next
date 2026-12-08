/-
Epoch 2 End-to-End Unified `.wrela` → `.wreel` v2 → V8 AOT WASM & Dawn `FluxV2` Pixel
Refinement Specification (`Wrela.Spec.Epoch2.EndToEnd`).

Pure-Kernel Tier (`Init` / `Std` + `Wrela.Spec.{Genesis, Epoch2.*}` only).
Ties the entire Epoch 2 verified stack cleanly to `Wrela.Spec.Genesis` with complete cross-subsystem wiring:
- `FrontendSema` → `LowerRefinement` → FULL `Certifier.certify` (SHA-256 + strict RFC 8032 Ed25519
  under non-torsion `pubKey` + sandboxed AOT WASM + FluxV2 + MDT + BrickSubTapes + `wgslModules`
  wired to `wgslSem`/`wgslVm` + phase-ordered, upload-disjoint, dataflow-connected multi-pass
  `gpuRing` cmds!) → `DeckWasm` + `SimRollback` (both locked to `canonicalEpoch2Layout`) +
  `CompilerTV` (binding `stack.mdtTable a` in exact dense ascending slot order `0..len-1`
  byte-for-byte to `a.bundle.mdtBytes`!) + `AudioRing` (non-empty validated `sceneAudio` modal frames)
  + live Chromium/Dawn execution (`runScene`).
- Satisfiable & non-vacuous independent parametric live sensitivity laws:
  - `LiveWreelRenderObs.healthy` requires `≥ 4` normalized `[0, microScale]` `frameSamples`!
  - `canaryGeomLive` covers ALL 6 distinct pairs from the 4-scale macroscopic family
    `[0.5f, 1.0f, 2.0f, 3.0f]` across arbitrary `modName` & `t` (Pigeonhole-safe, physically
    satisfiable, and kills 1-pair hardcoded cheats!).
  - `canaryRuleLive` covers all `t1 ≠ t2` across arbitrary `modName` & `g`.
- Full 64-byte cacheline `simLineMix` `SimRollback.foldHash` binding across ALL `evalModuleTickSim`-
  evaluable modules (catching writes to ALL 16 4-byte words `+0..+60` per cache line!).
-/

import Wrela.Spec.Genesis
import Wrela.Spec.Epoch2.ApproxConst
import Wrela.Spec.Epoch2.FluxV2Isa
import Wrela.Spec.Epoch2.CryptoWreel
import Wrela.Spec.Epoch2.SimRollback
import Wrela.Spec.Epoch2.AudioRing
import Wrela.Spec.Epoch2.WasmSemantics
import Wrela.Spec.Epoch2.DeckWasm
import Wrela.Spec.Epoch2.WgslVm
import Wrela.Spec.Epoch2.WgslSemantics
import Wrela.Spec.Epoch2.GpuRing
import Wrela.Spec.Epoch2.Certifier
import Wrela.Spec.Epoch2.CompilerTV
import Wrela.Spec.Epoch2.FrontendSema
import Wrela.Spec.Epoch2.LowerRefinement

namespace Wrela.Spec.Epoch2.EndToEnd

open Wrela.Spec.Genesis
open Wrela.Spec.Epoch2.ApproxConst
open Wrela.Spec.Epoch2.FluxV2Isa
open Wrela.Spec.Epoch2.CryptoWreel
open Wrela.Spec.Epoch2.SimRollback
open Wrela.Spec.Epoch2.AudioRing
open Wrela.Spec.Epoch2.WasmSemantics
open Wrela.Spec.Epoch2.DeckWasm
open Wrela.Spec.Epoch2.WgslVm
open Wrela.Spec.Epoch2.WgslSemantics
open Wrela.Spec.Epoch2.GpuRing
open Wrela.Spec.Epoch2.Certifier
open Wrela.Spec.Epoch2.CompilerTV
open Wrela.Spec.Epoch2.FrontendSema
open Wrela.Spec.Epoch2.LowerRefinement

/-- Minimum live Dawn framebuffer mean absolute error (`0.005` in micro-units = `5000` over `[0, 1_000_000]`)
    required when mutating a real `.wrela` scene (Section 7.2 Mutant #13). -/
def minSceneCanaryMaeMicro : Nat := 5000

/-- Macroscopically separated `f32` geometry scale family (`0.5f`, `1.0f`, `2.0f`, `3.0f`):
    6 distinct pairs, 100% Pigeonhole-safe & physically satisfiable by Dawn WebGPU! -/
def canaryGeomScales : List (BitVec 32) :=
  [0x3F000000#32, 0x3F800000#32, 0x40000000#32, 0x40400000#32]

/-- Deterministic mean luma (in normalized micro-units `[0, 1_000_000]`) from `frameSamples`. -/
def obsMeanLumaMicro (samples : List Nat) : Nat :=
  if samples.isEmpty then 0
  else samples.foldl (· + ·) 0 / samples.length

private def absDiffNat (a b : Nat) : Nat :=
  if a ≥ b then a - b else b - a

private def sumAbsDiffAux : List Nat → List Nat → Nat → Nat
  | [], [], acc => acc
  | a :: as, b :: bs, acc => sumAbsDiffAux as bs (acc + absDiffNat a b)
  | _, _, acc => acc

/-- Deterministic pixel Mean Absolute Error (in normalized micro-units `[0, 1_000_000]`) computed
    directly from two equal-length non-empty `frameSamples` probe vectors. -/
def computeMaeMicro (xs ys : List Nat) : Nat :=
  if xs.isEmpty || xs.length != ys.length then 0
  else sumAbsDiffAux xs ys 0 / xs.length

private def mdtPadNopWord : BitVec 32 :=
  encodeFluxV2Word { op := .nop, rawBit := false, toAcc := true, dst := 0#3, ra := 0#3, rb := 0#3, bcastB := .xyzw, imm13 := 0#13 }

/-- Pads a `1..4`-word Ring 2 MDT macro body to an exact `4`-word (`16 B`) slot with `.nop`. -/
def padMdtSlot4 (ws : List (BitVec 32)) : List (BitVec 32) :=
  let trimmed := ws.take maxMdtWordsPerSlot
  trimmed ++ List.replicate (maxMdtWordsPerSlot - trimmed.length) mdtPadNopWord

/-- Canonical byte serialization of a verified `CompilerTV` Ring 2 MDT table (`16 B` per slot),
    binding `stack.mdtTable a` directly to `a.bundle.mdtBytes`! -/
def encodeMdtTableBytes (tbl : List MdtMacroEntry) : List UInt8 :=
  encodeWordsLE (tbl.flatMap fun e => padMdtSlot4 e.body)

/-- Position-weighted non-cancelling mixer over ALL 16 4-byte words (`+0, +4, ..., +60`) of a
    `64 B` `SIM` cache line: maps all-zero lines to `0#32` (`coldHashZero` exact!), preserves
    single-word-0 writes as `w`, and distinguishes equal-word & swapped-word writes! -/
def simLineMixAux (simMem : Nat → BitVec 32) (base : Nat) : Nat → BitVec 32 → BitVec 32
  | 0, acc => acc
  | k + 1, acc =>
    let w := simMem (base + k * 4)
    let mixed :=
      if w == 0#32 then 0#32
      else if k == 0 then w
      else (w * BitVec.ofNat 32 (2 * k + 1)) ^^^ (w >>> (k % 16))
    simLineMixAux simMem base k (acc ^^^ mixed)

def simLineMix (simMem : Nat → BitVec 32) (lineIdx : Nat) : BitVec 32 :=
  simLineMixAux simMem (lineIdx * epoch2CacheLineBytes) 16 0#32

/-- Forward-ordered causal slab reachability over `cmds`: tracks slabs produced by `targetPass`
    and any downstream VM pass whose `srcSlab` is already live, requiring `presentFrame` to read
    a causally produced slab (kills dead-ended `traceVm` & inverted-order pass chains!). -/
def ringCausalDataflowAux (targetPass : WgslPassTag) (liveSlabs : List Nat) (sawPresent : Bool) :
    List RingCmd → Bool
  | [] => sawPresent
  | c :: rest =>
    match c.op with
    | .dispatchPass | .dispatchIndirect =>
      let live' :=
        if c.pass == targetPass || liveSlabs.contains c.srcSlab.toNat then
          c.dstSlab.toNat :: liveSlabs
        else liveSlabs.filter (fun s => s != c.dstSlab.toNat)
      ringCausalDataflowAux targetPass live' sawPresent rest
    | .presentFrame =>
      if liveSlabs.contains c.srcSlab.toNat then
        ringCausalDataflowAux targetPass liveSlabs true rest
      else false
    | .uploadFluxV2Tape | .uploadMdtTable | .uploadBrickHeaders
    | .copySlabToTex3d | .copySlabToTex2dArray =>
      ringCausalDataflowAux targetPass liveSlabs sawPresent rest

def ringCausalDataflow (targetPass : WgslPassTag) (cmds : List RingCmd) : Bool :=
  ringCausalDataflowAux targetPass [] false cmds

/-- Live browser execution observation for a compiled `.wreel` scene (V8 AOT WASM + Dawn WebGPU). -/
structure LiveWreelRenderObs where
  wreelBytes      : List UInt8
  simHash         : BitVec 128
  frameSamples    : List Nat
  webgpuErrorCnt  : Nat
  perSceneWgslCnt : Nat
  deriving DecidableEq, BEq

/-- Verifies a single live `.wreel` browser execution has a parseable `WreelV2Bundle` with sandboxed
    AOT WASM 2.0 + SIMD128, `≥ 4` normalized `[0, microScale]` non-black spatially non-flat pixel
    probe samples (killing solid-color `[L, L, L, L]` stubs!), `0` WebGPU errors, and `0` per-scene WGSL compiles. -/
def LiveWreelRenderObs.healthy (o : LiveWreelRenderObs) : Bool :=
  match parseWreelV2 o.wreelBytes with
  | none => false
  | some b =>
    aotWasmSandboxValid b.aotWasmBytes &&
    decide (4 ≤ o.frameSamples.length) &&
    o.frameSamples.all (fun s => decide (s ≤ microScale)) &&
    decide (0 < obsMeanLumaMicro o.frameSamples) &&
    o.frameSamples.any (fun s => s != o.frameSamples.headD 0) &&
    o.webgpuErrorCnt == 0 &&
    o.perSceneWgslCnt == 0

/-- Independent live geometry-to-pixel sensitivity gate (`g1 ≠ g2`, same `t`):
    kills any `runScene` ignoring `fluxV2Bytes` / Dawn pixels! -/
def geomMutationObserved (o1 o2 : LiveWreelRenderObs) : Bool :=
  match parseWreelV2 o1.wreelBytes, parseWreelV2 o2.wreelBytes with
  | some b1, some b2 =>
    o1.healthy && o2.healthy &&
    (o1.wreelBytes != o2.wreelBytes) &&
    (b1.fluxV2Bytes != b2.fluxV2Bytes) &&
    (o1.frameSamples.length == o2.frameSamples.length) &&
    (obsMeanLumaMicro o1.frameSamples != obsMeanLumaMicro o2.frameSamples) &&
    decide (computeMaeMicro o1.frameSamples o2.frameSamples > minSceneCanaryMaeMicro)
  | _, _ => false

/-- Independent live rule-to-`simHash` sensitivity gate (`t1 ≠ t2`, same `g`):
    kills any `runScene` ignoring `aotWasmBytes` / V8 `SIM` execution! -/
def ruleMutationObserved (o1 o2 : LiveWreelRenderObs) : Bool :=
  match parseWreelV2 o1.wreelBytes, parseWreelV2 o2.wreelBytes with
  | some b1, some b2 =>
    o1.healthy && o2.healthy &&
    (o1.wreelBytes != o2.wreelBytes) &&
    (b1.aotWasmBytes != b2.aotWasmBytes) &&
    (o1.simHash != o2.simHash)
  | _, _ => false

/-- Combined live `.wrela`-to-pixel & simulation sensitivity gate (Section 7.2 Mutant #13). -/
def sceneMutationObserved (o1 o2 : LiveWreelRenderObs) : Bool :=
  geomMutationObserved o1 o2 && ruleMutationObserved o1 o2

/-- Complete Epoch 2 stack implementation bundle aggregating every verified subsystem and live hook. -/
structure Epoch2StackImpl where
  approx      : ApproxConstImpl
  fluxIsa     : FluxV2IsaImpl
  crypto      : CryptoWreelV2Impl
  sim         : SimRollbackV2Impl (BitVec 32)
  audio       : AudioRingV2Impl
  wasmSem     : WasmSemanticsV2Impl
  deckWasm    : DeckWasmV2Impl
  wgslVm      : WgslVmV2Impl
  wgslSem     : WgslSemanticsV2Impl
  gpuRing     : GpuRingV2Impl
  certifier   : CertifierV2Impl
  compilerTv  : CompilerTvV2Impl
  frontend    : FrontendSemaV2Impl
  lower       : LowerRefinementV2Impl
  pubKey      : List UInt8
  wgslModules : List WgslModuleAst
  mkRingCmds  : LoweredArtifactV2 → List RingCmd
  mdtTable    : LoweredArtifactV2 → List MdtMacroEntry
  sceneAudio  : LoweredArtifactV2 → List Modal16Tuple
  runScene    : LoweredArtifactV2 → LiveWreelRenderObs
  observe     : WrelaModuleAst → GenesisObs

/-- Top-level Epoch 2 `VerifiedEpoch2EndToEnd` contract requiring ALL `14` subsystem contracts,
    full cryptographic `certifier.certify`, canonical `SimRollback` memory layout alignment,
    dense-ascending byte-exact `CompilerTV` MDT wiring (`slot == 0..len-1`), non-empty validated
    `AudioRing` modal frames, phase-ordered upload-disjoint dataflow-connected ring commands
    (with `presentFrame` reading a slab written by a dispatched pass!), full 64-byte cacheline
    `SimRollback.foldHash` `simHash` binding, and satisfiable independent live geometry (`4`-scale
    macroscopic family) + rule sensitivity. -/
structure VerifiedEpoch2EndToEnd (stack : Epoch2StackImpl) : Prop where
  vApprox              : VerifiedApproxConst stack.approx
  vFluxIsa             : VerifiedFluxV2Isa stack.fluxIsa
  vCrypto              : VerifiedCryptoWreelV2 stack.crypto
  vSim                 : VerifiedSimRollbackV2 stack.sim
  vAudio               : VerifiedAudioRingV2 stack.audio
  vWasmSem             : VerifiedWasmSemanticsV2 stack.wasmSem
  vDeckWasm            : VerifiedDeckWasmV2 stack.deckWasm
  vWgslVm              : VerifiedWgslVmV2 stack.wgslVm
  vWgslSem             : VerifiedWgslSemanticsV2 stack.wgslSem
  vGpuRing             : VerifiedGpuRingV2 stack.gpuRing
  vCertifier           : VerifiedCertifierV2 stack.certifier
  vCompilerTv          : VerifiedCompilerTvV2 stack.compilerTv
  vFrontend            : VerifiedFrontendSemaV2 stack.frontend
  vLower               : VerifiedLowerRefinementV2 stack.lower
  pubKeyValid          : stack.pubKey.length = 32 ∧ stack.pubKey ≠ zero32 ∧ stack.pubKey ≠ edIdentityPub
  simZeroValZero       : stack.sim.zeroVal = 0#32
  simLayoutCanonical   : stack.sim.layout = canonicalEpoch2Layout
  cryptoWired          : stack.certifier.crypto = stack.crypto
  simLayoutWired       : stack.deckWasm.simLayout = stack.sim.layout
  wgslSemWired         : stack.wgslModules = stack.wgslSem.modules
  wgslVmWired          : stack.wgslModules.map (fun m => m.desc) = stack.wgslVm.passes
  lowerCertifiesFull   : ∀ m a, stack.lower.lower m = some a →
    stack.certifier.certify {
      pubKey := stack.pubKey
      wreelBytes := serializeWreelV2 a.bundle
      pass := a.pass
      rawCert := a.rawCert
      maxWcet := a.maxWcet
      fluxRegion := a.fluxRegion
      wgslModules := stack.wgslModules
      ringCmds := stack.mkRingCmds a
    } = true
  mdtAndAudioWired     : ∀ m a, stack.lower.lower m = some a →
    stack.compilerTv.checkMdt (stack.mdtTable a) = true ∧
    (stack.mdtTable a).map (fun e => e.slot) = List.range (stack.mdtTable a).length ∧
    a.bundle.mdtBytes = encodeMdtTableBytes (stack.mdtTable a) ∧
    (∀ e, e ∈ stack.mdtTable a → e.pass = a.pass ∧ e.rawCert = a.rawCert) ∧
    !(stack.sceneAudio a).isEmpty ∧
    stack.audio.validateModal (stack.sceneAudio a) = true
  ringCompleteOrdered  : ∀ m a, stack.lower.lower m = some a →
    let cmds := stack.mkRingCmds a
    cmds.all stack.gpuRing.validateCmd = true ∧
    ringPhaseOrdered cmds = true ∧
    uploadRangesDisjoint cmds = true ∧
    uploadedSlabsIsolated a.pass cmds = true ∧
    ringHasWiredUploadAndDispatch a.pass a.bundle cmds = true ∧
    ringCausalDataflow a.pass cmds = true
  allScenesHealthy     : ∀ m a, stack.lower.lower m = some a →
    (stack.runScene a).healthy = true ∧
    (stack.runScene a).wreelBytes = serializeWreelV2 a.bundle
  runSceneSimHashGeneral : ∀ m a retVal simMem,
    checkModuleV2 m = true →
    evalModuleTickSim m = some (retVal, simMem) →
    stack.lower.lower m = some a →
    (stack.runScene a).simHash =
      foldHash (phiNorm stack.sim.phi stack.sim.zeroVal)
        (simLineMix simMem)
        stack.sim.layout.simTotalLines
  canaryGeomLive       : ∀ modName g1 g2 t a b,
    targetModLayer modName = some .gameWorld →
    g1 ∈ canaryGeomScales → g2 ∈ canaryGeomScales → g1 ≠ g2 →
    stack.lower.lower (anyWorldScene modName g1 t) = some a →
    stack.lower.lower (anyWorldScene modName g2 t) = some b →
    geomMutationObserved (stack.runScene a) (stack.runScene b) = true
  canaryRuleLive       : ∀ modName g t1 t2 a b,
    targetModLayer modName = some .gameWorld →
    isFiniteF32Bits g = true →
    t1 ≠ t2 →
    stack.lower.lower (anyWorldScene modName g t1) = some a →
    stack.lower.lower (anyWorldScene modName g t2) = some b →
    ruleMutationObserved (stack.runScene a) (stack.runScene b) = true
  obsEnclosureAll      : ∀ m, (stack.observe m).enclosureValid = checkModuleV2 m
  obsMatchesValid      : ∀ m a, stack.lower.lower m = some a →
    (stack.observe m).memImage = serializeWreelV2 a.bundle ∧
    (stack.observe m).simHash = (stack.runScene a).simHash ∧
    (stack.observe m).gpuBarrierUniform = true ∧
    (stack.observe m).vramDisjoint = true

-- ---- Concrete Positive & Section 7.2 Mandatory Negative Witness #13 ----

private def sampleObsA : LiveWreelRenderObs := {
  wreelBytes := serializeWreelV2 sampleArtA.bundle
  simHash := 0x11112222333344445555666677778888#128
  frameSamples := [300000, 320000, 340000, 320000]
  webgpuErrorCnt := 0
  perSceneWgslCnt := 0
}

private def sampleObsB : LiveWreelRenderObs := {
  wreelBytes := serializeWreelV2 sampleArtB.bundle
  simHash := 0x9999AAAABBBBCCCCDDDDEEEEFFFF0000#128
  frameSamples := [460000, 480000, 500000, 480000]
  webgpuErrorCnt := 0
  perSceneWgslCnt := 0
}

theorem witness_accept_epoch2_end_to_end :
    sceneMutationObserved sampleObsA sampleObsB = true ∧
    -- Verify position-weighted `simLineMix` catches symmetric writes (`SIM[0]=100, SIM[4]=100 ≠ 0`) & swaps!
    simLineMix (fun off => if off == 0 || off == 4 then 100#32 else 0#32) 0 ≠ 0#32 ∧
    simLineMix (fun off => if off == 0 then 10#32 else if off == 4 then 20#32 else 0#32) 0 ≠
      simLineMix (fun off => if off == 0 then 20#32 else if off == 4 then 10#32 else 0#32) 0 ∧
    simLineMix (fun off => if off == 64 then 101#32 else 0#32) 1 = 101#32 ∧
    -- Verify `ringCausalDataflow` accepts causal chain and rejects inverted/dead-ended chains!
    ringCausalDataflow .traceVm [
      { op := .dispatchIndirect, pass := .traceVm, srcSlab := 0#32, dstSlab := 2#32, offset := 0#32, sizeOrX := 0#32, dimY := 0#32, dimZ := 0#32 },
      { op := .dispatchIndirect, pass := .lightingVm, srcSlab := 2#32, dstSlab := 4#32, offset := 16#32, sizeOrX := 0#32, dimY := 0#32, dimZ := 0#32 },
      { op := .presentFrame, pass := .present, srcSlab := 4#32, dstSlab := 5#32, offset := 0#32, sizeOrX := 0#32, dimY := 0#32, dimZ := 0#32 }
    ] = true := by
  decide

/-- Section 7.2 Mutant #13: mutating a `.wrela` scene file's geometry/material/rule MUST change
    BOTH `fluxV2Bytes` AND `aotWasmBytes` inside parseable `.wreel` v2 bundles with sandboxed AOT WASM,
    MUST produce `≥ 4` normalized `[0, microScale]` non-black changed Dawn framebuffer `frameSamples`
    (`computeMaeMicro > 5000` ⇔ `MAE > 0.005`), MUST change V8 `simHash`, and MUST run with `0`
    WebGPU errors & `0` per-scene WGSL compiles! -/
theorem witness_reject_wreel_scene_bypass :
    -- (a) Unparseable / corrupted `.wreel` bytes or invalid AOT WASM rejected
    sceneMutationObserved { sampleObsA with wreelBytes := [0x57, 0x52, 0x32, 0x4C, 0x01] } sampleObsB = false ∧
    sceneMutationObserved { sampleObsA with
      wreelBytes := serializeWreelV2 {
        sampleArtA.bundle with aotWasmBytes := sampleAotWasmRet101 ++ [0x0B, 0x01, 0x00]
      } } sampleObsB = false ∧
    -- (b) Identical `.wreel` bytes OR header-only mutation (identical `fluxV2Bytes` or `aotWasmBytes`) rejected
    sceneMutationObserved sampleObsA { sampleObsB with wreelBytes := sampleObsA.wreelBytes } = false ∧
    sceneMutationObserved sampleObsA { sampleObsB with
      wreelBytes := serializeWreelV2 { sampleArtA.bundle with sceneId := 99 } } = false ∧
    sceneMutationObserved sampleObsA { sampleObsB with
      wreelBytes := serializeWreelV2 {
        sampleArtB.bundle with
        fluxV2Bytes := sampleArtA.bundle.fluxV2Bytes
        brickHdrBytes := sampleArtA.bundle.brickHdrBytes
      } } = false ∧
    sceneMutationObserved sampleObsA { sampleObsB with
      wreelBytes := serializeWreelV2 { sampleArtB.bundle with aotWasmBytes := sampleArtA.bundle.aotWasmBytes } } = false ∧
    -- (c) Black frame, <4 samples, flat solid-color `[L,L,L,L]`, out-of-range `> microScale`, unchanged luma, or `MAE <= 5000` rejected!
    sceneMutationObserved { sampleObsA with frameSamples := [0, 0, 0, 0] } sampleObsB = false ∧
    sceneMutationObserved { sampleObsA with frameSamples := [300000] } { sampleObsB with frameSamples := [600000] } = false ∧
    sceneMutationObserved { sampleObsA with frameSamples := [300000, 300000, 300000, 300000] } sampleObsB = false ∧
    sceneMutationObserved { sampleObsA with frameSamples := [1000001, 1000002, 1000001, 1000002] }
      { sampleObsB with frameSamples := [1007001, 1007002, 1007001, 1007002] } = false ∧
    sceneMutationObserved sampleObsA { sampleObsB with frameSamples := [305000, 325000, 345000, 325000] } = false ∧
    sceneMutationObserved sampleObsA { sampleObsB with frameSamples := sampleObsA.frameSamples } = false ∧
    -- (d) Unchanged V8 `simHash` (hardcoded simulation bypass) rejected
    sceneMutationObserved sampleObsA { sampleObsB with simHash := sampleObsA.simHash } = false ∧
    -- (e) Any per-scene WGSL compile, WebGPU error, or inverted/dead-ended causal ring rejected!
    sceneMutationObserved sampleObsA { sampleObsB with perSceneWgslCnt := 1 } = false ∧
    sceneMutationObserved sampleObsA { sampleObsB with webgpuErrorCnt := 1 } = false ∧
    ringCausalDataflow .traceVm [
      { op := .dispatchIndirect, pass := .lightingVm, srcSlab := 2#32, dstSlab := 4#32, offset := 16#32, sizeOrX := 0#32, dimY := 0#32, dimZ := 0#32 },
      { op := .dispatchIndirect, pass := .traceVm, srcSlab := 0#32, dstSlab := 2#32, offset := 0#32, sizeOrX := 0#32, dimY := 0#32, dimZ := 0#32 },
      { op := .presentFrame, pass := .present, srcSlab := 4#32, dstSlab := 5#32, offset := 0#32, sizeOrX := 0#32, dimY := 0#32, dimZ := 0#32 }
    ] = false ∧
    -- Kill-on-overwrite, GPU W^X bytecode clobbering, & cross-pass bytecode type-confusion rejected!
    ringCausalDataflow .traceVm [
      { op := .dispatchIndirect, pass := .traceVm, srcSlab := 0#32, dstSlab := 2#32, offset := 0#32, sizeOrX := 0#32, dimY := 0#32, dimZ := 0#32 },
      { op := .dispatchIndirect, pass := .lightingVm, srcSlab := 2#32, dstSlab := 4#32, offset := 16#32, sizeOrX := 0#32, dimY := 0#32, dimZ := 0#32 },
      { op := .dispatchIndirect, pass := .lightingVm, srcSlab := 3#32, dstSlab := 4#32, offset := 32#32, sizeOrX := 0#32, dimY := 0#32, dimZ := 0#32 },
      { op := .presentFrame, pass := .present, srcSlab := 4#32, dstSlab := 5#32, offset := 0#32, sizeOrX := 0#32, dimY := 0#32, dimZ := 0#32 }
    ] = false ∧
    uploadedSlabsIsolated .lightingVm [
      { op := .uploadFluxV2Tape, pass := .lightingVm, srcSlab := 9#32, dstSlab := 2#32, offset := 0#32, sizeOrX := 4#32, dimY := 0#32, dimZ := 0#32 },
      { op := .dispatchIndirect, pass := .traceVm, srcSlab := 0#32, dstSlab := 2#32, offset := 0#32, sizeOrX := 0#32, dimY := 0#32, dimZ := 0#32 },
      { op := .dispatchIndirect, pass := .lightingVm, srcSlab := 2#32, dstSlab := 4#32, offset := 16#32, sizeOrX := 0#32, dimY := 0#32, dimZ := 0#32 }
    ] = false ∧
    uploadedSlabsIsolated .traceVm [
      { op := .uploadFluxV2Tape, pass := .traceVm, srcSlab := 9#32, dstSlab := 0#32, offset := 0#32, sizeOrX := 4#32, dimY := 0#32, dimZ := 0#32 },
      { op := .dispatchIndirect, pass := .continuumVm, srcSlab := 0#32, dstSlab := 3#32, offset := 0#32, sizeOrX := 0#32, dimY := 0#32, dimZ := 0#32 }
    ] = false :=
  ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
   by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
   by decide, by decide, by decide⟩

end Wrela.Spec.Epoch2.EndToEnd
