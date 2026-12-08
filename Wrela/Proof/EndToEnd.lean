/-
Stage E Pure-Kernel End-to-End Char-to-Bytes Refinement Proof
(`Wrela.Proof.EndToEnd`).

Pure-Kernel Tier (zero `bv_decide`, zero `sorry`, zero custom axioms, checked by
BOTH `leanchecker-paranoid` AND independent `nanoda_bin`).

Directly imports the production pipeline `Wrela.Impl.Frontend.EndToEnd.runtimeEndToEndPipeline`
and instantiates `VerifiedEndToEnd runtimeEndToEndPipeline` from the verified proofs of
Stages A, B, 3, C, and D (WASM + WGSL), deriving the production top-level theorems:
1. `verifiedEndToEndWitness : VerifiedEndToEnd runtimeEndToEndPipeline`
2. `wrela_production_char_to_bytes_refinement`
3. `wrela_production_phase_expr_refinement`
4. `wrela_production_flux_expr_refinement`
5. `wrela_production_nonvacuous_summary`
6. `wrela_production_runtime_safety_summary`
-/

import Wrela.Spec.EndToEnd
import Wrela.Impl.Frontend.EndToEnd
import Wrela.Proof.Grammar
import Wrela.Proof.CoreSemantics
import Wrela.Proof.CompilerTV
import Wrela.Proof.LowerRefinement
import Wrela.Proof.WasmSemantics
import Wrela.Proof.WgslSemantics

namespace Wrela.Proof.EndToEnd

open Wrela.Spec.Genesis
open Wrela.Spec.Grammar
open Wrela.Spec.CoreSemantics
open Wrela.Spec.CompilerTV
open Wrela.Spec.LowerRefinement
open Wrela.Spec.WasmSemantics
open Wrela.Spec.WgslSemantics
open Wrela.Spec.FluxIsa
open Wrela.Spec.WgslVm
open Wrela.Spec.DeckWasm
open Wrela.Spec.EndToEnd
open Wrela.Impl.Frontend.EndToEnd
open Wrela.Proof.Grammar
open Wrela.Proof.CoreSemantics
open Wrela.Proof.CompilerTV
open Wrela.Proof.LowerRefinement
open Wrela.Proof.WasmSemantics
open Wrela.Proof.WgslSemantics

/-- Master Stage E Pure-Kernel Witness: the actual production pipeline
    `Wrela.Impl.Frontend.EndToEnd.runtimeEndToEndPipeline` satisfies the locked
    `VerifiedEndToEnd` specification across ALL stages (A → B → 3 → C → D WASM + WGSL). -/
theorem verifiedEndToEndWitness : VerifiedEndToEnd runtimeEndToEndPipeline := {
  grammarOk           := verifiedGrammarWitness
  coreOk              := verifiedCoreSemanticsWitness
  tvOk                := verifiedCompilerTvWitness
  lowerOk             := verifiedLowerRefinementWitness
  wasmOk              := verifiedWasmSemanticsWitness
  wgslOk              := verifiedWgslSemanticsWitness
  compileCoreSourceEq := fun _ _ => rfl
}

/-- Direct top-level production specialization of the single Char-to-Bytes refinement theorem:
    ANY `.wrela` source string `src` compiled by `runtimeEndToEndPipeline.compileCoreSource`
    into `PhaseIsa` words executes on the actual emitted `web/deck.wasm` bytes (`deck_phase_run`)
    to the exact bit-level value of Stage B `.wrela` semantics, satisfying `ensures` and
    preserving all out-of-`SCRATCH` WASM linear memory bytes! -/
theorem wrela_production_char_to_bytes_refinement
    (src fnName : String) (words : List (BitVec 32))
    (hCompile : runtimeEndToEndPipeline.compileCoreSource src fnName = some words) :
    ∃ (toks : List CoreTok) (prog : WrelaCore) (fn : CoreFnDecl),
      LexRel src.toList toks ∧
      ParseRel toks prog ∧
      prog.fns.find? (fun f => f.name == fnName) = some fn ∧
      fn.name = fnName ∧
      fn ∈ prog.fns ∧
      ProgContractsSound prog ∧
      phaseWordsValid words = true ∧
      words.length ≤ 4096 ∧
      (∀ (args : List CoreVal) (paramEnv : CoreEnv)
         (baseMem : WasmMem) (junk32 : List (BitVec 32)) (junk64 : List (BitVec 64)),
         bindCoreParams fn.params args = some paramEnv →
         ContractHolds prog paramEnv fn.requiresClause →
         baseMem.pages = 16 →
         junk32.length = 64 →
         junk64.length = 64 →
         ∃ (coreFuel : Nat) (v : CoreVal) (steps : Nat) (mem' : WasmMem),
           evalCoreFn prog coreFuel fn.name args = .ok v ∧
           typeOfVal v = fn.retTy ∧
           valWellFormed v ∧
           ContractHolds prog (envBind paramEnv "result" v) fn.ensuresClause ∧
           WasmPhaseRunRel runtimeEndToEndPipeline.wasm.deckWasmBytes (BitVec.ofNat 32 words.length) steps
             (loadPhaseStateMem words (initCorePhaseStateWith junk32 junk64 args) baseMem)
             1#32 mem' ∧
           mem'.pages = 16 ∧
           wasmMemMatchesCoreVal mem' v ∧
           (∀ addr, addr < wasmMemPhaseReg32Base ∨ addr ≥ wasmMemPhaseStateBase + 12 →
             mem'.bytes addr =
               (loadPhaseStateMem words (initCorePhaseStateWith junk32 junk64 args) baseMem).bytes addr) ∧
           (∀ addr, addr < wasmMemPhaseProgBase ∨ addr ≥ wasmMemPhaseStateBase + 12 →
             mem'.bytes addr = baseMem.bytes addr)) :=
  wrela_char_to_bytes_refinement verifiedEndToEndWitness src fnName words hCompile

/-- Direct top-level production specialization of Stage 3 `CompilerTV` + Stage C `optLowerPhase`
    + Stage D `web/deck.wasm` `deck_phase_run` refinement. -/
theorem wrela_production_phase_expr_refinement
    (pe : PhaseExpr) (env : List (BitVec 32)) (words : List (BitVec 32))
    (baseMem : WasmMem) (junk32 : List (BitVec 32)) (junk64 : List (BitVec 64))
    (hOptLow : runtimeEndToEndPipeline.lower.optLowerPhase runtimeEndToEndPipeline.compilerTv pe = some words)
    (hVars : phaseExprVarsIn 16 (runtimeEndToEndPipeline.compilerTv.optimizePhase pe) = true)
    (hPages : baseMem.pages = 16)
    (h32 : junk32.length = 64)
    (h64 : junk64.length = 64) :
    phaseWordsValid words = true ∧
    ∃ steps mem',
      WasmPhaseRunRel runtimeEndToEndPipeline.wasm.deckWasmBytes (BitVec.ofNat 32 words.length) steps
        (loadPhaseStateMem words (initPhaseExprStateWith junk32 junk64 env) baseMem)
        1#32 mem' ∧
      mem'.pages = 16 ∧
      wasmReadU32LE mem' wasmMemPhaseReg32Base = some (evalPhase env pe) ∧
      wasmReadU32LE mem' (wasmMemPhaseStateBase + 4) = some 1#32 ∧
      wasmReadU32LE mem' (wasmMemPhaseStateBase + 8) = some 0#32 ∧
      (∀ addr, addr < wasmMemPhaseReg32Base ∨ addr ≥ wasmMemPhaseStateBase + 12 →
        mem'.bytes addr =
          (loadPhaseStateMem words (initPhaseExprStateWith junk32 junk64 env) baseMem).bytes addr) ∧
      (∀ addr, addr < wasmMemPhaseProgBase ∨ addr ≥ wasmMemPhaseStateBase + 12 →
        mem'.bytes addr = baseMem.bytes addr) :=
  wrela_phase_expr_to_wasm_bytes_refinement verifiedEndToEndWitness
    pe env words baseMem junk32 junk64 hOptLow hVars hPages h32 h64

/-- Direct top-level production specialization of Stage 3 `CompilerTV` + Stage C `optLowerFlux`
    + `FtzRel` + Stage D `WgslSemantics` (`evalWgslFluxStream`, `words.length ≤ 256`,
    `pool.length ≤ 4096`, `wgslSafeF32Bits_sound`, `.deckTile`/`.deckWide` + `8/8` WGSL safety). -/
theorem wrela_production_flux_expr_refinement
    (budget : PgoBudget) (ctx : TvContext) (fe : FluxExpr)
    (env : List Int) (words : List (BitVec 32)) (pool : List Int)
    (junkRegs junkOuts : List Int)
    (hFacts : envSatisfiesFacts ctx.valueFacts env)
    (hOptLow : runtimeEndToEndPipeline.lower.optLowerFlux runtimeEndToEndPipeline.compilerTv budget ctx fe = some (words, pool))
    (hVars : fluxExprVarsIn 8 (runtimeEndToEndPipeline.compilerTv.optimizeFlux budget ctx fe).1 = true)
    (hJr : junkRegs.length = 32)
    (hJo : junkOuts.length = 16) :
    (fluxWordsValid ctx.accuracy words pool = true ∧
      words.length ≤ 256 ∧
      pool.length ≤ 4096) ∧
    (∃ steps,
      let vmF := evalWgslFluxStream ctx.accuracy pool words steps (initWgslFluxStateWith junkRegs junkOuts env)
      vmF.halted = true ∧ vmF.trapped = false ∧ intListGet vmF.outs 0 = evalFlux ctx.accuracy env fe) ∧
    (∀ bits : BitVec 32,
      (isF32Finite bits = true →
        FtzRel bits (runtimeEndToEndPipeline.lower.sanitizeF32 bits) ∧
        (isF32SubnormalOrZero bits = true → runtimeEndToEndPipeline.lower.sanitizeF32 bits = 0#32)) ∧
      (isF32Finite bits = false → runtimeEndToEndPipeline.lower.sanitizeF32 bits = 0#32) ∧
      isF32Finite (wgslSafeF32Bits bits) = true ∧
      wgslSafeF32Bits bits ≠ 0x80000000#32 ∧
      (isF32Finite bits = true → FtzRel (wgslSafeF32Bits bits) bits)) ∧
    (∃ mTile ∈ runtimeEndToEndPipeline.wgsl.modules,
      mTile.id = .deckTile ∧ checkEmittedWgslSource mTile (runtimeEndToEndPipeline.wgsl.emitSource mTile) = true) ∧
    (∃ mWide ∈ runtimeEndToEndPipeline.wgsl.modules,
      mWide.id = .deckWide ∧ checkEmittedWgslSource mWide (runtimeEndToEndPipeline.wgsl.emitSource mWide) = true) ∧
    runtimeEndToEndPipeline.wgsl.modules.map WgslModuleSpec.id = allWgslModules ∧
    (∀ m ∈ runtimeEndToEndPipeline.wgsl.modules,
      m.valid = true ∧
      checkEmittedWgslSource m (runtimeEndToEndPipeline.wgsl.emitSource m) = true ∧
      ∀ (nLanes : Nat) (oracle : WgslBranchOracle), 0 < nLanes →
        ∃ activeAfter trace nextStep,
          evalWgslWorkgroup m nLanes oracle = .ok activeAfter trace nextStep ∧
          (∀ mask, mask ∈ trace.barrierMasks → UniformBarrier mask) ∧
          (∀ slab, slab ∈ trace.writtenSlabs → slab ∈ m.writeSlabs ∧ slab ∉ m.readSlabs)) :=
  wrela_flux_expr_to_wgsl_refinement verifiedEndToEndWitness
    budget ctx fe env words pool junkRegs junkOuts hFacts hOptLow hVars hJr hJo

/-- Unconditional production non-vacuity summary: `runtimeEndToEndPipeline` compiles
    `canonicalCoreSource`, all `1,000,001` `mkAddConstSource k` (`0 ≤ k ≤ 1000000`),
    `optLowerPhase`, and both `@exact` and `@fast` `optLowerFlux` into certified bytecode! -/
theorem wrela_production_nonvacuous_summary :
    (∃ words, runtimeEndToEndPipeline.compileCoreSource canonicalCoreSource "clamp_nonneg" = some words ∧
      phaseWordsValid words = true) ∧
    (∀ k ≤ 1000000, ∃ words,
      runtimeEndToEndPipeline.compileCoreSource (mkAddConstSource k) "add_k" = some words ∧
      phaseWordsValid words = true) ∧
    (∃ words,
      runtimeEndToEndPipeline.lower.optLowerPhase runtimeEndToEndPipeline.compilerTv
        (.xor32 (.var32 0) (.var32 0)) = some words ∧
      phaseWordsValid words = true) ∧
    (let budget : PgoBudget := { maxSteps := 1, maxConflicts := 1 }
     let fe : FluxExpr := .add (.var 0) (.const 0)
     (∃ words pool,
       runtimeEndToEndPipeline.lower.optLowerFlux runtimeEndToEndPipeline.compilerTv
         budget { accuracy := .exact, valueFacts := [], mdtHash := 0, regionMasks := 0 } fe = some (words, pool) ∧
       fluxWordsValid .exact words pool = true ∧ words.length ≤ 256 ∧ pool.length ≤ 4096) ∧
     (∃ words pool,
       runtimeEndToEndPipeline.lower.optLowerFlux runtimeEndToEndPipeline.compilerTv
         budget { accuracy := .fast, valueFacts := [], mdtHash := 0, regionMasks := 0 } fe = some (words, pool) ∧
       fluxWordsValid .fast words pool = true ∧ words.length ≤ 256 ∧ pool.length ≤ 4096)) :=
  ⟨wrela_char_to_bytes_canonical_nonvacuous verifiedEndToEndWitness,
   fun k hk => wrela_char_to_bytes_add_family_nonvacuous verifiedEndToEndWitness k hk,
   wrela_phase_expr_optLower_nonvacuous verifiedEndToEndWitness,
   wrela_flux_expr_optLower_nonvacuous verifiedEndToEndWitness⟩

/-- Direct top-level production runtime artifact fidelity & safety summary for
    emitted `web/deck.wasm`, `web/modal16.wasm`, and `8/8` `web/deck_*.wgsl`. -/
theorem wrela_production_runtime_safety_summary :
    runtimeEndToEndPipeline.wasm.deckWasmBytes = encodeWasmModule runtimeEndToEndPipeline.wasm.deckAst ∧
    runtimeEndToEndPipeline.wasm.modal16WasmBytes = encodeWasmModule runtimeEndToEndPipeline.wasm.modal16Ast ∧
    decodeWasmModule runtimeEndToEndPipeline.wasm.deckWasmBytes = some runtimeEndToEndPipeline.wasm.deckAst ∧
    validateWasmModule runtimeEndToEndPipeline.wasm.deckAst = true ∧
    runtimeEndToEndPipeline.wasm.deckWasmBytes.length ≤ maxDeckWasmRawBytes ∧
    decodeWasmModule runtimeEndToEndPipeline.wasm.modal16WasmBytes = some runtimeEndToEndPipeline.wasm.modal16Ast ∧
    validateWasmModule runtimeEndToEndPipeline.wasm.modal16Ast = true ∧
    runtimeEndToEndPipeline.wasm.modal16WasmBytes.length ≤ maxModal16WasmBytes ∧
    runtimeEndToEndPipeline.wgsl.modules.map WgslModuleSpec.id = allWgslModules ∧
    (∀ m ∈ runtimeEndToEndPipeline.wgsl.modules,
      checkEmittedWgslSource m (runtimeEndToEndPipeline.wgsl.emitSource m) = true) :=
  wrela_runtime_safety_summary verifiedEndToEndWitness

end Wrela.Proof.EndToEnd
