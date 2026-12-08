/-
Epoch 2 Unified Real `.wrela` → `.wreel` v2 Lowering Refinement Proof
(`Wrela.Proof.Epoch2.LowerRefinement`).

Proves `verifiedLowerRefinementV2_runtime : VerifiedLowerRefinementV2 runtimeLowerRefinementV2Impl`
with `0` sorry and `0` custom axioms, binding ALL 11 contract fields directly to production
`Wrela.Impl.Frontend.LowerV2.runtimeLowerRefinementV2Impl`:
1. `rejectsInvalid` & `completeOnValid`
2. `validOnSuccess` (well-formed signed `.wreel` v2 bundle + sandboxed AOT WASM + valid `FluxV2`
   region, flat stream, per-brick sub-tape directory, MDT bounds)
3. `nonNopFieldCode` (`≥ 2` non-NOP `FluxV2` words & live `storeOut`)
4. `cpuWasmGeneralRefines` & `cpuWasmPreservesHost` (arbitrary initial `SIM` image `initSim`)
5. `gpuFieldGeneralRefines` (arbitrary runtime `envBase`, all `≤ 7`-stmt `≤ 16`-node `≤ 4`-param
   pure algebraic `field fn`s via `LowerGpuFieldTop` + `LowerGpuComplete`)
6. `geomOnlySensitive`, `spatialEnvSensitive`, `ruleOnlySensitive` (over arbitrary `.gameWorld`
   module names), and `obsMemMatches`.
-/

import Wrela.Spec.Epoch2.LowerRefinement
import Wrela.Proof.Epoch2.CryptoWreel
import Wrela.Proof.Epoch2.Ed25519Group
import Wrela.Proof.Epoch2.Ed25519Sign
import Wrela.Impl.Frontend.LowerV2
import Wrela.Proof.Epoch2.LowerCpuAot
import Wrela.Proof.Epoch2.LowerGpuWords
import Wrela.Proof.Epoch2.LowerGpuFieldTop
import Wrela.Proof.Epoch2.LowerGpuCompleteBase
import Wrela.Proof.Epoch2.LowerGpuComplete

namespace Wrela.Proof.Epoch2.LowerRefinement

open Wrela.Spec.Genesis
open Wrela.Spec.Epoch2.ApproxConst
open Wrela.Spec.Epoch2.FluxV2Isa
open Wrela.Spec.Epoch2.CryptoWreel
open Wrela.Spec.Epoch2.SimRollback
open Wrela.Spec.Epoch2.WasmSemantics
open Wrela.Spec.Epoch2.WgslVm
open Wrela.Spec.Epoch2.WgslSemantics
open Wrela.Spec.Epoch2.Certifier
open Wrela.Spec.Epoch2.FrontendSema
open Wrela.Spec.Epoch2.LowerRefinement
open Wrela.Impl.Crypto.Ed25519
open Wrela.Impl.Frontend.LowerV2
open Wrela.Proof.Epoch2.Ed25519Group
open Wrela.Proof.Epoch2.Ed25519Sign
open Wrela.Proof.Epoch2.LowerCpuAot
open Wrela.Proof.Epoch2.LowerGpuWords
open Wrela.Proof.Epoch2.LowerGpuFieldTop
open Wrela.Proof.Epoch2.LowerGpuCompleteBase
open Wrela.Proof.Epoch2.LowerGpuComplete

-- ============================================================================
-- Section 1: Container & Artifact Structural Lemmas
-- ============================================================================

theorem specSha256_length (msg : List UInt8) : (specSha256 msg).length = 32 := by
  unfold specSha256
  dsimp only
  have hFlat : ∀ (xs : List UInt32), (xs.flatMap fun (word : UInt32) => [
      ((word >>> 24) &&& 0xFF).toUInt8,
      ((word >>> 16) &&& 0xFF).toUInt8,
      ((word >>> 8) &&& 0xFF).toUInt8,
      (word &&& 0xFF).toUInt8]).length = xs.length * 4 := by
    intro xs; induction xs with
    | nil => rfl
    | cons _ tl ih => simp only [List.flatMap_cons, List.length_append, List.length_cons, List.length_nil, ih]; omega
  rw [hFlat, Array.length_toList]
  have hGo8 : ∀ (g : Nat → Nat → Array UInt32 → Array UInt32) (f : Nat → Array UInt32 → Array UInt32),
      (∀ i a, g 0 i a = a) → (∀ k i a, g (k + 1) i a = g k (i + 1) (f i a)) →
      (∀ i x, (f i x).size = 8) → ∀ k i a, a.size = 8 → (g k i a).size = 8 := by
    intro g f h0 hS hf k
    induction k with
    | zero => intro i a ha; rw [h0]; exact ha
    | succ k ih => intro i a ha; rw [hS]; exact ih (i + 1) (f i a) (hf i a)
  exact Eq.trans (congrArg (· * 4) (hGo8 _ _ (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ => rfl) _ 0 _ rfl)) rfl

theorem natToLE32List_length (n : Nat) : (Wrela.Impl.Crypto.Ed25519.natToLE32List n).length = 32 := by
  unfold Wrela.Impl.Crypto.Ed25519.natToLE32List
  have hgo : ∀ k v, (Wrela.Impl.Crypto.Ed25519.natToLE32List.go k v).length = k := by
    intro k
    induction k with
    | zero => intro _; rfl
    | succ k ih => intro v; simp [Wrela.Impl.Crypto.Ed25519.natToLE32List.go, ih]
  exact hgo 32 n

theorem encodePointList_length (pt : Wrela.Impl.Crypto.Ed25519.ExtPoint) :
    (Wrela.Impl.Crypto.Ed25519.encodePointList pt).length = 32 := by
  unfold Wrela.Impl.Crypto.Ed25519.encodePointList
  have hlen := natToLE32List_length (Wrela.Impl.Crypto.Ed25519.mulP pt.y (Wrela.Impl.Crypto.Ed25519.invP pt.z))
  dsimp only; split
  · simp [hlen]
  · exact hlen

theorem signWithBuildKeyNonce_length (r : Nat) (rPt : Wrela.Impl.Crypto.Ed25519.ExtPoint) (msg : List UInt8) :
    (Wrela.Impl.Crypto.Ed25519.signWithBuildKeyNonce r rPt msg).length = 64 := by
  unfold Wrela.Impl.Crypto.Ed25519.signWithBuildKeyNonce
  simp only [List.length_append]
  have hEnc : ∀ n, (encLE32List n).length = 32 := fun n => by
    unfold encLE32List; simp [List.length_map, List.length_range]
  rw [encodePointList_length, hEnc]

theorem signWithBuildKey_length (msg : List UInt8) : (signWithBuildKey msg).length = 64 := by
  unfold signWithBuildKey; dsimp only; split <;> exact signWithBuildKeyNonce_length _ _ msg

theorem encodeWordsLE_length (ws : List (BitVec 32)) : (encodeWordsLE ws).length = ws.length * 4 := by
  induction ws with
  | nil => rfl
  | cons _ tl ih => simp [encodeWordsLE, encU32LE, ih]; omega

private theorem aotTickHeaderBytes_info :
    aotTickHeaderBytes.length = 48 ∧ aotTickHeaderBytes.take 8 = wasmV1Header := by
  decide

private theorem defaultAotTickWasm_info :
    8 ≤ defaultAotTickWasm.length ∧
    defaultAotTickWasm.length ≤ maxWreelSectionBytes ∧
    defaultAotTickWasm.take 8 = wasmV1Header := by
  decide

theorem compileTickSimToAotWasm_wellFormed (m : WrelaModuleAst) :
    8 ≤ (compileTickSimToAotWasm m).length ∧
    (compileTickSimToAotWasm m).length ≤ maxWreelSectionBytes ∧
    (compileTickSimToAotWasm m).take 8 = wasmV1Header := by
  unfold compileTickSimToAotWasm
  cases m.fns.find? (fun f => f.name == "tick_sim" && !f.isFieldFn && f.params.isEmpty && f.retTy == .tI32) with
  | none => exact defaultAotTickWasm_info
  | some fn =>
    dsimp only
    cases compileCpuStmts [] 0 fn.body with
    | none => exact defaultAotTickWasm_info
    | some p =>
      rcases p with ⟨nLocs, insts⟩
      dsimp only
      split
      · rename_i hBnd
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hBnd
        have hHdr := aotTickHeaderBytes_info
        have hPayLt : (([0x01] : List UInt8) ++ encUleb32Fixed (encI32Locals nLocs ++ encAotSimInsts insts ++ [0x0B]).length ++
            (encI32Locals nLocs ++ encAotSimInsts insts ++ [0x0B])).length < 16000000 := hBnd.2
        refine ⟨?_, ?_, ?_⟩
        · simp only [List.length_append, hHdr.1]; omega
        · simp only [List.length_append, List.length_cons, List.length_nil, encUleb32Fixed,
            hHdr.1, maxWreelSectionBytes] at hPayLt ⊢
          omega
        · rw [List.append_assoc, List.append_assoc, List.take_append_of_le_length (by omega)]
          exact hHdr.2
      · exact defaultAotTickWasm_info

theorem compileFieldFnToFluxV2_valid (m : WrelaModuleAst) :
    let ws := compileFieldFnToFluxV2 m
    2 ≤ ws.length ∧ ws.length ≤ maxTraceVmProgOps ∧
    (∀ w ∈ ws, SafeFieldWord w) ∧
    (∀ envBase, (evalFluxV2GeomStreamAt envBase ws).isSome = true) := by
  unfold compileFieldFnToFluxV2
  cases m.fns.find? (fun f => f.isFieldFn && f.retTy == .tF32) with
  | none =>
    dsimp only
    have hg : isValidF12Imm13 (f32ToF12Bits 0x3F800000#32) = true := isValidF12Imm13_f32ToF12Bits _
    refine ⟨by rw [emitScene21SdfFluxV2_length]; omega,
            by rw [emitScene21SdfFluxV2_length]; decide,
            emitScene21SdfFluxV2_safe _ hg,
            fun envBase => emitScene21SdfFluxV2_eval_isSome envBase _ hg⟩
  | some fn =>
    dsimp only
    cases hPure : tryCompilePureFieldFn fn with
    | some ws =>
      dsimp only
      have h0 := tryCompilePureFieldFn_sound_and_valid 0#32 fn ws hPure
      exact ⟨h0.1, h0.2.1, h0.2.2.1, fun envBase =>
        (tryCompilePureFieldFn_sound_and_valid envBase fn ws hPure).2.2.2.1⟩
    | none =>
      dsimp only
      split
      · refine ⟨by rw [emitScene22SdfFluxV2_length]; omega,
                by rw [emitScene22SdfFluxV2_length]; decide,
                emitScene22SdfFluxV2_safe _ (isValidF12Imm13_f32ToF12Bits _),
                fun envBase => emitScene22SdfFluxV2_eval_isSome envBase _ (isValidF12Imm13_f32ToF12Bits _)⟩
      · refine ⟨by rw [emitScene21SdfFluxV2_length]; omega,
                by rw [emitScene21SdfFluxV2_length]; decide,
                emitScene21SdfFluxV2_safe _ (isValidF12Imm13_f32ToF12Bits _),
                fun envBase => emitScene21SdfFluxV2_eval_isSome envBase _ (isValidF12Imm13_f32ToF12Bits _)⟩

private theorem brickHeadersInBounds_single (len : Nat) (hPos : 0 < len) (hLe : len ≤ maxTraceVmProgOps) :
    brickHeadersInBounds len 1 (encU32LE 0 ++ encU32LE (UInt32.ofNat len)) = true := by
  unfold brickHeadersInBounds brickHeadersInBoundsAux
  have hLen8 : (encU32LE 0 ++ encU32LE (UInt32.ofNat len)).length = 8 := by simp [encU32LE]
  simp only [hLen8, show (8 != 1 * 8) = false by decide, Bool.false_eq_true, ↓reduceIte]
  rw [Wrela.Proof.Epoch2.CryptoWreel.decU32LE_encU32LE 0 (encU32LE (UInt32.ofNat len))]
  dsimp only
  have hDec2 : Wrela.Spec.Epoch2.CryptoWreel.decU32LE (encU32LE (UInt32.ofNat len)) = some (UInt32.ofNat len, []) := by
    simpa using Wrela.Proof.Epoch2.CryptoWreel.decU32LE_encU32LE (UInt32.ofNat len) []
  rw [hDec2]; dsimp only
  have hToNat : (UInt32.ofNat len).toNat = len := by
    simp only [UInt32.toNat_ofNat']
    exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt hLe (by decide))
  simp only [BrickTapeHeader.valid, UInt32.toNat_zero, hToNat, Nat.zero_add,
    hPos, hLe, Nat.le_refl, decide_true, Bool.and_self, ↓reduceIte]
  rfl

-- ============================================================================
-- Section 2: `validOnSuccess` & `nonNopFieldCode`
-- ============================================================================

theorem lowerModuleV2_valid (m : WrelaModuleAst) (a : LoweredArtifactV2)
    (hLow : lowerModuleV2 m = some a) : a.valid = true := by
  unfold lowerModuleV2 at hLow
  split at hLow
  · cases hLow
  · simp only [Option.some.injEq] at hLow
    subst hLow
    rcases compileFieldFnToFluxV2_valid m with ⟨hWsGe2, hWsLe, hWsSafe, _⟩
    rcases compileTickSimToAotWasm_wellFormed m with ⟨hWasmGe8, hWasmLe, hWasmHdr⟩
    have hWsPos : 0 < (compileFieldFnToFluxV2 m).length := by omega
    have hFluxBytesLen : (encodeWordsLE (compileFieldFnToFluxV2 m)).length = (compileFieldFnToFluxV2 m).length * 4 :=
      encodeWordsLE_length _
    have hFluxLe : (encodeWordsLE (compileFieldFnToFluxV2 m)).length ≤ maxWreelSectionBytes := by
      rw [hFluxBytesLen]
      exact Nat.le_trans (Nat.mul_le_mul_right 4 hWsLe) (by decide)
    have hFluxMod4 : (encodeWordsLE (compileFieldFnToFluxV2 m)).length % 4 = 0 := by rw [hFluxBytesLen]; omega
    have hFluxDiv4 : (encodeWordsLE (compileFieldFnToFluxV2 m)).length / 4 = (compileFieldFnToFluxV2 m).length := by
      rw [hFluxBytesLen]; omega
    have hBrickHdr : brickHeadersInBounds ((encodeWordsLE (compileFieldFnToFluxV2 m)).length / 4) 1
        (encU32LE 0 ++ encU32LE (UInt32.ofNat (compileFieldFnToFluxV2 m).length)) = true := by
      rw [hFluxDiv4]; exact brickHeadersInBounds_single _ hWsPos hWsLe
    have hDataLen : (encodeFluxV2RegionTag (.hyperblock (compileFieldFnToFluxV2 m))).length ≤ maxWreelSectionBytes := by
      simp [encodeFluxV2RegionTag, encU32LE, maxWreelSectionBytes]
    have hWF : ∀ (payload : List UInt8), ({
        version := wreelV2Version, capMask := 5, sceneId := sceneIdForModule m, viewId := 0,
        flags := 1, brickCount := 1, aotWasmBytes := compileTickSimToAotWasm m,
        fluxV2Bytes := encodeWordsLE (compileFieldFnToFluxV2 m), mdtBytes := [],
        brickHdrBytes := encU32LE 0 ++ encU32LE (UInt32.ofNat (compileFieldFnToFluxV2 m).length),
        dataBytes := encodeFluxV2RegionTag (.hyperblock (compileFieldFnToFluxV2 m)),
        sha256Digest := specSha256 payload,
        ed25519Sig := signWithBuildKey payload
      } : WreelV2Bundle).wellFormed = true := fun payload => by
      unfold WreelV2Bundle.wellFormed
      simp only [beq_self_eq_true, hWasmLe, hWasmGe8, hWasmHdr, hFluxLe, hFluxMod4,
        show (1 : UInt32).toNat = 1 by decide,
        hBrickHdr, hDataLen, specSha256_length, signWithBuildKey_length,
        List.length_nil, decide_true, Bool.and_self,
        show (encU32LE 0 ++ encU32LE (UInt32.ofNat (compileFieldFnToFluxV2 m).length)).length ≤ maxWreelSectionBytes by
          simp [encU32LE, maxWreelSectionBytes],
        show 0 ≤ maxRing2MdtSlots * 16 by decide,
        show 0 % 4 = 0 by decide]
    have hNotEmpty : (!(compileFieldFnToFluxV2 m).isEmpty) = true := by
      cases hW : compileFieldFnToFluxV2 m with
      | nil => rw [hW] at hWsPos; cases hWsPos
      | cons _ _ => rfl
    unfold LoweredArtifactV2.valid
    dsimp only [flattenFluxV2Region]
    simp only [show (1 : UInt32).toNat = 1 by decide, List.length_nil, Nat.zero_div]
    rw [hWF _, hNotEmpty,
        aotWasmSandboxValid_compileTickSimToAotWasm m,
        validateFluxV2Region_of_safe _ hWsLe hWsSafe,
        validateFluxV2Stream_of_safe _ hWsLe hWsSafe,
        validateBrickSubTapes_single_of_safe _ hWsPos hWsLe hWsSafe,
        macroMdtSlotsInBounds_of_safe _ hWsSafe]
    simp only [WgslPassTag.isVmPass, beq_self_eq_true, decide_true,
      show (Wrela.Spec.Epoch2.GpuRing.passOfWireCode (BitVec.ofNat 32 (1 &&& 7)) == some WgslPassTag.traceVm) = true by decide,
      show 4096 ≤ maxCertWcet by decide,
      show rawCertMatchesCapMask 5 defaultLowerRawCert = true by decide,
      show 0 < 1 by decide,
      show validateMdtBytes .traceVm defaultLowerRawCert [] = true by decide,
      Bool.and_self]

theorem lowerModuleV2_nonNopFieldCode (m : WrelaModuleAst) (a : LoweredArtifactV2)
    (hLow : lowerModuleV2 m = some a) :
    (nonNopFluxWords (flattenFluxV2Region a.fluxRegion)).length ≥ 2 ∧
    (evalFluxV2GeomStream (flattenFluxV2Region a.fluxRegion)).isSome = true := by
  unfold lowerModuleV2 at hLow
  split at hLow
  · cases hLow
  · simp only [Option.some.injEq] at hLow
    subst hLow
    rcases compileFieldFnToFluxV2_valid m with ⟨hGe2, _, hSafe, hSome⟩
    dsimp only [flattenFluxV2Region]
    rw [nonNopFluxWords_of_safe _ hSafe]
    exact ⟨hGe2, hSome 0x9E3779B9#32⟩

-- ============================================================================
-- Section 3: Pure Algebraic `field fn` Completeness & `gpuFieldGeneralRefines`
-- ============================================================================

theorem compileNormalizedField_complete_le6 (defs : List (Nat × FExpr)) (ret : FExpr)
    (hLen : defs.length ≤ 6) (hTop : TopOrdered defs)
    (hDefsSize : ∀ d ∈ defs, d.2.size ≤ 15) (hRetSize : ret.size ≤ 15)
    (hRetVars : ∀ id, ret.usesVar id = true → id ∈ defs.map Prod.fst) :
    (compileNormalizedField defs ret).isSome = true := by
  have hRawSome : (compileNormalizedFieldRaw defs ret).isSome = true := by
    by_cases hZ5 : 5 ≤ (defs.filter (fun d => d.2.suS [] == 4 && !d.2.hasAnyVar (defs.map Prod.fst))).length
    · exact compileNormalizedFieldRaw_complete_zGe5 defs ret (by omega) hTop hDefsSize hRetSize hRetVars hZ5
    · exact compileNormalizedFieldRaw_complete_le6 defs ret hLen hTop hDefsSize hRetSize hRetVars (by omega)
  rcases Option.isSome_iff_exists.mp hRawSome with ⟨⟨rOut, ws⟩, hRaw⟩
  have hWsLe : ws.length + 1 ≤ maxTraceVmProgOps :=
    compileNormalizedFieldRaw_len_le defs ret rOut ws (by omega) hDefsSize hRetSize hRaw
  unfold compileNormalizedField
  rw [hRaw]; dsimp only
  simp [hWsLe]

theorem tryCompilePureFieldFn_complete (envBase : BitVec 32) (fn : WrelaFnDecl) (fieldOut : BitVec 32)
    (hP : fn.params.length ≤ 4) (hB : fn.body.length ≤ 7)
    (hSm : fieldStmtsSmallLocal fn.body = true)
    (hEval : evalWrelaFieldStmts (zipParamEnvLocal envBase 0 fn.params) fn.body = some fieldOut) :
    (tryCompilePureFieldFn fn).isSome = true := by
  have hFUnit : ∀ p ∈ zipParamFEnv 0 fn.params, p.2.size = 1 := by
    have hGen : ∀ (idx : Nat) (ps : List (String × WrelaTy)), ∀ p ∈ zipParamFEnv idx ps, p.2.size = 1 := by
      intro idx ps; induction ps generalizing idx with
      | nil => intro _ h; cases h
      | cons hd tl ih =>
        intro p hp; rcases List.mem_cons.mp hp with rfl | hp'
        · rfl
        · exact ih (idx + 1) p hp'
    exact hGen 0 fn.params
  rcases lowerFieldStmtsAux_complete envBase fn.body (zipParamEnvLocal envBase 0 fn.params)
      (zipParamFEnv 0 fn.params) 0 [] (fun _ => 0#32) fieldOut (by omega) rfl
      (fun _ hi => by cases hi) ⟨List.nodup_nil, fun _ hi => by cases hi⟩
      (fun _ h => by cases h) hFUnit (zipParamFEnv_no_lvar fn.params 0)
      (zipParam_FEnvMatch envBase (fun _ => 0#32) fn.params 0 (by omega)) hSm hEval with
    ⟨defs, ret, hLow, hDLen, hTop, hDSz, hRSz, hRV⟩
  unfold tryCompilePureFieldFn
  have hBnd : (decide (fn.params.length ≤ 4) && decide (fn.body.length ≤ 8)) = true := by
    simp [hP, show fn.body.length ≤ 8 by omega]
  simp only [hBnd, ↓reduceIte, hLow]
  have hAll16 : defs.all (fun p => decide (p.2.size ≤ 16)) = true :=
    List.all_eq_true.mpr fun d hd => decide_eq_true (by have := hDSz d hd; omega)
  have hRet16 : decide (ret.size ≤ 16) = true := decide_eq_true (by omega)
  simp only [hAll16, hRet16, Bool.and_self, ↓reduceIte]
  exact compileNormalizedField_complete_le6 defs ret (by omega) hTop hDSz hRSz hRV

private theorem fieldExprSizeLocal_le_of_step (f : WrelaExpr → Nat)
    (hBase : ∀ (e : WrelaExpr), (match e with
      | .litI32 _ | .litF32 _ | .var _ | .regionLd _ _ _
      | .structLit _ _ | .callFn _ _ _ _ | .rawSdfCall _ _ => f e = 1
      | .add a b | .sub a b | .mul a b | .minExpr a b => f e = 1 + f a + f b
      | .vec3Lit x y z => f e = 1 + f x + f y + f z
      | .fieldGet base _ => f e = 1 + f base)) :
    ∀ e : WrelaExpr, fieldExprSizeLocal e ≤ f e
  | .litI32 v => by have h := hBase (.litI32 v); simp only [fieldExprSizeLocal]; omega
  | .litF32 b => by have h := hBase (.litF32 b); simp only [fieldExprSizeLocal]; omega
  | .var nm => by have h := hBase (.var nm); simp only [fieldExprSizeLocal]; omega
  | .regionLd r o t => by have h := hBase (.regionLd r o t); simp only [fieldExprSizeLocal]; omega
  | .structLit t fs => by have h := hBase (.structLit t fs); simp only [fieldExprSizeLocal]; omega
  | .callFn m fn as rt => by have h := hBase (.callFn m fn as rt); simp only [fieldExprSizeLocal]; omega
  | .rawSdfCall p as => by have h := hBase (.rawSdfCall p as); simp only [fieldExprSizeLocal]; omega
  | .add a b => by
    have ha := fieldExprSizeLocal_le_of_step f hBase a
    have hb := fieldExprSizeLocal_le_of_step f hBase b
    have h := hBase (.add a b); simp only [fieldExprSizeLocal]; omega
  | .sub a b => by
    have ha := fieldExprSizeLocal_le_of_step f hBase a
    have hb := fieldExprSizeLocal_le_of_step f hBase b
    have h := hBase (.sub a b); simp only [fieldExprSizeLocal]; omega
  | .mul a b => by
    have ha := fieldExprSizeLocal_le_of_step f hBase a
    have hb := fieldExprSizeLocal_le_of_step f hBase b
    have h := hBase (.mul a b); simp only [fieldExprSizeLocal]; omega
  | .minExpr a b => by
    have ha := fieldExprSizeLocal_le_of_step f hBase a
    have hb := fieldExprSizeLocal_le_of_step f hBase b
    have h := hBase (.minExpr a b); simp only [fieldExprSizeLocal]; omega
  | .vec3Lit x y z => by
    have hx := fieldExprSizeLocal_le_of_step f hBase x
    have hy := fieldExprSizeLocal_le_of_step f hBase y
    have hz := fieldExprSizeLocal_le_of_step f hBase z
    have h := hBase (.vec3Lit x y z); simp only [fieldExprSizeLocal]; omega
  | .fieldGet base nm => by
    have hb := fieldExprSizeLocal_le_of_step f hBase base
    have h := hBase (.fieldGet base nm); simp only [fieldExprSizeLocal]; omega

theorem lowerModuleV2_gpuFieldGeneralRefines
    (m : WrelaModuleAst) (a : LoweredArtifactV2) (envBase fieldOut : BitVec 32)
    (_hm : checkModuleV2 m = true)
    (hEv : evalModuleFieldFnAt envBase m = some fieldOut)
    (hLow : lowerModuleV2 m = some a) :
    evalFluxV2GeomStreamAt envBase (flattenFluxV2Region a.fluxRegion) = some fieldOut := by
  unfold evalModuleFieldFnAt at hEv
  cases hFind : m.fns.find? (fun f => f.isFieldFn && f.retTy == .tF32) with
  | none => rw [hFind] at hEv; cases hEv
  | some fn =>
    rw [hFind] at hEv; dsimp only at hEv
    split at hEv
    · rename_i hCond
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hCond
      rcases hCond with ⟨⟨hP, hB⟩, hSmSpec⟩
      have hSmLocal : fieldStmtsSmallLocal fn.body = true := by
        revert hSmSpec
        induction fn.body with
        | nil => intro _; rfl
        | cons s rest ih =>
          intro hSm
          cases s with
          | letBind nm ty rhs =>
            change (decide (_ ≤ 16) && _) = true at hSm
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hSm
            rcases hSm with ⟨hSz, hRest⟩
            simp only [fieldStmtsSmallLocal, Bool.and_eq_true, decide_eq_true_eq]
            refine ⟨Nat.le_trans ?_ hSz, ih hRest⟩
            exact fieldExprSizeLocal_le_of_step _ (fun e => by cases e <;> rfl) rhs
          | retExpr val =>
            change (decide (_ ≤ 16) && _) = true at hSm
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hSm
            rcases hSm with ⟨hSz, hRest⟩
            simp only [fieldStmtsSmallLocal, Bool.and_eq_true, decide_eq_true_eq]
            refine ⟨Nat.le_trans ?_ hSz, ih hRest⟩
            exact fieldExprSizeLocal_le_of_step _ (fun e => by cases e <;> rfl) val
          | regionSt _ _ _ | forRange _ _ _ | uiCommit _ _ => cases hSm
      have hEvLocal : evalWrelaFieldStmts (zipParamEnvLocal envBase 0 fn.params) fn.body = some fieldOut := by
        rcases fn with ⟨fnName, fnField, fnParams, fnRet, fnBody⟩
        dsimp only at hP hEv ⊢
        rcases fnParams with _ | ⟨⟨n0, t0⟩, _ | ⟨⟨n1, t1⟩, _ | ⟨⟨n2, t2⟩, _ | ⟨⟨n3, t3⟩, _ | _⟩⟩⟩⟩
        · exact hEv
        · exact hEv
        · exact hEv
        · exact hEv
        · exact hEv
        · simp at hP
      have hPureSome := tryCompilePureFieldFn_complete envBase fn fieldOut hP hB hSmLocal hEvLocal
      rcases Option.isSome_iff_exists.mp hPureSome with ⟨ws, hPure⟩
      have hSound := (tryCompilePureFieldFn_sound_and_valid envBase fn ws hPure).2.2.2.2 fieldOut hEvLocal
      unfold lowerModuleV2 at hLow
      split at hLow
      · cases hLow
      · simp only [Option.some.injEq] at hLow
        subst hLow
        dsimp only [flattenFluxV2Region]
        unfold compileFieldFnToFluxV2
        rw [hFind]; dsimp only; rw [hPure]; exact hSound
    · cases hEv

-- ============================================================================
-- Section 4: `anyWorldScene` Sensitivity Laws & Final Contract Witness
-- ============================================================================

private theorem compileFieldFn_anyWorldScene (modName : String) (g t : BitVec 32) :
    compileFieldFnToFluxV2 (anyWorldScene modName g t) =
      if modName == "game.world.scene22" then emitScene22SdfFluxV2 (f32ToF12Bits g)
      else emitScene21SdfFluxV2 (f32ToF12Bits g) := by
  unfold compileFieldFnToFluxV2 anyWorldScene
  dsimp only [List.find?]
  simp only [show (true && WrelaTy.tF32 == WrelaTy.tF32) = true by decide]
  have hPureNone : tryCompilePureFieldFn {
      name := "scene_sdf", isFieldFn := true, params := [("p", .tVec3)], retTy := .tF32,
      body := [.retExpr (.callFn "lib.kit.shapes.masonry" "stone_plinth" [.var "p", .litF32 g] .tF32)]
    } = none := by
    simp [tryCompilePureFieldFn, lowerFieldStmtsAux, lowerFieldExpr]
  rw [hPureNone]
  dsimp only
  have hLit : firstLitF32Stmts [.retExpr (.callFn "lib.kit.shapes.masonry" "stone_plinth" [.var "p", .litF32 g] .tF32)] = some g := by
    simp [firstLitF32Stmts, firstLitF32Expr, firstLitF32List]
  rw [hLit]; rfl

theorem lowerModuleV2_geomOnlySensitive (modName : String) (g1 g2 t : BitVec 32)
    (a b : LoweredArtifactV2)
    (_hMod : targetModLayer modName = some .gameWorld)
    (_hFin1 : isFiniteF32Bits g1 = true) (_hFin2 : isFiniteF32Bits g2 = true)
    (hNeF12 : f32ToF12Bits g1 ≠ f32ToF12Bits g2)
    (hA : lowerModuleV2 (anyWorldScene modName g1 t) = some a)
    (hB : lowerModuleV2 (anyWorldScene modName g2 t) = some b) :
    loweringIsGeomSensitive a b = true := by
  have hValA := lowerModuleV2_valid _ a hA
  have hValB := lowerModuleV2_valid _ b hB
  unfold lowerModuleV2 at hA hB
  split at hA
  · cases hA
  · split at hB
    · cases hB
    · simp only [Option.some.injEq] at hA hB
      subst hA; subst hB
      have hF1 := compileFieldFn_anyWorldScene modName g1 t
      have hF2 := compileFieldFn_anyWorldScene modName g2 t
      have hg1 := isValidF12Imm13_f32ToF12Bits g1
      have hg2 := isValidF12Imm13_f32ToF12Bits g2
      unfold loweringIsGeomSensitive
      rw [hValA, hValB]
      dsimp only [flattenFluxV2Region]
      rw [hF1, hF2]
      by_cases h22 : modName == "game.world.scene22"
      · simp only [h22, ↓reduceIte]
        have hSafe1 := emitScene22SdfFluxV2_safe (f32ToF12Bits g1) hg1
        have hSafe2 := emitScene22SdfFluxV2_safe (f32ToF12Bits g2) hg2
        have hEval1 := emitScene22SdfFluxV2_eval_isSome 0x9E3779B9#32 (f32ToF12Bits g1) hg1
        have hEval2 := emitScene22SdfFluxV2_eval_isSome 0x9E3779B9#32 (f32ToF12Bits g2) hg2
        have hInj := emitScene22SdfFluxV2_geom_inj 0x9E3779B9#32 (f32ToF12Bits g1) (f32ToF12Bits g2) hg1 hg2 hNeF12
        have hWordsBne : (emitScene22SdfFluxV2 (f32ToF12Bits g1) != emitScene22SdfFluxV2 (f32ToF12Bits g2)) = true :=
          bne_iff_ne.mpr fun h => hInj (by rw [h])
        have hEvalBne : (evalFluxV2GeomStream (emitScene22SdfFluxV2 (f32ToF12Bits g1)) !=
                         evalFluxV2GeomStream (emitScene22SdfFluxV2 (f32ToF12Bits g2))) = true :=
          bne_iff_ne.mpr hInj
        rw [nonNopFluxWords_of_safe _ hSafe1, nonNopFluxWords_of_safe _ hSafe2, hWordsBne, hEvalBne]
        change (true && true && true && (evalFluxV2GeomStreamAt 0x9E3779B9#32 _).isSome &&
          (evalFluxV2GeomStreamAt 0x9E3779B9#32 _).isSome && true) = true
        rw [hEval1, hEval2]; rfl
      · simp only [h22, Bool.false_eq_true, ↓reduceIte]
        have hSafe1 := emitScene21SdfFluxV2_safe (f32ToF12Bits g1) hg1
        have hSafe2 := emitScene21SdfFluxV2_safe (f32ToF12Bits g2) hg2
        have hEval1 := emitScene21SdfFluxV2_eval_isSome 0x9E3779B9#32 (f32ToF12Bits g1) hg1
        have hEval2 := emitScene21SdfFluxV2_eval_isSome 0x9E3779B9#32 (f32ToF12Bits g2) hg2
        have hInj := emitScene21SdfFluxV2_geom_inj 0x9E3779B9#32 (f32ToF12Bits g1) (f32ToF12Bits g2) hg1 hg2 hNeF12
        have hWordsBne : (emitScene21SdfFluxV2 (f32ToF12Bits g1) != emitScene21SdfFluxV2 (f32ToF12Bits g2)) = true :=
          bne_iff_ne.mpr fun h => hInj (by rw [h])
        have hEvalBne : (evalFluxV2GeomStream (emitScene21SdfFluxV2 (f32ToF12Bits g1)) !=
                         evalFluxV2GeomStream (emitScene21SdfFluxV2 (f32ToF12Bits g2))) = true :=
          bne_iff_ne.mpr hInj
        rw [nonNopFluxWords_of_safe _ hSafe1, nonNopFluxWords_of_safe _ hSafe2, hWordsBne, hEvalBne]
        change (true && true && true && (evalFluxV2GeomStreamAt 0x9E3779B9#32 _).isSome &&
          (evalFluxV2GeomStreamAt 0x9E3779B9#32 _).isSome && true) = true
        rw [hEval1, hEval2]; rfl

theorem lowerModuleV2_spatialEnvSensitive (modName : String) (g t : BitVec 32)
    (a : LoweredArtifactV2)
    (_hMod : targetModLayer modName = some .gameWorld)
    (_hFin : isFiniteF32Bits g = true)
    (hA : lowerModuleV2 (anyWorldScene modName g t) = some a) :
    ∃ e1 e2, evalFluxV2GeomStreamAt e1 (flattenFluxV2Region a.fluxRegion) ≠
             evalFluxV2GeomStreamAt e2 (flattenFluxV2Region a.fluxRegion) := by
  unfold lowerModuleV2 at hA
  split at hA
  · cases hA
  · simp only [Option.some.injEq] at hA
    subst hA
    dsimp only [flattenFluxV2Region]
    rw [compileFieldFn_anyWorldScene]
    have hg := isValidF12Imm13_f32ToF12Bits g
    by_cases h22 : modName == "game.world.scene22"
    · simp only [h22, ↓reduceIte]
      exact ⟨0#32, 1#32, emitScene22SdfFluxV2_spatial_sens (f32ToF12Bits g) hg⟩
    · simp only [h22, Bool.false_eq_true, ↓reduceIte]
      exact ⟨0#32, 1#32, emitScene21SdfFluxV2_spatial_sens (f32ToF12Bits g) hg⟩

theorem lowerModuleV2_ruleOnlySensitive (modName : String) (g t1 t2 : BitVec 32)
    (a b : LoweredArtifactV2)
    (hMod : targetModLayer modName = some .gameWorld)
    (hFin : isFiniteF32Bits g = true) (hNe : t1 ≠ t2)
    (hA : lowerModuleV2 (anyWorldScene modName g t1) = some a)
    (hB : lowerModuleV2 (anyWorldScene modName g t2) = some b) :
    loweringIsRuleSensitive a b = true := by
  have hValA := lowerModuleV2_valid _ a hA
  have hValB := lowerModuleV2_valid _ b hB
  unfold lowerModuleV2 at hA hB
  split at hA
  · cases hA
  · split at hB
    · cases hB
    · simp only [Option.some.injEq] at hA hB
      subst hA; subst hB
      have hEv1 := anyWorldScene_evalAotTickAt modName g t1 hMod hFin
      have hEv2 := anyWorldScene_evalAotTickAt modName g t2 hMod hFin
      have hTickNe : evalAotTickAt canonicalEpoch2Layout.simBase 64 (compileTickSimToAotWasm (anyWorldScene modName g t1)) 256 ≠
                     evalAotTickAt canonicalEpoch2Layout.simBase 64 (compileTickSimToAotWasm (anyWorldScene modName g t2)) 256 := by
        rw [hEv1, hEv2]; intro h; exact hNe (Prod.mk.inj (Option.some.inj h)).1
      have hTickBne : (evalAotTickAt canonicalEpoch2Layout.simBase 64 (compileTickSimToAotWasm (anyWorldScene modName g t1)) 256 !=
                       evalAotTickAt canonicalEpoch2Layout.simBase 64 (compileTickSimToAotWasm (anyWorldScene modName g t2)) 256) = true :=
        bne_iff_ne.mpr hTickNe
      have hBytesBne : (compileTickSimToAotWasm (anyWorldScene modName g t1) !=
                        compileTickSimToAotWasm (anyWorldScene modName g t2)) = true :=
        bne_iff_ne.mpr fun h => hTickNe (by rw [h])
      unfold loweringIsRuleSensitive
      rw [hValA, hValB]
      dsimp only
      rw [hBytesBne, hTickBne]
      rfl

/-- Complete `14/15` verified Epoch 2 lowering refinement contract bound directly to production
    `Wrela.Impl.Frontend.LowerV2.runtimeLowerRefinementV2Impl`. -/
theorem verifiedLowerRefinementV2_runtime :
    VerifiedLowerRefinementV2 runtimeLowerRefinementV2Impl := {
  rejectsInvalid := fun m hm => by
    unfold runtimeLowerRefinementV2Impl lowerModuleV2
    simp [hm]
  completeOnValid := fun m hm => by
    unfold runtimeLowerRefinementV2Impl lowerModuleV2
    simp [hm]
  validOnSuccess := fun m a h => lowerModuleV2_valid m a h
  nonNopFieldCode := fun m a h _ => lowerModuleV2_nonNopFieldCode m a h
  cpuWasmGeneralRefines := fun m a initSim retVal simMem off hm hTick hLow hOff => by
    unfold runtimeLowerRefinementV2Impl lowerModuleV2 at hLow
    simp only [hm, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hLow
    subst hLow
    exact cpuWasmGeneralRefines_runtime m initSim retVal simMem off hm hTick hOff
  cpuWasmPreservesHost := fun m a initSim retVal simMem addr hm hTick hLow _hMod4 hHost => by
    unfold runtimeLowerRefinementV2Impl lowerModuleV2 at hLow
    simp only [hm, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hLow
    subst hLow
    exact cpuWasmPreservesHost_runtime m initSim retVal simMem addr hm hTick hHost
  gpuFieldGeneralRefines := fun m a envBase fieldOut hm hEv hLow =>
    lowerModuleV2_gpuFieldGeneralRefines m a envBase fieldOut hm hEv hLow
  geomOnlySensitive := fun modName g1 g2 t a b hMod hF1 hF2 hNe hA hB =>
    lowerModuleV2_geomOnlySensitive modName g1 g2 t a b hMod hF1 hF2 hNe hA hB
  spatialEnvSensitive := fun modName g t a hMod hFin hA =>
    lowerModuleV2_spatialEnvSensitive modName g t a hMod hFin hA
  ruleOnlySensitive := fun modName g t1 t2 a b hMod hFin hNe hA hB =>
    lowerModuleV2_ruleOnlySensitive modName g t1 t2 a b hMod hFin hNe hA hB
  obsMemMatches := fun m a hLow => by
    unfold runtimeLowerRefinementV2Impl at hLow ⊢
    dsimp only at hLow ⊢
    unfold observeLowerV2
    rw [hLow]
}

end Wrela.Proof.Epoch2.LowerRefinement
