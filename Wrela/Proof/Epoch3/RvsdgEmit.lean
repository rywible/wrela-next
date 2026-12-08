/-
Epoch 3 Link 3 Pure-Kernel Verification: Dual-RVSDG → Signed `.wreel` v2 Emission
(`Wrela.Proof.Epoch3.RvsdgEmit`).

Proves directly against production `Wrela.Impl.Ir.Rvsdg`:
1. `compileRvsdgToFluxV2Words_valid` and `emitWreelFieldRefines_proof`: Sethi-Ullman `<= 8`-register
   (`r0..r7`) pure algebraic `FluxV2` emission refines `evalFieldRvsdgGeom` bit-for-bit across all
   `envBase`, emits `<= 768` safe non-NOP words, and passes all `LoweredArtifactV2` static checks.
2. `compileRvsdgToAotWasm_valid` and `emitWreelSimRefines_proof`: straight-line 32-bit `u32`/
   `SIM`/outbox (`[0x07E000, 0x080000)`) Core WASM 2.0 emission satisfies `aotWasmSandboxValid`
   and refines `evalRvsdg` bit-for-bit on return value and every `SIM`/outbox word across
   arbitrary `initSim` memory images.
3. `completeOnValidEmit_proof`, `emitWreelValid_proof`, and `obsMatches_proof` for
   `runtimeRvsdgCompilerImpl`.

Zero `sorry`, zero custom axioms, zero `Lean.*`/`Mathlib.*` imports.
-/

import Wrela.Spec.Genesis
import Wrela.Spec.Epoch2.ApproxConst
import Wrela.Spec.Epoch2.FluxV2Isa
import Wrela.Spec.Epoch2.CryptoWreel
import Wrela.Spec.Epoch2.SimRollback
import Wrela.Spec.Epoch2.WasmSemantics
import Wrela.Spec.Epoch2.WgslSemantics
import Wrela.Spec.Epoch2.Certifier
import Wrela.Spec.Epoch2.LowerRefinement
import Wrela.Spec.Epoch3.FluxDomain
import Wrela.Spec.Epoch3.RvsdgCompiler
import Wrela.Impl.Crypto.Ed25519
import Wrela.Impl.Frontend.LowerV2
import Wrela.Impl.Ir.Rvsdg
import Wrela.Proof.Epoch2.Ed25519Sign
import Wrela.Proof.Epoch2.LowerCpuAot
import Wrela.Proof.Epoch2.LowerGpuWords
import Wrela.Proof.Epoch2.LowerGpuCompleteBase
import Wrela.Proof.Epoch2.LowerRefinement

namespace Wrela.Proof.Epoch3.RvsdgEmit

open Wrela.Spec.Genesis
open Wrela.Spec.Epoch2.ApproxConst
open Wrela.Spec.Epoch2.FluxV2Isa
open Wrela.Spec.Epoch2.CryptoWreel
open Wrela.Spec.Epoch2.SimRollback
open Wrela.Spec.Epoch2.WasmSemantics
open Wrela.Spec.Epoch2.WgslSemantics
open Wrela.Spec.Epoch2.Certifier
open Wrela.Spec.Epoch2.LowerRefinement
open Wrela.Spec.Epoch3.FluxDomain
open Wrela.Spec.Epoch3.RvsdgCompiler
open Wrela.Impl.Crypto.Ed25519
open Wrela.Impl.Frontend.LowerV2
open Wrela.Impl.Ir.Rvsdg
open Wrela.Proof.Epoch2.LowerCpuAot
open Wrela.Proof.Epoch2.LowerGpuWords
open Wrela.Proof.Epoch2.LowerGpuCompleteBase
open Wrela.Proof.Epoch2.LowerRefinement

-- ============================================================================
-- Section 1: Pure Algebraic `FluxV2` GPU Field Codegen Completeness & Refinement
-- ============================================================================

private theorem defaultSpatialFluxV2Words_safe :
    ∀ w ∈ defaultSpatialFluxV2Words, SafeFieldWord w := by
  intro w hw
  simp only [defaultSpatialFluxV2Words, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl
  · exact safe_mkEnv4 1 0
  · exact ⟨_, decode_mkFluxInst .dot34 2 1 1 0#13 rfl, rfl,
           Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))⟩
  · exact ⟨_, decode_mkFluxInst .sqrt4 2 2 0 0#13 rfl, rfl,
           Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))⟩
  · exact safe_mkConst4 3 0x03C0#13 (by decide)
  · exact safe_mkBin4 .sub 0 2 3
  · exact safe_mkStoreOut 0

private theorem defaultSpatialFluxV2Words_eval_isSome :
    (evalFluxV2GeomStream defaultSpatialFluxV2Words).isSome = true := by
  decide

private theorem fExpr_suS_le_four_of_size_le_16 (fe : FExpr) (hSz : fe.size ≤ 16) :
    fe.suS [] ≤ 4 := by
  have hLeaves := (fLeaves_le_eight_of_size_le_16 fe hSz).1
  have hW := fSuWeight_le_two_leaves [] fe
  by_cases h0 : fe.suS [] = 0
  · omega
  · have hPow := pow_suS_le_fSuWeight [] fe (by omega)
    have hBound : 2 ^ fe.suS [] ≤ 16 := by omega
    by_cases h5 : 5 ≤ fe.suS []
    · have hGe32 : 32 ≤ 2 ^ fe.suS [] :=
        Nat.le_trans (by decide : 32 ≤ 2 ^ 5) (Nat.pow_le_pow_right (by decide : 0 < 2) h5)
      omega
    · omega

private theorem rvsdgToFExpr_expr_spec (r : RvsdgNode) (hPure : isPureFieldExprRvsdg r = true) :
    ∃ fe : FExpr,
      rvsdgToFExpr r = some fe ∧
      fe.wf ∧
      (∀ id, fe.usesVar id = false) ∧
      (∀ id, fe ≠ .lvar id) ∧
      fe.size ≤ r.nodeCount ∧
      ∀ envBase, evalFieldRvsdgGeom envBase r = some (fe.eval envBase (fun _ => 0#32)) := by
  suffices hMain : ∀ n r, r.nodeCount ≤ n → isPureFieldExprRvsdg r = true →
      ∃ fe : FExpr,
        rvsdgToFExpr r = some fe ∧ fe.wf ∧ (∀ id, fe.usesVar id = false) ∧ (∀ id, fe ≠ .lvar id) ∧
        fe.size ≤ r.nodeCount ∧
        ∀ envBase, evalFieldRvsdgGeom envBase r = some (fe.eval envBase (fun _ => 0#32)) from
    hMain r.nodeCount r (Nat.le_refl _) hPure
  intro n
  induction n with
  | zero => intro r hr; cases r <;> simp [RvsdgNode.nodeCount] at hr
  | succ n ih =>
    intro r hr hPure
    cases r with
    | simple op args =>
      cases op with
      | litF12 imm =>
        simp only [isPureFieldExprRvsdg, Bool.and_eq_true] at hPure
        cases args with
        | nil =>
          refine ⟨.lit imm, by simp [rvsdgToFExpr, hPure.1], hPure.1, (fun _ => rfl),
                  (fun _ h => by cases h), by simp [FExpr.size, RvsdgNode.nodeCount, rvsdgListNodeCount],
                  (fun envBase => by simp [evalFieldRvsdgGeom, FExpr.eval, hPure.1])⟩
        | cons _ _ => cases hPure.2
      | param idx =>
        simp only [isPureFieldExprRvsdg, Bool.and_eq_true, decide_eq_true_eq] at hPure
        cases args with
        | nil =>
          refine ⟨.param idx, by simp [rvsdgToFExpr, hPure.1], by simp [FExpr.wf]; omega,
                  (fun _ => rfl), (fun _ h => by cases h),
                  by simp [FExpr.size, RvsdgNode.nodeCount, rvsdgListNodeCount],
                  (fun envBase => by simp [evalFieldRvsdgGeom, FExpr.eval, hPure.1])⟩
        | cons _ _ => cases hPure.2
      | prim pop =>
        cases pop with
        | addF32 =>
          cases args with
          | nil => simp [isPureFieldExprRvsdg] at hPure
          | cons a tl => cases tl with
            | nil => simp [isPureFieldExprRvsdg] at hPure
            | cons b tl2 => cases tl2 with
              | cons _ _ => simp [isPureFieldExprRvsdg] at hPure
              | nil =>
                simp only [isPureFieldExprRvsdg, isPureFieldExprList, Bool.and_eq_true] at hPure
                simp only [RvsdgNode.nodeCount, rvsdgListNodeCount] at hr
                rcases ih a (by omega) hPure.2.1 with ⟨fa, hfa, hwfA, hnoVarA, _, hszA, hevA⟩
                rcases ih b (by omega) hPure.2.2.1 with ⟨fb, hfb, hwfB, hnoVarB, _, hszB, hevB⟩
                exact ⟨.bin .add fa fb, by simp [rvsdgToFExpr, hfa, hfb], ⟨hwfA, hwfB⟩,
                  (fun id => by simp [FExpr.usesVar, hnoVarA id, hnoVarB id]), (fun _ h => by cases h),
                  (by simp [FExpr.size, RvsdgNode.nodeCount, rvsdgListNodeCount]; omega),
                  (fun envBase => by simp [evalFieldRvsdgGeom, FExpr.eval, FBinOp.eval, hevA, hevB])⟩
        | subF32 =>
          cases args with
          | nil => simp [isPureFieldExprRvsdg] at hPure
          | cons a tl => cases tl with
            | nil => simp [isPureFieldExprRvsdg] at hPure
            | cons b tl2 => cases tl2 with
              | cons _ _ => simp [isPureFieldExprRvsdg] at hPure
              | nil =>
                simp only [isPureFieldExprRvsdg, isPureFieldExprList, Bool.and_eq_true] at hPure
                simp only [RvsdgNode.nodeCount, rvsdgListNodeCount] at hr
                rcases ih a (by omega) hPure.2.1 with ⟨fa, hfa, hwfA, hnoVarA, _, hszA, hevA⟩
                rcases ih b (by omega) hPure.2.2.1 with ⟨fb, hfb, hwfB, hnoVarB, _, hszB, hevB⟩
                exact ⟨.bin .sub fa fb, by simp [rvsdgToFExpr, hfa, hfb], ⟨hwfA, hwfB⟩,
                  (fun id => by simp [FExpr.usesVar, hnoVarA id, hnoVarB id]), (fun _ h => by cases h),
                  (by simp [FExpr.size, RvsdgNode.nodeCount, rvsdgListNodeCount]; omega),
                  (fun envBase => by simp [evalFieldRvsdgGeom, FExpr.eval, FBinOp.eval, hevA, hevB])⟩
        | mulF32 =>
          cases args with
          | nil => simp [isPureFieldExprRvsdg] at hPure
          | cons a tl => cases tl with
            | nil => simp [isPureFieldExprRvsdg] at hPure
            | cons b tl2 => cases tl2 with
              | cons _ _ => simp [isPureFieldExprRvsdg] at hPure
              | nil =>
                simp only [isPureFieldExprRvsdg, isPureFieldExprList, Bool.and_eq_true] at hPure
                simp only [RvsdgNode.nodeCount, rvsdgListNodeCount] at hr
                rcases ih a (by omega) hPure.2.1 with ⟨fa, hfa, hwfA, hnoVarA, _, hszA, hevA⟩
                rcases ih b (by omega) hPure.2.2.1 with ⟨fb, hfb, hwfB, hnoVarB, _, hszB, hevB⟩
                exact ⟨.bin .mul fa fb, by simp [rvsdgToFExpr, hfa, hfb], ⟨hwfA, hwfB⟩,
                  (fun id => by simp [FExpr.usesVar, hnoVarA id, hnoVarB id]), (fun _ h => by cases h),
                  (by simp [FExpr.size, RvsdgNode.nodeCount, rvsdgListNodeCount]; omega),
                  (fun envBase => by simp [evalFieldRvsdgGeom, FExpr.eval, FBinOp.eval, hevA, hevB])⟩
        | minF32 =>
          cases args with
          | nil => simp [isPureFieldExprRvsdg] at hPure
          | cons a tl => cases tl with
            | nil => simp [isPureFieldExprRvsdg] at hPure
            | cons b tl2 => cases tl2 with
              | cons _ _ => simp [isPureFieldExprRvsdg] at hPure
              | nil =>
                simp only [isPureFieldExprRvsdg, isPureFieldExprList, Bool.and_eq_true] at hPure
                simp only [RvsdgNode.nodeCount, rvsdgListNodeCount] at hr
                rcases ih a (by omega) hPure.2.1 with ⟨fa, hfa, hwfA, hnoVarA, _, hszA, hevA⟩
                rcases ih b (by omega) hPure.2.2.1 with ⟨fb, hfb, hwfB, hnoVarB, _, hszB, hevB⟩
                exact ⟨.bin .min fa fb, by simp [rvsdgToFExpr, hfa, hfb], ⟨hwfA, hwfB⟩,
                  (fun id => by simp [FExpr.usesVar, hnoVarA id, hnoVarB id]), (fun _ h => by cases h),
                  (by simp [FExpr.size, RvsdgNode.nodeCount, rvsdgListNodeCount]; omega),
                  (fun envBase => by simp [evalFieldRvsdgGeom, FExpr.eval, FBinOp.eval, hevA, hevB])⟩
        | addI64 | subI64 | mulI64 | minI64 | maxI64 | addU32 | subU32 | mulU32
        | maxF32 | absF32 | sqrtF32 | norm3F32 | sminF32 | polarWaveF32
        | eqOp | ltI64 | leI64 | andBool | orBool | notBool
        | slp4SumI64 | slp4MinI64 | slp4MaxI64 => simp [isPureFieldExprRvsdg] at hPure
      | litI64 _ | litU32 _ | litBool _ | litEnum _ | mkStruct | proj _
      | simLoad _ | simStore _ | outboxEmit _ | letIn _ | seq => simp [isPureFieldExprRvsdg] at hPure
    | gamma _ _ _ | theta _ _ _ _ _ | lambda _ _ _ _ => simp [isPureFieldExprRvsdg] at hPure

private theorem rvsdgToFExpr_pure_spec (r : RvsdgNode) (hPure : isPureFieldRvsdg r = true) :
    ∃ fe : FExpr,
      rvsdgToFExpr r = some fe ∧
      fe.wf ∧
      (∀ id, fe.usesVar id = false) ∧
      (∀ id, fe ≠ .lvar id) ∧
      fe.size ≤ r.nodeCount ∧
      ∀ envBase, evalFieldRvsdgGeom envBase r = some (fe.eval envBase (fun _ => 0#32)) := by
  unfold isPureFieldRvsdg at hPure
  simp only [Bool.and_eq_true] at hPure
  cases r with
  | lambda _ _ _ body =>
    rcases rvsdgToFExpr_expr_spec body hPure.2 with ⟨fe, hfe, hwf, hnv, hnl, hsz, hev⟩
    exact ⟨fe, hfe, hwf, hnv, hnl, by simp only [RvsdgNode.nodeCount]; omega, hev⟩
  | simple op args => exact rvsdgToFExpr_expr_spec (.simple op args) hPure.2
  | gamma _ _ _ | theta _ _ _ _ _ => cases hPure.2

private theorem free8_lt : ∀ f ∈ ([0, 1, 2, 3, 4, 5, 6, 7] : List Nat), f < 8 := by
  intro f hf; simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private theorem free8_nodup : ([0, 1, 2, 3, 4, 5, 6, 7] : List Nat).Nodup := by decide

private theorem compileRvsdgToFluxV2Words_valid (r : RvsdgNode) :
    let ws := compileRvsdgToFluxV2Words r
    2 ≤ ws.length ∧
    ws.length ≤ maxTraceVmProgOps ∧
    (∀ w ∈ ws, SafeFieldWord w) ∧
    (evalFluxV2GeomStream ws).isSome = true := by
  dsimp only
  unfold compileRvsdgToFluxV2Words
  by_cases hCond : (isPureFieldRvsdg r && decide (r.nodeCount ≤ 16)) = true
  · simp only [hCond, ↓reduceIte]
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hCond
    rcases rvsdgToFExpr_pure_spec r hCond.1 with ⟨fe, hfe, hwf, hnv, hnl, hsz, _⟩
    rw [hfe]; dsimp only
    have hFeSz : fe.size ≤ 16 := Nat.le_trans hsz hCond.2
    have hSu : fe.suS [] ≤ ([0, 1, 2, 3, 4, 5, 6, 7] : List Nat).length :=
      Nat.le_trans (fExpr_suS_le_four_of_size_le_16 fe hFeSz) (by decide)
    rcases compileNoClobber_complete [] [0, 1, 2, 3, 4, 5, 6, 7] fe
        (fun id hid => by rw [hnv id] at hid; cases hid) hSu with ⟨rOut, ws, hComp, hLen⟩
    rw [hComp]; dsimp only
    rcases compileNoClobber_sound 0#32 (fun _ => 0#32) [] [0, 1, 2, 3, 4, 5, 6, 7] fe rOut ws
        (fun _ h => by cases h) free8_lt free8_nodup (fun _ h => by cases h) hwf hComp with
      ⟨hrLt, hEmpty, _, hSafeWs, hEvalWs⟩
    have hWsNe : ws ≠ [] := fun h => by rcases hEmpty h with ⟨_, hm⟩; cases hm
    have hWsPos : 1 ≤ ws.length := by cases ws with | nil => exact absurd rfl hWsNe | cons _ _ => simp
    have hFullGe2 : 2 ≤ (ws ++ [mkStoreOut rOut]).length := by simp; omega
    have hFullLe : (ws ++ [mkStoreOut rOut]).length ≤ maxTraceVmProgOps := by
      simp only [List.length_append, List.length_singleton, maxTraceVmProgOps]; omega
    have hIf : (decide ((ws ++ [mkStoreOut rOut]).length ≤ maxTraceVmProgOps) &&
                decide ((ws ++ [mkStoreOut rOut]).length ≥ 2)) = true := by
      simp only [Bool.and_eq_true, decide_eq_true_eq]; exact ⟨hFullLe, hFullGe2⟩
    simp only [hIf, ↓reduceIte]
    refine ⟨hFullGe2, hFullLe, ?_, ?_⟩
    · intro w hw
      simp only [List.mem_append, List.mem_singleton] at hw
      rcases hw with hw | rfl
      · exact hSafeWs w hw
      · exact safe_mkStoreOut rOut
    · unfold evalFluxV2GeomStream evalFluxV2GeomStreamAt
      simp only [List.foldl_append, List.foldl_cons, List.foldl_nil]
      rw [step_mkStoreOut 2654435769#32 _ rOut hrLt]
      rfl
  · have hCondF : (isPureFieldRvsdg r && decide (r.nodeCount ≤ 16)) = false := Bool.eq_false_iff.mpr hCond
    simp only [hCondF, Bool.false_eq_true, ↓reduceIte]
    exact ⟨by decide, by decide, defaultSpatialFluxV2Words_safe, defaultSpatialFluxV2Words_eval_isSome⟩

theorem emitWreelFieldRefines_proof (sid : UInt32) (r : RvsdgNode) (art : LoweredArtifactV2)
    (envBase fieldOut : BitVec 32)
    (hPure : isPureFieldRvsdg r = true) (hCnt : r.nodeCount ≤ 16)
    (hEmit : emitRvsdgToWreel sid r = some art)
    (hField : evalFieldRvsdgGeom envBase r = some fieldOut) :
    evalFluxV2GeomStreamAt envBase (flattenFluxV2Region art.fluxRegion) =
      some (wgslCanonicalizeZero32 fieldOut) := by
  have hWf : r.wellFormed = true := (Bool.and_eq_true _ _ ▸ hPure).1
  unfold emitRvsdgToWreel at hEmit
  simp only [hWf, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hEmit
  subst hEmit
  dsimp only [packageSignedWreelV2, flattenFluxV2Region]
  unfold compileRvsdgToFluxV2Words
  have hCond : (isPureFieldRvsdg r && decide (r.nodeCount ≤ 16)) = true := by simp [hPure, hCnt]
  simp only [hCond, ↓reduceIte]
  rcases rvsdgToFExpr_pure_spec r hPure with ⟨fe, hfe, hwf, hnv, _, hsz, hev⟩
  rw [hfe]; dsimp only
  have hFieldEq : fieldOut = fe.eval envBase (fun _ => 0#32) := by
    have h1 := hev envBase; rw [hField] at h1; exact Option.some.inj h1
  subst hFieldEq
  have hFeSz : fe.size ≤ 16 := Nat.le_trans hsz hCnt
  have hSu : fe.suS [] ≤ ([0, 1, 2, 3, 4, 5, 6, 7] : List Nat).length :=
    Nat.le_trans (fExpr_suS_le_four_of_size_le_16 fe hFeSz) (by decide)
  rcases compileNoClobber_complete [] [0, 1, 2, 3, 4, 5, 6, 7] fe
      (fun id hid => by rw [hnv id] at hid; cases hid) hSu with ⟨rOut, ws, hComp, hLen⟩
  rw [hComp]; dsimp only
  rcases compileNoClobber_sound envBase (fun _ => 0#32) [] [0, 1, 2, 3, 4, 5, 6, 7] fe rOut ws
      (fun _ h => by cases h) free8_lt free8_nodup (fun _ h => by cases h) hwf hComp with
    ⟨hrLt, hEmpty, _, _, hEvalWs⟩
  have hWsNe : ws ≠ [] := fun h => by rcases hEmpty h with ⟨_, hm⟩; cases hm
  have hWsPos : 1 ≤ ws.length := by cases ws with | nil => exact absurd rfl hWsNe | cons _ _ => simp
  have hFullGe2 : 2 ≤ (ws ++ [mkStoreOut rOut]).length := by simp; omega
  have hFullLe : (ws ++ [mkStoreOut rOut]).length ≤ maxTraceVmProgOps := by
    simp only [List.length_append, List.length_singleton, maxTraceVmProgOps]; omega
  have hIf : (decide ((ws ++ [mkStoreOut rOut]).length ≤ maxTraceVmProgOps) &&
              decide ((ws ++ [mkStoreOut rOut]).length ≥ 2)) = true := by
    simp only [Bool.and_eq_true, decide_eq_true_eq]; exact ⟨hFullLe, hFullGe2⟩
  simp only [hIf, ↓reduceIte]
  unfold evalFluxV2GeomStreamAt
  simp only [List.foldl_append, List.foldl_cons, List.foldl_nil]
  rw [step_mkStoreOut envBase _ rOut hrLt]
  have hRegs0 : RegsMatch (fun _ => 0#32) [] (fun _ => 0#32) := fun _ h => by cases h
  have hRegOut := (hEvalWs { regs := fun _ => 0#32, outVal := none } hRegs0).2.1
  rw [hRegOut]

-- ============================================================================
-- Section 2: Sandboxed Core WASM 2.0 AOT Codegen Verification & Refinement
-- ============================================================================

private theorem simData_implies_read (off : Nat) (h : simDataAccessValid off 4 = true) :
    simReadAccessValid off 4 = true := by
  unfold simDataAccessValid simReadAccessValid simOutboxRelBase simOutboxAbsBase at *
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h ⊢
  have hSB : canonicalEpoch2Layout.simBase = 0x040000 := rfl
  have hSN : canonicalEpoch2Layout.simBytes = 262144 := rfl
  omega

private theorem simOutbox_implies_read (off : Nat) (h : simOutboxAccessValid off 4 = true) :
    simReadAccessValid off 4 = true := by
  unfold simOutboxAccessValid simReadAccessValid at *
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h ⊢
  omega

private theorem simRead_off_le_262140 (off : Nat) (h : simReadAccessValid off 4 = true) :
    off ≤ 262140 := by
  unfold simReadAccessValid at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  have hSN : canonicalEpoch2Layout.simBytes = 262144 := rfl
  omega

private theorem memAccessInBounds_simBase (off : Nat) (h : simReadAccessValid off 4 = true) :
    memAccessInBounds (BitVec.ofNat 32 off).toNat canonicalEpoch2Layout.simBase 4 = true := by
  have hLe := simRead_off_le_262140 off h
  have hNat : (BitVec.ofNat 32 off).toNat = off := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : off < 2 ^ 32)]
  unfold memAccessInBounds
  rw [hNat]
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  have hSB : canonicalEpoch2Layout.simBase = 0x040000 := rfl
  have hMem : epoch2FixedMemBytes = 4194304 := rfl
  omega

private theorem lookupRvsdgLoc_lt (env : List (Nat × Nat)) (nl : Nat)
    (hEnv : ∀ p ∈ env, p.2 < nl) (k idx : Nat)
    (hLk : lookupRvsdgLoc env k = some idx) : idx < nl := by
  induction env with
  | nil => cases hLk
  | cons hd tl ih =>
    unfold lookupRvsdgLoc at hLk
    by_cases heq : (hd.1 == k) = true
    · simp only [heq, ↓reduceIte, Option.some.injEq] at hLk
      subst hLk; exact hEnv hd (List.mem_cons_self ..)
    · simp only [heq] at hLk
      exact ih (fun p hp => hEnv p (List.mem_cons_of_mem _ hp)) hLk

private theorem checkInstListV2_append (memLim : Nat) (types : List WasmFuncType) (funcs : List WasmFunc)
    (locals : List WasmValType) (labels : List (List WasmValType))
    (a b : List WasmInst) (s0 s1 : PolyStack)
    (ha : checkInstListV2 memLim types funcs locals labels a s0 = some s1) :
    checkInstListV2 memLim types funcs locals labels (a ++ b) s0 =
      checkInstListV2 memLim types funcs locals labels b s1 := by
  induction a generalizing s0 with
  | nil =>
    simp only [List.nil_append, checkInstListV2, Option.some.injEq] at ha ⊢
    rw [ha]
  | cons i rest ih =>
    simp only [List.cons_append, checkInstListV2] at ha ⊢
    cases hStep : checkInstV2 memLim types funcs locals labels i s0 with
    | none => rw [hStep] at ha; cases ha
    | some sm =>
      rw [hStep] at ha; dsimp only at ha ⊢
      exact ih sm ha

private theorem encAotSimInsts_append (a b : List AotSimInst) :
    encAotSimInsts (a ++ b) = encAotSimInsts a ++ encAotSimInsts b := by
  induction a with
  | nil => rfl
  | cons x xs ih => simp [encAotSimInsts, ih, List.append_assoc]

private theorem encAotSimInst_len_le (i : AotSimInst) : (encAotSimInst i).length ≤ 11 := by
  cases i <;> simp [encAotSimInst, encUleb32Fixed, encSleb32Fixed]

private theorem encAotSimInsts_len_le_11 (is : List AotSimInst) :
    (encAotSimInsts is).length ≤ 11 * is.length := by
  induction is with
  | nil => simp [encAotSimInsts]
  | cons i rest ih =>
    simp only [encAotSimInsts, List.length_append, List.length_cons]
    have := encAotSimInst_len_le i; omega

private theorem compileRvsdgAotExpr_valid (r : RvsdgNode) (env : List (Nat × Nat))
    (nl tot : Nat) (hNlLe : nl ≤ tot) (hEnv : ∀ p ∈ env, p.2 < nl)
    (hExpr : isAotTickExprRvsdg r = true) :
    ∃ is : List AotSimInst,
      compileRvsdgAotExpr env r = some is ∧
      is.length ≤ 2 * r.nodeCount ∧
      (∀ i ∈ is, match i with | .localGet k | .localSet k => k < tot | _ => True) ∧
      ∀ (types : List WasmFuncType) (funcs : List WasmFunc) (labels : List (List WasmValType))
        (stk : List (Option WasmValType)),
        checkInstListV2 epoch2FixedMemBytes types funcs (List.replicate tot .i32) labels
          (is.map AotSimInst.toWasmInst) { vals := stk, unr := false } =
          some { vals := some .i32 :: stk, unr := false } := by
  suffices hMain : ∀ n r, r.nodeCount ≤ n → isAotTickExprRvsdg r = true →
      ∃ is : List AotSimInst,
        compileRvsdgAotExpr env r = some is ∧ is.length ≤ 2 * r.nodeCount ∧
        (∀ i ∈ is, match i with | .localGet k | .localSet k => k < tot | _ => True) ∧
        ∀ (types : List WasmFuncType) (funcs : List WasmFunc) (labels : List (List WasmValType))
          (stk : List (Option WasmValType)),
          checkInstListV2 epoch2FixedMemBytes types funcs (List.replicate tot .i32) labels
            (is.map AotSimInst.toWasmInst) { vals := stk, unr := false } =
            some { vals := some .i32 :: stk, unr := false } from
    hMain r.nodeCount r (Nat.le_refl _) hExpr
  intro n
  induction n with
  | zero => intro r hr; cases r <;> simp [RvsdgNode.nodeCount] at hr
  | succ n ih =>
    intro r hr hExpr
    cases r with
    | simple op args =>
      cases op with
      | litU32 v =>
        simp only [isAotTickExprRvsdg] at hExpr
        cases args with
        | cons _ _ => cases hExpr
        | nil =>
          refine ⟨[.i32Const v], by simp [compileRvsdgAotExpr], by simp [RvsdgNode.nodeCount, rvsdgListNodeCount],
            (fun i hi => by simp at hi; subst hi; trivial), (fun _ _ _ _ => rfl)⟩
      | param idx =>
        simp only [isAotTickExprRvsdg] at hExpr
        cases args with
        | cons _ _ => cases hExpr
        | nil =>
          unfold compileRvsdgAotExpr; dsimp only
          cases hLk : lookupRvsdgLoc env idx with
          | none =>
            refine ⟨[.i32Const 0#32], by simp, by simp [RvsdgNode.nodeCount, rvsdgListNodeCount],
              (fun i hi => by simp at hi; subst hi; trivial), (fun _ _ _ _ => rfl)⟩
          | some loc =>
            have hLocLt : loc < tot := Nat.lt_of_lt_of_le (lookupRvsdgLoc_lt env nl hEnv idx loc hLk) hNlLe
            refine ⟨[.localGet loc], by simp, by simp [RvsdgNode.nodeCount, rvsdgListNodeCount],
              (fun i hi => by simp at hi; subst hi; exact hLocLt),
              (fun _ _ _ stk => by
                simp only [List.map_cons, List.map_nil, AotSimInst.toWasmInst, checkInstListV2, checkInstV2]
                have hGet : (List.replicate tot WasmValType.i32)[loc]? = some .i32 := by
                  rw [List.getElem?_replicate]; simp [hLocLt]
                rw [hGet]; rfl)⟩
      | simLoad off =>
        simp only [isAotTickExprRvsdg, Bool.and_eq_true] at hExpr
        cases args with
        | cons _ _ => cases hExpr.1
        | nil =>
          refine ⟨[.i32Const (BitVec.ofNat 32 off), .i32LoadSim],
            by simp [compileRvsdgAotExpr, hExpr.2], by simp [RvsdgNode.nodeCount, rvsdgListNodeCount],
            (fun i hi => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hi; rcases hi with rfl | rfl <;> trivial),
            (fun _ _ _ _ => rfl)⟩
      | prim pop =>
        cases pop with
        | addU32 =>
          cases args with
          | nil => simp [isAotTickExprRvsdg] at hExpr
          | cons a tl => cases tl with
            | nil => simp [isAotTickExprRvsdg] at hExpr
            | cons b tl2 => cases tl2 with
              | cons _ _ => simp [isAotTickExprRvsdg] at hExpr
              | nil =>
                simp only [isAotTickExprRvsdg, isAotTickExprList, Bool.and_eq_true] at hExpr
                simp only [RvsdgNode.nodeCount, rvsdgListNodeCount] at hr
                rcases ih a (by omega) hExpr.2.1 with ⟨ia, hca, hla, hlocA, hchkA⟩
                rcases ih b (by omega) hExpr.2.2.1 with ⟨ib, hcb, hlb, hlocB, hchkB⟩
                refine ⟨ia ++ ib ++ [.i32Add], by simp [compileRvsdgAotExpr, hca, hcb], ?_, ?_, ?_⟩
                · simp only [List.length_append, List.length_singleton, RvsdgNode.nodeCount, rvsdgListNodeCount]; omega
                · intro i hi; simp only [List.mem_append, List.mem_singleton] at hi
                  rcases hi with (hi | hi) | rfl
                  · exact hlocA i hi
                  · exact hlocB i hi
                  · trivial
                · intro types funcs labels stk
                  simp only [List.map_append, List.map_cons, List.map_nil, List.append_assoc, AotSimInst.toWasmInst]
                  rw [checkInstListV2_append _ _ _ _ _ _ _ _ _ (hchkA types funcs labels stk)]
                  rw [checkInstListV2_append _ _ _ _ _ _ _ _ _ (hchkB types funcs labels (some .i32 :: stk))]; rfl
        | subU32 =>
          cases args with
          | nil => simp [isAotTickExprRvsdg] at hExpr
          | cons a tl => cases tl with
            | nil => simp [isAotTickExprRvsdg] at hExpr
            | cons b tl2 => cases tl2 with
              | cons _ _ => simp [isAotTickExprRvsdg] at hExpr
              | nil =>
                simp only [isAotTickExprRvsdg, isAotTickExprList, Bool.and_eq_true] at hExpr
                simp only [RvsdgNode.nodeCount, rvsdgListNodeCount] at hr
                rcases ih a (by omega) hExpr.2.1 with ⟨ia, hca, hla, hlocA, hchkA⟩
                rcases ih b (by omega) hExpr.2.2.1 with ⟨ib, hcb, hlb, hlocB, hchkB⟩
                refine ⟨ia ++ ib ++ [.i32Sub], by simp [compileRvsdgAotExpr, hca, hcb], ?_, ?_, ?_⟩
                · simp only [List.length_append, List.length_singleton, RvsdgNode.nodeCount, rvsdgListNodeCount]; omega
                · intro i hi; simp only [List.mem_append, List.mem_singleton] at hi
                  rcases hi with (hi | hi) | rfl
                  · exact hlocA i hi
                  · exact hlocB i hi
                  · trivial
                · intro types funcs labels stk
                  simp only [List.map_append, List.map_cons, List.map_nil, List.append_assoc, AotSimInst.toWasmInst]
                  rw [checkInstListV2_append _ _ _ _ _ _ _ _ _ (hchkA types funcs labels stk)]
                  rw [checkInstListV2_append _ _ _ _ _ _ _ _ _ (hchkB types funcs labels (some .i32 :: stk))]; rfl
        | mulU32 =>
          cases args with
          | nil => simp [isAotTickExprRvsdg] at hExpr
          | cons a tl => cases tl with
            | nil => simp [isAotTickExprRvsdg] at hExpr
            | cons b tl2 => cases tl2 with
              | cons _ _ => simp [isAotTickExprRvsdg] at hExpr
              | nil =>
                simp only [isAotTickExprRvsdg, isAotTickExprList, Bool.and_eq_true] at hExpr
                simp only [RvsdgNode.nodeCount, rvsdgListNodeCount] at hr
                rcases ih a (by omega) hExpr.2.1 with ⟨ia, hca, hla, hlocA, hchkA⟩
                rcases ih b (by omega) hExpr.2.2.1 with ⟨ib, hcb, hlb, hlocB, hchkB⟩
                refine ⟨ia ++ ib ++ [.i32Mul], by simp [compileRvsdgAotExpr, hca, hcb], ?_, ?_, ?_⟩
                · simp only [List.length_append, List.length_singleton, RvsdgNode.nodeCount, rvsdgListNodeCount]; omega
                · intro i hi; simp only [List.mem_append, List.mem_singleton] at hi
                  rcases hi with (hi | hi) | rfl
                  · exact hlocA i hi
                  · exact hlocB i hi
                  · trivial
                · intro types funcs labels stk
                  simp only [List.map_append, List.map_cons, List.map_nil, List.append_assoc, AotSimInst.toWasmInst]
                  rw [checkInstListV2_append _ _ _ _ _ _ _ _ _ (hchkA types funcs labels stk)]
                  rw [checkInstListV2_append _ _ _ _ _ _ _ _ _ (hchkB types funcs labels (some .i32 :: stk))]; rfl
        | addI64 | subI64 | mulI64 | minI64 | maxI64 | addF32 | subF32 | mulF32
        | minF32 | maxF32 | absF32 | sqrtF32 | norm3F32 | sminF32 | polarWaveF32
        | eqOp | ltI64 | leI64 | andBool | orBool | notBool
        | slp4SumI64 | slp4MinI64 | slp4MaxI64 => simp [isAotTickExprRvsdg] at hExpr
      | litI64 _ | litF12 _ | litBool _ | litEnum _ | mkStruct | proj _
      | simStore _ | outboxEmit _ | letIn _ | seq => simp [isAotTickExprRvsdg] at hExpr
    | gamma _ _ _ | theta _ _ _ _ _ | lambda _ _ _ _ => simp [isAotTickExprRvsdg] at hExpr

private theorem compileRvsdgAotBody_valid (r : RvsdgNode) (env : List (Nat × Nat)) (nl : Nat)
    (hEnv : ∀ p ∈ env, p.2 < nl) (hBody : isAotTickBodyRvsdg r = true) :
    ∃ (tot : Nat) (is : List AotSimInst),
      compileRvsdgAotBody env nl r = some (tot, is) ∧
      nl ≤ tot ∧
      tot - nl ≤ r.nodeCount ∧
      is.length ≤ 2 * r.nodeCount ∧
      (∀ i ∈ is, match i with | .localGet k | .localSet k => k < tot | _ => True) ∧
      ∀ (types : List WasmFuncType) (funcs : List WasmFunc) (labels : List (List WasmValType)),
        checkInstListV2 epoch2FixedMemBytes types funcs (List.replicate tot .i32) labels
          (is.map AotSimInst.toWasmInst) { vals := [], unr := false } =
          some { vals := [some .i32], unr := false } := by
  suffices hMain : ∀ n r env nl, r.nodeCount ≤ n → (∀ p ∈ env, p.2 < nl) → isAotTickBodyRvsdg r = true →
      ∃ (tot : Nat) (is : List AotSimInst),
        compileRvsdgAotBody env nl r = some (tot, is) ∧ nl ≤ tot ∧ tot - nl ≤ r.nodeCount ∧
        is.length ≤ 2 * r.nodeCount ∧
        (∀ i ∈ is, match i with | .localGet k | .localSet k => k < tot | _ => True) ∧
        ∀ (types : List WasmFuncType) (funcs : List WasmFunc) (labels : List (List WasmValType)),
          checkInstListV2 epoch2FixedMemBytes types funcs (List.replicate tot .i32) labels
            (is.map AotSimInst.toWasmInst) { vals := [], unr := false } =
            some { vals := [some .i32], unr := false } from
    hMain r.nodeCount r env nl (Nat.le_refl _) hEnv hBody
  intro n
  induction n with
  | zero => intro r _ _ hr; cases r <;> simp [RvsdgNode.nodeCount] at hr
  | succ n ih =>
    intro r env nl hr hEnv hBody
    cases r with
    | lambda _ _ _ body =>
      simp only [isAotTickBodyRvsdg] at hBody
      simp only [RvsdgNode.nodeCount] at hr
      rcases ih body env nl (by omega) hEnv hBody with ⟨tot, is, hc, hle, hdt, hlen, hloc, hchk⟩
      exact ⟨tot, is, hc, hle, by simp only [RvsdgNode.nodeCount]; omega,
             by simp only [RvsdgNode.nodeCount]; omega, hloc, hchk⟩
    | simple op args =>
      cases op with
      | letIn varIdx =>
        cases args with
        | nil => simp [isAotTickBodyRvsdg] at hBody
        | cons rhs tl => cases tl with
          | nil => simp [isAotTickBodyRvsdg] at hBody
          | cons body tl2 => cases tl2 with
            | cons _ _ => simp [isAotTickBodyRvsdg] at hBody
            | nil =>
              simp only [isAotTickBodyRvsdg, Bool.and_eq_true] at hBody
              simp only [RvsdgNode.nodeCount, rvsdgListNodeCount] at hr
              have hEnv1 : ∀ p ∈ ((varIdx, nl) :: env), p.2 < nl + 1 := by
                intro p hp; rcases List.mem_cons.mp hp with rfl | hp'
                · omega
                · have := hEnv p hp'; omega
              rcases ih body ((varIdx, nl) :: env) (nl + 1) (by omega) hEnv1 hBody.2 with
                ⟨tot, ib, hcb, hleB, hdtB, hlenB, hlocB, hchkB⟩
              rcases compileRvsdgAotExpr_valid rhs env nl tot (by omega) hEnv hBody.1 with
                ⟨ir, hcr, hlenR, hlocR, hchkR⟩
              refine ⟨tot, ir ++ [.localSet nl] ++ ib, by simp [compileRvsdgAotBody, hcr, hcb],
                by omega, by simp only [RvsdgNode.nodeCount, rvsdgListNodeCount]; omega,
                by simp only [List.length_append, List.length_singleton, RvsdgNode.nodeCount, rvsdgListNodeCount]; omega,
                (fun i hi => by
                  simp only [List.mem_append, List.mem_singleton] at hi
                  rcases hi with (hi | rfl) | hi
                  · exact hlocR i hi
                  · omega
                  · exact hlocB i hi),
                (fun types funcs labels => by
                  simp only [List.map_append, List.map_cons, List.map_nil, List.append_assoc, AotSimInst.toWasmInst]
                  rw [checkInstListV2_append _ _ _ _ _ _ _ _ _ (hchkR types funcs labels [])]
                  have hSet : checkInstListV2 epoch2FixedMemBytes types funcs (List.replicate tot .i32) labels
                      [.localSet nl] { vals := [some .i32], unr := false } = some { vals := [], unr := false } := by
                    simp only [checkInstListV2, checkInstV2]
                    have hGet : (List.replicate tot WasmValType.i32)[nl]? = some .i32 := by
                      rw [List.getElem?_replicate]; simp [show nl < tot by omega]
                    rw [hGet]; rfl
                  rw [checkInstListV2_append _ _ _ _ _ _ _ _ _ hSet]
                  exact hchkB types funcs labels)⟩
      | seq =>
        cases args with
        | nil => simp [isAotTickBodyRvsdg] at hBody
        | cons fst tl => cases tl with
          | nil => simp [isAotTickBodyRvsdg] at hBody
          | cons rest tl2 => cases tl2 with
            | cons _ _ => simp [isAotTickBodyRvsdg] at hBody
            | nil =>
              cases fst with
              | gamma _ _ _ | theta _ _ _ _ _ | lambda _ _ _ _ => simp [isAotTickBodyRvsdg] at hBody
              | simple opS sargs =>
                cases sargs with
                | nil => simp [isAotTickBodyRvsdg] at hBody
                | cons val stl => cases stl with
                  | cons _ _ => simp [isAotTickBodyRvsdg] at hBody
                  | nil =>
                    cases opS with
                    | simStore off | outboxEmit off =>
                      simp only [isAotTickBodyRvsdg, Bool.and_eq_true] at hBody
                      simp only [RvsdgNode.nodeCount, rvsdgListNodeCount] at hr
                      rcases ih rest env nl (by omega) hEnv hBody.2 with
                        ⟨tot, ir, hcr, hleR, hdtR, hlenR, hlocR, hchkR⟩
                      rcases compileRvsdgAotExpr_valid val env nl tot hleR hEnv hBody.1.2 with
                        ⟨iv, hcv, hlenV, hlocV, hchkV⟩
                      refine ⟨tot, [.i32Const (BitVec.ofNat 32 off)] ++ iv ++ [.i32StoreSim] ++ ir,
                        by simp [compileRvsdgAotBody, hBody.1.1, hcv, hcr],
                        hleR, by simp only [RvsdgNode.nodeCount, rvsdgListNodeCount]; omega,
                        by simp only [List.length_append, List.length_singleton, RvsdgNode.nodeCount, rvsdgListNodeCount]; omega,
                        (fun i hi => by
                          simp only [List.mem_append, List.mem_singleton] at hi
                          rcases hi with ((rfl | hi) | rfl) | hi
                          · trivial
                          · exact hlocV i hi
                          · trivial
                          · exact hlocR i hi),
                        (fun types funcs labels => by
                          simp only [List.map_append, List.map_cons, List.map_nil, List.append_assoc, AotSimInst.toWasmInst]
                          have hCst : checkInstListV2 epoch2FixedMemBytes types funcs (List.replicate tot .i32) labels
                              [.i32Const (BitVec.ofNat 32 off)] { vals := [], unr := false } =
                              some { vals := [some .i32], unr := false } := rfl
                          rw [checkInstListV2_append _ _ _ _ _ _ _ _ _ hCst]
                          rw [checkInstListV2_append _ _ _ _ _ _ _ _ _ (hchkV types funcs labels [some .i32])]
                          have hSt : checkInstListV2 epoch2FixedMemBytes types funcs (List.replicate tot .i32) labels
                              [.i32Store 2 canonicalEpoch2Layout.simBase] { vals := [some .i32, some .i32], unr := false } =
                              some { vals := [], unr := false } := rfl
                          rw [checkInstListV2_append _ _ _ _ _ _ _ _ _ hSt]
                          exact hchkR types funcs labels)⟩
                    | litI64 _ | litU32 _ | litF12 _ | litBool _ | litEnum _ | param _
                    | prim _ | mkStruct | proj _ | simLoad _ | letIn _ | seq =>
                      simp [isAotTickBodyRvsdg] at hBody
      | litU32 _ =>
        simp only [isAotTickBodyRvsdg] at hBody
        rcases compileRvsdgAotExpr_valid (.simple (.litU32 _) args) env nl nl (Nat.le_refl nl) hEnv hBody with
          ⟨ie, hce, hlenE, hlocE, hchkE⟩
        refine ⟨nl, ie, by simp [compileRvsdgAotBody, hce], Nat.le_refl nl, by omega, hlenE, hlocE,
          fun types funcs labels => hchkE types funcs labels []⟩
      | param _ =>
        simp only [isAotTickBodyRvsdg] at hBody
        rcases compileRvsdgAotExpr_valid (.simple (.param _) args) env nl nl (Nat.le_refl nl) hEnv hBody with
          ⟨ie, hce, hlenE, hlocE, hchkE⟩
        refine ⟨nl, ie, by simp [compileRvsdgAotBody, hce], Nat.le_refl nl, by omega, hlenE, hlocE,
          fun types funcs labels => hchkE types funcs labels []⟩
      | simLoad _ =>
        simp only [isAotTickBodyRvsdg] at hBody
        rcases compileRvsdgAotExpr_valid (.simple (.simLoad _) args) env nl nl (Nat.le_refl nl) hEnv hBody with
          ⟨ie, hce, hlenE, hlocE, hchkE⟩
        refine ⟨nl, ie, by simp [compileRvsdgAotBody, hce], Nat.le_refl nl, by omega, hlenE, hlocE,
          fun types funcs labels => hchkE types funcs labels []⟩
      | prim _ =>
        simp only [isAotTickBodyRvsdg] at hBody
        rcases compileRvsdgAotExpr_valid (.simple (.prim _) args) env nl nl (Nat.le_refl nl) hEnv hBody with
          ⟨ie, hce, hlenE, hlocE, hchkE⟩
        refine ⟨nl, ie, by simp [compileRvsdgAotBody, hce], Nat.le_refl nl, by omega, hlenE, hlocE,
          fun types funcs labels => hchkE types funcs labels []⟩
      | litI64 _ | litF12 _ | litBool _ | litEnum _ | mkStruct | proj _
      | simStore _ | outboxEmit _ => simp [isAotTickBodyRvsdg] at hBody
    | gamma _ _ _ | theta _ _ _ _ _ => simp [isAotTickBodyRvsdg] at hBody

-- Abstract sandbox verifier matching `aotWasmSandboxValid` over `compileRvsdgAotExpr`/`Body`.
private theorem abstract_sandbox_rvsdg_expr
    {Tag : Type} (anyTag : Tag) (constTag : BitVec 32 → Tag)
    (stepList : List Tag → Bool → List WasmInst → Option (List Tag × Bool))
    (hConst : ∀ v stk rest, stepList stk false (.i32Const v :: rest) = stepList (constTag v :: stk) false rest)
    (hLocalGet : ∀ i stk rest, stepList stk false (.localGet i :: rest) = stepList (anyTag :: stk) false rest)
    (hLoad : ∀ t stk rest, stepList (t :: stk) false (.i32Load 2 canonicalEpoch2Layout.simBase :: rest) = stepList (anyTag :: stk) false rest)
    (hAdd : ∀ t2 t1 stk rest, stepList (t2 :: t1 :: stk) false (.i32Add :: rest) = stepList (anyTag :: stk) false rest)
    (hSub : ∀ t2 t1 stk rest, stepList (t2 :: t1 :: stk) false (.i32Sub :: rest) = stepList (anyTag :: stk) false rest)
    (hMul : ∀ t2 t1 stk rest, stepList (t2 :: t1 :: stk) false (.i32Mul :: rest) = stepList (anyTag :: stk) false rest)
    (env : List (Nat × Nat)) (r : RvsdgNode) (is : List AotSimInst)
    (hComp : compileRvsdgAotExpr env r = some is) :
    ∀ stk rest, ∃ t, stepList stk false (is.map AotSimInst.toWasmInst ++ rest) = stepList (t :: stk) false rest := by
  suffices hMain : ∀ n r is, r.nodeCount ≤ n → compileRvsdgAotExpr env r = some is →
      ∀ stk rest, ∃ t, stepList stk false (is.map AotSimInst.toWasmInst ++ rest) = stepList (t :: stk) false rest from
    hMain r.nodeCount r is (Nat.le_refl _) hComp
  intro n
  induction n with
  | zero => intro r _ hr; cases r <;> simp [RvsdgNode.nodeCount] at hr
  | succ n ih =>
    intro r is hr hComp
    cases r with
    | simple op args =>
      cases op with
      | litU32 v =>
        cases args with
        | cons _ _ => simp [compileRvsdgAotExpr] at hComp
        | nil =>
          simp only [compileRvsdgAotExpr, List.isEmpty_nil, ↓reduceIte, Option.some.injEq] at hComp
          subst hComp; intro stk rest; exact ⟨constTag v, hConst v stk rest⟩
      | param idx =>
        cases args with
        | cons _ _ => simp [compileRvsdgAotExpr] at hComp
        | nil =>
          simp only [compileRvsdgAotExpr, List.isEmpty_nil, ↓reduceIte] at hComp
          cases hLk : lookupRvsdgLoc env idx with
          | none =>
            rw [hLk] at hComp; simp only [Option.some.injEq] at hComp; subst hComp
            intro stk rest; exact ⟨constTag 0#32, hConst 0#32 stk rest⟩
          | some loc =>
            rw [hLk] at hComp; simp only [Option.some.injEq] at hComp; subst hComp
            intro stk rest; exact ⟨anyTag, hLocalGet loc stk rest⟩
      | simLoad off =>
        cases args with
        | cons _ _ => simp [compileRvsdgAotExpr] at hComp
        | nil =>
          simp only [compileRvsdgAotExpr, List.isEmpty_nil, Bool.true_and] at hComp
          split at hComp
          · simp only [Option.some.injEq] at hComp; subst hComp
            intro stk rest
            simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append, AotSimInst.toWasmInst]
            rw [hConst, hLoad]; exact ⟨anyTag, rfl⟩
          · cases hComp
      | prim pop =>
        cases pop with
        | addU32 | subU32 | mulU32 =>
          cases args with
          | nil => simp [compileRvsdgAotExpr] at hComp
          | cons a tl => cases tl with
            | nil => simp [compileRvsdgAotExpr] at hComp
            | cons b tl2 => cases tl2 with
              | cons _ _ => simp [compileRvsdgAotExpr] at hComp
              | nil =>
                simp only [compileRvsdgAotExpr] at hComp
                simp only [RvsdgNode.nodeCount, rvsdgListNodeCount] at hr
                cases ha : compileRvsdgAotExpr env a with
                | none => rw [ha] at hComp; cases hComp
                | some ia =>
                  cases hb : compileRvsdgAotExpr env b with
                  | none => rw [ha, hb] at hComp; cases hComp
                  | some ib =>
                    rw [ha, hb] at hComp; simp only [Option.some.injEq] at hComp; subst hComp
                    intro stk rest
                    simp only [List.map_append, List.map_cons, List.map_nil, List.append_assoc,
                      List.cons_append, List.nil_append, AotSimInst.toWasmInst]
                    rcases ih a ia (by omega) ha stk _ with ⟨t1, h1⟩
                    rw [h1]
                    rcases ih b ib (by omega) hb (t1 :: stk) _ with ⟨t2, h2⟩
                    rw [h2]
                    first | (rw [hAdd]; exact ⟨anyTag, rfl⟩)
                          | (rw [hSub]; exact ⟨anyTag, rfl⟩)
                          | (rw [hMul]; exact ⟨anyTag, rfl⟩)
        | addI64 | subI64 | mulI64 | minI64 | maxI64 | addF32 | subF32 | mulF32
        | minF32 | maxF32 | absF32 | sqrtF32 | norm3F32 | sminF32 | polarWaveF32
        | eqOp | ltI64 | leI64 | andBool | orBool | notBool
        | slp4SumI64 | slp4MinI64 | slp4MaxI64 => simp [compileRvsdgAotExpr] at hComp
      | litI64 _ | litF12 _ | litBool _ | litEnum _ | mkStruct | proj _
      | simStore _ | outboxEmit _ | letIn _ | seq => simp [compileRvsdgAotExpr] at hComp
    | gamma _ _ _ | theta _ _ _ _ _ | lambda _ _ _ _ => simp [compileRvsdgAotExpr] at hComp

private theorem abstract_sandbox_rvsdg_body
    {Tag : Type} (anyTag : Tag) (constTag : BitVec 32 → Tag)
    (stepList : List Tag → Bool → List WasmInst → Option (List Tag × Bool))
    (hNil : ∀ stk, stepList stk false [] = some (stk, false))
    (hConst : ∀ v stk rest, stepList stk false (.i32Const v :: rest) = stepList (constTag v :: stk) false rest)
    (hLocalGet : ∀ i stk rest, stepList stk false (.localGet i :: rest) = stepList (anyTag :: stk) false rest)
    (hLocalSet : ∀ i t stk rest, stepList (t :: stk) false (.localSet i :: rest) = stepList stk false rest)
    (hLoad : ∀ t stk rest, stepList (t :: stk) false (.i32Load 2 canonicalEpoch2Layout.simBase :: rest) = stepList (anyTag :: stk) false rest)
    (hStore : ∀ off tv stk rest, simReadAccessValid off 4 = true →
      stepList (tv :: constTag (BitVec.ofNat 32 off) :: stk) false (.i32Store 2 canonicalEpoch2Layout.simBase :: rest) = stepList stk false rest)
    (hAdd : ∀ t2 t1 stk rest, stepList (t2 :: t1 :: stk) false (.i32Add :: rest) = stepList (anyTag :: stk) false rest)
    (hSub : ∀ t2 t1 stk rest, stepList (t2 :: t1 :: stk) false (.i32Sub :: rest) = stepList (anyTag :: stk) false rest)
    (hMul : ∀ t2 t1 stk rest, stepList (t2 :: t1 :: stk) false (.i32Mul :: rest) = stepList (anyTag :: stk) false rest)
    (r : RvsdgNode) (env : List (Nat × Nat)) (nl tot : Nat) (is : List AotSimInst)
    (hComp : compileRvsdgAotBody env nl r = some (tot, is)) :
    (stepList [] false (is.map AotSimInst.toWasmInst)).isSome = true := by
  suffices hMain : ∀ n r env nl tot is, r.nodeCount ≤ n →
      compileRvsdgAotBody env nl r = some (tot, is) →
      (stepList [] false (is.map AotSimInst.toWasmInst)).isSome = true from
    hMain r.nodeCount r env nl tot is (Nat.le_refl _) hComp
  intro n
  induction n with
  | zero => intro r _ _ _ _ hr; cases r <;> simp [RvsdgNode.nodeCount] at hr
  | succ n ih =>
    intro r env nl tot is hr hComp
    cases r with
    | lambda _ _ _ body =>
      simp only [RvsdgNode.nodeCount] at hr
      exact ih body env nl tot is (by omega) hComp
    | simple op args =>
      cases op with
      | letIn varIdx =>
        cases args with
        | nil => simp [compileRvsdgAotBody] at hComp
        | cons rhs tl => cases tl with
          | nil => simp [compileRvsdgAotBody] at hComp
          | cons body tl2 => cases tl2 with
            | cons _ _ => simp [compileRvsdgAotBody] at hComp
            | nil =>
              simp only [compileRvsdgAotBody] at hComp
              simp only [RvsdgNode.nodeCount, rvsdgListNodeCount] at hr
              cases hr' : compileRvsdgAotExpr env rhs with
              | none => rw [hr'] at hComp; cases hComp
              | some ir =>
                cases hb : compileRvsdgAotBody ((varIdx, nl) :: env) (nl + 1) body with
                | none => rw [hr', hb] at hComp; cases hComp
                | some pb =>
                  rcases pb with ⟨tot', ib⟩
                  rw [hr', hb] at hComp; simp only [Option.some.injEq, Prod.mk.injEq] at hComp
                  rcases hComp with ⟨rfl, rfl⟩
                  simp only [List.map_append, List.map_cons, List.map_nil, List.append_assoc,
                    List.cons_append, AotSimInst.toWasmInst]
                  rcases abstract_sandbox_rvsdg_expr anyTag constTag stepList hConst hLocalGet hLoad hAdd hSub hMul env rhs ir hr' [] _ with ⟨tr, hR⟩
                  rw [hR, hLocalSet]
                  exact ih body ((varIdx, nl) :: env) (nl + 1) tot' ib (by omega) hb
      | seq =>
        cases args with
        | nil => simp [compileRvsdgAotBody] at hComp
        | cons fst tl => cases tl with
          | nil => simp [compileRvsdgAotBody] at hComp
          | cons rest tl2 => cases tl2 with
            | cons _ _ => simp [compileRvsdgAotBody] at hComp
            | nil =>
              cases fst with
              | gamma _ _ _ | theta _ _ _ _ _ | lambda _ _ _ _ => simp [compileRvsdgAotBody] at hComp
              | simple opS sargs =>
                cases sargs with
                | nil => simp [compileRvsdgAotBody] at hComp
                | cons val stl => cases stl with
                  | cons _ _ => simp [compileRvsdgAotBody] at hComp
                  | nil =>
                    simp only [RvsdgNode.nodeCount, rvsdgListNodeCount] at hr
                    cases opS with
                    | simStore off =>
                      simp only [compileRvsdgAotBody] at hComp
                      by_cases hOk : simDataAccessValid off 4 = true
                      · simp only [hOk, ↓reduceIte] at hComp
                        cases hv : compileRvsdgAotExpr env val with
                        | none => rw [hv] at hComp; cases hComp
                        | some iv =>
                          cases hrb : compileRvsdgAotBody env nl rest with
                          | none => rw [hv, hrb] at hComp; cases hComp
                          | some pr =>
                            rcases pr with ⟨tot', irest⟩
                            rw [hv, hrb] at hComp; simp only [Option.some.injEq, Prod.mk.injEq] at hComp
                            rcases hComp with ⟨rfl, rfl⟩
                            simp only [List.map_append, List.map_cons, List.append_assoc,
                              List.cons_append, List.nil_append, AotSimInst.toWasmInst]
                            rw [hConst]
                            rcases abstract_sandbox_rvsdg_expr anyTag constTag stepList hConst hLocalGet hLoad hAdd hSub hMul env val iv hv
                              [constTag (BitVec.ofNat 32 off)] _ with ⟨tv, hV⟩
                            rw [hV, hStore off tv [] _ (simData_implies_read off hOk)]
                            exact ih rest env nl tot' irest (by omega) hrb
                      · simp [hOk] at hComp
                    | outboxEmit off =>
                      simp only [compileRvsdgAotBody] at hComp
                      by_cases hOk : simOutboxAccessValid off 4 = true
                      · simp only [hOk, ↓reduceIte] at hComp
                        cases hv : compileRvsdgAotExpr env val with
                        | none => rw [hv] at hComp; cases hComp
                        | some iv =>
                          cases hrb : compileRvsdgAotBody env nl rest with
                          | none => rw [hv, hrb] at hComp; cases hComp
                          | some pr =>
                            rcases pr with ⟨tot', irest⟩
                            rw [hv, hrb] at hComp; simp only [Option.some.injEq, Prod.mk.injEq] at hComp
                            rcases hComp with ⟨rfl, rfl⟩
                            simp only [List.map_append, List.map_cons, List.append_assoc,
                              List.cons_append, List.nil_append, AotSimInst.toWasmInst]
                            rw [hConst]
                            rcases abstract_sandbox_rvsdg_expr anyTag constTag stepList hConst hLocalGet hLoad hAdd hSub hMul env val iv hv
                              [constTag (BitVec.ofNat 32 off)] _ with ⟨tv, hV⟩
                            rw [hV, hStore off tv [] _ (simOutbox_implies_read off hOk)]
                            exact ih rest env nl tot' irest (by omega) hrb
                      · simp [hOk] at hComp
                    | litI64 _ | litU32 _ | litF12 _ | litBool _ | litEnum _ | param _
                    | prim _ | mkStruct | proj _ | simLoad _ | letIn _ | seq =>
                      simp [compileRvsdgAotBody] at hComp
      | litU32 _ =>
        simp only [compileRvsdgAotBody] at hComp
        cases he : compileRvsdgAotExpr env (.simple (.litU32 _) args) with
        | none => rw [he] at hComp; cases hComp
        | some ie =>
          rw [he] at hComp; simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hComp
          rcases hComp with ⟨_, rfl⟩
          rcases abstract_sandbox_rvsdg_expr anyTag constTag stepList hConst hLocalGet hLoad hAdd hSub hMul env (.simple (.litU32 _) args) ie he [] [] with ⟨tv, hV⟩
          simp only [List.append_nil] at hV; rw [hV, hNil]; rfl
      | param _ =>
        simp only [compileRvsdgAotBody] at hComp
        cases he : compileRvsdgAotExpr env (.simple (.param _) args) with
        | none => rw [he] at hComp; cases hComp
        | some ie =>
          rw [he] at hComp; simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hComp
          rcases hComp with ⟨_, rfl⟩
          rcases abstract_sandbox_rvsdg_expr anyTag constTag stepList hConst hLocalGet hLoad hAdd hSub hMul env (.simple (.param _) args) ie he [] [] with ⟨tv, hV⟩
          simp only [List.append_nil] at hV; rw [hV, hNil]; rfl
      | simLoad _ =>
        simp only [compileRvsdgAotBody] at hComp
        cases he : compileRvsdgAotExpr env (.simple (.simLoad _) args) with
        | none => rw [he] at hComp; cases hComp
        | some ie =>
          rw [he] at hComp; simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hComp
          rcases hComp with ⟨_, rfl⟩
          rcases abstract_sandbox_rvsdg_expr anyTag constTag stepList hConst hLocalGet hLoad hAdd hSub hMul env (.simple (.simLoad _) args) ie he [] [] with ⟨tv, hV⟩
          simp only [List.append_nil] at hV; rw [hV, hNil]; rfl
      | prim _ =>
        simp only [compileRvsdgAotBody] at hComp
        cases he : compileRvsdgAotExpr env (.simple (.prim _) args) with
        | none => rw [he] at hComp; cases hComp
        | some ie =>
          rw [he] at hComp; simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hComp
          rcases hComp with ⟨_, rfl⟩
          rcases abstract_sandbox_rvsdg_expr anyTag constTag stepList hConst hLocalGet hLoad hAdd hSub hMul env (.simple (.prim _) args) ie he [] [] with ⟨tv, hV⟩
          simp only [List.append_nil] at hV; rw [hV, hNil]; rfl
      | litI64 _ | litF12 _ | litBool _ | litEnum _ | mkStruct | proj _
      | simStore _ | outboxEmit _ => simp [compileRvsdgAotBody] at hComp
    | gamma _ _ _ | theta _ _ _ _ _ => simp [compileRvsdgAotBody] at hComp

private theorem encI32Locals_len_le_12_of_le_24 (n : Nat) (h : n ≤ 24) : (encI32Locals n).length ≤ 12 := by
  have hFin : ∀ k : Fin 25, (encI32Locals k.val).length ≤ 12 := by decide
  exact hFin ⟨n, by omega⟩

private theorem encodeAotTickWasm_bounds_small (nLocs : Nat) (insts : List AotSimInst)
    (hLocs : nLocs ≤ 24) (hInsts : insts.length ≤ 48) :
    8 ≤ (encodeAotTickWasm nLocs insts).length ∧
    (encodeAotTickWasm nLocs insts).length ≤ maxWreelSectionBytes ∧
    (encodeAotTickWasm nLocs insts).take 8 = [0x00, 0x61, 0x73, 0x6D, 0x01, 0x00, 0x00, 0x00] ∧
    (([0x01] : List UInt8) ++ encUleb32Fixed (encI32Locals nLocs ++ encAotSimInsts insts ++ [0x0B]).length ++
      (encI32Locals nLocs ++ encAotSimInsts insts ++ [0x0B])).length < 1073741824 := by
  have hLocLen := encI32Locals_len_le_12_of_le_24 nLocs hLocs
  have hInsLen : (encAotSimInsts insts).length ≤ 528 :=
    Nat.le_trans (encAotSimInsts_len_le_11 insts) (by omega)
  have hCodeLt : (([0x01] : List UInt8) ++ encUleb32Fixed (encI32Locals nLocs ++ encAotSimInsts insts ++ [0x0B]).length ++
      (encI32Locals nLocs ++ encAotSimInsts insts ++ [0x0B])).length < 1073741824 := by
    simp only [List.length_append, List.length_cons, List.length_nil, encUleb32Fixed]; omega
  have hHdrLen : 8 ≤ aotTickHeaderBytes.length ∧ aotTickHeaderBytes.length ≤ 100 := by decide
  refine ⟨?_, ?_, ?_, hCodeLt⟩
  · unfold encodeAotTickWasm
    simp only [List.length_append, List.length_cons, List.length_nil]; omega
  · unfold encodeAotTickWasm
    simp only [List.length_append, List.length_cons, List.length_nil, encUleb32Fixed, maxWreelSectionBytes]
    omega
  · unfold encodeAotTickWasm; rfl

private theorem compileRvsdgToAotWasm_valid (r : RvsdgNode) :
    let bs := compileRvsdgToAotWasm r
    8 ≤ bs.length ∧
    bs.length ≤ maxWreelSectionBytes ∧
    bs.take 8 = [0x00, 0x61, 0x73, 0x6D, 0x01, 0x00, 0x00, 0x00] ∧
    aotWasmSandboxValid bs = true := by
  unfold compileRvsdgToAotWasm
  by_cases hStr : isAotStraightLineRvsdg r = true
  · simp only [hStr, ↓reduceIte]
    unfold isAotStraightLineRvsdg at hStr
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hStr
    rcases compileRvsdgAotBody_valid r [] 0 (fun _ h => by cases h) hStr.2 with
      ⟨nLocs, insts, hComp, _, hDt, hLen, hLocIdx, hChk⟩
    rw [hComp]
    have hLocsLe24 : nLocs ≤ 24 := by omega
    have hInstsLe48 : insts.length ≤ 48 := by omega
    rcases encodeAotTickWasm_bounds_small nLocs insts hLocsLe24 hInstsLe48 with
      ⟨hGe8, hLeMax, hHdr, hCodeLt⟩
    refine ⟨hGe8, hLeMax, hHdr, ?_⟩
    have hLocIdx32 : ∀ i ∈ insts, match i with | .localGet k | .localSet k => k < 2 ^ 32 | _ => True := by
      intro i hi; have h := hLocIdx i hi; cases i <;> simp only at h ⊢ <;> omega
    have hDec := decodeWasmModuleV2_encodeAotTickWasm nLocs insts (by omega) hLocIdx32 hCodeLt
    unfold aotWasmSandboxValid
    rw [hDec]; dsimp only
    have hStatic : checkStaticModuleV2 (decodedAotTickModule nLocs insts) = true := by
      unfold checkStaticModuleV2 checkStaticModuleWithPagesV2 decodedAotTickModule
      change (true && true && true && true &&
        ((match checkInstListV2 epoch2FixedMemBytes
            [{ params := [], results := [.i32] }]
            [{ typeIdx := 0, locals := List.replicate nLocs .i32, body := insts.map AotSimInst.toWasmInst }]
            (List.replicate nLocs .i32) [[.i32]] (insts.map AotSimInst.toWasmInst) { vals := [], unr := false } with
          | some out => checkPolyEnd [.i32] out
          | none => false) && true)) = true
      rw [hChk]; rfl
    rw [hStatic]
    simp only [decodedAotTickModule, Bool.true_and, Bool.not_false, List.isEmpty_cons,
      List.any_cons, List.any_nil, Bool.or_false, beq_self_eq_true, Bool.and_self]
    change (_ && true) = true
    rw [Bool.and_true]
    refine abstract_sandbox_rvsdg_body _ _ _
      (fun _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ _ => rfl)
      (fun _ _ _ => rfl) ?_ (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl)
      r [] 0 nLocs insts hComp
    · intro off tv stk rest hReadOk
      have hOffLe := simRead_off_le_262140 off hReadOk
      have hBvNat : (BitVec.ofNat 32 off).toNat = off := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : off < 2 ^ 32)]
      rw [hBvNat]
      split
      · change (match (if (true && decide (off ≤ 262140)) = true then some (stk, false) else none) with
          | none => none | some (s, u) => _) = _
        simp [hOffLe]
      · split
        · change (match (if (true && decide (off ≤ 262140)) = true then some (stk, false) else none) with
            | none => none | some (s, u) => _) = _
          simp [hOffLe]
        · rename_i hNotSafe; exact absurd hOffLe hNotSafe
  · have hStrF : isAotStraightLineRvsdg r = false := Bool.eq_false_iff.mpr hStr
    simp only [hStrF, Bool.false_eq_true, ↓reduceIte]
    exact ⟨by decide, by decide, by decide, aotWasmSandboxValid_defaultAotTickWasm⟩

-- ============================================================================
-- Section 3: Straight-Line AOT WASM Operational Refinement (`emitWreelSimRefines`)
-- ============================================================================

private def RvsdgMemAgrees (simMem : RvsdgSimState) (linMem : Nat → UInt8) : Prop :=
  ∀ off, simReadAccessValid off 4 = true →
    BitVec.ofNat 32 (readMemBytes linMem (canonicalEpoch2Layout.simBase + off) 4) = simMem off

private theorem readMemBytes_four' (mem : Nat → UInt8) (addr : Nat) :
    readMemBytes mem addr 4 =
      (mem addr).toNat + (mem (addr + 1)).toNat * 256 +
      (mem (addr + 2)).toNat * 65536 + (mem (addr + 3)).toNat * 16777216 := by
  simp only [readMemBytes, show addr + 1 + 1 = addr + 2 by omega, show addr + 2 + 1 = addr + 3 by omega]
  omega

private theorem u8_ofNat_and_FF' (x : Nat) : (UInt8.ofNat (x &&& 0xFF)).toNat = x % 256 := by
  have hm := Nat.and_two_pow_sub_one_eq_mod x 8
  simp only [show 2 ^ 8 - 1 = 255 by decide, show 2 ^ 8 = 256 by decide] at hm
  rw [show (0xFF : Nat) = 255 from rfl, hm]
  simp [Nat.mod_eq_of_lt (Nat.mod_lt x (by decide : 0 < 256))]

private theorem rvsdgMemAgrees_init (initSim : RvsdgSimState) :
    RvsdgMemAgrees initSim (simImageToLinearMem canonicalEpoch2Layout.simBase initSim) := by
  intro off hRead
  unfold simReadAccessValid at hRead
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hRead
  have hMod : off % 4 = 0 := hRead.1.2
  have hLe : off + 4 ≤ canonicalEpoch2Layout.simBytes := hRead.2
  have hByte : ∀ j : Nat, j < 4 →
      simImageToLinearMem canonicalEpoch2Layout.simBase initSim (canonicalEpoch2Layout.simBase + off + j) =
        UInt8.ofNat (((initSim off).toNat >>> (j * 8)) &&& 0xFF) := by
    intro j hj
    unfold simImageToLinearMem
    have hIn : (decide (canonicalEpoch2Layout.simBase ≤ canonicalEpoch2Layout.simBase + off + j) &&
                decide (canonicalEpoch2Layout.simBase + off + j < canonicalEpoch2Layout.simBase + canonicalEpoch2Layout.simBytes)) = true := by
      simp only [Bool.and_eq_true, decide_eq_true_eq]; omega
    simp only [hIn, ↓reduceIte]
    have hRel : canonicalEpoch2Layout.simBase + off + j - canonicalEpoch2Layout.simBase = off + j := by omega
    rw [hRel, show (off + j) / 4 * 4 = off by omega, show (off + j) % 4 = j by omega]
  rw [readMemBytes_four']
  have hb0 := hByte 0 (by decide); simp only [Nat.add_zero] at hb0
  rw [hb0, hByte 1 (by decide), hByte 2 (by decide), hByte 3 (by decide)]
  apply BitVec.eq_of_toNat_eq
  have hv := (initSim off).isLt
  rw [u8_ofNat_and_FF', u8_ofNat_and_FF', u8_ofNat_and_FF', u8_ofNat_and_FF']
  simp only [Nat.zero_mul, show 1 * 8 = 8 from rfl, show 2 * 8 = 16 from rfl,
    show 3 * 8 = 24 from rfl, Nat.shiftRight_eq_div_pow, BitVec.toNat_ofNat]
  omega

private theorem writeMemBytes_four_at' (mem : Nat → UInt8) (base val k : Nat) :
    writeMemBytes mem base val 4 k =
      if k == base then UInt8.ofNat (val % 256)
      else if k == base + 1 then UInt8.ofNat (val / 256 % 256)
      else if k == base + 2 then UInt8.ofNat (val / 65536 % 256)
      else if k == base + 3 then UInt8.ofNat (val / 16777216 % 256)
      else mem k := by
  simp only [writeMemBytes, show base + 1 + 1 = base + 2 by omega, show base + 2 + 1 = base + 3 by omega]
  by_cases h0 : k = base
  · subst h0; simp
  · by_cases h1 : k = base + 1
    · subst h1; simp
    · by_cases h2 : k = base + 2
      · subst h2; simp [show val / 256 / 256 = val / 65536 by omega]
      · by_cases h3 : k = base + 3
        · subst h3; simp [show val / 256 / 256 / 256 = val / 16777216 by omega]
        · simp [h0, h1, h2, h3]

private theorem rvsdgMemAgrees_store (simMem : RvsdgSimState) (linMem : Nat → UInt8)
    (off : Nat) (v : BitVec 32) (hMem : RvsdgMemAgrees simMem linMem)
    (hRead : simReadAccessValid off 4 = true) :
    RvsdgMemAgrees (fun k => if k == off then v else simMem k)
      (writeMemBytes linMem (canonicalEpoch2Layout.simBase + off) v.toNat 4) := by
  unfold simReadAccessValid at hRead
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hRead
  have hOffMod : off % 4 = 0 := hRead.1.2
  intro off' hRead'
  by_cases hEq : off' = off
  · subst hEq
    simp only [beq_self_eq_true, ↓reduceIte]
    rw [readMemBytes_four', writeMemBytes_four_at', writeMemBytes_four_at',
        writeMemBytes_four_at', writeMemBytes_four_at']
    have hne1 : (canonicalEpoch2Layout.simBase + off' + 1 == canonicalEpoch2Layout.simBase + off') = false := beq_false_of_ne (by omega)
    have hne2 : (canonicalEpoch2Layout.simBase + off' + 2 == canonicalEpoch2Layout.simBase + off') = false := beq_false_of_ne (by omega)
    have hne3 : (canonicalEpoch2Layout.simBase + off' + 2 == canonicalEpoch2Layout.simBase + off' + 1) = false := beq_false_of_ne (by omega)
    have hne4 : (canonicalEpoch2Layout.simBase + off' + 3 == canonicalEpoch2Layout.simBase + off') = false := beq_false_of_ne (by omega)
    have hne5 : (canonicalEpoch2Layout.simBase + off' + 3 == canonicalEpoch2Layout.simBase + off' + 1) = false := beq_false_of_ne (by omega)
    have hne6 : (canonicalEpoch2Layout.simBase + off' + 3 == canonicalEpoch2Layout.simBase + off' + 2) = false := beq_false_of_ne (by omega)
    simp only [beq_self_eq_true, ↓reduceIte, hne1, hne2, hne3, hne4, hne5, hne6, Bool.false_eq_true]
    apply BitVec.eq_of_toNat_eq
    have hv := v.isLt
    have hu8 : ∀ x : Nat, (UInt8.ofNat (x % 256)).toNat = x % 256 := fun x => by
      simp [Nat.mod_eq_of_lt (Nat.mod_lt x (by decide : 0 < 256))]
    rw [hu8, hu8, hu8, hu8, BitVec.toNat_ofNat]; omega
  · have hRead'Copy := hRead'
    unfold simReadAccessValid at hRead'Copy
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hRead'Copy
    have hOff'Mod : off' % 4 = 0 := hRead'Copy.1.2
    have hDisj : ∀ j < 4, ∀ k < 4, canonicalEpoch2Layout.simBase + off' + j ≠ canonicalEpoch2Layout.simBase + off + k := by
      intro j hj k hk; omega
    have hByteUnch : ∀ j < 4,
        writeMemBytes linMem (canonicalEpoch2Layout.simBase + off) v.toNat 4
          (canonicalEpoch2Layout.simBase + off' + j) =
        linMem (canonicalEpoch2Layout.simBase + off' + j) := by
      intro j hj; rw [writeMemBytes_four_at']
      have h0 := beq_false_of_ne (hDisj j hj 0 (by decide)); simp only [Nat.add_zero] at h0
      have h1 := beq_false_of_ne (hDisj j hj 1 (by decide))
      have h2 := beq_false_of_ne (hDisj j hj 2 (by decide))
      have h3 := beq_false_of_ne (hDisj j hj 3 (by decide))
      simp [h0, h1, h2, h3]
    simp only [beq_false_of_ne hEq, Bool.false_eq_true, ↓reduceIte]
    rw [readMemBytes_four']
    have hb0 := hByteUnch 0 (by decide); simp only [Nat.add_zero] at hb0
    rw [hb0, hByteUnch 1 (by decide), hByteUnch 2 (by decide), hByteUnch 3 (by decide), ← readMemBytes_four']
    exact hMem off' hRead'

private def RvsdgEnvAgrees (rEnv : Nat → CoreVal) (cEnv : List (Nat × Nat))
    (nextLoc : Nat) (locs : Nat → WasmVal) : Prop :=
  (∀ p ∈ cEnv, p.2 < nextLoc) ∧
  ∀ k, match lookupRvsdgLoc cEnv k with
    | some idx => ∃ w : BitVec 32, rEnv k = .vU32 w ∧ locs idx = .vI32 w
    | none => rEnv k = .vU32 0#32

private theorem foldlM_append_opt {α β : Type} (f : α → β → Option α) (a b : List β) (s0 s1 : α)
    (ha : a.foldlM f s0 = some s1) :
    (a ++ b).foldlM f s0 = b.foldlM f s1 := by
  induction a generalizing s0 with
  | nil => cases ha; rfl
  | cons x xs ih =>
    simp only [List.cons_append, List.foldlM_cons, bind, Option.bind] at ha ⊢
    cases hx : f s0 x with
    | none => rw [hx] at ha; cases ha
    | some sm => rw [hx] at ha; exact ih sm ha

private theorem bv32_ofInt_asInt_u32 (w : BitVec 32) : BitVec.ofInt 32 (CoreVal.vU32 w).asInt = w := by
  simp only [CoreVal.asInt]
  apply BitVec.eq_of_toNat_eq
  simp

private theorem eval256_i32Const' (c : BitVec 32) (st : WasmExecState) :
    evalWasmInstV2 256 (.i32Const c) st = some { st with stack := .vI32 c :: st.stack } := rfl
private theorem eval256_localGet' (i : Nat) (st : WasmExecState) :
    evalWasmInstV2 256 (.localGet i) st = some { st with stack := st.locals i :: st.stack } := rfl
private theorem eval256_i32Load' (al off : Nat) (a : BitVec 32) (rest : List WasmVal)
    (locs : Nat → WasmVal) (mem : Nat → UInt8) (hBnd : memAccessInBounds a.toNat off 4 = true) :
    evalWasmInstV2 256 (.i32Load al off) { locals := locs, stack := .vI32 a :: rest, mem := mem } =
      some { locals := locs, stack := .vI32 (BitVec.ofNat 32 (readMemBytes mem (a.toNat + off) 4)) :: rest, mem := mem } := by
  change (if memAccessInBounds a.toNat off 4 then _ else none) = _; rw [hBnd]; rfl
private theorem eval256_i32Store' (al off : Nat) (a v : BitVec 32) (rest : List WasmVal)
    (locs : Nat → WasmVal) (mem : Nat → UInt8) (hBnd : memAccessInBounds a.toNat off 4 = true) :
    evalWasmInstV2 256 (.i32Store al off) { locals := locs, stack := .vI32 v :: .vI32 a :: rest, mem := mem } =
      some { locals := locs, stack := rest, mem := writeMemBytes mem (a.toNat + off) v.toNat 4 } := by
  change (if memAccessInBounds a.toNat off 4 then _ else none) = _; rw [hBnd]; rfl

private theorem compileRvsdgAotExpr_refines (r : RvsdgNode) (rEnv : Nat → CoreVal)
    (cEnv : List (Nat × Nat)) (nl : Nat) (simMem : RvsdgSimState)
    (locs : Nat → WasmVal) (linMem : Nat → UInt8)
    (hEnv : RvsdgEnvAgrees rEnv cEnv nl locs) (hMem : RvsdgMemAgrees simMem linMem)
    (hExpr : isAotTickExprRvsdg r = true) :
    ∀ (fuel : Nat) (v : CoreVal) (simOut : RvsdgSimState) (is : List AotSimInst) (stk : List WasmVal),
      compileRvsdgAotExpr cEnv r = some is →
      evalRvsdg fuel rEnv simMem r = some (v, simOut) →
      ∃ w : BitVec 32,
        v = .vU32 w ∧
        simOut = simMem ∧
        (is.map AotSimInst.toWasmInst).foldlM (fun s i => evalWasmInstV2 256 i s)
          { locals := locs, stack := stk, mem := linMem } =
          some { locals := locs, stack := .vI32 w :: stk, mem := linMem } := by
  suffices hMain : ∀ n r fuel v simOut is stk, r.nodeCount ≤ n → isAotTickExprRvsdg r = true →
      compileRvsdgAotExpr cEnv r = some is →
      evalRvsdg fuel rEnv simMem r = some (v, simOut) →
      ∃ w : BitVec 32, v = .vU32 w ∧ simOut = simMem ∧
        (is.map AotSimInst.toWasmInst).foldlM (fun s i => evalWasmInstV2 256 i s)
          { locals := locs, stack := stk, mem := linMem } =
          some { locals := locs, stack := .vI32 w :: stk, mem := linMem } from
    fun fuel v simOut is stk hComp hEval => hMain r.nodeCount r fuel v simOut is stk (Nat.le_refl _) hExpr hComp hEval
  intro n
  induction n with
  | zero => intro r _ _ _ _ _ hr; cases r <;> simp [RvsdgNode.nodeCount] at hr
  | succ n ih =>
    intro r fuel v simOut is stk hr hExpr hComp hEval
    cases fuel with
    | zero => cases hEval
    | succ f' =>
      cases r with
      | simple op args =>
        cases op with
        | litU32 w =>
          cases args with
          | cons _ _ => simp [isAotTickExprRvsdg] at hExpr
          | nil =>
            simp only [compileRvsdgAotExpr, List.isEmpty_nil, ↓reduceIte, Option.some.injEq] at hComp
            subst hComp
            simp only [evalRvsdg, evalRvsdgArgs, List.isEmpty_nil, ↓reduceIte,
              Option.some.injEq, Prod.mk.injEq] at hEval
            rcases hEval with ⟨rfl, rfl⟩
            exact ⟨w, rfl, rfl, rfl⟩
        | param idx =>
          cases args with
          | cons _ _ => simp [isAotTickExprRvsdg] at hExpr
          | nil =>
            simp only [evalRvsdg, evalRvsdgArgs, List.isEmpty_nil, ↓reduceIte,
              Option.some.injEq, Prod.mk.injEq] at hEval
            rcases hEval with ⟨rfl, rfl⟩
            simp only [compileRvsdgAotExpr, List.isEmpty_nil, ↓reduceIte] at hComp
            have hk := hEnv.2 idx
            cases hLk : lookupRvsdgLoc cEnv idx with
            | none =>
              rw [hLk] at hComp hk; simp only [Option.some.injEq] at hComp; subst hComp
              exact ⟨0#32, hk, rfl, rfl⟩
            | some loc =>
              rw [hLk] at hComp hk; simp only [Option.some.injEq] at hComp; subst hComp
              rcases hk with ⟨w, hw, hloc⟩
              refine ⟨w, hw, rfl, ?_⟩
              simp only [List.map_cons, List.map_nil, AotSimInst.toWasmInst, List.foldlM_cons, List.foldlM_nil, bind, Option.bind]
              rw [eval256_localGet']; dsimp only; rw [hloc]; rfl
        | simLoad off =>
          cases args with
          | cons _ _ => simp [isAotTickExprRvsdg] at hExpr
          | nil =>
            simp only [isAotTickExprRvsdg, Bool.and_eq_true] at hExpr
            simp only [compileRvsdgAotExpr, List.isEmpty_nil, hExpr.2, Bool.and_self, ↓reduceIte,
              Option.some.injEq] at hComp
            subst hComp
            simp only [evalRvsdg, evalRvsdgArgs, List.isEmpty_nil, hExpr.2, Bool.and_self, ↓reduceIte,
              Option.some.injEq, Prod.mk.injEq] at hEval
            rcases hEval with ⟨rfl, rfl⟩
            have hBnd := memAccessInBounds_simBase off hExpr.2
            have hOffNat : (BitVec.ofNat 32 off).toNat = off := by
              have := simRead_off_le_262140 off hExpr.2
              rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : off < 2 ^ 32)]
            refine ⟨simMem off, rfl, rfl, ?_⟩
            simp only [List.map_cons, List.map_nil, AotSimInst.toWasmInst, List.foldlM_cons, List.foldlM_nil, bind, Option.bind]
            rw [eval256_i32Const']; dsimp only
            rw [eval256_i32Load' 2 canonicalEpoch2Layout.simBase (BitVec.ofNat 32 off) stk locs linMem hBnd]
            rw [hOffNat, Nat.add_comm off canonicalEpoch2Layout.simBase, hMem off hExpr.2]; rfl
        | prim pop =>
          cases pop with
          | addU32 | subU32 | mulU32 =>
            cases args with
            | nil => simp [isAotTickExprRvsdg] at hExpr
            | cons a tl => cases tl with
              | nil => simp [isAotTickExprRvsdg] at hExpr
              | cons b tl2 => cases tl2 with
                | cons _ _ => simp [isAotTickExprRvsdg] at hExpr
                | nil =>
                  simp only [isAotTickExprRvsdg, isAotTickExprList, Bool.and_eq_true] at hExpr
                  simp only [RvsdgNode.nodeCount, rvsdgListNodeCount] at hr
                  simp only [compileRvsdgAotExpr] at hComp
                  cases hca : compileRvsdgAotExpr cEnv a with
                  | none => rw [hca] at hComp; cases hComp
                  | some ia =>
                    cases hcb : compileRvsdgAotExpr cEnv b with
                    | none => rw [hca, hcb] at hComp; cases hComp
                    | some ib =>
                      rw [hca, hcb] at hComp; simp only [Option.some.injEq] at hComp; subst hComp
                      simp only [evalRvsdg, evalRvsdgArgs] at hEval
                      cases ha : evalRvsdg f' rEnv simMem a with
                      | none => rw [ha] at hEval; cases hEval
                      | some pa =>
                        rcases pa with ⟨va, s1⟩; rw [ha] at hEval; dsimp only at hEval
                        rcases ih a f' va s1 ia stk (by omega) hExpr.2.1 hca ha with ⟨wa, hwaEq, hs1Eq, hexA⟩
                        subst hwaEq; subst hs1Eq
                        cases hb : evalRvsdg f' rEnv s1 b with
                        | none => rw [hb] at hEval; cases hEval
                        | some pb =>
                          rcases pb with ⟨vb, s2⟩; rw [hb] at hEval; dsimp only at hEval
                          rcases ih b f' vb s2 ib (.vI32 wa :: stk) (by omega) hExpr.2.2.1 hcb hb with ⟨wb, hwbEq, hs2Eq, hexB⟩
                          subst hwbEq; subst hs2Eq
                          simp only [evalFullCoreOp, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hEval
                          rcases hEval with ⟨rfl, rfl⟩
                          refine ⟨_, rfl, rfl, ?_⟩
                          simp only [List.map_append, List.map_cons, List.map_nil, List.append_assoc, AotSimInst.toWasmInst]
                          rw [foldlM_append_opt _ _ _ _ _ hexA, foldlM_append_opt _ _ _ _ _ hexB]
                          rfl
          | addI64 | subI64 | mulI64 | minI64 | maxI64 | addF32 | subF32 | mulF32
          | minF32 | maxF32 | absF32 | sqrtF32 | norm3F32 | sminF32 | polarWaveF32
          | eqOp | ltI64 | leI64 | andBool | orBool | notBool
          | slp4SumI64 | slp4MinI64 | slp4MaxI64 => simp [isAotTickExprRvsdg] at hExpr
        | litI64 _ | litF12 _ | litBool _ | litEnum _ | mkStruct | proj _
        | simStore _ | outboxEmit _ | letIn _ | seq => simp [isAotTickExprRvsdg] at hExpr
      | gamma _ _ _ | theta _ _ _ _ _ | lambda _ _ _ _ => simp [isAotTickExprRvsdg] at hExpr

private theorem compileRvsdgAotBody_refines (r : RvsdgNode) (rEnv : Nat → CoreVal)
    (cEnv : List (Nat × Nat)) (nl : Nat) (simMem : RvsdgSimState)
    (locs : Nat → WasmVal) (linMem : Nat → UInt8)
    (hEnv : RvsdgEnvAgrees rEnv cEnv nl locs) (hMem : RvsdgMemAgrees simMem linMem)
    (hBody : isAotTickBodyRvsdg r = true) :
    ∀ (fuel : Nat) (retVal : BitVec 32) (simOut : RvsdgSimState) (tot : Nat) (is : List AotSimInst),
      compileRvsdgAotBody cEnv nl r = some (tot, is) →
      evalRvsdg fuel rEnv simMem r = some (.vU32 retVal, simOut) →
      ∃ (locs' : Nat → WasmVal) (linMem' : Nat → UInt8),
        (is.map AotSimInst.toWasmInst).foldlM (fun s i => evalWasmInstV2 256 i s)
          { locals := locs, stack := [], mem := linMem } =
          some { locals := locs', stack := [.vI32 retVal], mem := linMem' } ∧
        RvsdgMemAgrees simOut linMem' := by
  suffices hMain : ∀ n r rEnv cEnv nl simMem locs linMem fuel retVal simOut tot is,
      r.nodeCount ≤ n → RvsdgEnvAgrees rEnv cEnv nl locs → RvsdgMemAgrees simMem linMem →
      isAotTickBodyRvsdg r = true →
      compileRvsdgAotBody cEnv nl r = some (tot, is) →
      evalRvsdg fuel rEnv simMem r = some (.vU32 retVal, simOut) →
      ∃ (locs' : Nat → WasmVal) (linMem' : Nat → UInt8),
        (is.map AotSimInst.toWasmInst).foldlM (fun s i => evalWasmInstV2 256 i s)
          { locals := locs, stack := [], mem := linMem } =
          some { locals := locs', stack := [.vI32 retVal], mem := linMem' } ∧
        RvsdgMemAgrees simOut linMem' from
    fun fuel retVal simOut tot is hComp hEval =>
      hMain r.nodeCount r rEnv cEnv nl simMem locs linMem fuel retVal simOut tot is (Nat.le_refl _) hEnv hMem hBody hComp hEval
  intro n
  induction n with
  | zero => intro r _ _ _ _ _ _ _ _ _ _ _ hr; cases r <;> simp [RvsdgNode.nodeCount] at hr
  | succ n ih =>
    intro r rEnv cEnv nl simMem locs linMem fuel retVal simOut tot is hr hEnv hMem hBody hComp hEval
    cases fuel with
    | zero => cases hEval
    | succ f' =>
      cases r with
      | lambda _ _ _ body =>
        simp only [RvsdgNode.nodeCount] at hr
        exact ih body rEnv cEnv nl simMem locs linMem f' retVal simOut tot is (by omega) hEnv hMem hBody hComp hEval
      | simple op args =>
        cases op with
        | letIn varIdx =>
          cases args with
          | nil => simp [isAotTickBodyRvsdg] at hBody
          | cons rhs tl => cases tl with
            | nil => simp [isAotTickBodyRvsdg] at hBody
            | cons body tl2 => cases tl2 with
              | cons _ _ => simp [isAotTickBodyRvsdg] at hBody
              | nil =>
                simp only [isAotTickBodyRvsdg, Bool.and_eq_true] at hBody
                simp only [RvsdgNode.nodeCount, rvsdgListNodeCount] at hr
                simp only [compileRvsdgAotBody] at hComp
                cases hcr : compileRvsdgAotExpr cEnv rhs with
                | none => rw [hcr] at hComp; cases hComp
                | some ir =>
                  cases hcb : compileRvsdgAotBody ((varIdx, nl) :: cEnv) (nl + 1) body with
                  | none => rw [hcr, hcb] at hComp; cases hComp
                  | some pb =>
                    rcases pb with ⟨tot', ib⟩
                    rw [hcr, hcb] at hComp; simp only [Option.some.injEq, Prod.mk.injEq] at hComp
                    rcases hComp with ⟨rfl, rfl⟩
                    simp only [evalRvsdg] at hEval
                    cases hr' : evalRvsdg f' rEnv simMem rhs with
                    | none => rw [hr'] at hEval; cases hEval
                    | some pr =>
                      rcases pr with ⟨vr, s1⟩; rw [hr'] at hEval; dsimp only at hEval
                      rcases compileRvsdgAotExpr_refines rhs rEnv cEnv nl simMem locs linMem hEnv hMem hBody.1 f' vr s1 ir [] hcr hr' with
                        ⟨wr, hvrEq, hs1Eq, hexR⟩
                      subst hvrEq; subst hs1Eq
                      let locs1 : Nat → WasmVal := fun k => if k == nl then .vI32 wr else locs k
                      have hEnv1 : RvsdgEnvAgrees (fun i => if i == varIdx then .vU32 wr else rEnv i)
                          ((varIdx, nl) :: cEnv) (nl + 1) locs1 := by
                        constructor
                        · intro p hp; rcases List.mem_cons.mp hp with rfl | hp'
                          · omega
                          · have := hEnv.1 p hp'; omega
                        · intro k
                          by_cases hq : k = varIdx
                          · subst hq
                            simp only [lookupRvsdgLoc, beq_self_eq_true, ↓reduceIte]
                            exact ⟨wr, rfl, by simp [locs1]⟩
                          · have hNe : (varIdx == k) = false := beq_false_of_ne (Ne.symm hq)
                            have hNe' : (k == varIdx) = false := beq_false_of_ne hq
                            simp only [lookupRvsdgLoc, hNe, hNe', Bool.false_eq_true, ↓reduceIte]
                            have hk := hEnv.2 k
                            cases hLk : lookupRvsdgLoc cEnv k with
                            | none => rw [hLk] at hk; exact hk
                            | some idx =>
                              rw [hLk] at hk
                              rcases hk with ⟨wk, hwk, hlk⟩
                              have hIdxLt := lookupRvsdgLoc_lt cEnv nl hEnv.1 k idx hLk
                              have hIdxNe : (idx == nl) = false := beq_false_of_ne (by omega)
                              exact ⟨wk, hwk, by simp only [locs1, hIdxNe, Bool.false_eq_true, ↓reduceIte, hlk]⟩
                      rcases ih body _ ((varIdx, nl) :: cEnv) (nl + 1) s1 locs1 linMem f' retVal simOut tot' ib (by omega) hEnv1 hMem hBody.2 hcb hEval with
                        ⟨locs', linMem', hexB, hMem'⟩
                      refine ⟨locs', linMem', ?_, hMem'⟩
                      simp only [List.map_append, List.map_cons, List.map_nil, List.append_assoc, AotSimInst.toWasmInst]
                      rw [foldlM_append_opt _ _ _ _ _ hexR]
                      have hSet : ([WasmInst.localSet nl]).foldlM (fun s i => evalWasmInstV2 256 i s)
                          { locals := locs, stack := [.vI32 wr], mem := linMem } =
                          some { locals := locs1, stack := [], mem := linMem } := rfl
                      rw [foldlM_append_opt _ _ _ _ _ hSet]
                      exact hexB
        | seq =>
          cases args with
          | nil => simp [isAotTickBodyRvsdg] at hBody
          | cons fst tl => cases tl with
            | nil => simp [isAotTickBodyRvsdg] at hBody
            | cons rest tl2 => cases tl2 with
              | cons _ _ => simp [isAotTickBodyRvsdg] at hBody
              | nil =>
                cases fst with
                | gamma _ _ _ | theta _ _ _ _ _ | lambda _ _ _ _ => simp [isAotTickBodyRvsdg] at hBody
                | simple opS sargs =>
                  cases sargs with
                  | nil => simp [isAotTickBodyRvsdg] at hBody
                  | cons val stl => cases stl with
                    | cons _ _ => simp [isAotTickBodyRvsdg] at hBody
                    | nil =>
                      simp only [RvsdgNode.nodeCount, rvsdgListNodeCount] at hr
                      cases opS with
                      | simStore off | outboxEmit off =>
                        simp only [isAotTickBodyRvsdg, Bool.and_eq_true] at hBody
                        have hReadOk : simReadAccessValid off 4 = true := by
                          first | exact simData_implies_read off hBody.1.1
                                | exact simOutbox_implies_read off hBody.1.1
                        simp only [compileRvsdgAotBody, hBody.1.1, ↓reduceIte] at hComp
                        cases hcv : compileRvsdgAotExpr cEnv val with
                        | none => rw [hcv] at hComp; cases hComp
                        | some iv =>
                          cases hcr : compileRvsdgAotBody cEnv nl rest with
                          | none => rw [hcv, hcr] at hComp; cases hComp
                          | some pr =>
                            rcases pr with ⟨tot', irest⟩
                            rw [hcv, hcr] at hComp; simp only [Option.some.injEq, Prod.mk.injEq] at hComp
                            rcases hComp with ⟨rfl, rfl⟩
                            simp only [evalRvsdg, evalRvsdgArgs] at hEval
                            cases hf1 : evalRvsdg f' rEnv simMem _ with
                            | none => rw [hf1] at hEval; cases hEval
                            | some pf1 =>
                              rcases pf1 with ⟨vf1, s1⟩; rw [hf1] at hEval; dsimp only at hEval
                              cases hr2 : evalRvsdg f' rEnv s1 rest with
                              | none => rw [hr2] at hEval; cases hEval
                              | some pr2 =>
                                rcases pr2 with ⟨vr2, s2⟩; rw [hr2] at hEval
                                simp only [List.reverse_cons, List.reverse_nil, List.nil_append,
                                  List.cons_append, Option.some.injEq, Prod.mk.injEq] at hEval
                                rcases hEval with ⟨rfl, rfl⟩
                                cases f' with
                                | zero => cases hf1
                                | succ f'' =>
                                  simp only [evalRvsdg, evalRvsdgArgs, hBody.1.1, Bool.not_true,
                                    Bool.false_eq_true, ↓reduceIte] at hf1
                                  cases hv : evalRvsdg f'' rEnv simMem val with
                                  | none => rw [hv] at hf1; cases hf1
                                  | some pv =>
                                    rcases pv with ⟨vv, sv⟩; rw [hv] at hf1
                                    simp only [Option.some.injEq, Prod.mk.injEq] at hf1
                                    rcases compileRvsdgAotExpr_refines val rEnv cEnv nl simMem locs linMem hEnv hMem hBody.1.2 f'' vv sv iv [.vI32 (BitVec.ofNat 32 off)] hcv hv with
                                      ⟨wv, hvvEq, hsvEq, hexV⟩
                                    subst hvvEq; subst hsvEq
                                    rw [bv32_ofInt_asInt_u32 wv] at hf1
                                    have hs1Eq : s1 = (fun k => if k == off then wv else sv k) := hf1.2.symm
                                    subst hs1Eq
                                    let linMem1 := writeMemBytes linMem (canonicalEpoch2Layout.simBase + off) wv.toNat 4
                                    have hMem1 := rvsdgMemAgrees_store sv linMem off wv hMem hReadOk
                                    rcases ih rest rEnv cEnv nl _ locs linMem1 (f'' + 1) retVal s2 tot' irest (by omega) hEnv hMem1 hBody.2 hcr hr2 with
                                      ⟨locs', linMem', hexR, hMem'⟩
                                    refine ⟨locs', linMem', ?_, hMem'⟩
                                    simp only [List.map_append, List.map_cons, List.map_nil, List.append_assoc, AotSimInst.toWasmInst]
                                    have hPushOff : ([WasmInst.i32Const (BitVec.ofNat 32 off)]).foldlM (fun s i => evalWasmInstV2 256 i s)
                                        { locals := locs, stack := [], mem := linMem } =
                                        some { locals := locs, stack := [.vI32 (BitVec.ofNat 32 off)], mem := linMem } := rfl
                                    rw [foldlM_append_opt _ _ _ _ _ hPushOff]
                                    rw [foldlM_append_opt _ _ _ _ _ hexV]
                                    have hBnd := memAccessInBounds_simBase off hReadOk
                                    have hOffNat : (BitVec.ofNat 32 off).toNat = off := by
                                      have := simRead_off_le_262140 off hReadOk
                                      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : off < 2 ^ 32)]
                                    have hStoreStep : ([WasmInst.i32Store 2 canonicalEpoch2Layout.simBase]).foldlM (fun s i => evalWasmInstV2 256 i s)
                                        { locals := locs, stack := [.vI32 wv, .vI32 (BitVec.ofNat 32 off)], mem := linMem } =
                                        some { locals := locs, stack := [], mem := linMem1 } := by
                                      simp only [List.foldlM_cons, List.foldlM_nil, bind, Option.bind]
                                      rw [eval256_i32Store' 2 canonicalEpoch2Layout.simBase (BitVec.ofNat 32 off) wv [] locs linMem hBnd]
                                      rw [hOffNat, Nat.add_comm off canonicalEpoch2Layout.simBase]; rfl
                                    rw [foldlM_append_opt _ _ _ _ _ hStoreStep]
                                    exact hexR
                      | litI64 _ | litU32 _ | litF12 _ | litBool _ | litEnum _ | param _
                      | prim _ | mkStruct | proj _ | simLoad _ | letIn _ | seq =>
                        simp [isAotTickBodyRvsdg] at hBody
        | litU32 _ =>
          simp only [isAotTickBodyRvsdg] at hBody; simp only [compileRvsdgAotBody] at hComp
          cases hce : compileRvsdgAotExpr cEnv (.simple (.litU32 _) args) with
          | none => rw [hce] at hComp; cases hComp
          | some ie =>
            rw [hce] at hComp; simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hComp
            rcases hComp with ⟨_, rfl⟩
            rcases compileRvsdgAotExpr_refines (.simple (.litU32 _) args) rEnv cEnv nl simMem locs linMem hEnv hMem hBody (f' + 1) (.vU32 retVal) simOut ie [] hce hEval with
              ⟨w, hw, rfl, hexE⟩
            cases hw; exact ⟨locs, linMem, hexE, hMem⟩
        | param _ =>
          simp only [isAotTickBodyRvsdg] at hBody; simp only [compileRvsdgAotBody] at hComp
          cases hce : compileRvsdgAotExpr cEnv (.simple (.param _) args) with
          | none => rw [hce] at hComp; cases hComp
          | some ie =>
            rw [hce] at hComp; simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hComp
            rcases hComp with ⟨_, rfl⟩
            rcases compileRvsdgAotExpr_refines (.simple (.param _) args) rEnv cEnv nl simMem locs linMem hEnv hMem hBody (f' + 1) (.vU32 retVal) simOut ie [] hce hEval with
              ⟨w, hw, rfl, hexE⟩
            cases hw; exact ⟨locs, linMem, hexE, hMem⟩
        | simLoad _ =>
          simp only [isAotTickBodyRvsdg] at hBody; simp only [compileRvsdgAotBody] at hComp
          cases hce : compileRvsdgAotExpr cEnv (.simple (.simLoad _) args) with
          | none => rw [hce] at hComp; cases hComp
          | some ie =>
            rw [hce] at hComp; simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hComp
            rcases hComp with ⟨_, rfl⟩
            rcases compileRvsdgAotExpr_refines (.simple (.simLoad _) args) rEnv cEnv nl simMem locs linMem hEnv hMem hBody (f' + 1) (.vU32 retVal) simOut ie [] hce hEval with
              ⟨w, hw, rfl, hexE⟩
            cases hw; exact ⟨locs, linMem, hexE, hMem⟩
        | prim _ =>
          simp only [isAotTickBodyRvsdg] at hBody; simp only [compileRvsdgAotBody] at hComp
          cases hce : compileRvsdgAotExpr cEnv (.simple (.prim _) args) with
          | none => rw [hce] at hComp; cases hComp
          | some ie =>
            rw [hce] at hComp; simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hComp
            rcases hComp with ⟨_, rfl⟩
            rcases compileRvsdgAotExpr_refines (.simple (.prim _) args) rEnv cEnv nl simMem locs linMem hEnv hMem hBody (f' + 1) (.vU32 retVal) simOut ie [] hce hEval with
              ⟨w, hw, rfl, hexE⟩
            cases hw; exact ⟨locs, linMem, hexE, hMem⟩
        | litI64 _ | litF12 _ | litBool _ | litEnum _ | mkStruct | proj _
        | simStore _ | outboxEmit _ => simp [isAotTickBodyRvsdg] at hBody
      | gamma _ _ _ | theta _ _ _ _ _ => simp [isAotTickBodyRvsdg] at hBody

theorem emitWreelSimRefines_proof (sid : UInt32) (r : RvsdgNode) (art : LoweredArtifactV2)
    (initSim : RvsdgSimState) (fuel : Nat) (retVal : BitVec 32) (simOut : RvsdgSimState) (off : Nat)
    (hStr : isAotStraightLineRvsdg r = true)
    (hEmit : emitRvsdgToWreel sid r = some art)
    (hEval : evalRvsdg fuel (fun _ => .vU32 0#32) initSim r = some (.vU32 retVal, simOut))
    (hOff : simReadAccessValid off 4 = true) :
    evalAotTickWithMem canonicalEpoch2Layout.simBase off
      (simImageToLinearMem canonicalEpoch2Layout.simBase initSim) art.bundle.aotWasmBytes 256 =
      some (retVal, simOut off) := by
  have hStrCopy := hStr
  unfold isAotStraightLineRvsdg at hStrCopy
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hStrCopy
  unfold emitRvsdgToWreel at hEmit
  simp only [hStrCopy.1.1, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hEmit
  subst hEmit
  dsimp only [packageSignedWreelV2]
  unfold compileRvsdgToAotWasm
  simp only [hStr, ↓reduceIte]
  rcases compileRvsdgAotBody_valid r [] 0 (fun _ h => by cases h) hStrCopy.2 with
    ⟨nLocs, insts, hComp, _, hDt, hLen, hLocIdx, _⟩
  rw [hComp]
  have hLocsLe24 : nLocs ≤ 24 := by omega
  have hInstsLe48 : insts.length ≤ 48 := by omega
  rcases encodeAotTickWasm_bounds_small nLocs insts hLocsLe24 hInstsLe48 with ⟨_, _, _, hCodeLt⟩
  have hLocIdx32 : ∀ i ∈ insts, match i with | .localGet k | .localSet k => k < 2 ^ 32 | _ => True := by
    intro i hi; have h := hLocIdx i hi; cases i <;> simp only at h ⊢ <;> omega
  have hDec := decodeWasmModuleV2_encodeAotTickWasm nLocs insts (by omega) hLocIdx32 hCodeLt
  have hEnv0 : RvsdgEnvAgrees (fun _ => .vU32 0#32) [] 0 (fun _ => .vI32 0#32) :=
    ⟨(fun _ h => by cases h), (fun _ => rfl)⟩
  rcases compileRvsdgAotBody_refines r (fun _ => .vU32 0#32) [] 0 initSim (fun _ => .vI32 0#32)
      (simImageToLinearMem canonicalEpoch2Layout.simBase initSim) hEnv0 (rvsdgMemAgrees_init initSim)
      hStrCopy.2 fuel retVal simOut nLocs insts hComp hEval with
    ⟨locs', linMem', hExec, hMem'⟩
  unfold evalAotTickWithMem
  rw [hDec]
  dsimp only [decodedAotTickModule]
  change (match evalWasmFuncV2 256
      { typeIdx := 0, locals := List.replicate nLocs .i32, body := insts.map AotSimInst.toWasmInst }
      { locals := fun _ => .vI32 0#32, stack := [], mem := simImageToLinearMem canonicalEpoch2Layout.simBase initSim } with
    | some st => match st.stack with
      | [.vI32 r] => some (r, BitVec.ofNat 32 (readMemBytes st.mem (canonicalEpoch2Layout.simBase + off) 4))
      | _ => none
    | none => none) = _
  unfold evalWasmFuncV2
  rw [hExec]
  dsimp only
  rw [hMem' off hOff]

-- ============================================================================
-- Section 4: `completeOnValidEmit`, `emitWreelValid`, & `obsMatches`
-- ============================================================================

theorem completeOnValidEmit_proof (sid : UInt32) (r : RvsdgNode) (hWf : r.wellFormed = true) :
    (emitRvsdgToWreel sid r).isSome = true := by
  unfold emitRvsdgToWreel
  simp [hWf]

private theorem brickHeadersInBounds_single' (len : Nat) (hPos : 0 < len)
    (hLe : len ≤ maxTraceVmProgOps) :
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

theorem emitWreelValid_proof (sid : UInt32) (r : RvsdgNode) (art : LoweredArtifactV2)
    (hWf : r.wellFormed = true)
    (hEmit : emitRvsdgToWreel sid r = some art) :
    art.valid = true ∧
    art.bundle.sceneId = sid ∧
    (flattenFluxV2Region art.fluxRegion).length ≤ maxTraceVmProgOps ∧
    (nonNopFluxWords (flattenFluxV2Region art.fluxRegion)).length ≥ 2 ∧
    (evalFluxV2GeomStream (flattenFluxV2Region art.fluxRegion)).isSome = true ∧
    aotWasmSandboxValid art.bundle.aotWasmBytes = true := by
  unfold emitRvsdgToWreel at hEmit
  simp only [hWf, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hEmit
  subst hEmit
  rcases compileRvsdgToFluxV2Words_valid r with ⟨hWsGe2, hWsLe, hWsSafe, hEvalSome⟩
  rcases compileRvsdgToAotWasm_valid r with ⟨hWasmGe8, hWasmLe, hWasmHdr, hSandbox⟩
  have hWsPos : 0 < (compileRvsdgToFluxV2Words r).length := by omega
  have hFluxBytesLen : (encodeWordsLE (compileRvsdgToFluxV2Words r)).length = (compileRvsdgToFluxV2Words r).length * 4 :=
    encodeWordsLE_length _
  have hFluxLe : (encodeWordsLE (compileRvsdgToFluxV2Words r)).length ≤ maxWreelSectionBytes := by
    rw [hFluxBytesLen]; exact Nat.le_trans (Nat.mul_le_mul_right 4 hWsLe) (by decide)
  have hFluxMod4 : (encodeWordsLE (compileRvsdgToFluxV2Words r)).length % 4 = 0 := by rw [hFluxBytesLen]; omega
  have hFluxDiv4 : (encodeWordsLE (compileRvsdgToFluxV2Words r)).length / 4 = (compileRvsdgToFluxV2Words r).length := by
    rw [hFluxBytesLen]; omega
  have hBrickHdr : brickHeadersInBounds ((encodeWordsLE (compileRvsdgToFluxV2Words r)).length / 4) 1
      (encU32LE 0 ++ encU32LE (UInt32.ofNat (compileRvsdgToFluxV2Words r).length)) = true := by
    rw [hFluxDiv4]; exact brickHeadersInBounds_single' _ hWsPos hWsLe
  have hDataLen : (encodeFluxV2RegionTag (.hyperblock (compileRvsdgToFluxV2Words r))).length ≤ maxWreelSectionBytes := by
    simp [encodeFluxV2RegionTag, encU32LE, maxWreelSectionBytes]
  have hBundleWf : (packageSignedWreelV2 sid (compileRvsdgToAotWasm r) (compileRvsdgToFluxV2Words r)).bundle.wellFormed = true := by
    unfold packageSignedWreelV2 WreelV2Bundle.wellFormed
    simp only [beq_self_eq_true, hWasmLe, hWasmGe8, hWasmHdr, hFluxLe, hFluxMod4,
      show ([0x00, 0x61, 0x73, 0x6D, 0x01, 0x00, 0x00, 0x00] == wasmV1Header) = true by decide,
      show (1 : UInt32).toNat = 1 by decide,
      hBrickHdr, hDataLen, specSha256_length, signWithBuildKey_length,
      List.length_nil, decide_true, Bool.and_self,
      show (encU32LE 0 ++ encU32LE (UInt32.ofNat (compileRvsdgToFluxV2Words r).length)).length ≤ maxWreelSectionBytes by
        simp [encU32LE, maxWreelSectionBytes],
      show 0 ≤ maxRing2MdtSlots * 16 by decide,
      show 0 % 4 = 0 by decide]
  have hNotEmpty : (!(compileRvsdgToFluxV2Words r).isEmpty) = true := by
    cases hW : compileRvsdgToFluxV2Words r with
    | nil => rw [hW] at hWsPos; cases hWsPos
    | cons _ _ => rfl
  have hArtValid : (packageSignedWreelV2 sid (compileRvsdgToAotWasm r) (compileRvsdgToFluxV2Words r)).valid = true := by
    unfold LoweredArtifactV2.valid
    rw [hBundleWf]
    dsimp only [packageSignedWreelV2, flattenFluxV2Region]
    simp only [show (1 : UInt32).toNat = 1 by decide, List.length_nil, Nat.zero_div]
    rw [hNotEmpty, hSandbox,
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
  have hNonNop : (nonNopFluxWords (compileRvsdgToFluxV2Words r)).length ≥ 2 := by
    rw [nonNopFluxWords_of_safe _ hWsSafe]; exact hWsGe2
  exact ⟨hArtValid, rfl, hWsLe, hNonNop, hEvalSome, hSandbox⟩

theorem obsMatches_proof (m : FullCoreModule) (r : RvsdgNode) (art : LoweredArtifactV2)
    (hLow : lowerFullCoreModule m = some r)
    (hEmit : emitRvsdgToWreel m.sceneId r = some art) :
    (observeRvsdgCompiler m).memImage = serializeWreelV2 art.bundle ∧
    ExactBitDet (fun _ : Unit => (observeRvsdgCompiler m).outputWords)
                (fun _ : Unit => flattenFluxV2Region art.fluxRegion) := by
  unfold observeRvsdgCompiler
  rw [hLow]; dsimp only; rw [hEmit]
  exact ⟨rfl, fun _ => rfl⟩

end Wrela.Proof.Epoch3.RvsdgEmit
