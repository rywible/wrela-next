/-
Stage D Core WebGPU 1.0 WGSL VM-Emitter Refinement Proofs (`Wrela.Proof.WgslSemantics`).

Pure-Kernel Tier (zero `bv_decide`, zero `Lean.*`, zero `Mathlib.*`, zero `sorry`, zero wildcards).
Independently verified by BOTH `leanchecker-paranoid` AND `nanoda_bin`.
Instantiates `VerifiedWgslSemantics Wrela.Impl.Wgsl.EmitWgsl.runtimeWgslEmitterImpl` over the
actual production `EmitWgsl` module specs (`allDeckModuleSpecs`) and source emitter (`emitWgslSource`).
-/

import Wrela.Spec.WgslSemantics
import Wrela.Impl.Wgsl.EmitWgsl
import Wrela.Proof.WgslSemanticsChunk
import Wrela.Proof.WgslSemanticsParts
import Wrela.Proof.WgslSemanticsMain
import Wrela.Proof.WgslSemanticsTrace

namespace Wrela.Proof.WgslSemantics

open Wrela.Spec.Genesis
open Wrela.Spec.WgslVm
open Wrela.Spec.WgslSemantics
open Wrela.Impl.Wgsl.EmitWgsl
open Wrela.Proof.WgslSemanticsChunk
open Wrela.Proof.WgslSemanticsParts
open Wrela.Proof.WgslSemanticsMain
open Wrela.Proof.WgslSemanticsTrace

set_option maxRecDepth 16384

-- ============================================================================
-- Section 1: Multi-Lane Workgroup Operational Safety Lemmas
-- ============================================================================

private theorem all_replicate_id (n : Nat) : (List.replicate n true).all id = true := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [List.replicate_succ, List.all_cons, id_eq, Bool.true_and]
    exact ih

private theorem allLanesUniform_replicate_true (n : Nat) :
    allLanesUniform (List.replicate n true) = true := by
  unfold allLanesUniform
  rw [all_replicate_id n]
  rfl

private theorem allLanesTrue_replicate_true (n : Nat) :
    allLanesTrue (List.replicate n true) = true :=
  all_replicate_id n

private theorem uniformBarrier_replicate_true (n : Nat) (_hn : 0 < n) :
    UniformBarrier (List.replicate n true) :=
  Or.inl fun _ hb => List.eq_of_mem_replicate hb

private theorem maskZipOr_and_compl :
    ∀ (a m : List Bool), a.length = m.length →
      maskZipOr (maskZipAnd a m) (maskZipAnd a (m.map (!·))) = a
  | [], [], _ => rfl
  | x :: xs, y :: ys, h => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at h
    unfold maskZipOr maskZipAnd
    simp only [List.map_cons, List.zip_cons_cons]
    have ih := maskZipOr_and_compl xs ys h
    unfold maskZipOr maskZipAnd at ih
    rw [ih]
    cases x <;> cases y <;> rfl

private theorem length_laneMaskFromFn (n : Nat) (f : Nat → Bool) :
    (laneMaskFromFn n f).length = n := by
  unfold laneMaskFromFn
  simp only [List.length_map, List.length_range]

private theorem evalWgslStmts_nil (r w : List Nat) (n : Nat) (o : WgslBranchOracle)
    (step : Nat) (act : List Bool) :
    evalWgslStmts r w n o step act [] = .ok act { barrierMasks := [], writtenSlabs := [] } step := by
  rw [evalWgslStmts.eq_def]

private theorem evalWgslStmts_cons (r w : List Nat) (n : Nat) (o : WgslBranchOracle)
    (step : Nat) (act : List Bool) (s : WgslIR) (rest : List WgslIR)
    (act1 : List Bool) (tr1 : WgslExecTrace) (step1 : Nat)
    (h1 : evalWgslStmt r w n o step act s = .ok act1 tr1 step1)
    (act2 : List Bool) (tr2 : WgslExecTrace) (step2 : Nat)
    (h2 : evalWgslStmts r w n o step1 act1 rest = .ok act2 tr2 step2) :
    evalWgslStmts r w n o step act (s :: rest) =
      .ok act2 { barrierMasks := tr1.barrierMasks ++ tr2.barrierMasks,
                 writtenSlabs := tr1.writtenSlabs ++ tr2.writtenSlabs } step2 := by
  simp only [evalWgslStmts, h1, h2]

private theorem evalWgslStmt_barrier_uniform (r w : List Nat) (n : Nat) (o : WgslBranchOracle)
    (step : Nat) :
    evalWgslStmt r w n o step (List.replicate n true) .workgroupBarrier =
      .ok (List.replicate n true) { barrierMasks := [List.replicate n true], writtenSlabs := [] } step := by
  rw [evalWgslStmt.eq_def]
  simp only [allLanesUniform_replicate_true, allLanesTrue_replicate_true, ↓reduceIte]

private theorem evalWgslStmt_wgLoad_uniform (r w : List Nat) (n : Nat) (o : WgslBranchOracle)
    (step : Nat) (dst src : String) :
    evalWgslStmt r w n o step (List.replicate n true) (.workgroupLoad dst src) =
      .ok (List.replicate n true) { barrierMasks := [List.replicate n true], writtenSlabs := [] } step := by
  rw [evalWgslStmt.eq_def]
  simp only [allLanesUniform_replicate_true, allLanesTrue_replicate_true, ↓reduceIte]

private theorem evalWgslStmt_assignVar (r w : List Nat) (n : Nat) (o : WgslBranchOracle)
    (step : Nat) (act : List Bool) (dst expr : String) :
    evalWgslStmt r w n o step act (.assignVar dst expr) =
      .ok act { barrierMasks := [], writtenSlabs := [] } step := by
  rw [evalWgslStmt.eq_def]

private theorem evalWgslStmt_storageWrite_ok (r w : List Nat) (n : Nat) (o : WgslBranchOracle)
    (step : Nat) (act : List Bool) (slab : Nat) (idxExpr valExpr : String)
    (hOk : (w.contains slab && !r.contains slab) = true) :
    evalWgslStmt r w n o step act (.storageWrite slab idxExpr valExpr) =
      .ok act { barrierMasks := [], writtenSlabs := if anyLaneTrue act then [slab] else [] } step := by
  rw [evalWgslStmt.eq_def]
  simp only [hOk, ↓reduceIte]

private theorem evalWgslStmt_returnStmt (r w : List Nat) (n : Nat) (o : WgslBranchOracle)
    (step : Nat) (act : List Bool) (expr : String) :
    evalWgslStmt r w n o step act (.returnStmt expr) =
      .ok (List.replicate act.length false) { barrierMasks := [], writtenSlabs := [] } step := by
  rw [evalWgslStmt.eq_def]

private theorem evalWgslStmts_assignVar_only
    (r w : List Nat) (n : Nat) (o : WgslBranchOracle)
    (step : Nat) (act : List Bool) (dst expr : String) :
    evalWgslStmts r w n o step act [.assignVar dst expr] =
      .ok act { barrierMasks := [], writtenSlabs := [] } step := by
  exact evalWgslStmts_cons r w n o step act (.assignVar dst expr) [] act _ step
    (evalWgslStmt_assignVar r w n o step act dst expr) act _ step
    (evalWgslStmts_nil r w n o step act)

private theorem evalWgslStmts_storageWrite_single
    (r w : List Nat) (n : Nat) (o : WgslBranchOracle)
    (step : Nat) (act : List Bool) (slab : Nat) (idxExpr valExpr : String)
    (hOk : (w.contains slab && !r.contains slab) = true) :
    evalWgslStmts r w n o step act [.storageWrite slab idxExpr valExpr] =
      .ok act { barrierMasks := [], writtenSlabs := if anyLaneTrue act then [slab] else [] } step := by
  have h := evalWgslStmts_cons r w n o step act (.storageWrite slab idxExpr valExpr) [] act _ step
    (evalWgslStmt_storageWrite_ok r w n o step act slab idxExpr valExpr hOk) act _ step
    (evalWgslStmts_nil r w n o step act)
  simpa only [List.append_nil] using h

private theorem evalWgslStmt_divergentIf_noBarrier
    (r w : List Nat) (n : Nat) (o : WgslBranchOracle)
    (step : Nat) (act : List Bool) (cond : String) (tb : List WgslIR)
    (hLen : act.length = n)
    (hTb : ∀ a, ∃ ws nextStep,
      evalWgslStmts r w n o (step + 1) a tb =
        .ok a { barrierMasks := [], writtenSlabs := ws } nextStep ∧
      (∀ s, s ∈ ws → s ∈ w ∧ s ∉ r)) :
    ∃ ws nextStep,
      evalWgslStmt r w n o step act (.divergentIf cond tb []) =
        .ok act { barrierMasks := [], writtenSlabs := ws } nextStep ∧
      (∀ s, s ∈ ws → s ∈ w ∧ s ∉ r) := by
  rw [evalWgslStmt.eq_def]
  let condMask := laneMaskFromFn n (o.divLaneCond step)
  let thenMask := maskZipAnd act condMask
  let elseMask := maskZipAnd act (condMask.map (!·))
  rcases hTb thenMask with ⟨ws, ns, hEvT, hWs⟩
  have hRec : maskZipOr thenMask elseMask = act :=
    maskZipOr_and_compl act condMask (by rw [hLen, length_laneMaskFromFn])
  refine ⟨ws, ns, ?_, hWs⟩
  dsimp only
  change (match evalWgslStmts r w n o (step + 1) thenMask tb with
    | .barrierDeadlock => WgslExecRes.barrierDeadlock
    | .vramAliasTrap => .vramAliasTrap
    | .ok thenAfter trT step1 =>
      match evalWgslStmts r w n o step1 elseMask [] with
      | .barrierDeadlock => .barrierDeadlock
      | .vramAliasTrap => .vramAliasTrap
      | .ok elseAfter trE step2 =>
        .ok (maskZipOr thenAfter elseAfter) {
          barrierMasks := trT.barrierMasks ++ trE.barrierMasks,
          writtenSlabs := trT.writtenSlabs ++ trE.writtenSlabs
        } step2) = _
  rw [hEvT]; dsimp only; rw [evalWgslStmts_nil]
  simp only [hRec, List.append_nil]

private theorem runWgslUniformLoop_assignVar
    (r w : List Nat) (n : Nat) (o : WgslBranchOracle) (dst expr : String) :
    ∀ (k step : Nat) (act : List Bool),
      runWgslUniformLoop
        (fun st a => evalWgslStmts r w n o st a [.assignVar dst expr]) step k act =
        .ok act { barrierMasks := [], writtenSlabs := [] } step
  | 0, _, _ => rfl
  | k + 1, step, act => by
    unfold runWgslUniformLoop
    rw [evalWgslStmts_assignVar_only]
    dsimp only
    rw [runWgslUniformLoop_assignVar r w n o dst expr k step act]
    rfl

private theorem workgroupExecSafe_tileOrWide
    (m : WgslModuleSpec) (valExpr : String)
    (hR : m.readSlabs = [0, 1]) (hW : m.writeSlabs = [2])
    (hBody : m.body = [
      .workgroupBarrier,
      .workgroupLoad "prog_n" "sh_prog_len",
      .divergentIf "in_bounds" [.assignVar "acc" "flux_exec_prog(prog_n, a, b, acc)"] [],
      .workgroupBarrier,
      .divergentIf "in_bounds" [.storageWrite 2 "pix" valExpr] []
    ])
    (nLanes : Nat) (oracle : WgslBranchOracle) (hn : 0 < nLanes) :
    ∃ activeAfter trace nextStep,
      evalWgslWorkgroup m nLanes oracle = .ok activeAfter trace nextStep ∧
      (∀ mask, mask ∈ trace.barrierMasks → UniformBarrier mask) ∧
      (∀ slab, slab ∈ trace.writtenSlabs → slab ∈ m.writeSlabs ∧ slab ∉ m.readSlabs) := by
  unfold evalWgslWorkgroup
  rw [hBody, hR, hW]
  let act := List.replicate nLanes true
  have hLen : act.length = nLanes := List.length_replicate
  have hUB := uniformBarrier_replicate_true nLanes hn
  have hOk2 : (([2] : List Nat).contains 2 && !([0, 1] : List Nat).contains 2) = true := rfl
  rcases evalWgslStmt_divergentIf_noBarrier [0, 1] [2] nLanes oracle 0 act "in_bounds"
      [.assignVar "acc" "flux_exec_prog(prog_n, a, b, acc)"] hLen
      (fun a => ⟨[], 1, evalWgslStmts_assignVar_only [0, 1] [2] nLanes oracle 1 a _ _, fun _ h => nomatch h⟩)
    with ⟨ws1, s1, hEvD1, hWs1⟩
  rcases evalWgslStmt_divergentIf_noBarrier [0, 1] [2] nLanes oracle s1 act "in_bounds"
      [.storageWrite 2 "pix" valExpr] hLen (fun a => by
        refine ⟨if anyLaneTrue a then [2] else [], s1 + 1,
          evalWgslStmts_storageWrite_single [0, 1] [2] nLanes oracle (s1 + 1) a 2 "pix" valExpr hOk2, ?_⟩
        intro s hs
        cases hA : anyLaneTrue a <;> simp [hA] at hs
        subst hs; decide)
    with ⟨ws2, s2, hEvD2, hWs2⟩
  have h5 := evalWgslStmts_cons [0, 1] [2] nLanes oracle s1 act _ [] act _ s2 hEvD2 act _ s2 (evalWgslStmts_nil _ _ _ _ _ _)
  have h4 := evalWgslStmts_cons [0, 1] [2] nLanes oracle s1 act _ _ act _ s1 (evalWgslStmt_barrier_uniform _ _ _ _ s1) act _ s2 h5
  have h3 := evalWgslStmts_cons [0, 1] [2] nLanes oracle 0 act _ _ act _ s1 hEvD1 act _ s2 h4
  have h2 := evalWgslStmts_cons [0, 1] [2] nLanes oracle 0 act _ _ act _ 0 (evalWgslStmt_wgLoad_uniform _ _ _ _ 0 "prog_n" "sh_prog_len") act _ s2 h3
  have h1 := evalWgslStmts_cons [0, 1] [2] nLanes oracle 0 act _ _ act _ 0 (evalWgslStmt_barrier_uniform _ _ _ _ 0) act _ s2 h2
  refine ⟨act, _, s2, h1, ?_, ?_⟩
  · intro mask hm
    simp only [List.append_nil, List.nil_append, List.cons_append, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl <;> exact hUB
  · intro slab hs
    simp only [List.append_nil, List.nil_append, List.mem_append] at hs
    rcases hs with h | h
    · exact hWs1 slab h
    · exact hWs2 slab h

private theorem workgroupExecSafe_all :
    ∀ m, m ∈ runtimeWgslEmitterImpl.modules →
    ∀ (nLanes : Nat) (oracle : WgslBranchOracle),
      0 < nLanes →
      ∃ activeAfter trace nextStep,
        evalWgslWorkgroup m nLanes oracle = .ok activeAfter trace nextStep ∧
        (∀ mask, mask ∈ trace.barrierMasks → UniformBarrier mask) ∧
        (∀ slab, slab ∈ trace.writtenSlabs → slab ∈ m.writeSlabs ∧ slab ∉ m.readSlabs) := by
  intro m hm nLanes oracle hn
  simp only [runtimeWgslEmitterImpl, allDeckModuleSpecs, allWgslModules, List.map_cons,
    List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hm
  have hOk2 : (([2] : List Nat).contains 2 && !([0, 1] : List Nat).contains 2) = true := rfl
  let act := List.replicate nLanes true
  have hLen : act.length = nLanes := List.length_replicate
  have hUB := uniformBarrier_replicate_true nLanes hn
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · -- deckMicro12
    unfold evalWgslWorkgroup deckModuleSpec
    dsimp only
    have h2 := evalWgslStmts_storageWrite_single [0, 1] [2] nLanes oracle 0 act 2 "idx" "bitcast<u32>(acc)" hOk2
    have h1 := evalWgslStmts_cons [0, 1] [2] nLanes oracle 0 act _ _ act _ 0
      (evalWgslStmt_assignVar _ _ _ _ 0 act "acc" "flux_step_alu(1u, a, b, 0.0)") act _ 0 h2
    refine ⟨act, _, 0, h1, fun _ h => by simp at h, ?_⟩
    intro s hs
    simp only [List.nil_append] at hs
    cases hA : anyLaneTrue act <;> simp [hA] at hs
    subst hs; decide
  · -- deckFast32
    unfold evalWgslWorkgroup deckModuleSpec
    dsimp only
    have hLoop : evalWgslStmt [0, 1] [2] nLanes oracle 0 act
        (.uniformLoop 4 [.assignVar "acc" "flux_step_alu(5u, a, b, acc)"]) =
        .ok act { barrierMasks := [], writtenSlabs := [] } 0 := by
      rw [evalWgslStmt.eq_def]
      exact runWgslUniformLoop_assignVar [0, 1] [2] nLanes oracle "acc" "flux_step_alu(5u, a, b, acc)" 4 0 act
    have h2 := evalWgslStmts_storageWrite_single [0, 1] [2] nLanes oracle 0 act 2 "idx" "bitcast<u32>(acc)" hOk2
    have h1 := evalWgslStmts_cons [0, 1] [2] nLanes oracle 0 act _ _ act _ 0 hLoop act _ 0 h2
    refine ⟨act, _, 0, h1, fun _ h => by simp at h, ?_⟩
    intro s hs
    simp only [List.nil_append] at hs
    cases hA : anyLaneTrue act <;> simp [hA] at hs
    subst hs; decide
  · -- deckTile
    exact workgroupExecSafe_tileOrWide (deckModuleSpec .deckTile)
      "pack4x8unorm(vec4<f32>(acc, acc, acc, 1.0))" rfl rfl rfl nLanes oracle hn
  · -- deckWide
    exact workgroupExecSafe_tileOrWide (deckModuleSpec .deckWide)
      "bitcast<u32>(acc)" rfl rfl rfl nLanes oracle hn
  · -- deckAdmin
    unfold evalWgslWorkgroup deckModuleSpec
    dsimp only
    have hTb : ∀ a, ∃ ws nextStep,
        evalWgslStmts [0, 1] [2] nLanes oracle 1 a [
          .storageWrite 2 "0u" "max(1u, dispatch_ubo.tile_x)",
          .storageWrite 2 "1u" "max(1u, dispatch_ubo.tile_y)",
          .storageWrite 2 "2u" "1u"
        ] = .ok a { barrierMasks := [], writtenSlabs := ws } nextStep ∧
        (∀ s, s ∈ ws → s ∈ ([2] : List Nat) ∧ s ∉ ([0, 1] : List Nat)) := by
      intro a
      have ha3 := evalWgslStmts_storageWrite_single [0, 1] [2] nLanes oracle 1 a 2 "2u" "1u" hOk2
      have ha2 := evalWgslStmts_cons [0, 1] [2] nLanes oracle 1 a _ _ a _ 1
        (evalWgslStmt_storageWrite_ok _ _ _ _ 1 a 2 "1u" "max(1u, dispatch_ubo.tile_y)" hOk2) a _ 1 ha3
      have ha1 := evalWgslStmts_cons [0, 1] [2] nLanes oracle 1 a _ _ a _ 1
        (evalWgslStmt_storageWrite_ok _ _ _ _ 1 a 2 "0u" "max(1u, dispatch_ubo.tile_x)" hOk2) a _ 1 ha2
      refine ⟨_, 1, ha1, ?_⟩
      intro s hs
      cases hA : anyLaneTrue a <;> simp [hA] at hs
      rcases hs with rfl | rfl | rfl <;> decide
    rcases evalWgslStmt_divergentIf_noBarrier [0, 1] [2] nLanes oracle 0 act "gid.x == 0u" _ hLen hTb
      with ⟨ws, ns, hEvD, hWs⟩
    have h1 := evalWgslStmts_cons [0, 1] [2] nLanes oracle 0 act _ [] act _ ns hEvD act _ ns (evalWgslStmts_nil _ _ _ _ _ _)
    refine ⟨act, _, ns, h1, fun _ h => by simp at h, ?_⟩
    intro s hs
    simp only [List.append_nil] at hs
    exact hWs s hs
  · -- deckTrace
    unfold evalWgslWorkgroup deckModuleSpec
    dsimp only
    rcases evalWgslStmt_divergentIf_noBarrier [0, 1] [2] nLanes oracle 0 act "in_bounds"
        [.storageWrite 2 "pix" "bitcast<u32>(t_hit)"] hLen (fun a => by
          refine ⟨if anyLaneTrue a then [2] else [], 1,
            evalWgslStmts_storageWrite_single [0, 1] [2] nLanes oracle 1 a 2 "pix" "bitcast<u32>(t_hit)" hOk2, ?_⟩
          intro s hs
          cases hA : anyLaneTrue a <;> simp [hA] at hs
          subst hs; decide)
      with ⟨ws, ns, hEvD, hWs⟩
    have h2 := evalWgslStmts_cons [0, 1] [2] nLanes oracle 0 act _ [] act _ ns hEvD act _ ns (evalWgslStmts_nil _ _ _ _ _ _)
    have h1 := evalWgslStmts_cons [0, 1] [2] nLanes oracle 0 act _ _ act _ 0
      (evalWgslStmt_barrier_uniform _ _ _ _ 0) act _ ns h2
    refine ⟨act, _, ns, h1, ?_, ?_⟩
    · intro mask hm
      simp only [List.append_nil, List.mem_cons, List.not_mem_nil, or_false] at hm
      subst hm; exact hUB
    · intro s hs
      simp only [List.nil_append, List.append_nil] at hs
      exact hWs s hs
  · -- deckVisbuf
    unfold evalWgslWorkgroup deckModuleSpec
    dsimp only
    have h1 := evalWgslStmts_cons [0] [2] nLanes oracle 0 act (.returnStmt "out") []
      (List.replicate act.length false) _ 0 (evalWgslStmt_returnStmt _ _ _ _ 0 act "out")
      (List.replicate act.length false) _ 0 (evalWgslStmts_nil _ _ _ _ 0 _)
    exact ⟨_, _, 0, h1, fun _ h => by simp at h, fun _ h => by simp at h⟩
  · -- deckPresent
    unfold evalWgslWorkgroup deckModuleSpec
    dsimp only
    have h1 := evalWgslStmts_cons [0] [2] nLanes oracle 0 act (.returnStmt "vec4<f32>(col, 1.0)") []
      (List.replicate act.length false) _ 0 (evalWgslStmt_returnStmt _ _ _ _ 0 act "vec4<f32>(col, 1.0)")
      (List.replicate act.length false) _ 0 (evalWgslStmts_nil _ _ _ _ 0 _)
    exact ⟨_, _, 0, h1, fun _ h => by simp at h, fun _ h => by simp at h⟩

-- ============================================================================
-- Section 2: Compositional Emitted WGSL Source Verification (`8/8` Production Shaders)
-- ============================================================================

private theorem genHdr_prepend (fname rest : String) :
    "// @generated by wrela-lean" ++ (" (WgslIR Core WebGPU 1.0)\n// Module: " ++ fname ++ "\n\n" ++ rest) =
    ("// @generated by wrela-lean (WgslIR Core WebGPU 1.0)\n// Module: " ++ fname ++ "\n\n") ++ rest := by
  simp only [← String.append_assoc]; rfl

private theorem natListContainsSub_self (l : List Nat) (hl : l ≠ []) :
    natListContainsSub l l = true := by
  cases l with
  | nil => exact absurd rfl hl
  | cons x xs =>
    unfold natListContainsSub; simp only [Bool.or_eq_true]; left
    have hRefl : ∀ (u : List Nat), natListStartsWith u u = true := by
      intro u; induction u with | nil => rfl | cons a as ih => unfold natListStartsWith; simp [ih]
    exact hRefl (x :: xs)

private theorem alu_has_canon :
    natListContainsSub aluClean (strToNats canonicalFluxSafeF32Norm) = true ∧
    natListContainsSub aluClean (strToNats canonicalFluxWrapPiNorm) = true ∧
    natListContainsSub aluClean (canonicalFluxStepAluChars.map Char.toNat) = true := by
  have h1Ne : aluC1 ≠ [] := by decide
  have h2Ne : aluC2 ≠ [] := by decide
  have h3Ne : aluC3 ++ (aluC4 ++ (aluC5 ++ aluC6)) ≠ [] := by
    intro h; have hL : aluC3.length > 0 := by decide
    have h0 := congrArg List.length h
    simp only [List.length_append, List.length_nil] at h0; omega
  refine ⟨?_, ?_, ?_⟩
  · unfold aluClean; apply natListContainsSub_append_left
    rw [← alu_canonical_parts.1]; exact natListContainsSub_self aluC1 h1Ne
  · unfold aluClean; apply natListContainsSub_append_right; apply natListContainsSub_append_left
    rw [← alu_canonical_parts.2.1]; exact natListContainsSub_self aluC2 h2Ne
  · unfold aluClean; apply natListContainsSub_append_right; apply natListContainsSub_append_right
    rw [← alu_canonical_parts.2.2]; exact natListContainsSub_self _ h3Ne

private theorem exec_has_canon :
    natListContainsSub execClean (canonicalFluxExecProgChars.map Char.toNat) = true := by
  rw [← exec_canonical]
  exact natListContainsSub_self execClean (by
    unfold execClean; intro h; have hL : execC1.length > 0 := by decide
    have h0 := congrArg List.length h
    simp only [List.length_append, List.length_nil] at h0; omega)

private theorem findAtBraceDepthZeroNat_at_start (needle tail acc : List Nat)
    (hNe : needle ≠ []) (hBnd : acc = [] ∨ acc.head? = some 59 ∨ acc.head? = some 125) :
    findAtBraceDepthZeroNat needle 0 acc (needle ++ tail) = some acc.reverse := by
  cases needle with
  | nil => exact absurd rfl hNe
  | cons x xs =>
    simp only [List.cons_append]
    rw [findAtBraceDepthZeroNat.eq_def]
    have hRefl : ∀ u : List Nat, natListStartsWith u u = true := by
      intro u; induction u with | nil => rfl | cons a as ih => unfold natListStartsWith; simp [ih]
    have hSw : natListStartsWith (x :: (xs ++ tail)) (x :: xs) = true := by
      simpa [List.cons_append] using natListStartsWith_append_true (x :: xs) tail (x :: xs) (hRefl (x :: xs))
    rcases hBnd with rfl | h59 | h125
    · simp [hSw]
    · cases acc with
      | nil => cases h59
      | cons p ps => injection h59 with hp; subst hp; simp [hSw]
    · cases acc with
      | nil => cases h125
      | cons p ps => injection h125 with hp; subst hp; simp [hSw]

/-- Helper to prove `check_deckVisbuf` using `<= 320`-byte chunks (`vis1 ++ vis2`). -/
private theorem check_deckVisbuf :
    checkEmittedWgslSource (deckModuleSpec .deckVisbuf) (emitWgslSource (deckModuleSpec .deckVisbuf)) = true := by
  let vis1 :=
    "struct VisOut {\n" ++
    "  @location(0) id_mat: vec4<u32>,\n" ++
    "  @location(1) bary_aux: vec4<u32>,\n" ++
    "  @builtin(frag_depth) depth: f32,\n" ++
    "};\n\n" ++
    "@group(0) @binding(0) var<storage, read> vis_slab: array<u32>;\n\n" ++
    "@vertex fn vs_vis_box(@builtin(vertex_index) vid: u32) -> @builtin(position) vec4<f32> {\n" ++
    "  let x = f32((vid & 1u) * 2u) - 1.0;\n" ++
    "  let y = f32(((vid >> 1u) & 1u) * 2u) - 1.0;\n" ++
    "  return vec4<f32>(x, y, 0.5, 1.0);\n" ++
    "}\n\n"
  let vis2 :=
    "@fragment fn fs_vis(@builtin(position) pos: vec4<f32>) -> VisOut {\n" ++
    "  let id = vis_slab[u32(pos.x) & 0xFFu];\n" ++
    "  var out: VisOut;\n" ++
    "  out.id_mat = vec4<u32>(id, 1u, 0u, 0u);\n" ++
    "  out.bary_aux = vec4<u32>(u32(pos.x), u32(pos.y), 0u, 0u);\n" ++
    "  out.depth = clamp(pos.z, 0.0, 1.0);\n" ++
    "  return out;\n" ++
    "}\n"
  let rest := vis1 ++ vis2
  have hSrcEq : emitWgslSource (deckModuleSpec .deckVisbuf) =
      ("// @generated by wrela-lean (WgslIR Core WebGPU 1.0)\n// Module: " ++ "web/deck_visbuf.wgsl" ++ "\n\n") ++ rest := by
    have hB : emitWgslStmts "  " (deckModuleSpec .deckVisbuf).body = "  return out;\n" := by
      simp only [deckModuleSpec, emitWgslStmts, String.append_assoc]; rfl
    unfold emitWgslSource emitWgslBody
    rw [hB]
    dsimp only [deckModuleSpec, WgslModuleId.filename]
    rw [← genHdr_prepend "web/deck_visbuf.wgsl" rest]
    simp only [rest, vis1, vis2, String.append_assoc]
  have h1F : strToNats vis1 = fastNats vis1 := strToNats_eq_fastNats _ (by decide)
  have h2F : strToNats vis2 = fastNats vis2 := strToNats_eq_fastNats _ (by decide)
  have hSN := strip_norm_2 vis1 vis2 125 (Or.inr rfl) h1F h2F (by decide) (by decide) (by decide)
    ⟨(fastNats vis1).take ((fastNats vis1).length - 3), [10, 10], by decide, by decide⟩
  have hHdr := strip_norm_gen_hdr "web/deck_visbuf.wgsl" rest _ (by decide) hSN.1
  have hRestAscii : (strToNats rest).all isAllowedWgslCodepoint = true := by
    simp only [rest, strToNats_append, List.all_append, h1F, h2F]
    exact Bool.and_eq_true _ _ |>.mpr ⟨by decide, by decide⟩
  unfold checkEmittedWgslSource checkEmittedWgslNats
  rw [hSrcEq, strToNats_append, List.all_append, hHdr.1, hRestAscii, ← strToNats_append, hHdr.2.1, hHdr.2.2.1]
  have hBodyStrip : stripWgslCommentsNat .normal [] ((renderWgslStmtsChars [] (deckModuleSpec .deckVisbuf).body).map Char.toNat) =
      some (fastNats "return out;\n") := by decide
  have hBodySafe : (!(deckModuleSpec .deckVisbuf).body.isEmpty && wgslIrSafeStmts (deckModuleSpec .deckVisbuf).body) = true := by decide
  simp only [hBodySafe, hBodyStrip, Bool.and_true, Bool.not_true, Bool.or_self, Bool.false_eq_true, ↓reduceIte, hHdr.2.2.2]
  let c1 := fastNats (
    "struct VisOut{@location(0)id_mat:vec4<u32>,@location(1)bary_aux:vec4<u32>,@builtin(frag_depth)depth:f32,};" ++
    "@group(0)@binding(0)var<storage,read>vis_slab:array<u32>;" ++
    "@vertex fn vs_vis_box(@builtin(vertex_index)vid:u32)->@builtin(position)vec4<f32>{" ++
    "let x=f32((vid&1u)*2u)-1.0;let y=f32(((vid>>1u)&1u)*2u)-1.0;return vec4<f32>(x,y,0.5,1.0);}")
  let c2 := fastNats (
    "@fragment fn fs_vis(@builtin(position)pos:vec4<f32>)->VisOut{" ++
    "let id=vis_slab[u32(pos.x)&0xFFu];var out:VisOut;out.id_mat=vec4<u32>(id,1u,0u,0u);" ++
    "out.bary_aux=vec4<u32>(u32(pos.x),u32(pos.y),0u,0u);out.depth=clamp(pos.z,0.0,1.0);return out;}")
  have hN1 : normalizeWgslWsNat false false [] (fastNats vis1) = c1 := by decide
  have hN2 : normalizeWgslWsNat false false [] (fastNats vis2) = c2 := by decide
  rw [hSN.2, hN1, hN2]
  dsimp only [deckModuleSpec, hasEnableDirectiveNat, hasAliasDirectiveNat]
  have hM1 : MainChunkOk c1 125 1 1 0 0 0 0 0 1 0 0 1 0 := mainChunkOk_of_dec (by decide)
  have hM2 : MainChunkOk c2 125 0 0 0 0 0 0 0 0 1 0 0 0 := mainChunkOk_of_dec (by decide)
  have hM := mainChunkOk_append hM1 hM2 (by decide) (by decide) (by decide) (by decide)
  have hBnd : checkBindingsSinglePass 1 0 0 (c1 ++ c2) = true := by
    rw [checkBindingsSinglePass_append_step 1 c1 c2 125 (Or.inr rfl) hM1.lastTerm 0 1 0 (by decide)]
    exact checkBindingsSinglePass_noGroupOrBinding 1 c2 (by decide) (by decide) 1 0
  have hSram : sumWorkgroupSramBytesNat 0 (c1 ++ c2) = some 0 := by
    rw [sumWorkgroupSramBytesNat_append_none c1 c2 0 125 hM1.lastTerm (by decide) hM1.noWg]
    decide
  have hEnt : extractEntrypointBodyNat (strToNats "@fragment fn fs_vis(") (c1 ++ c2) =
      extractEntrypointBodyNat (strToNats "@fragment fn fs_vis(") c2 :=
    extractEntrypointBodyNat_append_skip _ c1 c2 125 hM1.lastTerm (by decide) (by decide)
  have hCntVs : countSubNatAux (strToNats "@vertex fn vs_vis_box(") 0 (c1 ++ c2) = 1 := by
    rw [countSubNatAux_append_term _ c1 c2 125 hM1.lastTerm (by decide) (by decide),
        show countSubNatAux (strToNats "@vertex fn vs_vis_box(") 0 c1 = 1 by decide,
        show countSubNatAux (strToNats "@vertex fn vs_vis_box(") 0 c2 = 0 by decide]
  have hCntFs : countSubNatAux (strToNats "@fragment fn fs_vis(") 0 (c1 ++ c2) = 1 := by
    rw [countSubNatAux_append_term _ c1 c2 125 hM1.lastTerm (by decide) (by decide),
        show countSubNatAux (strToNats "@fragment fn fs_vis(") 0 c1 = 0 by decide,
        show countSubNatAux (strToNats "@fragment fn fs_vis(") 0 c2 = 1 by decide]
  rw [hBnd, hM.noShadow, hM.noPriv, hM.noPtr, hM.noEnable, hM.noReq, hM.noAlias,
      hM.noStBar, hM.noTxBar, hM.noTxStor, hM.noR32f,
      hM.cntSt, hM.cntStR, hM.cntStRW, hM.cntTex, hSram, hM.cntBar, hM.cntWgL,
      hEnt, hM.cntComp, hM.cntVert, hM.cntFrag, hM.cntG0, hCntVs, hCntFs]
  decide

private theorem check_deckPresent :
    checkEmittedWgslSource (deckModuleSpec .deckPresent) (emitWgslSource (deckModuleSpec .deckPresent)) = true := by
  let pr1 :=
    "struct PresentUni {\n" ++
    "  resolution: vec4<f32>,\n" ++
    "  scene_info: vec4<f32>,\n" ++
    "};\n\n" ++
    "@group(0) @binding(0) var<storage, read> fb_slab: array<u32>;\n" ++
    "@group(0) @binding(1) var<uniform> present_uni: PresentUni;\n\n" ++
    "struct VsOut {\n" ++
    "  @builtin(position) pos: vec4<f32>,\n" ++
    "  @location(0) uv: vec2<f32>,\n" ++
    "};\n\n"
  let pr2 :=
    "@vertex fn vs_main(@builtin(vertex_index) vid: u32) -> VsOut {\n" ++
    "  var out: VsOut;\n" ++
    "  let x = f32((vid << 1u) & 2u);\n" ++
    "  let y = f32(vid & 2u);\n" ++
    "  out.pos = vec4<f32>(x * 2.0 - 1.0, 1.0 - y * 2.0, 0.0, 1.0);\n" ++
    "  out.uv = vec2<f32>(x, y);\n" ++
    "  return out;\n" ++
    "}\n\n"
  let pr3 :=
    "@fragment fn fs_main(inp: VsOut) -> @location(0) vec4<f32> {\n" ++
    "  let w = u32(max(present_uni.resolution.x, 1.0));\n" ++
    "  let h = u32(max(present_uni.resolution.y, 1.0));\n" ++
    "  let px = min(u32(inp.uv.x * f32(w)), w - 1u);\n" ++
    "  let py = min(u32(inp.uv.y * f32(h)), h - 1u);\n" ++
    "  let packed = fb_slab[(py * w + px) & 0xFFFFFu];\n" ++
    "  let t = bitcast<f32>(packed);\n"
  let pr4 :=
    "  let sky = mix(vec3<f32>(0.12, 0.19, 0.34), vec3<f32>(0.68, 0.78, 0.90), clamp(1.0 - inp.uv.y, 0.0, 1.0));\n" ++
    "  let shade = clamp(1.0 - t * 0.08, 0.12, 0.96);\n" ++
    "  let warm = vec3<f32>(0.76, 0.56, 0.36) * shade + vec3<f32>(0.10, 0.14, 0.22) * (1.0 - shade);\n" ++
    "  let hit = select(0.0, 1.0, t > 0.01 && t < 38.0);\n" ++
    "  let col = mix(sky, warm, hit);\n" ++
    "  return vec4<f32>(col, 1.0);\n" ++
    "}\n"
  let rest := pr1 ++ (pr2 ++ (pr3 ++ pr4))
  have hSrcEq : emitWgslSource (deckModuleSpec .deckPresent) =
      ("// @generated by wrela-lean (WgslIR Core WebGPU 1.0)\n// Module: " ++ "web/deck_present.wgsl" ++ "\n\n") ++ rest := by
    have hB : emitWgslStmts "  " (deckModuleSpec .deckPresent).body = "  return vec4<f32>(col, 1.0);\n" := by
      simp only [deckModuleSpec, emitWgslStmts, String.append_assoc]; rfl
    unfold emitWgslSource emitWgslBody
    rw [hB]
    dsimp only [deckModuleSpec, WgslModuleId.filename]
    rw [← genHdr_prepend "web/deck_present.wgsl" rest]
    simp only [rest, pr1, pr2, pr3, pr4, String.append_assoc]
  have h1F : strToNats pr1 = fastNats pr1 := strToNats_eq_fastNats _ (by decide)
  have h2F : strToNats pr2 = fastNats pr2 := strToNats_eq_fastNats _ (by decide)
  have h3F : strToNats pr3 = fastNats pr3 := strToNats_eq_fastNats _ (by decide)
  have h4F : strToNats pr4 = fastNats pr4 := strToNats_eq_fastNats _ (by decide)
  have hSN34 := strip_norm_2 pr3 pr4 59 (Or.inl rfl) h3F h4F (by decide) (by decide) (by decide)
    ⟨(fastNats pr3).take ((fastNats pr3).length - 2), [10], by decide, by decide⟩
  have hSN234 := strip_norm_append_brace_nl pr2 (pr3 ++ pr4) pr2 (by rw [h2F]; decide) (by rw [h2F]; decide)
    (by rw [h2F]; exact ⟨(fastNats pr2).take ((fastNats pr2).length - 3), [10, 10], by decide, by decide⟩) _ hSN34.1
  have hSN1234 := strip_norm_append_semi_nl pr1 (pr2 ++ (pr3 ++ pr4)) pr1 (by rw [h1F]; decide) (by rw [h1F]; decide)
    (by rw [h1F]; exact ⟨(fastNats pr1).take ((fastNats pr1).length - 3), [10, 10], by decide, by decide⟩) _ hSN234.1
  have hHdr := strip_norm_gen_hdr "web/deck_present.wgsl" rest _ (by decide) hSN1234.1
  have hRestAscii : (strToNats rest).all isAllowedWgslCodepoint = true := by
    simp only [rest, strToNats_append, List.all_append, h1F, h2F, h3F, h4F]
    have ha : (fastNats pr1).all isAllowedWgslCodepoint = true := by decide
    have hb : (fastNats pr2).all isAllowedWgslCodepoint = true := by decide
    have hc : (fastNats pr3).all isAllowedWgslCodepoint = true := by decide
    have hd : (fastNats pr4).all isAllowedWgslCodepoint = true := by decide
    rw [ha, hb, hc, hd]; rfl
  unfold checkEmittedWgslSource checkEmittedWgslNats
  rw [hSrcEq, strToNats_append, List.all_append, hHdr.1, hRestAscii, ← strToNats_append, hHdr.2.1, hHdr.2.2.1]
  have hBodyStrip : stripWgslCommentsNat .normal [] ((renderWgslStmtsChars [] (deckModuleSpec .deckPresent).body).map Char.toNat) =
      some (fastNats "return vec4<f32>(col, 1.0);\n") := by decide
  have hBodySafe : (!(deckModuleSpec .deckPresent).body.isEmpty && wgslIrSafeStmts (deckModuleSpec .deckPresent).body) = true := by decide
  simp only [hBodySafe, hBodyStrip, Bool.and_true, Bool.not_true, Bool.or_self, Bool.false_eq_true, ↓reduceIte, hHdr.2.2.2]
  let c1 := fastNats (
    "struct PresentUni{resolution:vec4<f32>,scene_info:vec4<f32>,};" ++
    "@group(0)@binding(0)var<storage,read>fb_slab:array<u32>;" ++
    "@group(0)@binding(1)var<uniform>present_uni:PresentUni;" ++
    "struct VsOut{@builtin(position)pos:vec4<f32>,@location(0)uv:vec2<f32>,};")
  let c2 := fastNats (
    "@vertex fn vs_main(@builtin(vertex_index)vid:u32)->VsOut{" ++
    "var out:VsOut;let x=f32((vid<<1u)&2u);let y=f32(vid&2u);" ++
    "out.pos=vec4<f32>(x*2.0-1.0,1.0-y*2.0,0.0,1.0);out.uv=vec2<f32>(x,y);return out;}")
  let c3 := fastNats (
    "@fragment fn fs_main(inp:VsOut)->@location(0)vec4<f32>{" ++
    "let w=u32(max(present_uni.resolution.x,1.0));let h=u32(max(present_uni.resolution.y,1.0));" ++
    "let px=min(u32(inp.uv.x*f32(w)),w-1u);let py=min(u32(inp.uv.y*f32(h)),h-1u);" ++
    "let packed=fb_slab[(py*w+px)&0xFFFFFu];let t=bitcast<f32>(packed);")
  let c4 := fastNats (
    "let sky=mix(vec3<f32>(0.12,0.19,0.34),vec3<f32>(0.68,0.78,0.90),clamp(1.0-inp.uv.y,0.0,1.0));" ++
    "let shade=clamp(1.0-t*0.08,0.12,0.96);" ++
    "let warm=vec3<f32>(0.76,0.56,0.36)*shade+vec3<f32>(0.10,0.14,0.22)*(1.0-shade);" ++
    "let hit=select(0.0,1.0,t>0.01&&t<38.0);let col=mix(sky,warm,hit);return vec4<f32>(col,1.0);}")
  have hN1 : normalizeWgslWsNat false false [] (fastNats pr1) = c1 := by decide
  have hN2 : normalizeWgslWsNat false false [] (fastNats pr2) = c2 := by decide
  have hN3 : normalizeWgslWsNat false false [] (fastNats pr3) = c3 := by decide
  have hN4 : normalizeWgslWsNat false false [] (fastNats pr4) = c4 := by decide
  have hCleanEq : normalizeWgslWsNat false false [] (strToNats pr1 ++ (strToNats pr2 ++ (strToNats pr3 ++ strToNats pr4))) =
      c1 ++ (c2 ++ (c3 ++ c4)) := by
    rw [hSN1234.2, hSN234.2, hSN34.2, h1F, h2F, hN1, hN2, hN3, hN4]
  rw [hCleanEq]
  dsimp only [deckModuleSpec, hasEnableDirectiveNat, hasAliasDirectiveNat]
  have hM1 : MainChunkOk c1 59 1 1 0 0 0 0 0 0 0 0 1 0 := mainChunkOk_of_dec (by decide)
  have hM2 : MainChunkOk c2 125 0 0 0 0 0 0 0 1 0 0 0 0 := mainChunkOk_of_dec (by decide)
  have hM3 : MainChunkOk c3 59 0 0 0 0 0 0 0 0 1 0 0 0 := mainChunkOk_of_dec (by decide)
  have hM4 : MainChunkOk c4 125 0 0 0 0 0 0 0 0 0 0 0 0 := mainChunkOk_of_dec (by decide)
  have hM34 := mainChunkOk_append hM3 hM4 (by decide) (by decide) (by decide) (by decide)
  have hM234 := mainChunkOk_append hM2 hM34 (by decide) (by decide) (by decide) (by decide)
  have hM := mainChunkOk_append hM1 hM234 (by decide) (by decide) (by decide) (by decide)
  have hBnd : checkBindingsSinglePass 1 0 0 (c1 ++ (c2 ++ (c3 ++ c4))) = true := by
    rw [checkBindingsSinglePass_append_step 1 c1 _ 59 (Or.inl rfl) hM1.lastTerm 0 3 0 (by decide)]
    refine checkBindingsSinglePass_noGroupOrBinding 1 _ ?_ ?_ 3 0
    · rw [natListContainsSub_append_term c2 _ _ 125 hM2.lastTerm (by decide) (by decide),
          natListContainsSub_append_term c3 _ _ 59 hM3.lastTerm (by decide) (by decide),
          show natListContainsSub c2 (strToNats "@group(") = false by decide,
          show natListContainsSub c3 (strToNats "@group(") = false by decide,
          show natListContainsSub c4 (strToNats "@group(") = false by decide]; rfl
    · rw [natListContainsSub_append_term c2 _ _ 125 hM2.lastTerm (by decide) (by decide),
          natListContainsSub_append_term c3 _ _ 59 hM3.lastTerm (by decide) (by decide),
          show natListContainsSub c2 (strToNats "@binding(") = false by decide,
          show natListContainsSub c3 (strToNats "@binding(") = false by decide,
          show natListContainsSub c4 (strToNats "@binding(") = false by decide]; rfl
  have hSram : sumWorkgroupSramBytesNat 0 (c1 ++ (c2 ++ (c3 ++ c4))) = some 0 := by
    rw [sumWorkgroupSramBytesNat_append_none c1 _ 0 59 hM1.lastTerm (by decide) hM1.noWg,
        sumWorkgroupSramBytesNat_append_none c2 _ 0 125 hM2.lastTerm (by decide) hM2.noWg,
        sumWorkgroupSramBytesNat_append_none c3 _ 0 59 hM3.lastTerm (by decide) hM3.noWg]
    decide
  let c3Body := fastNats (
    "let w=u32(max(present_uni.resolution.x,1.0));let h=u32(max(present_uni.resolution.y,1.0));" ++
    "let px=min(u32(inp.uv.x*f32(w)),w-1u);let py=min(u32(inp.uv.y*f32(h)),h-1u);" ++
    "let packed=fb_slab[(py*w+px)&0xFFFFFu];let t=bitcast<f32>(packed);")
  let c4Inner := fastNats (
    "let sky=mix(vec3<f32>(0.12,0.19,0.34),vec3<f32>(0.68,0.78,0.90),clamp(1.0-inp.uv.y,0.0,1.0));" ++
    "let shade=clamp(1.0-t*0.08,0.12,0.96);" ++
    "let warm=vec3<f32>(0.76,0.56,0.36)*shade+vec3<f32>(0.10,0.14,0.22)*(1.0-shade);" ++
    "let hit=select(0.0,1.0,t>0.01&&t<38.0);let col=mix(sky,warm,hit);return vec4<f32>(col,1.0);")
  have hEnt : extractEntrypointBodyNat (strToNats "@fragment fn fs_main(") (c1 ++ (c2 ++ (c3 ++ c4))) =
      some (c3Body ++ c4Inner) := by
    rw [extractEntrypointBodyNat_append_skip _ c1 _ 59 hM1.lastTerm (by decide) (by decide),
        extractEntrypointBodyNat_append_skip _ c2 _ 125 hM2.lastTerm (by decide) (by decide),
        extractEntrypointBodyNat_of_hdr _ c3 c4 c3Body (by decide) (by decide) (by decide) (by decide),
        collectBracedBodyNat_append 1 [] c3Body c4 1 (by decide),
        List.append_nil,
        collectBracedBodyNat_finish 1 c3Body.reverse c4 c4Inner (by decide),
        List.reverse_reverse]
  let bodyNeedle := normalizeWgslWsNat false false [] (fastNats "return vec4<f32>(col, 1.0);\n")
  let c4Before := fastNats (
    "let sky=mix(vec3<f32>(0.12,0.19,0.34),vec3<f32>(0.68,0.78,0.90),clamp(1.0-inp.uv.y,0.0,1.0));" ++
    "let shade=clamp(1.0-t*0.08,0.12,0.96);" ++
    "let warm=vec3<f32>(0.76,0.56,0.36)*shade+vec3<f32>(0.10,0.14,0.22)*(1.0-shade);" ++
    "let hit=select(0.0,1.0,t>0.01&&t<38.0);let col=mix(sky,warm,hit);")
  have hFind : findAtBraceDepthZeroNat bodyNeedle 0 [] (c3Body ++ c4Inner) = some (c3Body ++ c4Before) := by
    rw [findAtBraceDepthZeroNat_append_skip bodyNeedle (strToNats "return ") 0 [] c3Body c4Inner 0 59
          (by decide) (by decide) (by decide) (by decide) (by decide),
        List.append_nil]
    have hAcc := findAtBraceDepthZeroNat_acc bodyNeedle 0 [] c3Body.reverse c4Inner c4Before
      (Or.inr (Or.inl (by decide))) (by decide)
    simpa [List.reverse_reverse] using hAcc
  have hNoRet : hasWordReturnNat false (c3Body ++ c4Before) = false := by
    rw [hasWordReturnNat_append_term c3Body c4Before 59 (by decide) rfl (by decide) false,
        show hasWordReturnNat false c3Body = false by decide,
        show hasWordReturnNat false c4Before = false by decide]; rfl
  have hCntVs : countSubNatAux (strToNats "@vertex fn vs_main(") 0 (c1 ++ (c2 ++ (c3 ++ c4))) = 1 := by
    rw [countSubNatAux_append_term _ c1 _ 59 hM1.lastTerm (by decide) (by decide),
        countSubNatAux_append_term _ c2 _ 125 hM2.lastTerm (by decide) (by decide),
        countSubNatAux_append_term _ c3 c4 59 hM3.lastTerm (by decide) (by decide),
        show countSubNatAux (strToNats "@vertex fn vs_main(") 0 c1 = 0 by decide,
        show countSubNatAux (strToNats "@vertex fn vs_main(") 0 c2 = 1 by decide,
        show countSubNatAux (strToNats "@vertex fn vs_main(") 0 c3 = 0 by decide,
        show countSubNatAux (strToNats "@vertex fn vs_main(") 0 c4 = 0 by decide]
  have hCntFs : countSubNatAux (strToNats "@fragment fn fs_main(") 0 (c1 ++ (c2 ++ (c3 ++ c4))) = 1 := by
    rw [countSubNatAux_append_term _ c1 _ 59 hM1.lastTerm (by decide) (by decide),
        countSubNatAux_append_term _ c2 _ 125 hM2.lastTerm (by decide) (by decide),
        countSubNatAux_append_term _ c3 c4 59 hM3.lastTerm (by decide) (by decide),
        show countSubNatAux (strToNats "@fragment fn fs_main(") 0 c1 = 0 by decide,
        show countSubNatAux (strToNats "@fragment fn fs_main(") 0 c2 = 0 by decide,
        show countSubNatAux (strToNats "@fragment fn fs_main(") 0 c3 = 1 by decide,
        show countSubNatAux (strToNats "@fragment fn fs_main(") 0 c4 = 0 by decide]
  rw [hBnd, hM.noShadow, hM.noPriv, hM.noPtr, hM.noEnable, hM.noReq, hM.noAlias,
      hM.noStBar, hM.noTxBar, hM.noTxStor, hM.noR32f,
      hM.cntSt, hM.cntStR, hM.cntStRW, hM.cntTex, hSram, hM.cntBar, hM.cntWgL,
      hEnt]
  dsimp only
  rw [hFind]
  dsimp only
  rw [hNoRet, hM.cntComp, hM.cntVert, hM.cntFrag, hM.cntG0, hCntVs, hCntFs]
  decide

private theorem check_deckAdmin :
    checkEmittedWgslSource (deckModuleSpec .deckAdmin) (emitWgslSource (deckModuleSpec .deckAdmin)) = true := by
  let ad1 :=
    "@compute @workgroup_size(64, 1, 1)\n" ++
    "fn main(@builtin(global_invocation_id) gid: vec3<u32>) {\n" ++
    "  if (gid.x == 0u) {\n" ++
    "    pong_out_slab[0u] = max(1u, dispatch_ubo.tile_x);\n" ++
    "    pong_out_slab[1u] = max(1u, dispatch_ubo.tile_y);\n" ++
    "    pong_out_slab[2u] = 1u;\n" ++
    "  }\n"
  let ad2 :=
    "  let _s = textureSampleLevel(sdf_atlas_3d, smp_linear, vec3<f32>(0.5), 0.0).x +\n" ++
    "           textureSampleLevel(mat_atlas_3d, smp_linear, vec3<f32>(0.5), 0.0).x +\n" ++
    "           textureSampleLevel(bilinear_2d_array, smp_linear, vec2<f32>(0.5), 0i, 0.0).x;\n" ++
    "  if (gid.x == 0u && _s < -1e30 && ro_slab[0u] == 0xFFFFFFFFu && ping_in_slab[0u] == 0xFFFFFFFFu) {\n" ++
    "    atomicAdd(&atomic_slab[0u], 1u);\n" ++
    "  }\n" ++
    "}\n"
  let mainSrc := ad1 ++ ad2
  let rest := computeBindingsHeader ++ mainSrc
  have hSrcEq : emitWgslSource (deckModuleSpec .deckAdmin) =
      ("// @generated by wrela-lean (WgslIR Core WebGPU 1.0)\n// Module: " ++ "web/deck_admin.wgsl" ++ "\n\n") ++ rest := by
    have hB : emitWgslStmts "  " (deckModuleSpec .deckAdmin).body =
        "  if (gid.x == 0u) {\n" ++
        "    pong_out_slab[0u] = max(1u, dispatch_ubo.tile_x);\n" ++
        "    pong_out_slab[1u] = max(1u, dispatch_ubo.tile_y);\n" ++
        "    pong_out_slab[2u] = 1u;\n" ++
        "  }\n" := by
      have hL1 : "  " ++ "if (" ++ "gid.x == 0u" ++ ") {\n" = "  if (gid.x == 0u) {\n" := rfl
      have hL2 : ("  " ++ "  " ++ "pong_out_slab") ++ "[" ++ "0u" ++ "] = " ++ "max(1u, dispatch_ubo.tile_x)" ++ ";\n" =
          "    pong_out_slab[0u] = max(1u, dispatch_ubo.tile_x);\n" := by
        have a : ("  " ++ "  " ++ "pong_out_slab") ++ "[" ++ "0u" ++ "] = " = "    pong_out_slab[0u] = " := rfl
        have b : "max(1u, dispatch_ubo.tile_x)" ++ ";\n" = "max(1u, dispatch_ubo.tile_x);\n" := rfl
        rw [a, String.append_assoc, b]; rfl
      have hL3 : ("  " ++ "  " ++ "pong_out_slab") ++ "[" ++ "1u" ++ "] = " ++ "max(1u, dispatch_ubo.tile_y)" ++ ";\n" =
          "    pong_out_slab[1u] = max(1u, dispatch_ubo.tile_y);\n" := by
        have a : ("  " ++ "  " ++ "pong_out_slab") ++ "[" ++ "1u" ++ "] = " = "    pong_out_slab[1u] = " := rfl
        have b : "max(1u, dispatch_ubo.tile_y)" ++ ";\n" = "max(1u, dispatch_ubo.tile_y);\n" := rfl
        rw [a, String.append_assoc, b]; rfl
      have hL4 : ("  " ++ "  " ++ "pong_out_slab") ++ "[" ++ "2u" ++ "] = " ++ "1u" ++ ";\n" =
          "    pong_out_slab[2u] = 1u;\n" := rfl
      have hL5 : "  " ++ ("}" ++ "\n") = "  }\n" := rfl
      simp only [deckModuleSpec, emitWgslStmts, List.isEmpty, show (2 == 0) = false from rfl,
        show (2 == 1) = false from rfl, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte,
        String.append_empty, hL1, hL2, hL3, hL4]
      simp only [String.append_assoc, hL5]
    unfold emitWgslSource emitWgslBody
    rw [hB]
    dsimp only [deckModuleSpec, WgslModuleId.filename]
    rw [← genHdr_prepend "web/deck_admin.wgsl" rest]
    simp only [rest, mainSrc, ad1, ad2, String.append_assoc]
  have h1F : strToNats ad1 = fastNats ad1 := strToNats_eq_fastNats _ (by decide)
  have h2F : strToNats ad2 = fastNats ad2 := strToNats_eq_fastNats _ (by decide)
  have hSN := strip_norm_2 ad1 ad2 125 (Or.inr rfl) h1F h2F (by decide) (by decide) (by decide)
    ⟨(fastNats ad1).take ((fastNats ad1).length - 2), [10], by decide, by decide⟩
  have hRestSN := strip_norm_prepend_bindings mainSrc (strToNats ad1 ++ strToNats ad2) hSN.1
  have hHdr := strip_norm_gen_hdr "web/deck_admin.wgsl" rest _ (by decide) hRestSN.1
  have hRestAscii : (strToNats rest).all isAllowedWgslCodepoint = true := by
    simp only [rest, mainSrc, strToNats_append, List.all_append, bindings_ascii, Bool.true_and, h1F, h2F]
    exact Bool.and_eq_true _ _ |>.mpr ⟨by decide, by decide⟩
  unfold checkEmittedWgslSource checkEmittedWgslNats
  rw [hSrcEq, strToNats_append, List.all_append, hHdr.1, hRestAscii, ← strToNats_append, hHdr.2.1, hHdr.2.2.1]
  have hBodySafe : (!(deckModuleSpec .deckAdmin).body.isEmpty && wgslIrSafeStmts (deckModuleSpec .deckAdmin).body) = true := by decide
  have hBodyStrip : stripWgslCommentsNat .normal [] ((renderWgslStmtsChars [] (deckModuleSpec .deckAdmin).body).map Char.toNat) =
      some (fastNats "if (gid.x == 0u) {\n  pong_out_slab[0u] = max(1u, dispatch_ubo.tile_x);\n  pong_out_slab[1u] = max(1u, dispatch_ubo.tile_y);\n  pong_out_slab[2u] = 1u;\n}\n") := by decide
  simp only [hBodySafe, hBodyStrip, Bool.and_true, Bool.not_true, Bool.or_self, Bool.false_eq_true, ↓reduceIte, hHdr.2.2.2]
  let c1 := fastNats (
    "@compute@workgroup_size(64,1,1)fn main(@builtin(global_invocation_id)gid:vec3<u32>){" ++
    "if(gid.x==0u){pong_out_slab[0u]=max(1u,dispatch_ubo.tile_x);pong_out_slab[1u]=max(1u,dispatch_ubo.tile_y);pong_out_slab[2u]=1u;}")
  let c2 := fastNats (
    "let _s=textureSampleLevel(sdf_atlas_3d,smp_linear,vec3<f32>(0.5),0.0).x+" ++
    "textureSampleLevel(mat_atlas_3d,smp_linear,vec3<f32>(0.5),0.0).x+" ++
    "textureSampleLevel(bilinear_2d_array,smp_linear,vec2<f32>(0.5),0i,0.0).x;" ++
    "if(gid.x==0u&&_s<-1e30&&ro_slab[0u]==0xFFFFFFFFu&&ping_in_slab[0u]==0xFFFFFFFFu){atomicAdd(&atomic_slab[0u],1u);}}")
  have hN1 : normalizeWgslWsNat false false [] (fastNats ad1) = c1 := by decide
  have hN2 : normalizeWgslWsNat false false [] (fastNats ad2) = c2 := by decide
  have hCleanEq : normalizeWgslWsNat false false [] (strToNats computeBindingsHeader ++ (strToNats ad1 ++ strToNats ad2)) =
      bindingsClean ++ (c1 ++ c2) := by
    rw [hRestSN.2, hSN.2, hN1, hN2]
  rw [hCleanEq]
  dsimp only [deckModuleSpec, hasEnableDirectiveNat, hasAliasDirectiveNat]
  have hM1 : MainChunkOk c1 125 0 0 0 0 0 0 1 0 0 1 0 0 := mainChunkOk_of_dec (by decide)
  have hM2 : MainChunkOk c2 125 0 0 0 0 0 0 0 0 0 0 0 0 := mainChunkOk_of_dec (by decide)
  have hM := mainChunkOk_append hM1 hM2 (by decide) (by decide) (by decide) (by decide)
  rcases check_bindings_prefix_skip (c1 ++ c2)
    (by rw [natListContainsSub_append_term c1 c2 _ 125 hM1.lastTerm (by decide) (by decide),
            show natListContainsSub c1 (strToNats "@group(") = false by decide,
            show natListContainsSub c2 (strToNats "@group(") = false by decide]; rfl)
    (by rw [natListContainsSub_append_term c1 c2 _ 125 hM1.lastTerm (by decide) (by decide),
            show natListContainsSub c1 (strToNats "@binding(") = false by decide,
            show natListContainsSub c2 (strToNats "@binding(") = false by decide]; rfl)
    with ⟨s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19,
          s20, s21, s22, s23, s24, s25, s26, s27, s28, s29⟩
  have hSram : sumWorkgroupSramBytesNat 0 (c1 ++ c2) = some 0 := by
    rw [sumWorkgroupSramBytesNat_append_none c1 c2 0 125 hM1.lastTerm (by decide) hM1.noWg]
    decide
  let ad1Body := fastNats "if(gid.x==0u){pong_out_slab[0u]=max(1u,dispatch_ubo.tile_x);pong_out_slab[1u]=max(1u,dispatch_ubo.tile_y);pong_out_slab[2u]=1u;}"
  let ad2Inner := fastNats (
    "let _s=textureSampleLevel(sdf_atlas_3d,smp_linear,vec3<f32>(0.5),0.0).x+" ++
    "textureSampleLevel(mat_atlas_3d,smp_linear,vec3<f32>(0.5),0.0).x+" ++
    "textureSampleLevel(bilinear_2d_array,smp_linear,vec2<f32>(0.5),0i,0.0).x;" ++
    "if(gid.x==0u&&_s<-1e30&&ro_slab[0u]==0xFFFFFFFFu&&ping_in_slab[0u]==0xFFFFFFFFu){atomicAdd(&atomic_slab[0u],1u);}")
  have hEnt : extractComputeMainBodyNat (c1 ++ c2) = some (ad1Body ++ ad2Inner) := by
    rw [extractComputeMainBodyNat_of_hdr c1 c2 (c1.drop 31) ad1Body (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
        collectBracedBodyNat_append 1 [] ad1Body c2 1 (by decide),
        List.append_nil,
        collectBracedBodyNat_finish 1 ad1Body.reverse c2 ad2Inner (by decide),
        List.reverse_reverse]
  let bodyNeedle := normalizeWgslWsNat false false []
    (fastNats "if (gid.x == 0u) {\n  pong_out_slab[0u] = max(1u, dispatch_ubo.tile_x);\n  pong_out_slab[1u] = max(1u, dispatch_ubo.tile_y);\n  pong_out_slab[2u] = 1u;\n}\n")
  have hFind : findAtBraceDepthZeroNat bodyNeedle 0 [] (ad1Body ++ ad2Inner) = some [] := by
    have hEq : ad1Body = bodyNeedle := by decide
    rw [hEq]
    cases hB : bodyNeedle with
    | nil => cases (show bodyNeedle ≠ [] by decide) hB
    | cons x xs =>
      simp only [List.cons_append]
      rw [findAtBraceDepthZeroNat.eq_def]
      have hSw : natListStartsWith (x :: (xs ++ ad2Inner)) (x :: xs) = true := by
        simpa [List.cons_append] using natListStartsWith_append_true (x :: xs) ad2Inner (x :: xs) (by rw [← hB]; decide)
      simp [hSw]
  simp only [s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19,
      s20, s21, s22, s23, s24, s25, s26, s27, s28, s29,
      hM.noShadow, hM.noPriv, hM.noPtr, hM.noEnable, hM.noReq, hM.noAlias,
      hM.noStBar, hM.noTxBar, hM.noTxStor, hM.noR32f,
      hM.cntSt, hM.cntStR, hM.cntStRW, hM.cntTex, hSram, hM.cntBar, hM.cntWgL,
      hEnt,
      hM.cntComp, hM.cntVert, hM.cntFrag, hM.cntMain, hM.cntG0, hM.cntG1, hM.noRoAsg, hM.noPiAsg]
  rw [hFind]
  decide

private theorem check_deckMicro12 :
    checkEmittedWgslSource (deckModuleSpec .deckMicro12) (emitWgslSource (deckModuleSpec .deckMicro12)) = true := by
  let mi1 :=
    "@compute @workgroup_size(64, 1, 1)\n" ++
    "fn main(@builtin(global_invocation_id) gid: vec3<u32>) {\n" ++
    "  let idx = gid.x;\n" ++
    "  let a = bitcast<f32>(ping_in_slab[idx & 0x3FFFu]);\n" ++
    "  let b = frame_uni.time_scene.x;\n" ++
    "  var acc: f32 = 0.0;\n" ++
    "  acc = flux_step_alu(1u, a, b, 0.0);\n" ++
    "  pong_out_slab[idx] = bitcast<u32>(acc);\n"
  let mi2 :=
    "  let _atlas = textureSampleLevel(sdf_atlas_3d, smp_linear, vec3<f32>(0.5), 0.0).x;\n" ++
    "  let _mat = textureSampleLevel(mat_atlas_3d, smp_linear, vec3<f32>(0.5), 0.0).x;\n" ++
    "  let _sky = textureSampleLevel(bilinear_2d_array, smp_linear, vec2<f32>(0.5), 0i, 0.0).x;\n" ++
    "  if (idx == 0u && _atlas + _mat + _sky < -1e30) { atomicAdd(&atomic_slab[0u], 1u); }\n" ++
    "}\n"
  let mainSrc := mi1 ++ mi2
  let rest := computeBindingsHeader ++ (fluxAluHelper ++ mainSrc)
  have hSrcEq : emitWgslSource (deckModuleSpec .deckMicro12) =
      ("// @generated by wrela-lean (WgslIR Core WebGPU 1.0)\n// Module: " ++ "web/deck_micro12.wgsl" ++ "\n\n") ++ rest := by
    have hB : emitWgslStmts "  " (deckModuleSpec .deckMicro12).body =
        "  acc = flux_step_alu(1u, a, b, 0.0);\n" ++
        "  pong_out_slab[idx] = bitcast<u32>(acc);\n" := by
      have hL1 : "  " ++ "acc" ++ " = " ++ "flux_step_alu(1u, a, b, 0.0)" ++ ";\n" =
          "  acc = flux_step_alu(1u, a, b, 0.0);\n" := by
        have a : "  " ++ "acc" ++ " = " = "  acc = " := rfl
        have b : "flux_step_alu(1u, a, b, 0.0)" ++ ";\n" = "flux_step_alu(1u, a, b, 0.0);\n" := rfl
        rw [a, String.append_assoc, b]; rfl
      have hL2 : ("  " ++ "pong_out_slab") ++ "[" ++ "idx" ++ "] = " ++ "bitcast<u32>(acc)" ++ ";\n" =
          "  pong_out_slab[idx] = bitcast<u32>(acc);\n" := by
        have a : ("  " ++ "pong_out_slab") ++ "[" ++ "idx" ++ "] = " = "  pong_out_slab[idx] = " := rfl
        have b : "bitcast<u32>(acc)" ++ ";\n" = "bitcast<u32>(acc);\n" := rfl
        rw [a, String.append_assoc, b]; rfl
      simp only [deckModuleSpec, emitWgslStmts, show (2 == 0) = false from rfl,
        show (2 == 1) = false from rfl, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte,
        String.append_empty, hL1, hL2]
    unfold emitWgslSource emitWgslBody
    rw [hB]
    dsimp only [deckModuleSpec, WgslModuleId.filename]
    rw [← genHdr_prepend "web/deck_micro12.wgsl" rest]
    simp only [rest, mainSrc, mi1, mi2, String.append_assoc]
  have h1F : strToNats mi1 = fastNats mi1 := strToNats_eq_fastNats _ (by decide)
  have h2F : strToNats mi2 = fastNats mi2 := strToNats_eq_fastNats _ (by decide)
  have hSN := strip_norm_2 mi1 mi2 59 (Or.inl rfl) h1F h2F (by decide) (by decide) (by decide)
    ⟨(fastNats mi1).take ((fastNats mi1).length - 2), [10], by decide, by decide⟩
  have hAluMain := strip_norm_prepend_alu mainSrc (strToNats mi1 ++ strToNats mi2) hSN.1
  have hAllSN := strip_norm_prepend_bindings (fluxAluHelper ++ mainSrc) _ hAluMain.1
  have hHdr := strip_norm_gen_hdr "web/deck_micro12.wgsl" rest _ (by decide) hAllSN.1
  have hRestAscii : (strToNats rest).all isAllowedWgslCodepoint = true := by
    simp only [rest, mainSrc, strToNats_append, List.all_append, bindings_ascii, alu_ascii, Bool.true_and, h1F, h2F]
    exact Bool.and_eq_true _ _ |>.mpr ⟨by decide, by decide⟩
  unfold checkEmittedWgslSource checkEmittedWgslNats
  rw [hSrcEq, strToNats_append, List.all_append, hHdr.1, hRestAscii, ← strToNats_append, hHdr.2.1, hHdr.2.2.1]
  have hBodySafe : (!(deckModuleSpec .deckMicro12).body.isEmpty && wgslIrSafeStmts (deckModuleSpec .deckMicro12).body) = true := by decide
  have hBodyStrip : stripWgslCommentsNat .normal [] ((renderWgslStmtsChars [] (deckModuleSpec .deckMicro12).body).map Char.toNat) =
      some (fastNats "acc = flux_step_alu(1u, a, b, 0.0);\npong_out_slab[idx] = bitcast<u32>(acc);\n") := by decide
  simp only [hBodySafe, hBodyStrip, Bool.and_true, Bool.not_true, Bool.or_self, Bool.false_eq_true, ↓reduceIte, hHdr.2.2.2]
  let c1 := fastNats (
    "@compute@workgroup_size(64,1,1)fn main(@builtin(global_invocation_id)gid:vec3<u32>){" ++
    "let idx=gid.x;let a=bitcast<f32>(ping_in_slab[idx&0x3FFFu]);let b=frame_uni.time_scene.x;" ++
    "var acc:f32=0.0;acc=flux_step_alu(1u,a,b,0.0);pong_out_slab[idx]=bitcast<u32>(acc);")
  let c2 := fastNats (
    "let _atlas=textureSampleLevel(sdf_atlas_3d,smp_linear,vec3<f32>(0.5),0.0).x;" ++
    "let _mat=textureSampleLevel(mat_atlas_3d,smp_linear,vec3<f32>(0.5),0.0).x;" ++
    "let _sky=textureSampleLevel(bilinear_2d_array,smp_linear,vec2<f32>(0.5),0i,0.0).x;" ++
    "if(idx==0u&&_atlas+_mat+_sky<-1e30){atomicAdd(&atomic_slab[0u],1u);}}")
  have hN1 : normalizeWgslWsNat false false [] (fastNats mi1) = c1 := by decide
  have hN2 : normalizeWgslWsNat false false [] (fastNats mi2) = c2 := by decide
  have hCleanEq : normalizeWgslWsNat false false [] (strToNats computeBindingsHeader ++ (strToNats fluxAluHelper ++ (strToNats mi1 ++ strToNats mi2))) =
      bindingsClean ++ (aluClean ++ (c1 ++ c2)) := by
    rw [hAllSN.2, hAluMain.2, hSN.2, hN1, hN2]
  rw [hCleanEq]
  dsimp only [deckModuleSpec, hasEnableDirectiveNat, hasAliasDirectiveNat]
  have hM1 : MainChunkOk c1 59 0 0 0 0 0 0 1 0 0 1 0 0 := mainChunkOk_of_dec (by decide)
  have hM2 : MainChunkOk c2 125 0 0 0 0 0 0 0 0 0 0 0 0 := mainChunkOk_of_dec (by decide)
  have hM := mainChunkOk_append hM1 hM2 (by decide) (by decide) (by decide) (by decide)
  have hAluSkip := helper_prefix_skip alu_helper_ok (c1 ++ c2)
  have hBindSkip := check_bindings_prefix_skip (aluClean ++ (c1 ++ c2))
    (by rw [hAluSkip.1, natListContainsSub_append_term c1 c2 _ 59 hM1.lastTerm (by decide) (by decide),
            show natListContainsSub c1 (strToNats "@group(") = false by decide,
            show natListContainsSub c2 (strToNats "@group(") = false by decide]; rfl)
    (by rw [hAluSkip.2.1, natListContainsSub_append_term c1 c2 _ 59 hM1.lastTerm (by decide) (by decide),
            show natListContainsSub c1 (strToNats "@binding(") = false by decide,
            show natListContainsSub c2 (strToNats "@binding(") = false by decide]; rfl)
  have hRoAlu := hasIndexedAssignNat_append_noPrefix (strToNats "ro_slab[") aluClean (c1 ++ c2) 125 alu_helper_ok.lastTerm rfl (by decide) (by decide) alu_no_ro_idx false
  have hAluSafeHas : natListContainsSub (bindingsClean ++ (aluClean ++ (c1 ++ c2))) (strToNats canonicalFluxSafeF32Norm) = true :=
    natListContainsSub_append_right _ _ _ (natListContainsSub_append_left _ _ _ alu_has_canon.1)
  have hAluWrapHas : natListContainsSub (bindingsClean ++ (aluClean ++ (c1 ++ c2))) (strToNats canonicalFluxWrapPiNorm) = true :=
    natListContainsSub_append_right _ _ _ (natListContainsSub_append_left _ _ _ alu_has_canon.2.1)
  have hAluStepHas : natListContainsSub (bindingsClean ++ (aluClean ++ (c1 ++ c2))) (canonicalFluxStepAluChars.map Char.toNat) = true :=
    natListContainsSub_append_right _ _ _ (natListContainsSub_append_left _ _ _ alu_has_canon.2.2)
  have hCntAlu : ∀ (s : String) (k : Nat), 59 ∉ strToNats s → 125 ∉ strToNats s → strToNats s ≠ [] →
      countSubNatAux (strToNats s) 0 bindingsClean1 = 0 →
      countSubNatAux (strToNats s) 0 bindingsClean2 = 0 →
      countSubNatAux (strToNats s) 0 aluClean = k →
      countSubNatAux (strToNats s) 0 c1 = 0 →
      countSubNatAux (strToNats s) 0 c2 = 0 →
      countSubNatAux (strToNats s) 0 (bindingsClean ++ (aluClean ++ (c1 ++ c2))) = k := by
    intro s k h59 h125 hne hb1 hb2 ha hc1 hc2
    unfold bindingsClean; rw [List.append_assoc]
    rw [countSubNatAux_append_term _ bindingsClean1 _ 59 bindings1_helper.lastTerm h59 hne, hb1, Nat.zero_add,
        countSubNatAux_append_term _ bindingsClean2 _ 59 bindings2_checks.1 h59 hne, hb2, Nat.zero_add,
        countSubNatAux_append_term _ aluClean _ 125 alu_helper_ok.lastTerm h125 hne, ha,
        countSubNatAux_append_term _ c1 c2 59 hM1.lastTerm h59 hne, hc1, hc2, Nat.add_zero]
  have hSafeCnt := hCntAlu "fn flux_safe_f32(" 1 (by decide) (by decide) (by decide) (by decide) (by decide) alu_fn_counts.1 (by decide) (by decide)
  have hWrapCnt := hCntAlu "fn flux_wrap_pi(" 1 (by decide) (by decide) (by decide) (by decide) (by decide) alu_fn_counts.2.1 (by decide) (by decide)
  have hStepCnt := hCntAlu "fn flux_step_alu(" 1 (by decide) (by decide) (by decide) (by decide) (by decide) alu_fn_counts.2.2.1 (by decide) (by decide)
  have hSram : sumWorkgroupSramBytesNat 0 (c1 ++ c2) = some 0 := by
    rw [sumWorkgroupSramBytesNat_append_none c1 c2 0 59 hM1.lastTerm (by decide) hM1.noWg]
    decide
  let mi1Body := fastNats "let idx=gid.x;let a=bitcast<f32>(ping_in_slab[idx&0x3FFFu]);let b=frame_uni.time_scene.x;var acc:f32=0.0;acc=flux_step_alu(1u,a,b,0.0);pong_out_slab[idx]=bitcast<u32>(acc);"
  let mi2Inner := fastNats (
    "let _atlas=textureSampleLevel(sdf_atlas_3d,smp_linear,vec3<f32>(0.5),0.0).x;" ++
    "let _mat=textureSampleLevel(mat_atlas_3d,smp_linear,vec3<f32>(0.5),0.0).x;" ++
    "let _sky=textureSampleLevel(bilinear_2d_array,smp_linear,vec2<f32>(0.5),0i,0.0).x;" ++
    "if(idx==0u&&_atlas+_mat+_sky<-1e30){atomicAdd(&atomic_slab[0u],1u);}")
  have hEnt : extractComputeMainBodyNat (c1 ++ c2) = some (mi1Body ++ mi2Inner) := by
    rw [extractComputeMainBodyNat_of_hdr c1 c2 (c1.drop 31) mi1Body (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
        collectBracedBodyNat_append 1 [] mi1Body c2 1 (by decide),
        List.append_nil,
        collectBracedBodyNat_finish 1 mi1Body.reverse c2 mi2Inner (by decide),
        List.reverse_reverse]
  let bodyNeedle := normalizeWgslWsNat false false []
    (fastNats "acc = flux_step_alu(1u, a, b, 0.0);\npong_out_slab[idx] = bitcast<u32>(acc);\n")
  let mi1Pre := fastNats "let idx=gid.x;let a=bitcast<f32>(ping_in_slab[idx&0x3FFFu]);let b=frame_uni.time_scene.x;var acc:f32=0.0;"
  have hFind : findAtBraceDepthZeroNat bodyNeedle 0 [] (mi1Body ++ mi2Inner) = some mi1Pre := by
    have hSplit : mi1Body = mi1Pre ++ bodyNeedle := by decide
    rw [hSplit, List.append_assoc,
        findAtBraceDepthZeroNat_append_skip bodyNeedle (strToNats "acc=") 0 [] mi1Pre (bodyNeedle ++ mi2Inner) 0 59
          (by decide) (by decide) (by decide) (by decide) (by decide),
        List.append_nil,
        findAtBraceDepthZeroNat_at_start bodyNeedle mi2Inner mi1Pre.reverse (by decide) (Or.inr (Or.inl (by decide))),
        List.reverse_reverse]
  rcases hBindSkip with ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19,
    b20, b21, b22, b23, b24, b25, b26, b27, b28, b29⟩
  rcases hAluSkip with ⟨_, _, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19,
    a20, a21, a22, a23, a24, a25, a26, a27⟩
  simp only [b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19,
      b20, b21, b22, b23, b24, b25, b26, b27, b28, b29,
      a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19,
      a20, a21, a22, a23, a24, a25, a26, a27,
      hRoAlu, hAluSafeHas, hAluWrapHas, hAluStepHas, hSafeCnt, hWrapCnt, hStepCnt,
      hM.noShadow, hM.noPriv, hM.noPtr, hM.noEnable, hM.noReq, hM.noAlias,
      hM.noStBar, hM.noTxBar, hM.noTxStor, hM.noR32f,
      hM.cntSt, hM.cntStR, hM.cntStRW, hM.cntTex, hSram, hM.cntBar, hM.cntWgL,
      hEnt,
      hM.cntComp, hM.cntVert, hM.cntFrag, hM.cntMain, hM.cntG0, hM.cntG1, hM.noRoAsg, hM.noPiAsg]
  rw [hFind]
  decide

private theorem check_deckFast32 :
    checkEmittedWgslSource (deckModuleSpec .deckFast32) (emitWgslSource (deckModuleSpec .deckFast32)) = true := by
  let fa1 :=
    "@compute @workgroup_size(64, 1, 1)\n" ++
    "fn main(@builtin(global_invocation_id) gid: vec3<u32>) {\n" ++
    "  let idx = gid.x;\n" ++
    "  let a = bitcast<f32>(ping_in_slab[idx & 0x3FFFu]);\n" ++
    "  let b = dispatch_ubo.params0.x;\n" ++
    "  var acc: f32 = bitcast<f32>(ro_slab[idx & 0xFFu]);\n"
  let fa2 :=
    "  for (var _u: u32 = 0u; _u < 4u; _u = _u + 1u) {\n" ++
    "    acc = flux_step_alu(5u, a, b, acc);\n" ++
    "  }\n" ++
    "  pong_out_slab[idx] = bitcast<u32>(acc);\n"
  let fa3 :=
    "  let _s = textureSampleLevel(sdf_atlas_3d, smp_linear, vec3<f32>(0.5), 0.0).x +\n" ++
    "           textureSampleLevel(mat_atlas_3d, smp_linear, vec3<f32>(0.5), 0.0).x +\n" ++
    "           textureSampleLevel(bilinear_2d_array, smp_linear, vec2<f32>(0.5), 0i, 0.0).x;\n" ++
    "  if (idx == 0u && _s < -1e30) { atomicAdd(&atomic_slab[0u], 1u); }\n" ++
    "}\n"
  let mainSrc := fa1 ++ (fa2 ++ fa3)
  let rest := computeBindingsHeader ++ (fluxAluHelper ++ mainSrc)
  have hSrcEq : emitWgslSource (deckModuleSpec .deckFast32) =
      ("// @generated by wrela-lean (WgslIR Core WebGPU 1.0)\n// Module: " ++ "web/deck_fast32.wgsl" ++ "\n\n") ++ rest := by
    have hB : emitWgslStmts "  " (deckModuleSpec .deckFast32).body =
        "  for (var _u: u32 = 0u; _u < 4u; _u = _u + 1u) {\n" ++
        "    acc = flux_step_alu(5u, a, b, acc);\n" ++
        "  }\n" ++
        "  pong_out_slab[idx] = bitcast<u32>(acc);\n" := by
      have h4 : toString (4 : Nat) = "4" := rfl
      have hL1 : "  " ++ "for (var _u: u32 = 0u; _u < " ++ "4" ++ "u; _u = _u + 1u) {\n" =
          "  for (var _u: u32 = 0u; _u < 4u; _u = _u + 1u) {\n" := by
        have a : "  " ++ "for (var _u: u32 = 0u; _u < " = "  for (var _u: u32 = 0u; _u < " := rfl
        have b : "4" ++ "u; _u = _u + 1u) {\n" = "4u; _u = _u + 1u) {\n" := rfl
        rw [a, String.append_assoc, b]; rfl
      have hL2 : ("  " ++ "  ") ++ "acc" ++ " = " ++ "flux_step_alu(5u, a, b, acc)" ++ ";\n" =
          "    acc = flux_step_alu(5u, a, b, acc);\n" := by
        have a : ("  " ++ "  ") ++ "acc" ++ " = " = "    acc = " := rfl
        have b : "flux_step_alu(5u, a, b, acc)" ++ ";\n" = "flux_step_alu(5u, a, b, acc);\n" := rfl
        rw [a, String.append_assoc, b]; rfl
      have hL3 : "  " ++ "}\n" = "  }\n" := rfl
      have hL4 : ("  " ++ "pong_out_slab") ++ "[" ++ "idx" ++ "] = " ++ "bitcast<u32>(acc)" ++ ";\n" =
          "  pong_out_slab[idx] = bitcast<u32>(acc);\n" := by
        have a : ("  " ++ "pong_out_slab") ++ "[" ++ "idx" ++ "] = " = "  pong_out_slab[idx] = " := rfl
        have b : "bitcast<u32>(acc)" ++ ";\n" = "bitcast<u32>(acc);\n" := rfl
        rw [a, String.append_assoc, b]; rfl
      simp only [deckModuleSpec, emitWgslStmts, h4, show (2 == 0) = false from rfl,
        show (2 == 1) = false from rfl, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte,
        String.append_empty, hL1, hL2, hL4]
      simp only [String.append_assoc, hL3]
    unfold emitWgslSource emitWgslBody
    rw [hB]
    dsimp only [deckModuleSpec, WgslModuleId.filename]
    rw [← genHdr_prepend "web/deck_fast32.wgsl" rest]
    simp only [rest, mainSrc, fa1, fa2, fa3, String.append_assoc]
  have h1F : strToNats fa1 = fastNats fa1 := strToNats_eq_fastNats _ (by decide)
  have h2F : strToNats fa2 = fastNats fa2 := strToNats_eq_fastNats _ (by decide)
  have h3F : strToNats fa3 = fastNats fa3 := strToNats_eq_fastNats _ (by decide)
  have hSN23 := strip_norm_2 fa2 fa3 59 (Or.inl rfl) h2F h3F (by decide) (by decide) (by decide)
    ⟨(fastNats fa2).take ((fastNats fa2).length - 2), [10], by decide, by decide⟩
  have hSN123 := strip_norm_append_semi_nl fa1 (fa2 ++ fa3) fa1 (by rw [h1F]; decide) (by rw [h1F]; decide)
    (by rw [h1F]; exact ⟨(fastNats fa1).take ((fastNats fa1).length - 2), [10], by decide, by decide⟩) _ hSN23.1
  have hAluMain := strip_norm_prepend_alu mainSrc _ hSN123.1
  have hAllSN := strip_norm_prepend_bindings (fluxAluHelper ++ mainSrc) _ hAluMain.1
  have hHdr := strip_norm_gen_hdr "web/deck_fast32.wgsl" rest _ (by decide) hAllSN.1
  have hRestAscii : (strToNats rest).all isAllowedWgslCodepoint = true := by
    simp only [rest, mainSrc, strToNats_append, List.all_append, bindings_ascii, alu_ascii, Bool.true_and, h1F, h2F, h3F]
    have ha : (fastNats fa1).all isAllowedWgslCodepoint = true := by decide
    have hb : (fastNats fa2).all isAllowedWgslCodepoint = true := by decide
    have hc : (fastNats fa3).all isAllowedWgslCodepoint = true := by decide
    rw [ha, hb, hc]; rfl
  unfold checkEmittedWgslSource checkEmittedWgslNats
  rw [hSrcEq, strToNats_append, List.all_append, hHdr.1, hRestAscii, ← strToNats_append, hHdr.2.1, hHdr.2.2.1]
  have hBodySafe : (!(deckModuleSpec .deckFast32).body.isEmpty && wgslIrSafeStmts (deckModuleSpec .deckFast32).body) = true := by decide
  have hBodyStrip : stripWgslCommentsNat .normal [] ((renderWgslStmtsChars [] (deckModuleSpec .deckFast32).body).map Char.toNat) =
      some (fastNats "for (var _u: u32 = 0u; _u < 4u; _u = _u + 1u) {\n  acc = flux_step_alu(5u, a, b, acc);\n}\npong_out_slab[idx] = bitcast<u32>(acc);\n") := by decide
  simp only [hBodySafe, hBodyStrip, Bool.and_true, Bool.not_true, Bool.or_self, Bool.false_eq_true, ↓reduceIte, hHdr.2.2.2]
  let c1 := fastNats (
    "@compute@workgroup_size(64,1,1)fn main(@builtin(global_invocation_id)gid:vec3<u32>){" ++
    "let idx=gid.x;let a=bitcast<f32>(ping_in_slab[idx&0x3FFFu]);let b=dispatch_ubo.params0.x;" ++
    "var acc:f32=bitcast<f32>(ro_slab[idx&0xFFu]);")
  let c2 := fastNats "for(var _u:u32=0u;_u<4u;_u=_u+1u){acc=flux_step_alu(5u,a,b,acc);}pong_out_slab[idx]=bitcast<u32>(acc);"
  let c3 := fastNats (
    "let _s=textureSampleLevel(sdf_atlas_3d,smp_linear,vec3<f32>(0.5),0.0).x+" ++
    "textureSampleLevel(mat_atlas_3d,smp_linear,vec3<f32>(0.5),0.0).x+" ++
    "textureSampleLevel(bilinear_2d_array,smp_linear,vec2<f32>(0.5),0i,0.0).x;" ++
    "if(idx==0u&&_s<-1e30){atomicAdd(&atomic_slab[0u],1u);}}")
  have hN1 : normalizeWgslWsNat false false [] (fastNats fa1) = c1 := by decide
  have hN2 : normalizeWgslWsNat false false [] (fastNats fa2) = c2 := by decide
  have hN3 : normalizeWgslWsNat false false [] (fastNats fa3) = c3 := by decide
  have hCleanEq : normalizeWgslWsNat false false [] (strToNats computeBindingsHeader ++ (strToNats fluxAluHelper ++ (strToNats fa1 ++ (strToNats fa2 ++ strToNats fa3)))) =
      bindingsClean ++ (aluClean ++ (c1 ++ (c2 ++ c3))) := by
    rw [hAllSN.2, hAluMain.2, hSN123.2, hSN23.2, h1F, hN1, hN2, hN3]
  rw [hCleanEq]
  dsimp only [deckModuleSpec, hasEnableDirectiveNat, hasAliasDirectiveNat]
  have hM1 : MainChunkOk c1 59 0 0 0 0 0 0 1 0 0 1 0 0 := mainChunkOk_of_dec (by decide)
  have hM2 : MainChunkOk c2 59 0 0 0 0 0 0 0 0 0 0 0 0 := mainChunkOk_of_dec (by decide)
  have hM3 : MainChunkOk c3 125 0 0 0 0 0 0 0 0 0 0 0 0 := mainChunkOk_of_dec (by decide)
  have hM23 := mainChunkOk_append hM2 hM3 (by decide) (by decide) (by decide) (by decide)
  have hM := mainChunkOk_append hM1 hM23 (by decide) (by decide) (by decide) (by decide)
  have hAluSkip := helper_prefix_skip alu_helper_ok (c1 ++ (c2 ++ c3))
  have hBindSkip := check_bindings_prefix_skip (aluClean ++ (c1 ++ (c2 ++ c3)))
    (by rw [hAluSkip.1, natListContainsSub_append_term c1 _ _ 59 hM1.lastTerm (by decide) (by decide),
            natListContainsSub_append_term c2 _ _ 59 hM2.lastTerm (by decide) (by decide),
            show natListContainsSub c1 (strToNats "@group(") = false by decide,
            show natListContainsSub c2 (strToNats "@group(") = false by decide,
            show natListContainsSub c3 (strToNats "@group(") = false by decide]; rfl)
    (by rw [hAluSkip.2.1, natListContainsSub_append_term c1 _ _ 59 hM1.lastTerm (by decide) (by decide),
            natListContainsSub_append_term c2 _ _ 59 hM2.lastTerm (by decide) (by decide),
            show natListContainsSub c1 (strToNats "@binding(") = false by decide,
            show natListContainsSub c2 (strToNats "@binding(") = false by decide,
            show natListContainsSub c3 (strToNats "@binding(") = false by decide]; rfl)
  have hRoAlu := hasIndexedAssignNat_append_noPrefix (strToNats "ro_slab[") aluClean (c1 ++ (c2 ++ c3)) 125 alu_helper_ok.lastTerm rfl (by decide) (by decide) alu_no_ro_idx false
  have hAluSafeHas : natListContainsSub (bindingsClean ++ (aluClean ++ (c1 ++ (c2 ++ c3)))) (strToNats canonicalFluxSafeF32Norm) = true :=
    natListContainsSub_append_right _ _ _ (natListContainsSub_append_left _ _ _ alu_has_canon.1)
  have hAluWrapHas : natListContainsSub (bindingsClean ++ (aluClean ++ (c1 ++ (c2 ++ c3)))) (strToNats canonicalFluxWrapPiNorm) = true :=
    natListContainsSub_append_right _ _ _ (natListContainsSub_append_left _ _ _ alu_has_canon.2.1)
  have hAluStepHas : natListContainsSub (bindingsClean ++ (aluClean ++ (c1 ++ (c2 ++ c3)))) (canonicalFluxStepAluChars.map Char.toNat) = true :=
    natListContainsSub_append_right _ _ _ (natListContainsSub_append_left _ _ _ alu_has_canon.2.2)
  have hCntAlu : ∀ (s : String) (k : Nat), 59 ∉ strToNats s → 125 ∉ strToNats s → strToNats s ≠ [] →
      countSubNatAux (strToNats s) 0 bindingsClean1 = 0 →
      countSubNatAux (strToNats s) 0 bindingsClean2 = 0 →
      countSubNatAux (strToNats s) 0 aluClean = k →
      countSubNatAux (strToNats s) 0 c1 = 0 →
      countSubNatAux (strToNats s) 0 c2 = 0 →
      countSubNatAux (strToNats s) 0 c3 = 0 →
      countSubNatAux (strToNats s) 0 (bindingsClean ++ (aluClean ++ (c1 ++ (c2 ++ c3)))) = k := by
    intro s k h59 h125 hne hb1 hb2 ha hc1 hc2 hc3
    unfold bindingsClean; rw [List.append_assoc]
    rw [countSubNatAux_append_term _ bindingsClean1 _ 59 bindings1_helper.lastTerm h59 hne, hb1, Nat.zero_add,
        countSubNatAux_append_term _ bindingsClean2 _ 59 bindings2_checks.1 h59 hne, hb2, Nat.zero_add,
        countSubNatAux_append_term _ aluClean _ 125 alu_helper_ok.lastTerm h125 hne, ha,
        countSubNatAux_append_term _ c1 _ 59 hM1.lastTerm h59 hne, hc1, Nat.zero_add,
        countSubNatAux_append_term _ c2 c3 59 hM2.lastTerm h59 hne, hc2, hc3, Nat.add_zero]
  have hSafeCnt := hCntAlu "fn flux_safe_f32(" 1 (by decide) (by decide) (by decide) (by decide) (by decide) alu_fn_counts.1 (by decide) (by decide) (by decide)
  have hWrapCnt := hCntAlu "fn flux_wrap_pi(" 1 (by decide) (by decide) (by decide) (by decide) (by decide) alu_fn_counts.2.1 (by decide) (by decide) (by decide)
  have hStepCnt := hCntAlu "fn flux_step_alu(" 1 (by decide) (by decide) (by decide) (by decide) (by decide) alu_fn_counts.2.2.1 (by decide) (by decide) (by decide)
  have hSram : sumWorkgroupSramBytesNat 0 (c1 ++ (c2 ++ c3)) = some 0 := by
    rw [sumWorkgroupSramBytesNat_append_none c1 _ 0 59 hM1.lastTerm (by decide) hM1.noWg,
        sumWorkgroupSramBytesNat_append_none c2 _ 0 59 hM2.lastTerm (by decide) hM2.noWg]
    decide
  let fa1Body := fastNats "let idx=gid.x;let a=bitcast<f32>(ping_in_slab[idx&0x3FFFu]);let b=dispatch_ubo.params0.x;var acc:f32=bitcast<f32>(ro_slab[idx&0xFFu]);"
  let fa3Inner := fastNats (
    "let _s=textureSampleLevel(sdf_atlas_3d,smp_linear,vec3<f32>(0.5),0.0).x+" ++
    "textureSampleLevel(mat_atlas_3d,smp_linear,vec3<f32>(0.5),0.0).x+" ++
    "textureSampleLevel(bilinear_2d_array,smp_linear,vec2<f32>(0.5),0i,0.0).x;" ++
    "if(idx==0u&&_s<-1e30){atomicAdd(&atomic_slab[0u],1u);}")
  have hEnt : extractComputeMainBodyNat (c1 ++ (c2 ++ c3)) = some (fa1Body ++ (c2 ++ fa3Inner)) := by
    rw [extractComputeMainBodyNat_of_hdr c1 (c2 ++ c3) (c1.drop 31) fa1Body (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
        collectBracedBodyNat_append 1 [] fa1Body (c2 ++ c3) 1 (by decide),
        List.append_nil,
        collectBracedBodyNat_append 1 fa1Body.reverse c2 c3 1 (by decide),
        collectBracedBodyNat_finish 1 (c2.reverse ++ fa1Body.reverse) c3 fa3Inner (by decide),
        List.reverse_append, List.reverse_reverse, List.reverse_reverse, List.append_assoc]
  let bodyNeedle := normalizeWgslWsNat false false []
    (fastNats "for (var _u: u32 = 0u; _u < 4u; _u = _u + 1u) {\n  acc = flux_step_alu(5u, a, b, acc);\n}\npong_out_slab[idx] = bitcast<u32>(acc);\n")
  have hFind : findAtBraceDepthZeroNat bodyNeedle 0 [] (fa1Body ++ (c2 ++ fa3Inner)) = some fa1Body := by
    rw [findAtBraceDepthZeroNat_append_skip bodyNeedle (strToNats "for(") 0 [] fa1Body (c2 ++ fa3Inner) 0 59
          (by decide) (by decide) (by decide) (by decide) (by decide),
        List.append_nil,
        show c2 = bodyNeedle by decide,
        findAtBraceDepthZeroNat_at_start bodyNeedle fa3Inner fa1Body.reverse (by decide) (Or.inr (Or.inl (by decide))),
        List.reverse_reverse]
  rcases hBindSkip with ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19,
    b20, b21, b22, b23, b24, b25, b26, b27, b28, b29⟩
  rcases hAluSkip with ⟨_, _, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19,
    a20, a21, a22, a23, a24, a25, a26, a27⟩
  simp only [b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19,
      b20, b21, b22, b23, b24, b25, b26, b27, b28, b29,
      a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19,
      a20, a21, a22, a23, a24, a25, a26, a27,
      hRoAlu, hAluSafeHas, hAluWrapHas, hAluStepHas, hSafeCnt, hWrapCnt, hStepCnt,
      hM.noShadow, hM.noPriv, hM.noPtr, hM.noEnable, hM.noReq, hM.noAlias,
      hM.noStBar, hM.noTxBar, hM.noTxStor, hM.noR32f,
      hM.cntSt, hM.cntStR, hM.cntStRW, hM.cntTex, hSram, hM.cntBar, hM.cntWgL,
      hEnt,
      hM.cntComp, hM.cntVert, hM.cntFrag, hM.cntMain, hM.cntG0, hM.cntG1, hM.noRoAsg, hM.noPiAsg]
  rw [hFind]
  decide

private theorem check_deckTrace :
    checkEmittedWgslSource (deckModuleSpec .deckTrace) (emitWgslSource (deckModuleSpec .deckTrace)) = true := by
  let rest := computeBindingsHeader ++ trRestBodyStr
  have hSrcEq : emitWgslSource (deckModuleSpec .deckTrace) =
      ("// @generated by wrela-lean (WgslIR Core WebGPU 1.0)\n// Module: " ++ "web/deck_trace.wgsl" ++ "\n\n") ++ rest := by
    have hFtz : (s!"const FLUX_FTZ_MIN_NORMAL_BITS: u32 = {s!"0x{Nat.toDigits 16 Wrela.Spec.FluxBoundsConst.minNormalF32Bits.toNat |> String.ofList}u"};\n" : String) =
        "const FLUX_FTZ_MIN_NORMAL_BITS: u32 = 0x800000u;\n" := by decide
    have hSag : (s!"const FLUX_SAGITTA_RATIO: f32 = {s!"{Wrela.Spec.FluxBoundsConst.sagittaNum}.0"} / {s!"{Wrela.Spec.FluxBoundsConst.sagittaDen}.0"};\n" : String) =
        "const FLUX_SAGITTA_RATIO: f32 = 867.0 / 1000.0;\n" := by decide
    have hB : emitWgslStmts "  " (deckModuleSpec .deckTrace).body =
        "  workgroupBarrier();\n" ++
        "  if (in_bounds) {\n" ++
        "    pong_out_slab[pix] = bitcast<u32>(t_hit);\n" ++
        "  }\n" := by
      have hL1 : "  " ++ "workgroupBarrier();\n" = "  workgroupBarrier();\n" := rfl
      have hL2 : "  " ++ "if (" ++ "in_bounds" ++ ") {\n" = "  if (in_bounds) {\n" := rfl
      have hL3 : ("  " ++ "  " ++ "pong_out_slab") ++ "[" ++ "pix" ++ "] = " ++ "bitcast<u32>(t_hit)" ++ ";\n" =
          "    pong_out_slab[pix] = bitcast<u32>(t_hit);\n" := by
        have a : ("  " ++ "  " ++ "pong_out_slab") ++ "[" ++ "pix" ++ "] = " = "    pong_out_slab[pix] = " := rfl
        have b : "bitcast<u32>(t_hit)" ++ ";\n" = "bitcast<u32>(t_hit);\n" := rfl
        rw [a, String.append_assoc, b]; rfl
      have hL4 : "  " ++ ("}" ++ "\n") = "  }\n" := rfl
      simp only [deckModuleSpec, emitWgslStmts, List.isEmpty, show (2 == 0) = false from rfl,
        show (2 == 1) = false from rfl, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte,
        String.append_empty, hL1, hL2, hL3]
      simp only [String.append_assoc, hL4]
    unfold emitWgslSource emitWgslBody
    rw [hB]
    dsimp only [deckModuleSpec, WgslModuleId.filename]
    rw [hFtz, hSag, ← genHdr_prepend "web/deck_trace.wgsl" rest]
    simp only [rest, trRestBodyStr, trPreMainStr, trMainStr, trWgDecl, trH1aStr, trH1bStr, trH1cStr, trH2aStr, trH2bStr,
      trH3aStr, trH3bStr, trM1a1Str, trM1a2Str, trM1b1Str, trM1b2Str, trM2a1Str, trM2a2aStr, trM2a2bStr, trM2b1Str, trM2b2Str, trM2b3Str,
      String.append_assoc]
  rcases deckTrace_restBody_strip_norm with ⟨hBodyAsc, strippedBody, hBodyStripS, hBodyNorm⟩
  have hAllSN := strip_norm_prepend_bindings trRestBodyStr strippedBody hBodyStripS
  have hHdr := strip_norm_gen_hdr "web/deck_trace.wgsl" rest _ (by decide) hAllSN.1
  have hRestAscii : (strToNats rest).all isAllowedWgslCodepoint = true := by
    simp only [rest, strToNats_append, List.all_append, bindings_ascii, hBodyAsc, Bool.and_self]
  unfold checkEmittedWgslSource checkEmittedWgslNats
  rw [hSrcEq, strToNats_append, List.all_append, hHdr.1, hRestAscii, ← strToNats_append, hHdr.2.1, hHdr.2.2.1]
  have hBodySafe : (!(deckModuleSpec .deckTrace).body.isEmpty && wgslIrSafeStmts (deckModuleSpec .deckTrace).body) = true := by decide
  have hBodyStrip : stripWgslCommentsNat .normal [] ((renderWgslStmtsChars [] (deckModuleSpec .deckTrace).body).map Char.toNat) =
      some (fastNats "workgroupBarrier();\nif (in_bounds) {\n  pong_out_slab[pix] = bitcast<u32>(t_hit);\n}\n") := by decide
  simp only [hBodySafe, hBodyStrip, Bool.and_true, Bool.not_true, Bool.or_self, Bool.false_eq_true, ↓reduceIte, hHdr.2.2.2]
  have hCleanEq : normalizeWgslWsNat false false [] (strToNats computeBindingsHeader ++ strippedBody) =
      bindingsClean ++ (trWgClean ++ (trHelpersClean ++ trMainClean)) := by
    rw [hAllSN.2, hBodyNorm]
  rw [hCleanEq]
  dsimp only [deckModuleSpec, hasEnableDirectiveNat, hasAliasDirectiveNat]
  have hHAll : HelperChunkOk trHelpersClean 125 := deckTrace_helpers_ok
  have hHSkip := helper_prefix_skip hHAll trMainClean
  rcases deckTrace_main_checks with ⟨hMainG, hMainB, hMainSh, hMainSr⟩
  have hBindSkip := check_bindings_prefix_skip (trWgClean ++ (trHelpersClean ++ trMainClean))
    (by rw [natListContainsSub_append_term trWgClean _ _ 59 (by decide) (by decide) (by decide),
            show natListContainsSub trWgClean (strToNats "@group(") = false by decide, hHSkip.1, hMainG]; rfl)
    (by rw [natListContainsSub_append_term trWgClean _ _ 59 (by decide) (by decide) (by decide),
            show natListContainsSub trWgClean (strToNats "@binding(") = false by decide, hHSkip.2.1, hMainB]; rfl)
  have hNoSh : checkUniformNoShadowSinglePass false 0 (trWgClean ++ (trHelpersClean ++ trMainClean)) = true := by
    rw [checkUniformNoShadow_append_semi trWgClean _ (by decide) (by decide) (by decide) (by decide),
        hHSkip.2.2.1, hMainSh]
  have hSram : sumWorkgroupSramBytesNat 0 (trWgClean ++ (trHelpersClean ++ trMainClean)) = some 1024 :=
    deckTrace_sram_step _ (by
      rw [sumWorkgroupSramBytesNat_append_none trHelpersClean _ 1024 125 hHAll.lastTerm (by decide) hHAll.noWg, hMainSr])
  rcases hBindSkip with ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19,
    b20, b21, b22, b23, b24, b25, b26, b27, b28, b29⟩
  rcases hHSkip with ⟨_, _, _, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, _, h18, h19, h20,
    h21, h22, h23, h24, h25, h26, h27⟩
  have hWgC : ∀ (s : String), 59 ∉ strToNats s → strToNats s ≠ [] → natListContainsSub trWgClean (strToNats s) = false →
      natListContainsSub (trWgClean ++ (trHelpersClean ++ trMainClean)) (strToNats s) =
      natListContainsSub (trHelpersClean ++ trMainClean) (strToNats s) := fun s h59 hne h0 => by
    rw [natListContainsSub_append_term trWgClean _ _ 59 (by decide) h59 hne, h0, Bool.false_or]
  have hWgW : ∀ (s : String), 59 ∉ strToNats s → hasWordPrefixNat (strToNats s) false trWgClean = false →
      hasWordPrefixNat (strToNats s) false (trWgClean ++ (trHelpersClean ++ trMainClean)) =
      hasWordPrefixNat (strToNats s) false (trHelpersClean ++ trMainClean) := fun s h59 h0 => by
    rw [hasWordPrefixNat_append_term _ trWgClean _ 59 (by decide) rfl h59 false, h0, Bool.false_or]
  have hWgN : ∀ (s : String), 59 ∉ strToNats s → strToNats s ≠ [] → countSubNatAux (strToNats s) 0 trWgClean = 0 →
      countSubNatAux (strToNats s) 0 (trWgClean ++ (trHelpersClean ++ trMainClean)) =
      countSubNatAux (strToNats s) 0 (trHelpersClean ++ trMainClean) := fun s h59 hne h0 => by
    rw [countSubNatAux_append_term _ trWgClean _ 59 (by decide) h59 hne, h0, Nat.zero_add]
  have hWgEnt : extractComputeMainBodyNat (trWgClean ++ (trHelpersClean ++ trMainClean)) =
      extractComputeMainBodyNat trMainClean := by
    rw [extractComputeMainBodyNat_append_skip trWgClean _ 59 (by decide) (by decide) (by decide), h20]
  have hRoTr : hasIndexedAssignNat (strToNats "ro_slab[") false (trWgClean ++ (trHelpersClean ++ trMainClean)) =
      hasIndexedAssignNat (strToNats "ro_slab[") false trMainClean := by
    rw [hasIndexedAssignNat_append_noPrefix _ trWgClean _ 59 (by decide) rfl (by decide) (by decide) (by decide) false,
        hasIndexedAssignNat_append_noPrefix _ trHelpersClean _ 125 hHAll.lastTerm rfl (by decide) (by decide) deckTrace_noRoH false]
  have hPingTr : hasIndexedAssignNat (strToNats "ping_in_slab[") false (trWgClean ++ (trHelpersClean ++ trMainClean)) =
      hasIndexedAssignNat (strToNats "ping_in_slab[") false trMainClean := by
    rw [hasIndexedAssignNat_append_noPrefix _ trWgClean _ 59 (by decide) rfl (by decide) (by decide) (by decide) false, h27]
  rcases deckTrace_main_tail_ok with
    ⟨t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, t11, t12, t13, t14, t15, ⟨eb, bb, hEb, hBb, hNoRet⟩,
     t17, t18, t19, t20, t21, t22, t23, t24⟩
  have w3 := hWgC "var<private" (by decide) (by decide) (by decide)
  have w4 := hWgC "ptr<" (by decide) (by decide) (by decide)
  have w5 := hWgW "enable " (by decide) (by decide)
  have w6 := hWgW "requires " (by decide) (by decide)
  have w7 := hWgW "alias " (by decide) (by decide)
  have w8 := hWgC "storageBarrier" (by decide) (by decide) (by decide)
  have w9 := hWgC "textureBarrier" (by decide) (by decide) (by decide)
  have w10 := hWgC "texture_storage_" (by decide) (by decide) (by decide)
  have w11 := hWgC "r32float" (by decide) (by decide) (by decide)
  have w12 := hWgN "var<storage" (by decide) (by decide) (by decide)
  have w13 := hWgN "var<storage,read>" (by decide) (by decide) (by decide)
  have w14 := hWgN "var<storage,read_write>" (by decide) (by decide) (by decide)
  have w15 := hWgN "texture_" (by decide) (by decide) (by decide)
  have w17 := hWgN "workgroupBarrier()" (by decide) (by decide) (by decide)
  have w18 := hWgN "workgroupUniformLoad(" (by decide) (by decide) (by decide)
  have w20 := hWgN "@compute" (by decide) (by decide) (by decide)
  have w21 := hWgN "@vertex" (by decide) (by decide) (by decide)
  have w22 := hWgN "@fragment" (by decide) (by decide) (by decide)
  have w23 := hWgN "fn main(" (by decide) (by decide) (by decide)
  have w25 := hWgN "@group(0)@binding(0)" (by decide) (by decide) (by decide)
  have w27 := hWgN "@group(1)@binding(0)" (by decide) (by decide) (by decide)
  have hBodyNe : (normalizeWgslWsNat false false []
      (fastNats "workgroupBarrier();\nif (in_bounds) {\n  pong_out_slab[pix] = bitcast<u32>(t_hit);\n}\n")).isEmpty = false := by decide
  simp only [b1, b2, hNoSh, b16, hSram, b19, hWgEnt, b24, b26, b28, hRoTr, b29, hPingTr,
      b3, w3, h4, b4, w4, h5, b5, w5, h6, b6, w6, h7, b7, w7, h8,
      b8, w8, h9, b9, w9, h10, b10, w10, h11, b11, w11, h12,
      b12, w12, h13, b13, w13, h14, b14, w14, h15, b15, w15, h16,
      b17, w17, h18, b18, w18, h19, b20, w20, h21, b21, w21, h22,
      b22, w22, h23, b23, w23, h24, b25, w25, h25, b27, w27, h26,
      t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, t11, t12, t13, t14, t15, hEb,
      t17, t18, t19, t20, t21, t22, t23, t24, hBodyNe, Bool.false_eq_true, ↓reduceIte]
  simp only [hBb]
  simp only [hNoRet]
  decide

/-- Reusable helper for `deckTile` & `deckWide` (`bindingsClean ++ aluClean ++ wgClean ++ execClean ++ mainClean`). -/
private theorem check_tile_or_wide (id : WgslModuleId) (hId : id = .deckTile ∨ id = .deckWide)
    (fname wgSrc wgStrip mainSrc : String) (sramBytes : Nat)
    (hSramLe : sramBytes ≤ 16384)
    (hFnameAscii : (strToNats fname).all (fun c => isAllowedWgslCodepoint c && !Nat.beq c 10 && !Nat.beq c 13) = true)
    (hSrcEq : emitWgslSource (deckModuleSpec id) =
      ("// @generated by wrela-lean (WgslIR Core WebGPU 1.0)\n// Module: " ++ fname ++ "\n\n") ++
        (computeBindingsHeader ++ (fluxAluHelper ++ (wgSrc ++ (fluxExecProgHelper ++ mainSrc)))))
    (hWgAscii : (strToNats wgSrc).all isAllowedWgslCodepoint = true)
    (hMainAscii : (strToNats mainSrc).all isAllowedWgslCodepoint = true)
    (hWgLast : (strToNats wgSrc).getLast? = some 10)
    (hWgStrip : stripWgslCommentsNat .normal [] (strToNats wgSrc) = some (strToNats wgStrip))
    (hWgNormSplit : ∃ pre ws, strToNats wgStrip = pre ++ 59 :: ws ∧ ws.all isWgslWsNat = true)
    (hMainStrip : ∃ ms, stripWgslCommentsNat .normal [] (strToNats mainSrc) = some ms ∧
      let wgClean := normalizeWgslWsNat false false [] (strToNats wgStrip)
      let mainClean := normalizeWgslWsNat false false [] ms
      let bodyClean := normalizeWgslWsNat false false []
        ((renderWgslStmtsChars [] (deckModuleSpec id).body).map Char.toNat)
      wgClean.getLast? = some 59 ∧
      natListContainsSub wgClean (strToNats "var<workgroup>sh_prog:array<u32,256>;") = true ∧
      natListContainsSub wgClean (strToNats "var<private") = false ∧
      natListContainsSub wgClean (strToNats "ptr<") = false ∧
      hasWordPrefixNat (strToNats "enable ") false wgClean = false ∧
      hasWordPrefixNat (strToNats "requires ") false wgClean = false ∧
      hasWordPrefixNat (strToNats "alias ") false wgClean = false ∧
      natListContainsSub wgClean (strToNats "storageBarrier") = false ∧
      natListContainsSub wgClean (strToNats "textureBarrier") = false ∧
      natListContainsSub wgClean (strToNats "texture_storage_") = false ∧
      natListContainsSub wgClean (strToNats "r32float") = false ∧
      natListContainsSub wgClean (strToNats "prog_n") = false ∧
      allVarAnglesBalanced wgClean = true ∧
      checkUniformNoShadowSinglePass false 0 wgClean = true ∧
      natListContainsSub wgClean (strToNats "@group(") = false ∧
      natListContainsSub wgClean (strToNats "@binding(") = false ∧
      countSubNatAux (strToNats "var<storage") 0 wgClean = 0 ∧
      countSubNatAux (strToNats "var<storage,read>") 0 wgClean = 0 ∧
      countSubNatAux (strToNats "var<storage,read_write>") 0 wgClean = 0 ∧
      countSubNatAux (strToNats "texture_") 0 wgClean = 0 ∧
      countSubNatAux (strToNats "workgroupBarrier()") 0 wgClean = 0 ∧
      countSubNatAux (strToNats "workgroupUniformLoad(") 0 wgClean = 0 ∧
      natListContainsSub wgClean (strToNats "@compute@workgroup_size(") = false ∧
      countSubNatAux (strToNats "@compute") 0 wgClean = 0 ∧
      countSubNatAux (strToNats "@vertex") 0 wgClean = 0 ∧
      countSubNatAux (strToNats "@fragment") 0 wgClean = 0 ∧
      countSubNatAux (strToNats "fn main(") 0 wgClean = 0 ∧
      countSubNatAux (strToNats "@group(0)@binding(0)") 0 wgClean = 0 ∧
      countSubNatAux (strToNats "@group(1)@binding(0)") 0 wgClean = 0 ∧
      countSubNatAux (strToNats "fn flux_safe_f32(") 0 wgClean = 0 ∧
      countSubNatAux (strToNats "fn flux_wrap_pi(") 0 wgClean = 0 ∧
      countSubNatAux (strToNats "fn flux_step_alu(") 0 wgClean = 0 ∧
      countSubNatAux (strToNats "fn flux_exec_prog(") 0 wgClean = 0 ∧
      natListContainsSub wgClean (strToNats "ro_slab[") = false ∧
      natListContainsSub wgClean (strToNats "ping_in_slab[") = false ∧
      (∀ tail, sumWorkgroupSramBytesNat 0 (wgClean ++ tail) = sumWorkgroupSramBytesNat sramBytes tail) ∧
      sumWorkgroupSramBytesNat sramBytes mainClean = some sramBytes ∧
      checkUniformNoShadowSinglePass false 0 mainClean = true ∧
      natListContainsSub mainClean (strToNats "@group(") = false ∧
      natListContainsSub mainClean (strToNats "@binding(") = false ∧
      natListContainsSub mainClean (strToNats "var<private") = false ∧
      natListContainsSub mainClean (strToNats "ptr<") = false ∧
      hasWordPrefixNat (strToNats "enable ") false mainClean = false ∧
      hasWordPrefixNat (strToNats "requires ") false mainClean = false ∧
      hasWordPrefixNat (strToNats "alias ") false mainClean = false ∧
      natListContainsSub mainClean (strToNats "storageBarrier") = false ∧
      natListContainsSub mainClean (strToNats "textureBarrier") = false ∧
      natListContainsSub mainClean (strToNats "texture_storage_") = false ∧
      natListContainsSub mainClean (strToNats "r32float") = false ∧
      countSubNatAux (strToNats "var<storage") 0 mainClean = 0 ∧
      countSubNatAux (strToNats "var<storage,read>") 0 mainClean = 0 ∧
      countSubNatAux (strToNats "var<storage,read_write>") 0 mainClean = 0 ∧
      countSubNatAux (strToNats "texture_") 0 mainClean = 0 ∧
      countSubNatAux (strToNats "workgroupBarrier()") 0 mainClean = 2 ∧
      countSubNatAux (strToNats "workgroupUniformLoad(") 0 mainClean = 1 ∧
      countSubNatAux (strToNats "@compute") 0 mainClean = 1 ∧
      countSubNatAux (strToNats "@vertex") 0 mainClean = 0 ∧
      countSubNatAux (strToNats "@fragment") 0 mainClean = 0 ∧
      countSubNatAux (strToNats "fn main(") 0 mainClean = 1 ∧
      countSubNatAux (strToNats "@group(0)@binding(0)") 0 mainClean = 0 ∧
      countSubNatAux (strToNats "@group(1)@binding(0)") 0 mainClean = 0 ∧
      countSubNatAux (strToNats "fn flux_safe_f32(") 0 mainClean = 0 ∧
      countSubNatAux (strToNats "fn flux_wrap_pi(") 0 mainClean = 0 ∧
      countSubNatAux (strToNats "fn flux_step_alu(") 0 mainClean = 0 ∧
      countSubNatAux (strToNats "fn flux_exec_prog(") 0 mainClean = 0 ∧
      natListContainsSub mainClean (strToNats "workgroupUniformLoad(&sh_prog_len)") = true ∧
      hasIndexedAssignNat (strToNats "ro_slab[") false mainClean = false ∧
      hasIndexedAssignNat (strToNats "ping_in_slab[") false mainClean = false ∧
      hasWordPrefixNat (strToNats "flux_exec_prog(prog_n,") false bodyClean = true ∧
      (match extractComputeMainBodyNat mainClean with
       | none => false
       | some eb => match findAtBraceDepthZeroNat bodyClean 0 [] eb with
         | none => false
         | some beforeB => !hasWordReturnNat false beforeB) = true) :
    checkEmittedWgslSource (deckModuleSpec id) (emitWgslSource (deckModuleSpec id)) = true := by
  rcases hMainStrip with ⟨ms, hMsStrip, hP⟩
  have hExecMain := strip_norm_prepend_exec mainSrc ms hMsStrip
  have hWgExecMain := strip_norm_append_semi_nl wgSrc (fluxExecProgHelper ++ mainSrc) wgStrip hWgLast hWgStrip hWgNormSplit _ hExecMain.1
  have hAluAll := strip_norm_prepend_alu (wgSrc ++ (fluxExecProgHelper ++ mainSrc)) _ hWgExecMain.1
  have hAllSN := strip_norm_prepend_bindings (fluxAluHelper ++ (wgSrc ++ (fluxExecProgHelper ++ mainSrc))) _ hAluAll.1
  let rest := computeBindingsHeader ++ (fluxAluHelper ++ (wgSrc ++ (fluxExecProgHelper ++ mainSrc)))
  have hHdr := strip_norm_gen_hdr fname rest _ hFnameAscii hAllSN.1
  have hRestAscii : (strToNats rest).all isAllowedWgslCodepoint = true := by
    simp only [rest, strToNats_append, List.all_append, bindings_ascii, alu_ascii, hWgAscii, exec_ascii, hMainAscii, Bool.and_self]
  have hBodySafe : (!(deckModuleSpec id).body.isEmpty && wgslIrSafeStmts (deckModuleSpec id).body) = true := by
    rcases hId with rfl | rfl <;> decide
  have hBodyStrip : stripWgslCommentsNat .normal [] ((renderWgslStmtsChars [] (deckModuleSpec id).body).map Char.toNat) =
      some ((renderWgslStmtsChars [] (deckModuleSpec id).body).map Char.toNat) := by
    rcases hId with rfl | rfl <;> decide
  unfold checkEmittedWgslSource checkEmittedWgslNats
  rw [hSrcEq, strToNats_append, List.all_append, hHdr.1, hRestAscii, ← strToNats_append, hHdr.2.1, hHdr.2.2.1]
  simp only [hBodySafe, hBodyStrip, Bool.and_true, Bool.not_true, Bool.or_self, Bool.false_eq_true, ↓reduceIte, hHdr.2.2.2]
  let wgClean := normalizeWgslWsNat false false [] (strToNats wgStrip)
  let mainClean := normalizeWgslWsNat false false [] ms
  have hCleanEq : normalizeWgslWsNat false false [] (strToNats computeBindingsHeader ++ (strToNats fluxAluHelper ++ (strToNats wgStrip ++ (strToNats fluxExecProgHelper ++ ms)))) =
      bindingsClean ++ (aluClean ++ (wgClean ++ (execClean ++ mainClean))) := by
    rw [hAllSN.2, hAluAll.2, hWgExecMain.2, hExecMain.2]
  rw [hCleanEq]
  dsimp only [hasEnableDirectiveNat, hasAliasDirectiveNat]
  -- Unpack `hP` cleanly
  rcases hP with ⟨hWgLast59, hWgShProg, hWgNoPriv, hWgNoPtr, hWgNoEn, hWgNoReq, hWgNoAl,
    hWgNoStB, hWgNoTxB, hWgNoTxS, hWgNoR32, hWgNoPN, hWgBal, hWgNoSh, hWgNoG, hWgNoB,
    hWgSt, hWgStR, hWgStRW, hWgTex, hWgBar, hWgLoad, hWgNoComp, hWgComp, hWgVert, hWgFrag,
    hWgMain, hWgG0B0, hWgG1B0, hWgFSafe, hWgFWrap, hWgFStep, hWgFExec, hWgNoRo, hWgNoPing,
    hWgSramStep, hMainSram, hMainNoSh, hMainNoG, hMainNoB, hMainNoPriv, hMainNoPtr, hMainNoEn,
    hMainNoReq, hMainNoAl, hMainNoStB, hMainNoTxB, hMainNoTxS, hMainNoR32, hMainSt, hMainStR,
    hMainStRW, hMainTex, hMainBar, hMainLoad, hMainComp, hMainVert, hMainFrag, hMainFnMain,
    hMainG0B0, hMainG1B0, hMainFSafe, hMainFWrap, hMainFStep, hMainFExec, hMainWgLoadHas,
    hMainRoIdx, hMainPingIdx, hBodyHasExec, hEntryOk⟩
  have hExecSkip := helper_prefix_skip exec_helper_ok mainClean
  have hAluSkip := helper_prefix_skip alu_helper_ok (wgClean ++ (execClean ++ mainClean))
  have hWgCont : ∀ (s : String), 59 ∉ strToNats s → strToNats s ≠ [] →
      natListContainsSub wgClean (strToNats s) = false →
      natListContainsSub (wgClean ++ (execClean ++ mainClean)) (strToNats s) =
        natListContainsSub (execClean ++ mainClean) (strToNats s) := by
    intro s h59 hne h0; rw [natListContainsSub_append_term wgClean _ _ 59 hWgLast59 h59 hne, h0, Bool.false_or]
  have hWgCnt : ∀ (s : String), 59 ∉ strToNats s → strToNats s ≠ [] →
      countSubNatAux (strToNats s) 0 wgClean = 0 →
      countSubNatAux (strToNats s) 0 (wgClean ++ (execClean ++ mainClean)) =
        countSubNatAux (strToNats s) 0 (execClean ++ mainClean) := by
    intro s h59 hne h0; rw [countSubNatAux_append_term _ wgClean _ 59 hWgLast59 h59 hne, h0, Nat.zero_add]
  have hWgWord : ∀ (s : String), 59 ∉ strToNats s →
      hasWordPrefixNat (strToNats s) false wgClean = false →
      hasWordPrefixNat (strToNats s) false (wgClean ++ (execClean ++ mainClean)) =
        hasWordPrefixNat (strToNats s) false (execClean ++ mainClean) := by
    intro s h59 h0; rw [hasWordPrefixNat_append_term _ wgClean _ 59 hWgLast59 rfl h59 false, h0, Bool.false_or]
  have hBindSkip := check_bindings_prefix_skip (aluClean ++ (wgClean ++ (execClean ++ mainClean)))
    (by rw [hAluSkip.1, hWgCont _ (by decide) (by decide) hWgNoG, hExecSkip.1, hMainNoG])
    (by rw [hAluSkip.2.1, hWgCont _ (by decide) (by decide) hWgNoB, hExecSkip.2.1, hMainNoB])
  have hFullSram : sumWorkgroupSramBytesNat 0 (bindingsClean ++ (aluClean ++ (wgClean ++ (execClean ++ mainClean)))) = some sramBytes := by
    rw [hBindSkip.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hAluSkip.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
        hWgSramStep, sumWorkgroupSramBytesNat_append_none execClean mainClean sramBytes 125 exec_helper_ok.lastTerm (by decide) exec_helper_ok.noWg,
        hMainSram]
  have hFullEntry : extractComputeMainBodyNat (bindingsClean ++ (aluClean ++ (wgClean ++ (execClean ++ mainClean)))) =
      extractComputeMainBodyNat mainClean := by
    rw [hBindSkip.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hAluSkip.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
        extractComputeMainBodyNat_append_skip wgClean _ 59 hWgLast59 (by decide) hWgNoComp,
        hExecSkip.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
  have hFullRo : hasIndexedAssignNat (strToNats "ro_slab[") false (bindingsClean ++ (aluClean ++ (wgClean ++ (execClean ++ mainClean)))) = false := by
    rw [hBindSkip.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
        hasIndexedAssignNat_append_noPrefix _ aluClean _ 125 alu_helper_ok.lastTerm rfl (by decide) (by decide) alu_no_ro_idx false,
        hasIndexedAssignNat_append_noPrefix _ wgClean _ 59 hWgLast59 rfl (by decide) (by decide) hWgNoRo false,
        hasIndexedAssignNat_exec_append mainClean, hMainRoIdx]
  have hFullPing : hasIndexedAssignNat (strToNats "ping_in_slab[") false (bindingsClean ++ (aluClean ++ (wgClean ++ (execClean ++ mainClean)))) = false := by
    rw [hBindSkip.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2,
        hAluSkip.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2,
        hasIndexedAssignNat_append_noPrefix _ wgClean _ 59 hWgLast59 rfl (by decide) (by decide) hWgNoPing false,
        hExecSkip.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2, hMainPingIdx]
  have hFullNoSh : checkUniformNoShadowSinglePass false 0 (bindingsClean ++ (aluClean ++ (wgClean ++ (execClean ++ mainClean)))) = true := by
    rw [hBindSkip.2.1, hAluSkip.2.2.1, checkUniformNoShadow_append_semi wgClean _ hWgLast59 hWgNoPN hWgBal hWgNoSh,
        hExecSkip.2.2.1, hMainNoSh]
  have hHasSafe : natListContainsSub (bindingsClean ++ (aluClean ++ (wgClean ++ (execClean ++ mainClean)))) (strToNats canonicalFluxSafeF32Norm) = true :=
    natListContainsSub_append_right _ _ _ (natListContainsSub_append_left _ _ _ alu_has_canon.1)
  have hHasWrap : natListContainsSub (bindingsClean ++ (aluClean ++ (wgClean ++ (execClean ++ mainClean)))) (strToNats canonicalFluxWrapPiNorm) = true :=
    natListContainsSub_append_right _ _ _ (natListContainsSub_append_left _ _ _ alu_has_canon.2.1)
  have hHasStep : natListContainsSub (bindingsClean ++ (aluClean ++ (wgClean ++ (execClean ++ mainClean)))) (canonicalFluxStepAluChars.map Char.toNat) = true :=
    natListContainsSub_append_right _ _ _ (natListContainsSub_append_left _ _ _ alu_has_canon.2.2)
  have hHasExec : natListContainsSub (bindingsClean ++ (aluClean ++ (wgClean ++ (execClean ++ mainClean)))) (canonicalFluxExecProgChars.map Char.toNat) = true :=
    natListContainsSub_append_right _ _ _ (natListContainsSub_append_right _ _ _ (natListContainsSub_append_right _ _ _ (natListContainsSub_append_left _ _ _ exec_has_canon)))
  have hHasShProg : natListContainsSub (bindingsClean ++ (aluClean ++ (wgClean ++ (execClean ++ mainClean)))) (strToNats "var<workgroup>sh_prog:array<u32,256>;") = true := by
    apply natListContainsSub_append_right; apply natListContainsSub_append_right; apply natListContainsSub_append_left; exact hWgShProg
  have hHasWgLoad : natListContainsSub (bindingsClean ++ (aluClean ++ (wgClean ++ (execClean ++ mainClean)))) (strToNats "workgroupUniformLoad(&sh_prog_len)") = true := by
    apply natListContainsSub_append_right; apply natListContainsSub_append_right; apply natListContainsSub_append_right; apply natListContainsSub_append_right; exact hMainWgLoadHas
  have hFnCnt : ∀ (s : String) (ka ke : Nat), 59 ∉ strToNats s → 125 ∉ strToNats s → strToNats s ≠ [] →
      countSubNatAux (strToNats s) 0 bindingsClean1 = 0 →
      countSubNatAux (strToNats s) 0 bindingsClean2 = 0 →
      countSubNatAux (strToNats s) 0 aluClean = ka →
      countSubNatAux (strToNats s) 0 wgClean = 0 →
      countSubNatAux (strToNats s) 0 execClean = ke →
      countSubNatAux (strToNats s) 0 mainClean = 0 →
      countSubNatAux (strToNats s) 0 (bindingsClean ++ (aluClean ++ (wgClean ++ (execClean ++ mainClean)))) = ka + ke := by
    intro s ka ke h59 h125 hne hb1 hb2 ha hw he hm
    unfold bindingsClean; rw [List.append_assoc]
    rw [countSubNatAux_append_term _ bindingsClean1 _ 59 bindings1_helper.lastTerm h59 hne, hb1, Nat.zero_add,
        countSubNatAux_append_term _ bindingsClean2 _ 59 bindings2_checks.1 h59 hne, hb2, Nat.zero_add,
        countSubNatAux_append_term _ aluClean _ 125 alu_helper_ok.lastTerm h125 hne, ha,
        countSubNatAux_append_term _ wgClean _ 59 hWgLast59 h59 hne, hw, Nat.zero_add,
        countSubNatAux_append_term _ execClean _ 125 exec_helper_ok.lastTerm h125 hne, he, hm, Nat.add_zero]
  have hFSafe := hFnCnt "fn flux_safe_f32(" 1 0 (by decide) (by decide) (by decide) (by decide) (by decide) alu_fn_counts.1 hWgFSafe exec_fn_counts.1 hMainFSafe
  have hFWrap := hFnCnt "fn flux_wrap_pi(" 1 0 (by decide) (by decide) (by decide) (by decide) (by decide) alu_fn_counts.2.1 hWgFWrap exec_fn_counts.2.1 hMainFWrap
  have hFStep := hFnCnt "fn flux_step_alu(" 1 0 (by decide) (by decide) (by decide) (by decide) (by decide) alu_fn_counts.2.2.1 hWgFStep exec_fn_counts.2.2.1 hMainFStep
  have hFExec := hFnCnt "fn flux_exec_prog(" 0 1 (by decide) (by decide) (by decide) (by decide) (by decide) alu_fn_counts.2.2.2 hWgFExec exec_fn_counts.2.2.2 hMainFExec
  have hBodyNonEmpty : (normalizeWgslWsNat false false [] ((renderWgslStmtsChars [] (deckModuleSpec id).body).map Char.toNat)).isEmpty = false := by
    rcases hId with rfl | rfl <;> decide
  have hIdSpecs : (deckModuleSpec id).bindGroupCount = 2 ∧ (deckModuleSpec id).storageBufferCount = 4 ∧
      (deckModuleSpec id).filteredTextureCount = 3 ∧ (deckModuleSpec id).workgroupSramBytes = 16384 ∧
      countBarriersInStmts (deckModuleSpec id).body = 2 ∧ countWgLoadsInStmts (deckModuleSpec id).body = 1 := by
    rcases hId with rfl | rfl <;> decide
  have hSramLeB : decide (sramBytes ≤ 16384) = true := decide_eq_true hSramLe
  have twNoPriv := hWgCont "var<private" (by decide) (by decide) hWgNoPriv
  have twNoPtr := hWgCont "ptr<" (by decide) (by decide) hWgNoPtr
  have twNoEn := hWgWord "enable " (by decide) hWgNoEn
  have twNoReq := hWgWord "requires " (by decide) hWgNoReq
  have twNoAl := hWgWord "alias " (by decide) hWgNoAl
  have twNoStB := hWgCont "storageBarrier" (by decide) (by decide) hWgNoStB
  have twNoTxB := hWgCont "textureBarrier" (by decide) (by decide) hWgNoTxB
  have twNoTxS := hWgCont "texture_storage_" (by rw [strToNats_eq_fastNats _ (by decide)]; decide) (by rw [strToNats_eq_fastNats _ (by decide)]; decide) hWgNoTxS
  have twNoR32 := hWgCont "r32float" (by decide) (by decide) hWgNoR32
  have twSt := hWgCnt "var<storage" (by decide) (by decide) hWgSt
  have twStR := hWgCnt "var<storage,read>" (by rw [strToNats_eq_fastNats _ (by decide)]; decide) (by rw [strToNats_eq_fastNats _ (by decide)]; decide) hWgStR
  have twStRW := hWgCnt "var<storage,read_write>" (by rw [strToNats_eq_fastNats _ (by decide)]; decide) (by rw [strToNats_eq_fastNats _ (by decide)]; decide) hWgStRW
  have twTex := hWgCnt "texture_" (by decide) (by decide) hWgTex
  have twBar := hWgCnt "workgroupBarrier()" (by rw [strToNats_eq_fastNats _ (by decide)]; decide) (by rw [strToNats_eq_fastNats _ (by decide)]; decide) hWgBar
  have twLoad := hWgCnt "workgroupUniformLoad(" (by rw [strToNats_eq_fastNats _ (by decide)]; decide) (by rw [strToNats_eq_fastNats _ (by decide)]; decide) hWgLoad
  have twComp := hWgCnt "@compute" (by decide) (by decide) hWgComp
  have twVert := hWgCnt "@vertex" (by decide) (by decide) hWgVert
  have twFrag := hWgCnt "@fragment" (by decide) (by decide) hWgFrag
  have twMain := hWgCnt "fn main(" (by decide) (by decide) hWgMain
  have twG0B0 := hWgCnt "@group(0)@binding(0)" (by rw [strToNats_eq_fastNats _ (by decide)]; decide) (by rw [strToNats_eq_fastNats _ (by decide)]; decide) hWgG0B0
  have twG1B0 := hWgCnt "@group(1)@binding(0)" (by rw [strToNats_eq_fastNats _ (by decide)]; decide) (by rw [strToNats_eq_fastNats _ (by decide)]; decide) hWgG1B0
  simp only [mainClean, hIdSpecs.1, hIdSpecs.2.1, hIdSpecs.2.2.1, hIdSpecs.2.2.2.1, hIdSpecs.2.2.2.2.1, hIdSpecs.2.2.2.2.2,
      hBindSkip.1, hFullNoSh, hFullSram, hFullEntry, hFullRo, hFullPing,
      hHasSafe, hHasWrap, hHasStep, hHasExec, hHasShProg, hHasWgLoad,
      hFSafe, hFWrap, hFStep, hFExec, hBodyNonEmpty, hBodyHasExec,
      hBindSkip.2.2.1, hAluSkip.2.2.2.1, twNoPriv, hExecSkip.2.2.2.1, hMainNoPriv,
      hBindSkip.2.2.2.1, hAluSkip.2.2.2.2.1, twNoPtr, hExecSkip.2.2.2.2.1, hMainNoPtr,
      hBindSkip.2.2.2.2.1, hAluSkip.2.2.2.2.2.1, twNoEn, hExecSkip.2.2.2.2.2.1, hMainNoEn,
      hBindSkip.2.2.2.2.2.1, hAluSkip.2.2.2.2.2.2.1, twNoReq, hExecSkip.2.2.2.2.2.2.1, hMainNoReq,
      hBindSkip.2.2.2.2.2.2.1, hAluSkip.2.2.2.2.2.2.2.1, twNoAl, hExecSkip.2.2.2.2.2.2.2.1, hMainNoAl,
      hBindSkip.2.2.2.2.2.2.2.1, hAluSkip.2.2.2.2.2.2.2.2.1, twNoStB, hExecSkip.2.2.2.2.2.2.2.2.1, hMainNoStB,
      hBindSkip.2.2.2.2.2.2.2.2.1, hAluSkip.2.2.2.2.2.2.2.2.2.1, twNoTxB, hExecSkip.2.2.2.2.2.2.2.2.2.1, hMainNoTxB,
      hBindSkip.2.2.2.2.2.2.2.2.2.1, hAluSkip.2.2.2.2.2.2.2.2.2.2.1, twNoTxS, hExecSkip.2.2.2.2.2.2.2.2.2.2.1, hMainNoTxS,
      hBindSkip.2.2.2.2.2.2.2.2.2.2.1, hAluSkip.2.2.2.2.2.2.2.2.2.2.2.1, twNoR32, hExecSkip.2.2.2.2.2.2.2.2.2.2.2.1, hMainNoR32,
      hBindSkip.2.2.2.2.2.2.2.2.2.2.2.1, hAluSkip.2.2.2.2.2.2.2.2.2.2.2.2.1, twSt, hExecSkip.2.2.2.2.2.2.2.2.2.2.2.2.1, hMainSt,
      hBindSkip.2.2.2.2.2.2.2.2.2.2.2.2.1, hAluSkip.2.2.2.2.2.2.2.2.2.2.2.2.2.1, twStR, hExecSkip.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hMainStR,
      hBindSkip.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hAluSkip.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, twStRW, hExecSkip.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hMainStRW,
      hBindSkip.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hAluSkip.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, twTex, hExecSkip.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hMainTex,
      hBindSkip.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hAluSkip.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, twBar, hExecSkip.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hMainBar,
      hBindSkip.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hAluSkip.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, twLoad, hExecSkip.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hMainLoad,
      hBindSkip.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hAluSkip.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, twComp, hExecSkip.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hMainComp,
      hBindSkip.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hAluSkip.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, twVert, hExecSkip.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hMainVert,
      hBindSkip.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hAluSkip.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, twFrag, hExecSkip.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hMainFrag,
      hBindSkip.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hAluSkip.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, twMain, hExecSkip.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hMainFnMain,
      hBindSkip.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      hBindSkip.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hAluSkip.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, twG0B0, hExecSkip.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hMainG0B0,
      hBindSkip.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      hBindSkip.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hAluSkip.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, twG1B0, hExecSkip.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hMainG1B0]
  rcases hId with rfl | rfl <;> (
    dsimp only [deckModuleSpec, mainClean] at hEntryOk ⊢
    simp only [hSramLeB, Bool.false_eq_true, ↓reduceIte]
    cases hEx : extractComputeMainBodyNat (normalizeWgslWsNat false false [] ms) with
    | none => rw [hEx] at hEntryOk; cases hEntryOk
    | some eb =>
      rw [hEx] at hEntryOk; dsimp only at hEntryOk ⊢
      cases hFd : findAtBraceDepthZeroNat _ 0 [] eb with
      | none => rw [hFd] at hEntryOk; cases hEntryOk
      | some bb =>
        rw [hFd] at hEntryOk; dsimp only at hEntryOk ⊢
        rw [hEntryOk]
        decide)

set_option maxHeartbeats 400000 in
private theorem check_deckTile :
    checkEmittedWgslSource (deckModuleSpec .deckTile) (emitWgslSource (deckModuleSpec .deckTile)) = true := by
  let wgSrc :=
    "var<workgroup> sh_prog: array<u32, 256>;\n" ++
    "var<workgroup> sh_prog_len: u32;\n" ++
    "var<workgroup> sh_tile: array<vec4<f32>, 324>; // 18x18 halo (5,184 B; total <= 16,384 B)\n\n"
  let wgStrip :=
    "var<workgroup> sh_prog: array<u32, 256>;\n" ++
    "var<workgroup> sh_prog_len: u32;\n" ++
    "var<workgroup> sh_tile: array<vec4<f32>, 324>;  \n"
  let m1a :=
    "@compute @workgroup_size(8, 8, 1)\n" ++
    "fn main(@builtin(global_invocation_id) gid: vec3<u32>, @builtin(local_invocation_index) lid: u32) {\n" ++
    "  if (lid == 0u) { sh_prog_len = max(1u, min(dispatch_ubo.prog_len, 256u)); }\n" ++
    "  for (var _k: u32 = lid; _k < 256u; _k = _k + 64u) {\n" ++
    "    sh_prog[_k] = ro_slab[(dispatch_ubo.prog_off + _k) & 0x3FFFu];\n" ++
    "  }\n"
  let m1b :=
    "  var regs: array<vec4<u32>, 9>; // 9 x vec4u register file including acc\n" ++
    "  regs[0] = vec4<u32>(gid.x, gid.y, lid, 0u);\n" ++
    "  let w = u32(max(frame_uni.resolution.x, 1.0));\n" ++
    "  let h = u32(max(frame_uni.resolution.y, 1.0));\n"
  let m1bS :=
    "  var regs: array<vec4<u32>, 9>;  " ++
    "  regs[0] = vec4<u32>(gid.x, gid.y, lid, 0u);\n" ++
    "  let w = u32(max(frame_uni.resolution.x, 1.0));\n" ++
    "  let h = u32(max(frame_uni.resolution.y, 1.0));\n"
  let m2a :=
    "  let in_bounds = gid.x < w && gid.y < h;\n" ++
    "  let pix = gid.y * w + gid.x;\n" ++
    "  let a = f32(gid.x) / f32(w);\n" ++
    "  let b = f32(gid.y) / f32(h);\n" ++
    "  var acc: f32 = 0.25;\n" ++
    "  sh_tile[lid] = vec4<f32>(a, b, acc, 1.0);\n"
  let m2b :=
    "  workgroupBarrier();\n" ++
    "  let prog_n = workgroupUniformLoad(&sh_prog_len);\n" ++
    "  if (in_bounds) {\n" ++
    "    acc = flux_exec_prog(prog_n, a, b, acc);\n" ++
    "  }\n" ++
    "  workgroupBarrier();\n" ++
    "  if (in_bounds) {\n" ++
    "    pong_out_slab[pix] = pack4x8unorm(vec4<f32>(acc, acc, acc, 1.0));\n" ++
    "  }\n"
  let m2c1 :=
    "  regs[8] = vec4<u32>(bitcast<u32>(acc), 0u, 0u, 0u);\n" ++
    "  let _u = textureSampleLevel(sdf_atlas_3d, smp_linear, vec3<f32>(a, b, 0.5), 0.0).x +\n" ++
    "           textureSampleLevel(mat_atlas_3d, smp_linear, vec3<f32>(a, b, 0.5), 0.0).x +\n" ++
    "           textureSampleLevel(bilinear_2d_array, smp_linear, vec2<f32>(a, b), 0i, 0.0).x;\n"
  let m2c2 :=
    "  if (lid == 0u && _u < -1e30 && regs[8].x == 0xFFFFFFFFu && ping_in_slab[0u] == 0xFFFFFFFFu) {\n" ++
    "    atomicAdd(&atomic_slab[0u], 1u);\n" ++
    "  }\n" ++
    "}\n"
  let mainSrc := m1a ++ (m1b ++ (m2a ++ (m2b ++ (m2c1 ++ m2c2))))
  have hWgSrcF : strToNats wgSrc = fastNats wgSrc := strToNats_eq_fastNats _ (by decide)
  have hWgStripF : strToNats wgStrip = fastNats wgStrip := strToNats_eq_fastNats _ (by decide)
  have h1aF : strToNats m1a = fastNats m1a := strToNats_eq_fastNats _ (by decide)
  have h1bF : strToNats m1b = fastNats m1b := strToNats_eq_fastNats _ (by decide)
  have h1bSF : strToNats m1bS = fastNats m1bS := strToNats_eq_fastNats _ (by decide)
  have h2aF : strToNats m2a = fastNats m2a := strToNats_eq_fastNats _ (by decide)
  have h2bF : strToNats m2b = fastNats m2b := strToNats_eq_fastNats _ (by decide)
  have h2c1F : strToNats m2c1 = fastNats m2c1 := strToNats_eq_fastNats _ (by decide)
  have h2c2F : strToNats m2c2 = fastNats m2c2 := strToNats_eq_fastNats _ (by decide)
  have hSNc := strip_norm_2 m2c1 m2c2 59 (Or.inl rfl) h2c1F h2c2F (by decide) (by decide) (by decide)
    ⟨(fastNats m2c1).take ((fastNats m2c1).length - 2), [10], by decide, by decide⟩
  have hSNbc := strip_norm_append_brace_nl m2b (m2c1 ++ m2c2) m2b (by rw [h2bF]; decide) (by rw [h2bF]; decide)
    (by rw [h2bF]; exact ⟨(fastNats m2b).take ((fastNats m2b).length - 2), [10], by decide, by decide⟩) _ hSNc.1
  have hSNabc := strip_norm_append_semi_nl m2a (m2b ++ (m2c1 ++ m2c2)) m2a (by rw [h2aF]; decide) (by rw [h2aF]; decide)
    (by rw [h2aF]; exact ⟨(fastNats m2a).take ((fastNats m2a).length - 2), [10], by decide, by decide⟩) _ hSNbc.1
  have hSN1b := strip_norm_append_semi_nl m1b (m2a ++ (m2b ++ (m2c1 ++ m2c2))) m1bS (by rw [h1bF]; decide) (by rw [h1bF, h1bSF]; decide)
    (by rw [h1bSF]; exact ⟨(fastNats m1bS).take ((fastNats m1bS).length - 2), [10], by decide, by decide⟩) _ hSNabc.1
  have hSNall := strip_norm_append_brace_nl m1a (m1b ++ (m2a ++ (m2b ++ (m2c1 ++ m2c2)))) m1a (by rw [h1aF]; decide) (by rw [h1aF]; decide)
    (by rw [h1aF]; exact ⟨(fastNats m1a).take ((fastNats m1a).length - 2), [10], by decide, by decide⟩) _ hSN1b.1
  refine check_tile_or_wide .deckTile (Or.inl rfl) "web/deck_tile.wgsl" wgSrc wgStrip mainSrc 6212 (by omega)
    (by decide)
    (by
      have hB : emitWgslStmts "  " (deckModuleSpec .deckTile).body =
          "  workgroupBarrier();\n" ++
          "  let prog_n = workgroupUniformLoad(&sh_prog_len);\n" ++
          "  if (in_bounds) {\n" ++
          "    acc = flux_exec_prog(prog_n, a, b, acc);\n" ++
          "  }\n" ++
          "  workgroupBarrier();\n" ++
          "  if (in_bounds) {\n" ++
          "    pong_out_slab[pix] = pack4x8unorm(vec4<f32>(acc, acc, acc, 1.0));\n" ++
          "  }\n" := by
        have hL1 : "  " ++ "workgroupBarrier();\n" = "  workgroupBarrier();\n" := rfl
        have hL2 : "  " ++ "let " ++ "prog_n" ++ " = workgroupUniformLoad(&" ++ "sh_prog_len" ++ ");\n" =
            "  let prog_n = workgroupUniformLoad(&sh_prog_len);\n" := by
          have a : "  " ++ "let " ++ "prog_n" ++ " = workgroupUniformLoad(&" = "  let prog_n = workgroupUniformLoad(&" := rfl
          have b : "sh_prog_len" ++ ");\n" = "sh_prog_len);\n" := rfl
          rw [a, String.append_assoc, b]; rfl
        have hL3 : "  " ++ "if (" ++ "in_bounds" ++ ") {\n" = "  if (in_bounds) {\n" := rfl
        have hL4 : ("  " ++ "  ") ++ "acc" ++ " = " ++ "flux_exec_prog(prog_n, a, b, acc)" ++ ";\n" =
            "    acc = flux_exec_prog(prog_n, a, b, acc);\n" := by
          have a : ("  " ++ "  ") ++ "acc" ++ " = " = "    acc = " := rfl
          have b : "flux_exec_prog(prog_n, a, b, acc)" ++ ";\n" = "flux_exec_prog(prog_n, a, b, acc);\n" := rfl
          rw [a, String.append_assoc, b]; rfl
        have hL5 : ("  " ++ "  " ++ "pong_out_slab") ++ "[" ++ "pix" ++ "] = " ++
            "pack4x8unorm(vec4<f32>(acc, acc, acc, 1.0))" ++ ";\n" =
            "    pong_out_slab[pix] = pack4x8unorm(vec4<f32>(acc, acc, acc, 1.0));\n" := by
          have a : ("  " ++ "  " ++ "pong_out_slab") ++ "[" ++ "pix" ++ "] = " = "    pong_out_slab[pix] = " := rfl
          have b : "pack4x8unorm(vec4<f32>(acc, acc, acc, 1.0))" ++ ";\n" =
              "pack4x8unorm(vec4<f32>(acc, acc, acc, 1.0));\n" := rfl
          rw [a, String.append_assoc, b]; rfl
        have hCl : "  " ++ ("}" ++ "\n") = "  }\n" := rfl
        simp only [deckModuleSpec, emitWgslStmts, List.isEmpty, show (2 == 0) = false from rfl,
          show (2 == 1) = false from rfl, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte,
          String.append_empty, hL1, hL2, hL3, hL4, hL5]
        simp only [String.append_assoc, hCl]
      unfold emitWgslSource emitWgslBody
      rw [hB]
      dsimp only [deckModuleSpec, WgslModuleId.filename]
      rw [← genHdr_prepend "web/deck_tile.wgsl" (computeBindingsHeader ++ (fluxAluHelper ++ (wgSrc ++ (fluxExecProgHelper ++ mainSrc))))]
      simp only [wgSrc, mainSrc, m1a, m1b, m2a, m2b, m2c1, m2c2, String.append_assoc])
    (by rw [hWgSrcF]; decide)
    (by
      simp only [mainSrc, strToNats_append, List.all_append, h1aF, h1bF, h2aF, h2bF, h2c1F, h2c2F]
      have a1 : (fastNats m1a).all isAllowedWgslCodepoint = true := by decide
      have a2 : (fastNats m1b).all isAllowedWgslCodepoint = true := by decide
      have a3 : (fastNats m2a).all isAllowedWgslCodepoint = true := by decide
      have a4 : (fastNats m2b).all isAllowedWgslCodepoint = true := by decide
      have a5 : (fastNats m2c1).all isAllowedWgslCodepoint = true := by decide
      have a6 : (fastNats m2c2).all isAllowedWgslCodepoint = true := by decide
      rw [a1, a2, a3, a4, a5, a6]; rfl)
    (by rw [hWgSrcF]; decide) (by rw [hWgSrcF, hWgStripF]; decide)
    (by rw [hWgStripF]; exact ⟨(fastNats wgStrip).take ((fastNats wgStrip).length - 4), [32, 32, 10], by decide, by decide⟩)
    ⟨_, hSNall.1, ?_⟩
  let c1a := fastNats (
    "@compute@workgroup_size(8,8,1)fn main(@builtin(global_invocation_id)gid:vec3<u32>,@builtin(local_invocation_index)lid:u32){" ++
    "if(lid==0u){sh_prog_len=max(1u,min(dispatch_ubo.prog_len,256u));}" ++
    "for(var _k:u32=lid;_k<256u;_k=_k+64u){sh_prog[_k]=ro_slab[(dispatch_ubo.prog_off+_k)&0x3FFFu];}")
  let c1b := fastNats (
    "var regs:array<vec4<u32>,9>;regs[0]=vec4<u32>(gid.x,gid.y,lid,0u);" ++
    "let w=u32(max(frame_uni.resolution.x,1.0));let h=u32(max(frame_uni.resolution.y,1.0));")
  let c2a := fastNats (
    "let in_bounds=gid.x<w&&gid.y<h;let pix=gid.y*w+gid.x;let a=f32(gid.x)/f32(w);let b=f32(gid.y)/f32(h);" ++
    "var acc:f32=0.25;sh_tile[lid]=vec4<f32>(a,b,acc,1.0);")
  let c2b := fastNats (
    "workgroupBarrier();let prog_n=workgroupUniformLoad(&sh_prog_len);" ++
    "if(in_bounds){acc=flux_exec_prog(prog_n,a,b,acc);}workgroupBarrier();" ++
    "if(in_bounds){pong_out_slab[pix]=pack4x8unorm(vec4<f32>(acc,acc,acc,1.0));}")
  let c2c1 := fastNats (
    "regs[8]=vec4<u32>(bitcast<u32>(acc),0u,0u,0u);" ++
    "let _u=textureSampleLevel(sdf_atlas_3d,smp_linear,vec3<f32>(a,b,0.5),0.0).x+" ++
    "textureSampleLevel(mat_atlas_3d,smp_linear,vec3<f32>(a,b,0.5),0.0).x+" ++
    "textureSampleLevel(bilinear_2d_array,smp_linear,vec2<f32>(a,b),0i,0.0).x;")
  let c2c2 := fastNats "if(lid==0u&&_u<-1e30&&regs[8].x==0xFFFFFFFFu&&ping_in_slab[0u]==0xFFFFFFFFu){atomicAdd(&atomic_slab[0u],1u);}}"
  have hN1a : normalizeWgslWsNat false false [] (fastNats m1a) = c1a := by decide
  have hN1b : normalizeWgslWsNat false false [] (fastNats m1bS) = c1b := by decide
  have hN2a : normalizeWgslWsNat false false [] (fastNats m2a) = c2a := by decide
  have hN2b : normalizeWgslWsNat false false [] (fastNats m2b) = c2b := by decide
  have hN2c1 : normalizeWgslWsNat false false [] (fastNats m2c1) = c2c1 := by decide
  have hN2c2 : normalizeWgslWsNat false false [] (fastNats m2c2) = c2c2 := by decide
  have hMNorm : normalizeWgslWsNat false false [] (strToNats m1a ++ (strToNats m1bS ++ (strToNats m2a ++ (strToNats m2b ++ (strToNats m2c1 ++ strToNats m2c2))))) =
      c1a ++ (c1b ++ (c2a ++ (c2b ++ (c2c1 ++ c2c2)))) := by
    rw [hSNall.2, hSN1b.2, hSNabc.2, hSNbc.2, hSNc.2, h1aF, h1bSF, h2aF, h2bF, hN1a, hN1b, hN2a, hN2b, hN2c1, hN2c2]
  have hNoSh2b : checkUniformNoShadowSinglePass false 0 (c2b ++ (c2c1 ++ c2c2)) = true := by
    have hSplitB : c2b = fastNats "workgroupBarrier();" ++ (fastNats "let prog_n=workgroupUniformLoad(&sh_prog_len);" ++
        fastNats "if(in_bounds){acc=flux_exec_prog(prog_n,a,b,acc);}workgroupBarrier();if(in_bounds){pong_out_slab[pix]=pack4x8unorm(vec4<f32>(acc,acc,acc,1.0));}") := by decide
    have hSplitC : c2c1 = fastNats "regs[8]=vec4<u32>(bitcast<u32>(acc),0u,0u,0u);" ++ (fastNats "let _u=" ++
        fastNats ("textureSampleLevel(sdf_atlas_3d,smp_linear,vec3<f32>(a,b,0.5),0.0).x+" ++
          "textureSampleLevel(mat_atlas_3d,smp_linear,vec3<f32>(a,b,0.5),0.0).x+" ++
          "textureSampleLevel(bilinear_2d_array,smp_linear,vec2<f32>(a,b),0i,0.0).x;")) := by decide
    rw [hSplitB, hSplitC]
    simp only [List.append_assoc]
    rw [checkUniformNoShadow_append_noDecl 59 (Or.inl rfl) 0 _ _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
        checkUniformNoShadow_prepend_progN,
        checkUniformNoShadow_append_noDecl 125 (Or.inr rfl) 1 _ _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
        checkUniformNoShadow_append_noDecl 59 (Or.inl rfl) 1 _ _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
        checkUniformNoShadow_prepend_let_u 1,
        checkUniformNoShadow_append_noDecl 59 (Or.inl rfl) 1 _ _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
    decide
  let bodyClean := normalizeWgslWsNat false false [] ((renderWgslStmtsChars [] (deckModuleSpec .deckTile).body).map Char.toNat)
  let b1a := fastNats "if(lid==0u){sh_prog_len=max(1u,min(dispatch_ubo.prog_len,256u));}for(var _k:u32=lid;_k<256u;_k=_k+64u){sh_prog[_k]=ro_slab[(dispatch_ubo.prog_off+_k)&0x3FFFu];}"
  let b2c2 := fastNats "if(lid==0u&&_u<-1e30&&regs[8].x==0xFFFFFFFFu&&ping_in_slab[0u]==0xFFFFFFFFu){atomicAdd(&atomic_slab[0u],1u);}"
  let eb := b1a ++ (c1b ++ (c2a ++ (c2b ++ (c2c1 ++ b2c2))))
  have hEx : extractComputeMainBodyNat (c1a ++ (c1b ++ (c2a ++ (c2b ++ (c2c1 ++ c2c2))))) = some eb := by
    rw [extractComputeMainBodyNat_of_hdr c1a _ (c1a.drop 30) b1a
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
        collectBracedBodyNat_append 1 [] b1a _ 1 (by decide), List.append_nil,
        collectBracedBodyNat_append 1 b1a.reverse c1b _ 1 (by decide),
        collectBracedBodyNat_append 1 (c1b.reverse ++ b1a.reverse) c2a _ 1 (by decide),
        collectBracedBodyNat_append 1 (c2a.reverse ++ (c1b.reverse ++ b1a.reverse)) c2b _ 1 (by decide),
        collectBracedBodyNat_append 1 (c2b.reverse ++ (c2a.reverse ++ (c1b.reverse ++ b1a.reverse))) c2c1 c2c2 1 (by decide),
        collectBracedBodyNat_finish 1 _ c2c2 b2c2 (by decide)]
    simp only [eb, List.reverse_append, List.reverse_reverse, List.append_assoc]
  let bb := b1a ++ (c1b ++ c2a)
  have hFd : findAtBraceDepthZeroNat bodyClean 0 [] eb = some bb := by
    dsimp only [eb]
    rw [findAtBraceDepthZeroNat_append_skip bodyClean [119, 111, 114, 107] 0 [] b1a _ 0 125
          (by decide) (by decide) (by decide) (by decide) (by decide), List.append_nil,
        findAtBraceDepthZeroNat_append_skip bodyClean [119, 111, 114, 107] 0 b1a.reverse c1b _ 0 59
          (by decide) (by decide) (by decide) (by decide) (by decide),
        findAtBraceDepthZeroNat_append_skip bodyClean [119, 111, 114, 107] 0 (c1b.reverse ++ b1a.reverse) c2a _ 0 59
          (by decide) (by decide) (by decide) (by decide) (by decide)]
    have hEqB : c2b = bodyClean := by decide
    rw [hEqB]
    have hHead : (c2a.reverse ++ (c1b.reverse ++ b1a.reverse)).head? = some 59 := by
      have h0 : c2a.reverse.head? = some 59 := by decide
      cases hR : c2a.reverse with
      | nil => rw [hR] at h0; cases h0
      | cons p ps => rw [hR] at h0; injection h0 with hp; subst hp; rfl
    rw [findAtBraceDepthZeroNat_at_start bodyClean (c2c1 ++ b2c2) (c2a.reverse ++ (c1b.reverse ++ b1a.reverse))
          (by decide) (Or.inr (Or.inl hHead))]
    simp only [bb, List.reverse_append, List.reverse_reverse, List.append_assoc]
  have hNoR : hasWordReturnNat false bb = false := by
    dsimp only [bb]
    rw [hasWordReturnNat_append_term b1a _ 125 (by decide) rfl (by decide) false,
        hasWordReturnNat_append_term c1b c2a 59 (by decide) rfl (by decide) false,
        show hasWordReturnNat false b1a = false by decide,
        show hasWordReturnNat false c1b = false by decide,
        show hasWordReturnNat false c2a = false by decide]; rfl
  have hMain := tile_or_wide_main_ok c1a c1b c2a c2b c2c1 c2c2 6212
    (mainChunkOk_of_dec (by decide)) (mainChunkOk_of_dec (by decide))
    (mainChunkOk_of_dec (by decide)) (mainChunkOk_of_dec (by decide))
    (mainChunkOk_of_dec (by decide)) (mainChunkOk_of_dec (by decide))
    ⟨by decide, by decide, by decide, by decide, by decide⟩
    ⟨by decide, by decide, by decide, by decide, by decide⟩
    ⟨by decide, by decide, by decide, by decide⟩
    ⟨by decide, by decide, by decide, by decide⟩
    hNoSh2b
    ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩
    ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩
    (by
      have hF1 : countSubNatAux (strToNats "fn flux_safe_f32(") 0 c1a = 0 ∧
          countSubNatAux (strToNats "fn flux_safe_f32(") 0 c1b = 0 ∧
          countSubNatAux (strToNats "fn flux_safe_f32(") 0 c2a = 0 ∧
          countSubNatAux (strToNats "fn flux_safe_f32(") 0 c2b = 0 ∧
          countSubNatAux (strToNats "fn flux_safe_f32(") 0 c2c1 = 0 ∧
          countSubNatAux (strToNats "fn flux_safe_f32(") 0 c2c2 = 0 := by
        rw [strToNats_eq_fastNats "fn flux_safe_f32(" (by decide)]
        exact ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩
      have hF2 : countSubNatAux (strToNats "fn flux_wrap_pi(") 0 c1a = 0 ∧
          countSubNatAux (strToNats "fn flux_wrap_pi(") 0 c1b = 0 ∧
          countSubNatAux (strToNats "fn flux_wrap_pi(") 0 c2a = 0 ∧
          countSubNatAux (strToNats "fn flux_wrap_pi(") 0 c2b = 0 ∧
          countSubNatAux (strToNats "fn flux_wrap_pi(") 0 c2c1 = 0 ∧
          countSubNatAux (strToNats "fn flux_wrap_pi(") 0 c2c2 = 0 := by
        rw [strToNats_eq_fastNats "fn flux_wrap_pi(" (by decide)]
        exact ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩
      have hF3 : countSubNatAux (strToNats "fn flux_step_alu(") 0 c1a = 0 ∧
          countSubNatAux (strToNats "fn flux_step_alu(") 0 c1b = 0 ∧
          countSubNatAux (strToNats "fn flux_step_alu(") 0 c2a = 0 ∧
          countSubNatAux (strToNats "fn flux_step_alu(") 0 c2b = 0 ∧
          countSubNatAux (strToNats "fn flux_step_alu(") 0 c2c1 = 0 ∧
          countSubNatAux (strToNats "fn flux_step_alu(") 0 c2c2 = 0 := by
        rw [strToNats_eq_fastNats "fn flux_step_alu(" (by decide)]
        exact ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩
      have hF4 : countSubNatAux (strToNats "fn flux_exec_prog(") 0 c1a = 0 ∧
          countSubNatAux (strToNats "fn flux_exec_prog(") 0 c1b = 0 ∧
          countSubNatAux (strToNats "fn flux_exec_prog(") 0 c2a = 0 ∧
          countSubNatAux (strToNats "fn flux_exec_prog(") 0 c2b = 0 ∧
          countSubNatAux (strToNats "fn flux_exec_prog(") 0 c2c1 = 0 ∧
          countSubNatAux (strToNats "fn flux_exec_prog(") 0 c2c2 = 0 := by
        rw [strToNats_eq_fastNats "fn flux_exec_prog(" (by decide)]
        exact ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩
      intro s hs; simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl | rfl | rfl | rfl
      · exact hF1
      · exact hF2
      · exact hF3
      · exact hF4)
    (by rw [strToNats_eq_fastNats "workgroupUniformLoad(&sh_prog_len)" (by decide)]; decide)
  have hWgEq : normalizeWgslWsNat false false [] (strToNats wgStrip) =
      strToNats "var<workgroup>sh_prog:array<u32,256>;var<workgroup>sh_prog_len:u32;var<workgroup>sh_tile:array<vec4<f32>,324>;" := by
    rw [hWgStripF, strToNats_eq_fastNats "var<workgroup>sh_prog:array<u32,256>;var<workgroup>sh_prog_len:u32;var<workgroup>sh_tile:array<vec4<f32>,324>;" (by decide)]; decide
  rcases hMain with ⟨m1, m2, m3, m4, m5, m6, m7, m8, m9, m10, m11, m12, m13, m14, m15, m16,
    m17, m18, m19, m20, m21, m22, m23, m24, m25, m26, m27, m28, m29, m30, m31, m32⟩
  refine ⟨by rw [hWgStripF]; decide, by rw [hWgStripF]; decide, by rw [hWgStripF]; decide, by rw [hWgStripF]; decide,
    by rw [hWgStripF]; decide, by rw [hWgStripF]; decide, by rw [hWgStripF]; decide, by rw [hWgStripF]; decide,
    by rw [hWgStripF]; decide, by rw [hWgStripF]; decide, by rw [hWgStripF]; decide, by rw [hWgStripF]; decide,
    by rw [hWgStripF]; decide, by rw [hWgStripF]; decide, by rw [hWgStripF]; decide, by rw [hWgStripF]; decide,
    by rw [hWgStripF]; decide, by rw [hWgStripF]; decide, by rw [hWgStripF]; decide, by rw [hWgStripF]; decide,
    by rw [hWgStripF]; decide, by rw [hWgStripF]; decide, by rw [hWgStripF]; decide, by rw [hWgStripF]; decide,
    by rw [hWgStripF]; decide, by rw [hWgStripF]; decide, by rw [hWgStripF]; decide, by rw [hWgStripF]; decide,
    by rw [hWgStripF]; decide, by rw [hWgStripF]; decide, by rw [hWgStripF]; decide, by rw [hWgStripF]; decide,
    by rw [hWgStripF]; decide, by rw [hWgStripF]; decide, by rw [hWgStripF]; decide,
    ?_, by rw [hMNorm]; exact m1, by rw [hMNorm]; exact m2, by rw [hMNorm]; exact m3,
    by rw [hMNorm]; exact m4, by rw [hMNorm]; exact m5, by rw [hMNorm]; exact m6,
    by rw [hMNorm]; exact m7, by rw [hMNorm]; exact m8, by rw [hMNorm]; exact m9,
    by rw [hMNorm]; exact m10, by rw [hMNorm]; exact m11, by rw [hMNorm]; exact m12,
    by rw [hMNorm]; exact m13, by rw [hMNorm]; exact m14, by rw [hMNorm]; exact m15,
    by rw [hMNorm]; exact m16, by rw [hMNorm]; exact m17, by rw [hMNorm]; exact m18,
    by rw [hMNorm]; exact m19, by rw [hMNorm]; exact m20, by rw [hMNorm]; exact m21,
    by rw [hMNorm]; exact m22, by rw [hMNorm]; exact m23, by rw [hMNorm]; exact m24,
    by rw [hMNorm]; exact m25, by rw [hMNorm]; exact m26, by rw [hMNorm]; exact m27,
    by rw [hMNorm]; exact m28, by rw [hMNorm]; exact m29, by rw [hMNorm]; exact m30,
    by rw [hMNorm]; exact m31, by rw [hMNorm]; exact m32, by decide,
    by rw [hMNorm, hEx]; dsimp only; rw [hFd]; dsimp only; rw [hNoR]; rfl⟩
  intro tail
  rw [hWgEq]
  exact sram_step_three_wg "sh_tile" "324" 324 (by rw [strToNats_eq_fastNats _ (by decide)]; decide)
    (fun t => by rw [show strToNats ("324" ++ ">;") = [51, 50, 52, 62, 59] by decide]; rfl)
    (fun t => by
      rw [strToNats_eq_fastNats ("sh_tile" ++ ":array<vec4<f32>," ++ "324" ++ ">;") (by decide),
          strToNats_eq_fastNats ("array<vec4<f32>," ++ "324" ++ ">;") (by decide)]
      exact skipIdentColonNat_append _ _ t false (by decide)) tail

set_option maxHeartbeats 400000 in
private theorem check_deckWide :
    checkEmittedWgslSource (deckModuleSpec .deckWide) (emitWgslSource (deckModuleSpec .deckWide)) = true := by
  let wgSrc :=
    "var<workgroup> sh_prog: array<u32, 256>;\n" ++
    "var<workgroup> sh_prog_len: u32;\n" ++
    "var<workgroup> sh_wide: array<vec4<f32>, 256>; // 4,096 B; total <= 16,384 B\n\n"
  let wgStrip :=
    "var<workgroup> sh_prog: array<u32, 256>;\n" ++
    "var<workgroup> sh_prog_len: u32;\n" ++
    "var<workgroup> sh_wide: array<vec4<f32>, 256>;  \n"
  let m1a :=
    "@compute @workgroup_size(8, 8, 1)\n" ++
    "fn main(@builtin(global_invocation_id) gid: vec3<u32>, @builtin(local_invocation_index) lid: u32) {\n" ++
    "  if (lid == 0u) { sh_prog_len = max(1u, min(dispatch_ubo.prog_len, 256u)); }\n" ++
    "  for (var _k: u32 = lid; _k < 256u; _k = _k + 64u) {\n" ++
    "    sh_prog[_k] = ro_slab[(dispatch_ubo.prog_off + _k) & 0x3FFFu];\n" ++
    "  }\n"
  let m1b :=
    "  var regs: array<vec4<u32>, 9>; // 9 x vec4u register file including acc\n" ++
    "  let w = u32(max(frame_uni.resolution.x, 1.0));\n" ++
    "  let h = u32(max(frame_uni.resolution.y, 1.0));\n"
  let m1bS :=
    "  var regs: array<vec4<u32>, 9>;  " ++
    "  let w = u32(max(frame_uni.resolution.x, 1.0));\n" ++
    "  let h = u32(max(frame_uni.resolution.y, 1.0));\n"
  let m2a :=
    "  let in_bounds = gid.x < w && gid.y < h;\n" ++
    "  let pix = gid.y * w + gid.x;\n" ++
    "  let a = f32(gid.x) / f32(w);\n" ++
    "  let b = f32(gid.y) / f32(h);\n" ++
    "  var acc: f32 = bitcast<f32>(ping_in_slab[pix & 0x3FFFu]);\n" ++
    "  sh_wide[lid] = vec4<f32>(a, b, acc, 1.0);\n"
  let m2b :=
    "  workgroupBarrier();\n" ++
    "  let prog_n = workgroupUniformLoad(&sh_prog_len);\n" ++
    "  if (in_bounds) {\n" ++
    "    acc = flux_exec_prog(prog_n, a, b, acc);\n" ++
    "  }\n" ++
    "  workgroupBarrier();\n" ++
    "  if (in_bounds) {\n" ++
    "    pong_out_slab[pix] = bitcast<u32>(acc);\n" ++
    "  }\n"
  let m2c1 :=
    "  regs[8] = vec4<u32>(bitcast<u32>(acc), 0u, 0u, 0u);\n" ++
    "  let _u = textureSampleLevel(sdf_atlas_3d, smp_linear, vec3<f32>(a, b, 0.5), 0.0).x +\n" ++
    "           textureSampleLevel(mat_atlas_3d, smp_linear, vec3<f32>(a, b, 0.5), 0.0).x +\n" ++
    "           textureSampleLevel(bilinear_2d_array, smp_linear, vec2<f32>(a, b), 0i, 0.0).x;\n"
  let m2c2 :=
    "  if (lid == 0u && _u < -1e30 && regs[8].x == 0xFFFFFFFFu) { atomicAdd(&atomic_slab[0u], 1u); }\n" ++
    "}\n"
  let mainSrc := m1a ++ (m1b ++ (m2a ++ (m2b ++ (m2c1 ++ m2c2))))
  have hWgSrcF : strToNats wgSrc = fastNats wgSrc := strToNats_eq_fastNats _ (by decide)
  have hWgStripF : strToNats wgStrip = fastNats wgStrip := strToNats_eq_fastNats _ (by decide)
  have h1aF : strToNats m1a = fastNats m1a := strToNats_eq_fastNats _ (by decide)
  have h1bF : strToNats m1b = fastNats m1b := strToNats_eq_fastNats _ (by decide)
  have h1bSF : strToNats m1bS = fastNats m1bS := strToNats_eq_fastNats _ (by decide)
  have h2aF : strToNats m2a = fastNats m2a := strToNats_eq_fastNats _ (by decide)
  have h2bF : strToNats m2b = fastNats m2b := strToNats_eq_fastNats _ (by decide)
  have h2c1F : strToNats m2c1 = fastNats m2c1 := strToNats_eq_fastNats _ (by decide)
  have h2c2F : strToNats m2c2 = fastNats m2c2 := strToNats_eq_fastNats _ (by decide)
  have hSNc := strip_norm_2 m2c1 m2c2 59 (Or.inl rfl) h2c1F h2c2F (by decide) (by decide) (by decide)
    ⟨(fastNats m2c1).take ((fastNats m2c1).length - 2), [10], by decide, by decide⟩
  have hSNbc := strip_norm_append_brace_nl m2b (m2c1 ++ m2c2) m2b (by rw [h2bF]; decide) (by rw [h2bF]; decide)
    (by rw [h2bF]; exact ⟨(fastNats m2b).take ((fastNats m2b).length - 2), [10], by decide, by decide⟩) _ hSNc.1
  have hSNabc := strip_norm_append_semi_nl m2a (m2b ++ (m2c1 ++ m2c2)) m2a (by rw [h2aF]; decide) (by rw [h2aF]; decide)
    (by rw [h2aF]; exact ⟨(fastNats m2a).take ((fastNats m2a).length - 2), [10], by decide, by decide⟩) _ hSNbc.1
  have hSN1b := strip_norm_append_semi_nl m1b (m2a ++ (m2b ++ (m2c1 ++ m2c2))) m1bS (by rw [h1bF]; decide) (by rw [h1bF, h1bSF]; decide)
    (by rw [h1bSF]; exact ⟨(fastNats m1bS).take ((fastNats m1bS).length - 2), [10], by decide, by decide⟩) _ hSNabc.1
  have hSNall := strip_norm_append_brace_nl m1a (m1b ++ (m2a ++ (m2b ++ (m2c1 ++ m2c2)))) m1a (by rw [h1aF]; decide) (by rw [h1aF]; decide)
    (by rw [h1aF]; exact ⟨(fastNats m1a).take ((fastNats m1a).length - 2), [10], by decide, by decide⟩) _ hSN1b.1
  refine check_tile_or_wide .deckWide (Or.inr rfl) "web/deck_wide.wgsl" wgSrc wgStrip mainSrc 5124 (by omega)
    (by decide)
    (by
      have hB : emitWgslStmts "  " (deckModuleSpec .deckWide).body =
          "  workgroupBarrier();\n" ++
          "  let prog_n = workgroupUniformLoad(&sh_prog_len);\n" ++
          "  if (in_bounds) {\n" ++
          "    acc = flux_exec_prog(prog_n, a, b, acc);\n" ++
          "  }\n" ++
          "  workgroupBarrier();\n" ++
          "  if (in_bounds) {\n" ++
          "    pong_out_slab[pix] = bitcast<u32>(acc);\n" ++
          "  }\n" := by
        have hL1 : "  " ++ "workgroupBarrier();\n" = "  workgroupBarrier();\n" := rfl
        have hL2 : "  " ++ "let " ++ "prog_n" ++ " = workgroupUniformLoad(&" ++ "sh_prog_len" ++ ");\n" =
            "  let prog_n = workgroupUniformLoad(&sh_prog_len);\n" := by
          have a : "  " ++ "let " ++ "prog_n" ++ " = workgroupUniformLoad(&" = "  let prog_n = workgroupUniformLoad(&" := rfl
          have b : "sh_prog_len" ++ ");\n" = "sh_prog_len);\n" := rfl
          rw [a, String.append_assoc, b]; rfl
        have hL3 : "  " ++ "if (" ++ "in_bounds" ++ ") {\n" = "  if (in_bounds) {\n" := rfl
        have hL4 : ("  " ++ "  ") ++ "acc" ++ " = " ++ "flux_exec_prog(prog_n, a, b, acc)" ++ ";\n" =
            "    acc = flux_exec_prog(prog_n, a, b, acc);\n" := by
          have a : ("  " ++ "  ") ++ "acc" ++ " = " = "    acc = " := rfl
          have b : "flux_exec_prog(prog_n, a, b, acc)" ++ ";\n" = "flux_exec_prog(prog_n, a, b, acc);\n" := rfl
          rw [a, String.append_assoc, b]; rfl
        have hL5 : ("  " ++ "  " ++ "pong_out_slab") ++ "[" ++ "pix" ++ "] = " ++ "bitcast<u32>(acc)" ++ ";\n" =
            "    pong_out_slab[pix] = bitcast<u32>(acc);\n" := by
          have a : ("  " ++ "  " ++ "pong_out_slab") ++ "[" ++ "pix" ++ "] = " = "    pong_out_slab[pix] = " := rfl
          have b : "bitcast<u32>(acc)" ++ ";\n" = "bitcast<u32>(acc);\n" := rfl
          rw [a, String.append_assoc, b]; rfl
        have hCl : "  " ++ ("}" ++ "\n") = "  }\n" := rfl
        simp only [deckModuleSpec, emitWgslStmts, List.isEmpty, show (2 == 0) = false from rfl,
          show (2 == 1) = false from rfl, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte,
          String.append_empty, hL1, hL2, hL3, hL4, hL5]
        simp only [String.append_assoc, hCl]
      unfold emitWgslSource emitWgslBody
      rw [hB]
      dsimp only [deckModuleSpec, WgslModuleId.filename]
      rw [← genHdr_prepend "web/deck_wide.wgsl" (computeBindingsHeader ++ (fluxAluHelper ++ (wgSrc ++ (fluxExecProgHelper ++ mainSrc))))]
      simp only [wgSrc, mainSrc, m1a, m1b, m2a, m2b, m2c1, m2c2, String.append_assoc])
    (by rw [hWgSrcF]; decide)
    (by
      simp only [mainSrc, strToNats_append, List.all_append, h1aF, h1bF, h2aF, h2bF, h2c1F, h2c2F]
      have a1 : (fastNats m1a).all isAllowedWgslCodepoint = true := by decide
      have a2 : (fastNats m1b).all isAllowedWgslCodepoint = true := by decide
      have a3 : (fastNats m2a).all isAllowedWgslCodepoint = true := by decide
      have a4 : (fastNats m2b).all isAllowedWgslCodepoint = true := by decide
      have a5 : (fastNats m2c1).all isAllowedWgslCodepoint = true := by decide
      have a6 : (fastNats m2c2).all isAllowedWgslCodepoint = true := by decide
      rw [a1, a2, a3, a4, a5, a6]; rfl)
    (by rw [hWgSrcF]; decide) (by rw [hWgSrcF, hWgStripF]; decide)
    (by rw [hWgStripF]; exact ⟨(fastNats wgStrip).take ((fastNats wgStrip).length - 4), [32, 32, 10], by decide, by decide⟩)
    ⟨_, hSNall.1, ?_⟩
  let c1a := fastNats (
    "@compute@workgroup_size(8,8,1)fn main(@builtin(global_invocation_id)gid:vec3<u32>,@builtin(local_invocation_index)lid:u32){" ++
    "if(lid==0u){sh_prog_len=max(1u,min(dispatch_ubo.prog_len,256u));}" ++
    "for(var _k:u32=lid;_k<256u;_k=_k+64u){sh_prog[_k]=ro_slab[(dispatch_ubo.prog_off+_k)&0x3FFFu];}")
  let c1b := fastNats (
    "var regs:array<vec4<u32>,9>;" ++
    "let w=u32(max(frame_uni.resolution.x,1.0));let h=u32(max(frame_uni.resolution.y,1.0));")
  let c2a := fastNats (
    "let in_bounds=gid.x<w&&gid.y<h;let pix=gid.y*w+gid.x;let a=f32(gid.x)/f32(w);let b=f32(gid.y)/f32(h);" ++
    "var acc:f32=bitcast<f32>(ping_in_slab[pix&0x3FFFu]);sh_wide[lid]=vec4<f32>(a,b,acc,1.0);")
  let c2b := fastNats (
    "workgroupBarrier();let prog_n=workgroupUniformLoad(&sh_prog_len);" ++
    "if(in_bounds){acc=flux_exec_prog(prog_n,a,b,acc);}workgroupBarrier();" ++
    "if(in_bounds){pong_out_slab[pix]=bitcast<u32>(acc);}")
  let c2c1 := fastNats (
    "regs[8]=vec4<u32>(bitcast<u32>(acc),0u,0u,0u);" ++
    "let _u=textureSampleLevel(sdf_atlas_3d,smp_linear,vec3<f32>(a,b,0.5),0.0).x+" ++
    "textureSampleLevel(mat_atlas_3d,smp_linear,vec3<f32>(a,b,0.5),0.0).x+" ++
    "textureSampleLevel(bilinear_2d_array,smp_linear,vec2<f32>(a,b),0i,0.0).x;")
  let c2c2 := fastNats "if(lid==0u&&_u<-1e30&&regs[8].x==0xFFFFFFFFu){atomicAdd(&atomic_slab[0u],1u);}}"
  have hN1a : normalizeWgslWsNat false false [] (fastNats m1a) = c1a := by decide
  have hN1b : normalizeWgslWsNat false false [] (fastNats m1bS) = c1b := by decide
  have hN2a : normalizeWgslWsNat false false [] (fastNats m2a) = c2a := by decide
  have hN2b : normalizeWgslWsNat false false [] (fastNats m2b) = c2b := by decide
  have hN2c1 : normalizeWgslWsNat false false [] (fastNats m2c1) = c2c1 := by decide
  have hN2c2 : normalizeWgslWsNat false false [] (fastNats m2c2) = c2c2 := by decide
  have hMNorm : normalizeWgslWsNat false false [] (strToNats m1a ++ (strToNats m1bS ++ (strToNats m2a ++ (strToNats m2b ++ (strToNats m2c1 ++ strToNats m2c2))))) =
      c1a ++ (c1b ++ (c2a ++ (c2b ++ (c2c1 ++ c2c2)))) := by
    rw [hSNall.2, hSN1b.2, hSNabc.2, hSNbc.2, hSNc.2, h1aF, h1bSF, h2aF, h2bF, hN1a, hN1b, hN2a, hN2b, hN2c1, hN2c2]
  have hNoSh2b : checkUniformNoShadowSinglePass false 0 (c2b ++ (c2c1 ++ c2c2)) = true := by
    have hSplitB : c2b = fastNats "workgroupBarrier();" ++ (fastNats "let prog_n=workgroupUniformLoad(&sh_prog_len);" ++
        fastNats "if(in_bounds){acc=flux_exec_prog(prog_n,a,b,acc);}workgroupBarrier();if(in_bounds){pong_out_slab[pix]=bitcast<u32>(acc);}") := by decide
    have hSplitC : c2c1 = fastNats "regs[8]=vec4<u32>(bitcast<u32>(acc),0u,0u,0u);" ++ (fastNats "let _u=" ++
        fastNats ("textureSampleLevel(sdf_atlas_3d,smp_linear,vec3<f32>(a,b,0.5),0.0).x+" ++
          "textureSampleLevel(mat_atlas_3d,smp_linear,vec3<f32>(a,b,0.5),0.0).x+" ++
          "textureSampleLevel(bilinear_2d_array,smp_linear,vec2<f32>(a,b),0i,0.0).x;")) := by decide
    rw [hSplitB, hSplitC]
    simp only [List.append_assoc]
    rw [checkUniformNoShadow_append_noDecl 59 (Or.inl rfl) 0 _ _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
        checkUniformNoShadow_prepend_progN,
        checkUniformNoShadow_append_noDecl 125 (Or.inr rfl) 1 _ _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
        checkUniformNoShadow_append_noDecl 59 (Or.inl rfl) 1 _ _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
        checkUniformNoShadow_prepend_let_u 1,
        checkUniformNoShadow_append_noDecl 59 (Or.inl rfl) 1 _ _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
    decide
  let bodyClean := normalizeWgslWsNat false false [] ((renderWgslStmtsChars [] (deckModuleSpec .deckWide).body).map Char.toNat)
  let b1a := fastNats "if(lid==0u){sh_prog_len=max(1u,min(dispatch_ubo.prog_len,256u));}for(var _k:u32=lid;_k<256u;_k=_k+64u){sh_prog[_k]=ro_slab[(dispatch_ubo.prog_off+_k)&0x3FFFu];}"
  let b2c2 := fastNats "if(lid==0u&&_u<-1e30&&regs[8].x==0xFFFFFFFFu){atomicAdd(&atomic_slab[0u],1u);}"
  let eb := b1a ++ (c1b ++ (c2a ++ (c2b ++ (c2c1 ++ b2c2))))
  have hEx : extractComputeMainBodyNat (c1a ++ (c1b ++ (c2a ++ (c2b ++ (c2c1 ++ c2c2))))) = some eb := by
    rw [extractComputeMainBodyNat_of_hdr c1a _ (c1a.drop 30) b1a
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
        collectBracedBodyNat_append 1 [] b1a _ 1 (by decide), List.append_nil,
        collectBracedBodyNat_append 1 b1a.reverse c1b _ 1 (by decide),
        collectBracedBodyNat_append 1 (c1b.reverse ++ b1a.reverse) c2a _ 1 (by decide),
        collectBracedBodyNat_append 1 (c2a.reverse ++ (c1b.reverse ++ b1a.reverse)) c2b _ 1 (by decide),
        collectBracedBodyNat_append 1 (c2b.reverse ++ (c2a.reverse ++ (c1b.reverse ++ b1a.reverse))) c2c1 c2c2 1 (by decide),
        collectBracedBodyNat_finish 1 _ c2c2 b2c2 (by decide)]
    simp only [eb, List.reverse_append, List.reverse_reverse, List.append_assoc]
  let bb := b1a ++ (c1b ++ c2a)
  have hFd : findAtBraceDepthZeroNat bodyClean 0 [] eb = some bb := by
    dsimp only [eb]
    rw [findAtBraceDepthZeroNat_append_skip bodyClean [119, 111, 114, 107] 0 [] b1a _ 0 125
          (by decide) (by decide) (by decide) (by decide) (by decide), List.append_nil,
        findAtBraceDepthZeroNat_append_skip bodyClean [119, 111, 114, 107] 0 b1a.reverse c1b _ 0 59
          (by decide) (by decide) (by decide) (by decide) (by decide),
        findAtBraceDepthZeroNat_append_skip bodyClean [119, 111, 114, 107] 0 (c1b.reverse ++ b1a.reverse) c2a _ 0 59
          (by decide) (by decide) (by decide) (by decide) (by decide)]
    have hEqB : c2b = bodyClean := by decide
    rw [hEqB]
    have hHead : (c2a.reverse ++ (c1b.reverse ++ b1a.reverse)).head? = some 59 := by
      have h0 : c2a.reverse.head? = some 59 := by decide
      cases hR : c2a.reverse with
      | nil => rw [hR] at h0; cases h0
      | cons p ps => rw [hR] at h0; injection h0 with hp; subst hp; rfl
    rw [findAtBraceDepthZeroNat_at_start bodyClean (c2c1 ++ b2c2) (c2a.reverse ++ (c1b.reverse ++ b1a.reverse))
          (by decide) (Or.inr (Or.inl hHead))]
    simp only [bb, List.reverse_append, List.reverse_reverse, List.append_assoc]
  have hNoR : hasWordReturnNat false bb = false := by
    dsimp only [bb]
    rw [hasWordReturnNat_append_term b1a _ 125 (by decide) rfl (by decide) false,
        hasWordReturnNat_append_term c1b c2a 59 (by decide) rfl (by decide) false,
        show hasWordReturnNat false b1a = false by decide,
        show hasWordReturnNat false c1b = false by decide,
        show hasWordReturnNat false c2a = false by decide]; rfl
  have hMain := tile_or_wide_main_ok c1a c1b c2a c2b c2c1 c2c2 5124
    (mainChunkOk_of_dec (by decide)) (mainChunkOk_of_dec (by decide))
    (mainChunkOk_of_dec (by decide)) (mainChunkOk_of_dec (by decide))
    (mainChunkOk_of_dec (by decide)) (mainChunkOk_of_dec (by decide))
    ⟨by decide, by decide, by decide, by decide, by decide⟩
    ⟨by decide, by decide, by decide, by decide, by decide⟩
    ⟨by decide, by decide, by decide, by decide⟩
    ⟨by decide, by decide, by decide, by decide⟩
    hNoSh2b
    ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩
    ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩
    (by
      have hF1 : countSubNatAux (strToNats "fn flux_safe_f32(") 0 c1a = 0 ∧
          countSubNatAux (strToNats "fn flux_safe_f32(") 0 c1b = 0 ∧
          countSubNatAux (strToNats "fn flux_safe_f32(") 0 c2a = 0 ∧
          countSubNatAux (strToNats "fn flux_safe_f32(") 0 c2b = 0 ∧
          countSubNatAux (strToNats "fn flux_safe_f32(") 0 c2c1 = 0 ∧
          countSubNatAux (strToNats "fn flux_safe_f32(") 0 c2c2 = 0 := by
        rw [strToNats_eq_fastNats "fn flux_safe_f32(" (by decide)]
        exact ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩
      have hF2 : countSubNatAux (strToNats "fn flux_wrap_pi(") 0 c1a = 0 ∧
          countSubNatAux (strToNats "fn flux_wrap_pi(") 0 c1b = 0 ∧
          countSubNatAux (strToNats "fn flux_wrap_pi(") 0 c2a = 0 ∧
          countSubNatAux (strToNats "fn flux_wrap_pi(") 0 c2b = 0 ∧
          countSubNatAux (strToNats "fn flux_wrap_pi(") 0 c2c1 = 0 ∧
          countSubNatAux (strToNats "fn flux_wrap_pi(") 0 c2c2 = 0 := by
        rw [strToNats_eq_fastNats "fn flux_wrap_pi(" (by decide)]
        exact ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩
      have hF3 : countSubNatAux (strToNats "fn flux_step_alu(") 0 c1a = 0 ∧
          countSubNatAux (strToNats "fn flux_step_alu(") 0 c1b = 0 ∧
          countSubNatAux (strToNats "fn flux_step_alu(") 0 c2a = 0 ∧
          countSubNatAux (strToNats "fn flux_step_alu(") 0 c2b = 0 ∧
          countSubNatAux (strToNats "fn flux_step_alu(") 0 c2c1 = 0 ∧
          countSubNatAux (strToNats "fn flux_step_alu(") 0 c2c2 = 0 := by
        rw [strToNats_eq_fastNats "fn flux_step_alu(" (by decide)]
        exact ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩
      have hF4 : countSubNatAux (strToNats "fn flux_exec_prog(") 0 c1a = 0 ∧
          countSubNatAux (strToNats "fn flux_exec_prog(") 0 c1b = 0 ∧
          countSubNatAux (strToNats "fn flux_exec_prog(") 0 c2a = 0 ∧
          countSubNatAux (strToNats "fn flux_exec_prog(") 0 c2b = 0 ∧
          countSubNatAux (strToNats "fn flux_exec_prog(") 0 c2c1 = 0 ∧
          countSubNatAux (strToNats "fn flux_exec_prog(") 0 c2c2 = 0 := by
        rw [strToNats_eq_fastNats "fn flux_exec_prog(" (by decide)]
        exact ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩
      intro s hs; simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl | rfl | rfl | rfl
      · exact hF1
      · exact hF2
      · exact hF3
      · exact hF4)
    (by rw [strToNats_eq_fastNats "workgroupUniformLoad(&sh_prog_len)" (by decide)]; decide)
  have hWgEq : normalizeWgslWsNat false false [] (strToNats wgStrip) =
      strToNats "var<workgroup>sh_prog:array<u32,256>;var<workgroup>sh_prog_len:u32;var<workgroup>sh_wide:array<vec4<f32>,256>;" := by
    rw [hWgStripF, strToNats_eq_fastNats "var<workgroup>sh_prog:array<u32,256>;var<workgroup>sh_prog_len:u32;var<workgroup>sh_wide:array<vec4<f32>,256>;" (by decide)]; decide
  rcases hMain with ⟨m1, m2, m3, m4, m5, m6, m7, m8, m9, m10, m11, m12, m13, m14, m15, m16,
    m17, m18, m19, m20, m21, m22, m23, m24, m25, m26, m27, m28, m29, m30, m31, m32⟩
  refine ⟨by rw [hWgStripF]; decide, by rw [hWgStripF]; decide, by rw [hWgStripF]; decide, by rw [hWgStripF]; decide,
    by rw [hWgStripF]; decide, by rw [hWgStripF]; decide, by rw [hWgStripF]; decide, by rw [hWgStripF]; decide,
    by rw [hWgStripF]; decide, by rw [hWgStripF]; decide, by rw [hWgStripF]; decide, by rw [hWgStripF]; decide,
    by rw [hWgStripF]; decide, by rw [hWgStripF]; decide, by rw [hWgStripF]; decide, by rw [hWgStripF]; decide,
    by rw [hWgStripF]; decide, by rw [hWgStripF]; decide, by rw [hWgStripF]; decide, by rw [hWgStripF]; decide,
    by rw [hWgStripF]; decide, by rw [hWgStripF]; decide, by rw [hWgStripF]; decide, by rw [hWgStripF]; decide,
    by rw [hWgStripF]; decide, by rw [hWgStripF]; decide, by rw [hWgStripF]; decide, by rw [hWgStripF]; decide,
    by rw [hWgStripF]; decide, by rw [hWgStripF]; decide, by rw [hWgStripF]; decide, by rw [hWgStripF]; decide,
    by rw [hWgStripF]; decide, by rw [hWgStripF]; decide, by rw [hWgStripF]; decide,
    ?_, by rw [hMNorm]; exact m1, by rw [hMNorm]; exact m2, by rw [hMNorm]; exact m3,
    by rw [hMNorm]; exact m4, by rw [hMNorm]; exact m5, by rw [hMNorm]; exact m6,
    by rw [hMNorm]; exact m7, by rw [hMNorm]; exact m8, by rw [hMNorm]; exact m9,
    by rw [hMNorm]; exact m10, by rw [hMNorm]; exact m11, by rw [hMNorm]; exact m12,
    by rw [hMNorm]; exact m13, by rw [hMNorm]; exact m14, by rw [hMNorm]; exact m15,
    by rw [hMNorm]; exact m16, by rw [hMNorm]; exact m17, by rw [hMNorm]; exact m18,
    by rw [hMNorm]; exact m19, by rw [hMNorm]; exact m20, by rw [hMNorm]; exact m21,
    by rw [hMNorm]; exact m22, by rw [hMNorm]; exact m23, by rw [hMNorm]; exact m24,
    by rw [hMNorm]; exact m25, by rw [hMNorm]; exact m26, by rw [hMNorm]; exact m27,
    by rw [hMNorm]; exact m28, by rw [hMNorm]; exact m29, by rw [hMNorm]; exact m30,
    by rw [hMNorm]; exact m31, by rw [hMNorm]; exact m32, by decide,
    by rw [hMNorm, hEx]; dsimp only; rw [hFd]; dsimp only; rw [hNoR]; rfl⟩
  intro tail
  rw [hWgEq]
  exact sram_step_three_wg "sh_wide" "256" 256 (by rw [strToNats_eq_fastNats _ (by decide)]; decide)
    (fun t => by rw [show strToNats ("256" ++ ">;") = [50, 53, 54, 62, 59] by decide]; rfl)
    (fun t => by
      rw [strToNats_eq_fastNats ("sh_wide" ++ ":array<vec4<f32>," ++ "256" ++ ">;") (by decide),
          strToNats_eq_fastNats ("array<vec4<f32>," ++ "256" ++ ">;") (by decide)]
      exact skipIdentColonNat_append _ _ t false (by decide)) tail

-- ============================================================================
-- Section 3: Main Stage D WGSL VM-Emitter Refinement Witness
-- ============================================================================

theorem verifiedWgslSemanticsWitness : VerifiedWgslSemantics runtimeWgslEmitterImpl := {
  exactEightModules := rfl
  allModulesValid := by
    intro m hm
    simp only [runtimeWgslEmitterImpl, allDeckModuleSpecs, allWgslModules, List.map_cons,
      List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  allEmittedSourcesValid := by
    intro m hm
    simp only [runtimeWgslEmitterImpl, allDeckModuleSpecs, allWgslModules, List.map_cons,
      List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact check_deckMicro12
    · exact check_deckFast32
    · exact check_deckTile
    · exact check_deckWide
    · exact check_deckAdmin
    · exact check_deckTrace
    · exact check_deckVisbuf
    · exact check_deckPresent
  workgroupExecSafe := workgroupExecSafe_all
}

end Wrela.Proof.WgslSemantics
