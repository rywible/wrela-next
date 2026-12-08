/-
Epoch 2 Pure Algebraic `field fn` → `FluxV2` Top-Level Compiler Soundness & Validity Proofs
(`Wrela.Proof.Epoch2.LowerGpuFieldTop`).

Proves (with zero `sorry` and zero custom axioms) full operational soundness and word-validity of:
- `subtreesFor`, `tryPreContract`, `compileIn8`, `compileIn7`, `tryTwoSplit`,
- `compileNormalizedFieldRaw`, `compileNormalizedField`,
- `lowerFieldExpr`, `lowerFieldStmtsAux`, and `tryCompilePureFieldFn`.
-/

import Wrela.Impl.Frontend.LowerV2
import Wrela.Proof.Epoch2.LowerGpuField

namespace Wrela.Proof.Epoch2.LowerGpuFieldTop

open Wrela.Spec.Epoch2.ApproxConst
open Wrela.Spec.Epoch2.FluxV2Isa
open Wrela.Spec.Epoch2.CryptoWreel
open Wrela.Spec.Epoch2.WgslVm
open Wrela.Spec.Epoch2.WgslSemantics
open Wrela.Spec.Epoch2.Certifier
open Wrela.Spec.Epoch2.FrontendSema
open Wrela.Spec.Epoch2.LowerRefinement
open Wrela.Impl.Frontend.LowerV2
open Wrela.Proof.Epoch2.LowerGpuWords
open Wrela.Proof.Epoch2.LowerGpuField

-- ============================================================================
-- Section 1: `subtreesFor`, `tryPreContract`, `compileIn8`, `compileIn7`, `tryTwoSplit`
-- ============================================================================

theorem subtreesFor_spec (envBase : BitVec 32) (valEnv : Nat → BitVec 32) (id6 : Nat) :
    ∀ (e : FExpr), e.wf → (∀ id, e.usesVar id = true → id < 8888) →
      ∀ sub ret', (sub, ret') ∈ subtreesFor id6 e →
        sub.wf ∧ ret'.wf ∧ sub.usesVar id6 = false ∧
        sub.size ≤ e.size ∧ ret'.size ≤ e.size ∧
        (∀ id, sub.usesVar id = true → id < 8888) ∧
        (∀ id, ret'.usesVar id = true → id < 8888 ∨ id = 8888) ∧
        ret'.eval envBase (fun k => if k == 8888 then sub.eval envBase valEnv else valEnv k) =
          e.eval envBase valEnv
  | .lit _, _, _, _, _, hMem => by simp [subtreesFor] at hMem
  | .param _, _, _, _, _, hMem => by simp [subtreesFor] at hMem
  | .lvar _, _, _, _, _, hMem => by simp [subtreesFor] at hMem
  | .bin op a b, hWf, hIds, sub, ret', hMem => by
    simp only [subtreesFor, List.mem_append, List.mem_map] at hMem
    have hWa : a.wf := hWf.1
    have hWb : b.wf := hWf.2
    have hIdsA : ∀ id, a.usesVar id = true → id < 8888 := fun id hid =>
      hIds id (by simp [FExpr.usesVar, hid])
    have hIdsB : ∀ id, b.usesVar id = true → id < 8888 := fun id hid =>
      hIds id (by simp [FExpr.usesVar, hid])
    rcases hMem with (hSelf | ⟨⟨s, a'⟩, hA, hEq⟩) | ⟨⟨s, b'⟩, hB, hEq⟩
    · split at hSelf
      · rename_i hNo6
        simp only [List.mem_singleton, Prod.mk.injEq] at hSelf
        rcases hSelf with ⟨rfl, rfl⟩
        have hNo6' : (FExpr.bin op a b).usesVar id6 = false := by
          simpa [Bool.not_eq_true'] using hNo6
        refine ⟨hWf, by simp [FExpr.wf], hNo6', Nat.le_refl _, by simp [FExpr.size]; omega,
          hIds, fun id hid => Or.inr (by simp only [FExpr.usesVar, beq_iff_eq] at hid; exact hid.symm), ?_⟩
        simp [FExpr.eval]
      · simp at hSelf
    · simp only [Prod.mk.injEq] at hEq
      rcases hEq with ⟨rfl, rfl⟩
      rcases subtreesFor_spec envBase valEnv id6 a hWa hIdsA s a' hA with
        ⟨hWs, hWa', hNo6, hSzS, hSzA', hIdsS, hIdsA', hEvA'⟩
      have hEvB : b.eval envBase (fun k => if k == 8888 then s.eval envBase valEnv else valEnv k) =
          b.eval envBase valEnv := by
        apply FExpr.eval_congr; intro id hid
        have hLt := hIdsB id hid
        have hNe : id ≠ 8888 := by omega
        simp only [beq_false_of_ne hNe, Bool.false_eq_true, ↓reduceIte]
      refine ⟨hWs, ⟨hWa', hWb⟩, hNo6, by simp [FExpr.size]; omega, by simp [FExpr.size]; omega,
        hIdsS, fun id hid => ?_, by rw [FExpr.eval, FExpr.eval, hEvA', hEvB]⟩
      simp only [FExpr.usesVar, Bool.or_eq_true] at hid
      rcases hid with h | h
      · exact hIdsA' id h
      · exact Or.inl (hIdsB id h)
    · simp only [Prod.mk.injEq] at hEq
      rcases hEq with ⟨rfl, rfl⟩
      rcases subtreesFor_spec envBase valEnv id6 b hWb hIdsB s b' hB with
        ⟨hWs, hWb', hNo6, hSzS, hSzB', hIdsS, hIdsB', hEvB'⟩
      have hEvA : a.eval envBase (fun k => if k == 8888 then s.eval envBase valEnv else valEnv k) =
          a.eval envBase valEnv := by
        apply FExpr.eval_congr; intro id hid
        have hLt := hIdsA id hid
        have hNe : id ≠ 8888 := by omega
        simp only [beq_false_of_ne hNe, Bool.false_eq_true, ↓reduceIte]
      refine ⟨hWs, ⟨hWa, hWb'⟩, hNo6, by simp [FExpr.size]; omega, by simp [FExpr.size]; omega,
        hIdsS, fun id hid => ?_, by rw [FExpr.eval, FExpr.eval, hEvA, hEvB']⟩
      simp only [FExpr.usesVar, Bool.or_eq_true] at hid
      rcases hid with h | h
      · exact Or.inl (hIdsA id h)
      · exact hIdsB' id h

theorem tryPreContract_sound
    (envBase : BitVec 32) (valEnv : Nat → BitVec 32)
    (id6 : Nat) (rhs6 : FExpr) (live6 : List (Nat × Nat)) (free6 : List Nat) (ret : FExpr)
    (rRet : Nat) (wTail : List (BitVec 32))
    (hId6Lt : id6 < 8888)
    (hRhs6Wf : rhs6.wf) (hRhs6Ids : ∀ id, rhs6.usesVar id = true → id < 8888)
    (hRhs6Val : valEnv id6 = rhs6.eval envBase valEnv)
    (hRetWf : ret.wf) (hRetIds : ∀ id, ret.usesVar id = true → id < 8888)
    (hL6Ids : ∀ p ∈ live6, p.1 < 8888)
    (hL6Lt : ∀ p ∈ live6, p.2 < 8)
    (hL6Nodup : (live6.map Prod.snd).Nodup)
    (hF6Lt : ∀ f ∈ free6, f < 8)
    (hF6Nodup : free6.Nodup)
    (hDisj6 : ∀ p ∈ live6, p.2 ∉ free6)
    (hComp : tryPreContract id6 rhs6 live6 free6 ret = some (rRet, wTail)) :
    rRet < 8 ∧ (∀ w ∈ wTail, SafeFieldWord w) ∧
    (∀ st : FluxGeomEvalState, RegsMatch valEnv live6 st.regs →
      (wTail.foldl (stepFluxGeomWord envBase) st).regs rRet = ret.eval envBase valEnv) := by
  unfold tryPreContract at hComp
  rcases List.findSome?_eq_some_iff.mp hComp with ⟨l1, ⟨sub, ret'⟩, l2, hSplit, hBody, _⟩
  have hSubMem : (sub, ret') ∈ subtreesFor id6 ret := by rw [hSplit]; simp
  rcases subtreesFor_spec envBase valEnv id6 ret hRetWf hRetIds sub ret' hSubMem with
    ⟨hSubWf, hRet'Wf, _, _, _, _, _, hRet'Ev⟩
  dsimp only at hBody
  let allRegs : List Nat := [0, 1, 2, 3, 4, 5, 6, 7]
  let keepSub := live6.filter (fun p => rhs6.usesVar p.1 || ret'.usesVar p.1)
  let deadSub := live6.filter (fun p => !rhs6.usesVar p.1 && !ret'.usesVar p.1)
  cases hCS : compileDestructive keepSub deadSub free6 sub with
  | none => rw [hCS] at hBody; cases hBody
  | some pS =>
    rcases pS with ⟨rSubRaw, wSubRaw⟩; rw [hCS] at hBody; dsimp only at hBody
    cases hMatS : materializeOutside keepSub rSubRaw wSubRaw with
    | none => rw [hMatS] at hBody; cases hBody
    | some pS2 =>
      rcases pS2 with ⟨rSub, wSub⟩; rw [hMatS] at hBody; dsimp only at hBody
      let freeAfterS := allRegs.filter (fun r => r != rSub && !keepSub.any (fun p => p.2 == r))
      let keepFor6 := (8888, rSub) :: keepSub.filter (fun p => ret'.usesVar p.1)
      let deadFor6 := keepSub.filter (fun p => !ret'.usesVar p.1)
      cases hC6 : compileDestructive keepFor6 deadFor6 freeAfterS rhs6 with
      | none => rw [hC6] at hBody; cases hBody
      | some p6 =>
        rcases p6 with ⟨r6raw, w6raw⟩; rw [hC6] at hBody; dsimp only at hBody
        cases hMat6 : materializeOutside keepFor6 r6raw w6raw with
        | none => rw [hMat6] at hBody; cases hBody
        | some p62 =>
          rcases p62 with ⟨r6, w6⟩; rw [hMat6] at hBody; dsimp only at hBody
          let liveAfter6 := (id6, r6) :: keepFor6
          let freeAfter6 := allRegs.filter (fun r => !liveAfter6.any (fun p => p.2 == r))
          cases hCR : compileDestructive [] liveAfter6 freeAfter6 ret' with
          | none => rw [hCR] at hBody; cases hBody
          | some pR =>
            rcases pR with ⟨rR, wR⟩; rw [hCR] at hBody
            simp only [Option.some.injEq, Prod.mk.injEq] at hBody
            rcases hBody with ⟨rfl, rfl⟩
            have hPoolS : PoolsValid keepSub deadSub free6 := by
              refine ⟨(fun p hp => hL6Lt p (List.mem_filter.mp hp).1),
                (fun p hp => hL6Lt p (List.mem_filter.mp hp).1),
                hF6Lt, hF6Nodup, nodup_map_filter_snd _ _ hL6Nodup, ?_,
                (fun p hp => hDisj6 p (List.mem_filter.mp hp).1),
                (fun p hp => hDisj6 p (List.mem_filter.mp hp).1)⟩
              intro p hp hm
              rcases List.mem_map.mp hm with ⟨q, hq, hEqQ⟩
              rcases List.mem_filter.mp hp with ⟨hp6, hpK⟩
              rcases List.mem_filter.mp hq with ⟨hq6, hqD⟩
              have := dead_snd_inj hL6Nodup hp6 hq6 hEqQ; subst this
              simp only [Bool.or_eq_true] at hpK
              simp only [Bool.and_eq_true, Bool.not_eq_true'] at hqD
              rcases hpK with h | h
              · simp [h] at hqD
              · simp [h] at hqD
            rcases compileDestructive_sound envBase valEnv sub keepSub deadSub free6 rSubRaw wSubRaw
              hPoolS hSubWf hCS with ⟨hrSubRawLt, hSafeSRaw, hEvSRaw⟩
            rcases materializeOutside_sound envBase keepSub rSubRaw rSub wSubRaw wSub hrSubRawLt hSafeSRaw hMatS with
              ⟨hrSubLt, hrSubNotKS, hSafeS, hEvMatS⟩
            let valEnv' : Nat → BitVec 32 := fun k => if k == 8888 then sub.eval envBase valEnv else valEnv k
            have hKeepSubNodup : (keepSub.map Prod.snd).Nodup := nodup_map_filter_snd _ _ hL6Nodup
            have hPool6 : PoolsValid keepFor6 deadFor6 freeAfterS := by
              refine ⟨?_, (fun p hp => hL6Lt p (List.mem_filter.mp (List.mem_filter.mp hp).1).1),
                (fun f hf => allRegs_lt8 f (List.mem_filter.mp hf).1),
                nodup_filter _ allRegs_nodup, nodup_map_filter_snd _ _ hKeepSubNodup, ?_, ?_, ?_⟩
              · intro p hp; rcases List.mem_cons.mp hp with rfl | hp'
                · exact hrSubLt
                · exact hL6Lt p (List.mem_filter.mp (List.mem_filter.mp hp').1).1
              · intro p hp hm
                rcases List.mem_map.mp hm with ⟨q, hq, hEqQ⟩
                rcases List.mem_filter.mp hq with ⟨hqKS, hqNR⟩
                rcases List.mem_cons.mp hp with rfl | hp'
                · exact hrSubNotKS (List.mem_map.mpr ⟨q, hqKS, hEqQ⟩)
                · rcases List.mem_filter.mp hp' with ⟨hpKS, hpR⟩
                  have := dead_snd_inj hKeepSubNodup hpKS hqKS hEqQ; subst this
                  simp [hpR] at hqNR
              · intro p hp hm
                rcases List.mem_filter.mp hm with ⟨_, hCond⟩
                simp only [Bool.and_eq_true, bne_iff_ne, Bool.not_eq_true'] at hCond
                rcases List.mem_cons.mp hp with rfl | hp'
                · exact hCond.1 rfl
                · have hKS : p ∈ keepSub := (List.mem_filter.mp hp').1
                  have : keepSub.any (fun q => q.2 == p.2) = true := List.any_eq_true.mpr ⟨p, hKS, by simp⟩
                  simp [this] at hCond
              · intro p hp hm
                rcases List.mem_filter.mp hm with ⟨_, hCond⟩
                simp only [Bool.and_eq_true, bne_iff_ne, Bool.not_eq_true'] at hCond
                have hKS : p ∈ keepSub := (List.mem_filter.mp hp).1
                have : keepSub.any (fun q => q.2 == p.2) = true := List.any_eq_true.mpr ⟨p, hKS, by simp⟩
                simp [this] at hCond
            rcases compileDestructive_sound envBase valEnv' rhs6 keepFor6 deadFor6 freeAfterS r6raw w6raw
              hPool6 hRhs6Wf hC6 with ⟨hr6RawLt, hSafe6Raw, hEv6Raw⟩
            rcases materializeOutside_sound envBase keepFor6 r6raw r6 w6raw w6 hr6RawLt hSafe6Raw hMat6 with
              ⟨hr6Lt, hr6NotK6, hSafe6, hEvMat6⟩
            have hKeepFor6Nodup : (keepFor6.map Prod.snd).Nodup := by
              simp only [keepFor6, List.map_cons]
              refine List.nodup_cons.mpr ⟨?_, nodup_map_filter_snd _ _ hKeepSubNodup⟩
              intro hm; rcases List.mem_map.mp hm with ⟨q, hq, hEqQ⟩
              exact hrSubNotKS (List.mem_map.mpr ⟨q, (List.mem_filter.mp hq).1, hEqQ⟩)
            have hPoolR : PoolsValid [] liveAfter6 freeAfter6 := by
              refine ⟨(fun _ h => by cases h), ?_, (fun f hf => allRegs_lt8 f (List.mem_filter.mp hf).1),
                nodup_filter _ allRegs_nodup, ?_, (fun _ h => by cases h), (fun _ h => by cases h), ?_⟩
              · intro p hp; rcases List.mem_cons.mp hp with rfl | hp'
                · exact hr6Lt
                · exact hPool6.1 p hp'
              · simp only [liveAfter6, List.map_cons]
                exact List.nodup_cons.mpr ⟨hr6NotK6, hKeepFor6Nodup⟩
              · intro p hp hm
                rcases List.mem_filter.mp hm with ⟨_, hCond⟩
                have : liveAfter6.any (fun q => q.2 == p.2) = true := List.any_eq_true.mpr ⟨p, hp, by simp⟩
                simp [this] at hCond
            rcases compileDestructive_sound envBase valEnv' ret' [] liveAfter6 freeAfter6 rR wR
              hPoolR hRet'Wf hCR with ⟨hrRLt, hSafeR, hEvR⟩
            refine ⟨hrRLt, fun w hw => ?_, fun st hM6 => ?_⟩
            · simp only [List.mem_append] at hw
              rcases hw with (hw | hw) | hw
              · exact hSafeS w hw
              · exact hSafe6 w hw
              · exact hSafeR w hw
            · simp only [List.foldl_append]
              have hKSM : RegsMatch valEnv keepSub st.regs := fun p hp => hM6 p (List.mem_filter.mp hp).1
              have hDSM : RegsMatch valEnv deadSub st.regs := fun p hp => hM6 p (List.mem_filter.mp hp).1
              rcases hEvSRaw st hKSM hDSM with ⟨_, hValSRaw, hPresSRaw⟩
              rcases hEvMatS st with ⟨_, hValMatS, hPresMatS⟩
              let st1 := wSub.foldl (stepFluxGeomWord envBase) st
              have hK6M : RegsMatch valEnv' keepFor6 st1.regs := by
                intro p hp; rcases List.mem_cons.mp hp with rfl | hp'
                · exact ⟨hrSubLt, fun _ => by simp only [st1, hValMatS, hValSRaw, valEnv', beq_self_eq_true, ↓reduceIte]⟩
                · have hKS : p ∈ keepSub := (List.mem_filter.mp hp').1
                  have hNe8888 : p.1 ≠ 8888 := by have := hL6Ids p (List.mem_filter.mp hKS).1; omega
                  refine ⟨(hKSM p hKS).1, fun hlt => ?_⟩
                  simp only [st1, hPresMatS p hKS, hPresSRaw p hKS, valEnv', beq_false_of_ne hNe8888, Bool.false_eq_true, ↓reduceIte]
                  exact (hKSM p hKS).2 hlt
              have hD6M : RegsMatch valEnv' deadFor6 st1.regs := by
                intro p hp
                have hKS : p ∈ keepSub := (List.mem_filter.mp hp).1
                have hNe8888 : p.1 ≠ 8888 := by have := hL6Ids p (List.mem_filter.mp hKS).1; omega
                refine ⟨(hKSM p hKS).1, fun hlt => ?_⟩
                simp only [st1, hPresMatS p hKS, hPresSRaw p hKS, valEnv', beq_false_of_ne hNe8888, Bool.false_eq_true, ↓reduceIte]
                exact (hKSM p hKS).2 hlt
              rcases hEv6Raw st1 hK6M hD6M with ⟨_, hVal6Raw, hPres6Raw⟩
              rcases hEvMat6 st1 with ⟨_, hValMat6, hPresMat6⟩
              have hRhs6EvEq : rhs6.eval envBase valEnv' = rhs6.eval envBase valEnv := by
                apply FExpr.eval_congr; intro id hid
                have hNe : id ≠ 8888 := by have := hRhs6Ids id hid; omega
                simp only [valEnv', beq_false_of_ne hNe, Bool.false_eq_true, ↓reduceIte]
              have hId6Ne : id6 ≠ 8888 := by omega
              have hLiveAfter6M : RegsMatch valEnv' liveAfter6 (w6.foldl (stepFluxGeomWord envBase) st1).regs := by
                intro p hp; rcases List.mem_cons.mp hp with rfl | hp'
                · refine ⟨hr6Lt, fun _ => ?_⟩
                  rw [hValMat6, hVal6Raw, hRhs6EvEq]
                  simp only [valEnv', beq_false_of_ne hId6Ne, Bool.false_eq_true, ↓reduceIte, hRhs6Val]
                · exact ⟨(hK6M p hp').1, fun hlt => by rw [hPresMat6 p hp', hPres6Raw p hp', (hK6M p hp').2 hlt]⟩
              rw [(hEvR _ (fun _ h => by cases h) hLiveAfter6M).2.1, hRet'Ev]

theorem compileIn8_sound
    (envBase : BitVec 32) (valEnv : Nat → BitVec 32)
    (pref6 : List (Nat × FExpr)) (id6 : Nat) (rhs6 : FExpr) (e : FExpr)
    (r : Nat) (ws : List (BitVec 32))
    (hPrefGood : DefsGood envBase valEnv pref6)
    (hPrefNonempty : 1 ≤ pref6.length)
    (hRhs6Wf : rhs6.wf) (hRhs6Val : valEnv id6 = rhs6.eval envBase valEnv)
    (hEWf : e.wf)
    (hComp : compileIn8 pref6 id6 rhs6 e = some (r, ws)) :
    r < 8 ∧ 1 ≤ ws.length ∧ (∀ w ∈ ws, SafeFieldWord w) ∧
    (ws.foldl (stepFluxGeomWord envBase) { regs := fun _ => 0#32, outVal := none }).regs r =
      e.eval envBase valEnv := by
  unfold compileIn8 at hComp
  dsimp only at hComp
  let allRegs : List Nat := [0, 1, 2, 3, 4, 5, 6, 7]
  let st0 : FluxGeomEvalState := { regs := fun _ => 0#32, outVal := none }
  cases hCP : compileDefsPrefix [] allRegs pref6 with
  | none => rw [hCP] at hComp; cases hComp
  | some pP =>
    rcases pP with ⟨live6, free6, wPref6⟩
    rw [hCP] at hComp; dsimp only at hComp
    have hPosP6 : 1 ≤ wPref6.length := by
      have := compileDefsPrefix_length_ge pref6 [] live6 allRegs free6 wPref6 hCP; omega
    rcases compileDefsPrefix_sound envBase valEnv pref6 [] live6 allRegs free6 wPref6
      (fun _ h => by cases h) List.nodup_nil allRegs_lt8 allRegs_nodup (fun _ h => by cases h)
      (fun d hd => (hPrefGood d hd).2.1) (fun d hd => (hPrefGood d hd).2.2.2) hCP with
      ⟨hL6Lt, hL6Nodup, hF6Lt, hF6Nodup, hDisj6, _, hSafeP6, hEvP6⟩
    split at hComp
    · cases hCE : compileDestructive [] live6 free6 e with
      | none => rw [hCE] at hComp; cases hComp
      | some pE =>
        rcases pE with ⟨rE, wE⟩; rw [hCE] at hComp
        simp only [Option.some.injEq, Prod.mk.injEq] at hComp; rcases hComp with ⟨rfl, rfl⟩
        have hPool : PoolsValid [] live6 free6 :=
          ⟨(fun _ h => by cases h), hL6Lt, hF6Lt, hF6Nodup, hL6Nodup,
           (fun _ h => by cases h), (fun _ h => by cases h), hDisj6⟩
        rcases compileDestructive_sound envBase valEnv e [] live6 free6 rE wE hPool hEWf hCE with
          ⟨hrELt, hSafeE, hEvE⟩
        refine ⟨hrELt, by simp; omega, fun w hw => (List.mem_append.mp hw).elim (hSafeP6 w) (hSafeE w), ?_⟩
        rw [List.foldl_append]
        exact (hEvE _ (fun _ h => by cases h) (hEvP6 st0 (fun _ h => by cases h)).2.1).2.1
    · let live6ForE := live6.filter (fun p => e.usesVar p.1)
      let dead6 := live6.filter (fun p => !e.usesVar p.1)
      cases hC6 : compileDestructive live6ForE dead6 free6 rhs6 with
      | none => rw [hC6] at hComp; cases hComp
      | some p6raw =>
        rcases p6raw with ⟨r6raw, w6raw⟩; rw [hC6] at hComp; dsimp only at hComp
        cases hMat : materializeOutside live6ForE r6raw w6raw with
        | none => rw [hMat] at hComp; cases hComp
        | some p6 =>
          rcases p6 with ⟨r6, w6⟩; rw [hMat] at hComp; dsimp only at hComp
          let freeAfter6 := allRegs.filter (fun r => r != r6 && !live6ForE.any (fun p => p.2 == r))
          cases hCE : compileDestructive [] ((id6, r6) :: live6ForE) freeAfter6 e with
          | none => rw [hCE] at hComp; cases hComp
          | some pE =>
            rcases pE with ⟨rE, wE⟩; rw [hCE] at hComp
            simp only [Option.some.injEq, Prod.mk.injEq] at hComp; rcases hComp with ⟨rfl, rfl⟩
            have hPool6 : PoolsValid live6ForE dead6 free6 := by
              refine ⟨(fun p hp => hL6Lt p (List.mem_filter.mp hp).1),
                (fun p hp => hL6Lt p (List.mem_filter.mp hp).1),
                hF6Lt, hF6Nodup, nodup_map_filter_snd _ _ hL6Nodup, ?_,
                (fun p hp => hDisj6 p (List.mem_filter.mp hp).1),
                (fun p hp => hDisj6 p (List.mem_filter.mp hp).1)⟩
              intro p hp hm; rcases List.mem_map.mp hm with ⟨q, hq, hEqQ⟩
              rcases List.mem_filter.mp hp with ⟨hp6, hpU⟩
              rcases List.mem_filter.mp hq with ⟨hq6, hqNU⟩
              have := dead_snd_inj hL6Nodup hp6 hq6 hEqQ; subst this; simp [hpU] at hqNU
            rcases compileDestructive_sound envBase valEnv rhs6 live6ForE dead6 free6 r6raw w6raw
              hPool6 hRhs6Wf hC6 with ⟨hr6RawLt, hSafe6Raw, hEv6Raw⟩
            rcases materializeOutside_sound envBase live6ForE r6raw r6 w6raw w6 hr6RawLt hSafe6Raw hMat with
              ⟨hr6Lt, hr6NotK, hSafe6, hEvMat⟩
            have hPoolE : PoolsValid [] ((id6, r6) :: live6ForE) freeAfter6 := by
              refine ⟨(fun _ h => by cases h), ?_, (fun f hf => allRegs_lt8 f (List.mem_filter.mp hf).1),
                nodup_filter _ allRegs_nodup, ?_, (fun _ h => by cases h), (fun _ h => by cases h), ?_⟩
              · intro p hp; rcases List.mem_cons.mp hp with rfl | hp'
                · exact hr6Lt
                · exact hL6Lt p (List.mem_filter.mp hp').1
              · simp only [List.map_cons]
                exact List.nodup_cons.mpr ⟨hr6NotK, nodup_map_filter_snd _ _ hL6Nodup⟩
              · intro p hp hm
                rcases List.mem_filter.mp hm with ⟨_, hCond⟩
                simp only [Bool.and_eq_true, bne_iff_ne, Bool.not_eq_true'] at hCond
                rcases List.mem_cons.mp hp with rfl | hp'
                · exact hCond.1 rfl
                · have : live6ForE.any (fun q => q.2 == p.2) = true := List.any_eq_true.mpr ⟨p, hp', by simp⟩
                  simp [this] at hCond
            rcases compileDestructive_sound envBase valEnv e [] ((id6, r6) :: live6ForE) freeAfter6 rE wE
              hPoolE hEWf hCE with ⟨hrELt, hSafeE, hEvE⟩
            refine ⟨hrELt, by simp; omega, fun w hw => ?_, ?_⟩
            · simp only [List.mem_append] at hw
              rcases hw with (hw | hw) | hw
              · exact hSafeP6 w hw
              · exact hSafe6 w hw
              · exact hSafeE w hw
            · simp only [List.foldl_append]
              let st1 := wPref6.foldl (stepFluxGeomWord envBase) st0
              have hM6 : RegsMatch valEnv live6 st1.regs := (hEvP6 st0 (fun _ h => by cases h)).2.1
              have hK6M : RegsMatch valEnv live6ForE st1.regs := fun p hp => hM6 p (List.mem_filter.mp hp).1
              have hD6M : RegsMatch valEnv dead6 st1.regs := fun p hp => hM6 p (List.mem_filter.mp hp).1
              rcases hEv6Raw st1 hK6M hD6M with ⟨_, hVal6Raw, hPres6Raw⟩
              rcases hEvMat st1 with ⟨_, hValMat, hPresMat⟩
              have hDeadEM : RegsMatch valEnv ((id6, r6) :: live6ForE) (w6.foldl (stepFluxGeomWord envBase) st1).regs := by
                intro p hp; rcases List.mem_cons.mp hp with rfl | hp'
                · exact ⟨hr6Lt, fun _ => by rw [hValMat, hVal6Raw, hRhs6Val]⟩
                · exact ⟨(hK6M p hp').1, fun hlt => by rw [hPresMat p hp', hPres6Raw p hp', (hK6M p hp').2 hlt]⟩
              exact (hEvE _ (fun _ h => by cases h) hDeadEM).2.1

theorem compileIn7_sound
    (envBase : BitVec 32) (valEnv : Nat → BitVec 32)
    (defs5 : List (Nat × FExpr)) (id5 : Nat) (rhs5 : FExpr)
    (keep1 : List (Nat × Nat)) (free7 : List Nat) (e : FExpr)
    (r : Nat) (ws : List (BitVec 32))
    (hDefs5Good : DefsGood envBase valEnv defs5)
    (hRhs5Wf : rhs5.wf) (hRhs5Val : valEnv id5 = rhs5.eval envBase valEnv)
    (hEWf : e.wf)
    (hKeepLt : ∀ p ∈ keep1, p.2 < 8)
    (hKeepNodup : (keep1.map Prod.snd).Nodup)
    (hFree7Lt : ∀ f ∈ free7, f < 8)
    (hFree7Nodup : free7.Nodup)
    (hDisj1 : ∀ p ∈ keep1, p.2 ∉ free7)
    (hComp : compileIn7 defs5 id5 rhs5 keep1 free7 e = some (r, ws)) :
    r < 8 ∧ (∀ w ∈ ws, SafeFieldWord w) ∧
    (∀ st : FluxGeomEvalState, RegsMatch valEnv keep1 st.regs →
      let st' := ws.foldl (stepFluxGeomWord envBase) st
      st'.regs r = e.eval envBase valEnv ∧ ∀ p ∈ keep1, st'.regs p.2 = st.regs p.2) := by
  unfold compileIn7 at hComp
  cases hCP : compileDefsPrefix keep1 free7 defs5 with
  | none => rw [hCP] at hComp; cases hComp
  | some pP =>
    rcases pP with ⟨live5, free5, wPref5⟩
    rw [hCP] at hComp; dsimp only at hComp
    rcases compileDefsPrefix_sound envBase valEnv defs5 keep1 live5 free7 free5 wPref5
      hKeepLt hKeepNodup hFree7Lt hFree7Nodup hDisj1
      (fun d hd => (hDefs5Good d hd).2.1) (fun d hd => (hDefs5Good d hd).2.2.2) hCP with
      ⟨hL5Lt, hL5Nodup, hF5Lt, hF5Nodup, hDisj5, hF5Sub, hSafeP5, hEvP5⟩
    rcases compileDefsPrefix_live_regs_subset envBase valEnv defs5 keep1 live5 free7 free5 wPref5
      hKeepLt hFree7Lt hFree7Nodup hDisj1 (fun d hd => (hDefs5Good d hd).2.1) hCP with ⟨hL5Regs, hKeepInL5⟩
    let temps5 := live5.filter (fun p => !keep1.any (fun k => k.2 == p.2))
    have hTempsNotKeep : ∀ p ∈ temps5, p.2 ∉ keep1.map Prod.snd := by
      intro p hp hm
      rcases List.mem_filter.mp hp with ⟨_, hCond⟩
      rcases List.mem_map.mp hm with ⟨k, hk, hEq⟩
      have : keep1.any (fun k => k.2 == p.2) = true := List.any_eq_true.mpr ⟨k, hk, by simp [hEq]⟩
      simp [this] at hCond
    have hKeepNotTemps : ∀ p ∈ keep1, p.2 ∉ temps5.map Prod.snd := by
      intro p hp hm
      rcases List.mem_map.mp hm with ⟨q, hq, hEq⟩
      exact hTempsNotKeep q hq (List.mem_map.mpr ⟨p, hp, hEq.symm⟩)
    have hTempsNodup : (temps5.map Prod.snd).Nodup := nodup_map_filter_snd _ _ hL5Nodup
    have hTempsInFree7 : ∀ p ∈ temps5, p.2 ∈ free7 := by
      intro p hp
      have hL5 := (List.mem_filter.mp hp).1
      rcases hL5Regs p hL5 with hInK | hInF
      · exact False.elim (hTempsNotKeep p hp (List.mem_map.mpr ⟨p, hInK, rfl⟩))
      · exact hInF
    split at hComp
    · cases hCE : compileDestructive keep1 temps5 free5 e with
      | none => rw [hCE] at hComp; cases hComp
      | some pE =>
        rcases pE with ⟨rE, wE⟩; rw [hCE] at hComp
        simp only [Option.some.injEq, Prod.mk.injEq] at hComp; rcases hComp with ⟨rfl, rfl⟩
        have hPoolE : PoolsValid keep1 temps5 free5 :=
          ⟨hKeepLt, (fun p hp => hL5Lt p (List.mem_filter.mp hp).1),
           hF5Lt, hF5Nodup, hTempsNodup, hKeepNotTemps,
           (fun p hp => hDisj5 p (hKeepInL5 p hp)),
           (fun p hp => hDisj5 p (List.mem_filter.mp hp).1)⟩
        rcases compileDestructive_sound envBase valEnv e keep1 temps5 free5 rE wE hPoolE hEWf hCE with
          ⟨hrELt, hSafeE, hEvE⟩
        refine ⟨hrELt, fun w hw => (List.mem_append.mp hw).elim (hSafeP5 w) (hSafeE w), fun st hKM => ?_⟩
        dsimp only; rw [List.foldl_append]
        rcases hEvP5 st hKM with ⟨_, hL5M, hPresP5⟩
        let st1 := wPref5.foldl (stepFluxGeomWord envBase) st
        have hK1M : RegsMatch valEnv keep1 st1.regs := fun p hp => hL5M p (hKeepInL5 p hp)
        have hT5M : RegsMatch valEnv temps5 st1.regs := fun p hp => hL5M p (List.mem_filter.mp hp).1
        rcases hEvE st1 hK1M hT5M with ⟨_, hValE, hPresE⟩
        exact ⟨hValE, fun p hp => by rw [hPresE p hp, hPresP5 p.2 (hDisj1 p hp)]⟩
    · let keep5ForE := keep1 ++ temps5.filter (fun p => e.usesVar p.1)
      let dead5 := temps5.filter (fun p => !e.usesVar p.1)
      cases hC5 : compileDestructive keep5ForE dead5 free5 rhs5 with
      | none => rw [hC5] at hComp; cases hComp
      | some p5raw =>
        rcases p5raw with ⟨r5raw, w5raw⟩; rw [hC5] at hComp; dsimp only at hComp
        cases hMat : materializeOutside keep5ForE r5raw w5raw with
        | none => rw [hMat] at hComp; cases hComp
        | some p5 =>
          rcases p5 with ⟨r5, w5⟩; rw [hMat] at hComp; dsimp only at hComp
          let liveAfter5 := (id5, r5) :: temps5.filter (fun p => e.usesVar p.1)
          let freeAfter5 := free7.filter (fun r => r != r5 && !temps5.any (fun p => e.usesVar p.1 && p.2 == r))
          cases hCE : compileDestructive keep1 liveAfter5 freeAfter5 e with
          | none => rw [hCE] at hComp; cases hComp
          | some pE =>
            rcases pE with ⟨rE, wE⟩; rw [hCE] at hComp
            simp only [Option.some.injEq, Prod.mk.injEq] at hComp; rcases hComp with ⟨rfl, rfl⟩
            have hPool5 : PoolsValid keep5ForE dead5 free5 := by
              refine ⟨?_, (fun p hp => hL5Lt p (List.mem_filter.mp (List.mem_filter.mp hp).1).1),
                hF5Lt, hF5Nodup, nodup_map_filter_snd _ _ hTempsNodup, ?_, ?_,
                (fun p hp => hDisj5 p (List.mem_filter.mp (List.mem_filter.mp hp).1).1)⟩
              · intro p hp; rcases List.mem_append.mp hp with hp | hp
                · exact hKeepLt p hp
                · exact hL5Lt p (List.mem_filter.mp (List.mem_filter.mp hp).1).1
              · intro p hp hm
                rcases List.mem_map.mp hm with ⟨q, hq, hEqQ⟩
                rcases List.mem_filter.mp hq with ⟨hqT, hqNU⟩
                rcases List.mem_append.mp hp with hpK | hpT
                · exact hKeepNotTemps p hpK (List.mem_map.mpr ⟨q, hqT, hEqQ⟩)
                · rcases List.mem_filter.mp hpT with ⟨hpT5, hpU⟩
                  have := dead_snd_inj hTempsNodup hpT5 hqT hEqQ; subst this; simp [hpU] at hqNU
              · intro p hp; rcases List.mem_append.mp hp with hp | hp
                · exact hDisj5 p (hKeepInL5 p hp)
                · exact hDisj5 p (List.mem_filter.mp (List.mem_filter.mp hp).1).1
            rcases compileDestructive_sound envBase valEnv rhs5 keep5ForE dead5 free5 r5raw w5raw
              hPool5 hRhs5Wf hC5 with ⟨hr5RawLt, hSafe5Raw, hEv5Raw⟩
            rcases materializeOutside_sound envBase keep5ForE r5raw r5 w5raw w5 hr5RawLt hSafe5Raw hMat with
              ⟨hr5Lt, hr5NotK5, hSafe5, hEvMat⟩
            have hr5NotKeep1 : r5 ∉ keep1.map Prod.snd := fun hm => by
              rcases List.mem_map.mp hm with ⟨q, hq, hEq⟩
              exact hr5NotK5 (List.mem_map.mpr ⟨q, List.mem_append_left _ hq, hEq⟩)
            have hr5NotTempsE : r5 ∉ (temps5.filter (fun p => e.usesVar p.1)).map Prod.snd := fun hm => by
              rcases List.mem_map.mp hm with ⟨q, hq, hEq⟩
              exact hr5NotK5 (List.mem_map.mpr ⟨q, List.mem_append_right _ hq, hEq⟩)
            have hPoolE : PoolsValid keep1 liveAfter5 freeAfter5 := by
              refine ⟨hKeepLt, ?_, (fun f hf => hFree7Lt f (List.mem_filter.mp hf).1),
                nodup_filter _ hFree7Nodup, ?_, ?_, ?_, ?_⟩
              · intro p hp; rcases List.mem_cons.mp hp with rfl | hp'
                · exact hr5Lt
                · exact hL5Lt p (List.mem_filter.mp (List.mem_filter.mp hp').1).1
              · simp only [liveAfter5, List.map_cons]
                exact List.nodup_cons.mpr ⟨hr5NotTempsE, nodup_map_filter_snd _ _ hTempsNodup⟩
              · intro p hp hm
                rcases List.mem_map.mp hm with ⟨q, hq, hEqQ⟩
                rcases List.mem_cons.mp hq with rfl | hq'
                · exact hr5NotKeep1 (List.mem_map.mpr ⟨p, hp, hEqQ.symm⟩)
                · exact hKeepNotTemps p hp (List.mem_map.mpr ⟨q, (List.mem_filter.mp hq').1, hEqQ⟩)
              · intro p hp hm
                exact hDisj1 p hp (List.mem_filter.mp hm).1
              · intro p hp hm
                rcases List.mem_filter.mp hm with ⟨_, hCond⟩
                simp only [Bool.and_eq_true, bne_iff_ne, Bool.not_eq_true'] at hCond
                rcases List.mem_cons.mp hp with rfl | hp'
                · exact hCond.1 rfl
                · rcases List.mem_filter.mp hp' with ⟨hpT, hpU⟩
                  have : temps5.any (fun q => e.usesVar q.1 && q.2 == p.2) = true :=
                    List.any_eq_true.mpr ⟨p, hpT, by simp [hpU]⟩
                  simp [this] at hCond
            rcases compileDestructive_sound envBase valEnv e keep1 liveAfter5 freeAfter5 rE wE
              hPoolE hEWf hCE with ⟨hrELt, hSafeE, hEvE⟩
            refine ⟨hrELt, fun w hw => ?_, fun st hKM => ?_⟩
            · simp only [List.mem_append] at hw
              rcases hw with (hw | hw) | hw
              · exact hSafeP5 w hw
              · exact hSafe5 w hw
              · exact hSafeE w hw
            · dsimp only; simp only [List.foldl_append]
              rcases hEvP5 st hKM with ⟨_, hL5M, hPresP5⟩
              let st1 := wPref5.foldl (stepFluxGeomWord envBase) st
              have hK5M : RegsMatch valEnv keep5ForE st1.regs := by
                intro p hp; rcases List.mem_append.mp hp with hp | hp
                · exact hL5M p (hKeepInL5 p hp)
                · exact hL5M p (List.mem_filter.mp (List.mem_filter.mp hp).1).1
              have hD5M : RegsMatch valEnv dead5 st1.regs :=
                fun p hp => hL5M p (List.mem_filter.mp (List.mem_filter.mp hp).1).1
              rcases hEv5Raw st1 hK5M hD5M with ⟨_, hVal5Raw, hPres5Raw⟩
              rcases hEvMat st1 with ⟨_, hValMat, hPresMat⟩
              let st2 := w5.foldl (stepFluxGeomWord envBase) st1
              have hK1M2 : RegsMatch valEnv keep1 st2.regs := by
                intro p hp
                have hp5 : p ∈ keep5ForE := List.mem_append_left _ hp
                exact ⟨(hK5M p hp5).1, fun hlt => by simp only [st2]; rw [hPresMat p hp5, hPres5Raw p hp5, (hK5M p hp5).2 hlt]⟩
              have hL5M2 : RegsMatch valEnv liveAfter5 st2.regs := by
                intro p hp; rcases List.mem_cons.mp hp with rfl | hp'
                · exact ⟨hr5Lt, fun _ => by simp only [st2]; rw [hValMat, hVal5Raw, hRhs5Val]⟩
                · have hp5 : p ∈ keep5ForE := List.mem_append_right _ hp'
                  exact ⟨(hK5M p hp5).1, fun hlt => by simp only [st2]; rw [hPresMat p hp5, hPres5Raw p hp5, (hK5M p hp5).2 hlt]⟩
              rcases hEvE st2 hK1M2 hL5M2 with ⟨_, hValE, hPresE⟩
              refine ⟨hValE, fun p hp => ?_⟩
              have hp5 : p ∈ keep5ForE := List.mem_append_left _ hp
              rw [hPresE p hp]
              simp only [st2]
              rw [hPresMat p hp5, hPres5Raw p hp5, hPresP5 p.2 (hDisj1 p hp)]

theorem tryTwoSplit_sound
    (envBase : BitVec 32) (valEnv : Nat → BitVec 32)
    (ordered : List (Nat × FExpr)) (id6 : Nat) (rhs6 : FExpr) (ret : FExpr)
    (rOut : Nat) (ws : List (BitVec 32))
    (hOrdGood : DefsGood envBase valEnv ordered)
    (hRhs6Wf : rhs6.wf) (hRhs6Val : valEnv id6 = rhs6.eval envBase valEnv)
    (hRetWf : ret.wf) (hRetIds : ∀ id, ret.usesVar id = true → id < 8888)
    (hComp : tryTwoSplit ordered id6 rhs6 ret = some (rOut, ws)) :
    rOut < 8 ∧ 1 ≤ ws.length ∧ (∀ w ∈ ws, SafeFieldWord w) ∧
    (ws.foldl (stepFluxGeomWord envBase) { regs := fun _ => 0#32, outVal := none }).regs rOut =
      ret.eval envBase valEnv := by
  unfold tryTwoSplit at hComp
  cases hGet5 : ordered[5]? with
  | none => rw [hGet5] at hComp; cases hComp
  | some d5 =>
    rcases d5 with ⟨id5, rhs5⟩
    cases ret with
    | lit _ | param _ | lvar _ => rw [hGet5] at hComp; cases hComp
    | bin op a b =>
      rw [hGet5] at hComp; dsimp only at hComp
      have hOrdGe6 : 6 ≤ ordered.length := by
        rcases List.getElem?_eq_some_iff.mp hGet5 with ⟨hLt, _⟩; omega
      have hD5Mem : (id5, rhs5) ∈ ordered := List.mem_of_getElem? hGet5
      have hD5Good := hOrdGood (id5, rhs5) hD5Mem
      let allRegs : List Nat := [0, 1, 2, 3, 4, 5, 6, 7]
      let defs5 := ordered.take 5
      let pref6 := ordered.take 6
      have hPref6Good : DefsGood envBase valEnv pref6 := fun d hd => hOrdGood d (List.mem_of_mem_take hd)
      have hDefs5Good : DefsGood envBase valEnv defs5 := fun d hd => hOrdGood d (List.mem_of_mem_take hd)
      have hPref6Ne : 1 ≤ pref6.length := by simp [pref6]; omega
      have hWa : a.wf := hRetWf.1
      have hWb : b.wf := hRetWf.2
      have hIdsA : ∀ id, a.usesVar id = true → id < 8888 := fun id hid => hRetIds id (by simp [FExpr.usesVar, hid])
      have hIdsB : ∀ id, b.usesVar id = true → id < 8888 := fun id hid => hRetIds id (by simp [FExpr.usesVar, hid])
      have hTryOk : ∀ (eFirst eSecond : FExpr) (swap : Bool) (r1 : Nat) (w1 : List (BitVec 32))
          (r2 : Nat) (w2 : List (BitVec 32)),
          eFirst.wf → eSecond.wf → (∀ id, eSecond.usesVar id = true → id < 8888) →
          compileIn8 pref6 id6 rhs6 eFirst = some (r1, w1) →
          compileIn7 defs5 id5 rhs5 [(9999, r1)] (allRegs.filter (· != r1)) eSecond = some (r2, w2) →
          r1 < 8 ∧ 1 ≤ (w1 ++ w2 ++ [mkBin4 op r1 (if swap then r2 else r1) (if swap then r1 else r2)]).length ∧
          (∀ w ∈ (w1 ++ w2 ++ [mkBin4 op r1 (if swap then r2 else r1) (if swap then r1 else r2)]), SafeFieldWord w) ∧
          ((w1 ++ w2 ++ [mkBin4 op r1 (if swap then r2 else r1) (if swap then r1 else r2)]).foldl
              (stepFluxGeomWord envBase) { regs := fun _ => 0#32, outVal := none }).regs r1 =
            op.eval (if swap then eSecond.eval envBase valEnv else eFirst.eval envBase valEnv)
                    (if swap then eFirst.eval envBase valEnv else eSecond.eval envBase valEnv) := by
        intro eFirst eSecond swap r1 w1 r2 w2 hW1 hW2 hIds2 hC1 hC2
        rcases compileIn8_sound envBase valEnv pref6 id6 rhs6 eFirst r1 w1
          hPref6Good hPref6Ne hRhs6Wf hRhs6Val hW1 hC1 with ⟨hr1Lt, _, hSafe1, hEv1⟩
        let valEnv' : Nat → BitVec 32 := fun k => if k == 9999 then eFirst.eval envBase valEnv else valEnv k
        have hDefs5Good' : DefsGood envBase valEnv' defs5 := by
          intro d hd
          rcases hDefs5Good d hd with ⟨hdLt, hdWf, hdIds, hdVal⟩
          have hdNe : d.1 ≠ 9999 := by omega
          have hEvEq : d.2.eval envBase valEnv' = d.2.eval envBase valEnv := by
            apply FExpr.eval_congr; intro id hid
            have hNe : id ≠ 9999 := by have := hdIds id hid; omega
            simp only [valEnv', beq_false_of_ne hNe, Bool.false_eq_true, ↓reduceIte]
          refine ⟨hdLt, hdWf, hdIds, ?_⟩
          simp only [valEnv', beq_false_of_ne hdNe, Bool.false_eq_true, ↓reduceIte, hEvEq, hdVal]
        have hRhs5Val' : valEnv' id5 = rhs5.eval envBase valEnv' := by
          have hNe5 : id5 ≠ 9999 := by have := hD5Good.1; omega
          have hEvEq : rhs5.eval envBase valEnv' = rhs5.eval envBase valEnv := by
            apply FExpr.eval_congr; intro id hid
            have hNe : id ≠ 9999 := by have := hD5Good.2.2.1 id hid; omega
            simp only [valEnv', beq_false_of_ne hNe, Bool.false_eq_true, ↓reduceIte]
          simp only [valEnv', beq_false_of_ne hNe5, Bool.false_eq_true, ↓reduceIte, hEvEq, hD5Good.2.2.2]
        have hE2EvEq : eSecond.eval envBase valEnv' = eSecond.eval envBase valEnv := by
          apply FExpr.eval_congr; intro id hid
          have hNe : id ≠ 9999 := by have := hIds2 id hid; omega
          simp only [valEnv', beq_false_of_ne hNe, Bool.false_eq_true, ↓reduceIte]
        rcases compileIn7_sound envBase valEnv' defs5 id5 rhs5 [(9999, r1)] (allRegs.filter (· != r1)) eSecond r2 w2
          hDefs5Good' hD5Good.2.1 hRhs5Val' hW2
          (fun p hp => by simp only [List.mem_singleton] at hp; subst hp; exact hr1Lt)
          (by simp)
          (fun f hf => allRegs_lt8 f (List.mem_filter.mp hf).1)
          (nodup_filter _ allRegs_nodup)
          (fun p hp hm => by
            simp only [List.mem_singleton] at hp; subst hp
            rcases List.mem_filter.mp hm with ⟨_, hNe⟩; simp at hNe)
          hC2 with ⟨hr2Lt, hSafe2, hEv2⟩
        refine ⟨hr1Lt, by simp; omega, fun w hw => ?_, ?_⟩
        · simp only [List.mem_append, List.mem_singleton] at hw
          rcases hw with (hw | hw) | rfl
          · exact hSafe1 w hw
          · exact hSafe2 w hw
          · exact safe_mkBin4 op r1 _ _
        · simp only [List.foldl_append, List.foldl_cons, List.foldl_nil]
          let st1 := w1.foldl (stepFluxGeomWord envBase) { regs := fun _ => 0#32, outVal := none }
          have hK1M : RegsMatch valEnv' [(9999, r1)] st1.regs := by
            intro p hp; simp only [List.mem_singleton] at hp; subst hp
            exact ⟨hr1Lt, fun _ => by simp only [st1, hEv1, valEnv', beq_self_eq_true, ↓reduceIte]⟩
          rcases hEv2 st1 hK1M with ⟨hVal2, hPres2⟩
          have hR1Pres := hPres2 (9999, r1) (List.mem_cons_self ..)
          cases swap
          · simp only [Bool.false_eq_true, ↓reduceIte]
            rw [step_mkBin4 envBase _ op r1 r1 r2 hr1Lt hr1Lt hr2Lt]
            simp only [beq_self_eq_true, ↓reduceIte, hR1Pres, st1, hEv1, hVal2, hE2EvEq]
          · simp only [↓reduceIte]
            rw [step_mkBin4 envBase _ op r1 r2 r1 hr1Lt hr2Lt hr1Lt]
            simp only [beq_self_eq_true, ↓reduceIte, hR1Pres, st1, hEv1, hVal2, hE2EvEq]
      split at hComp
      · rename_i res hAB
        simp only [Option.some.injEq] at hComp; subst hComp
        cases hC1 : compileIn8 pref6 id6 rhs6 a with
        | none => rw [hC1] at hAB; cases hAB
        | some p1 =>
          rcases p1 with ⟨r1, w1⟩; rw [hC1] at hAB; dsimp only at hAB
          cases hC2 : compileIn7 defs5 id5 rhs5 [(9999, r1)] (allRegs.filter (· != r1)) b with
          | none => rw [hC2] at hAB; cases hAB
          | some p2 =>
            rcases p2 with ⟨r2, w2⟩; rw [hC2] at hAB
            simp only [Option.some.injEq, Prod.mk.injEq] at hAB; rcases hAB with ⟨rfl, rfl⟩
            simpa [FExpr.eval] using hTryOk a b false r1 w1 r2 w2 hWa hWb hIdsB hC1 hC2
      · cases hC1 : compileIn8 pref6 id6 rhs6 b with
        | none => rw [hC1] at hComp; cases hComp
        | some p1 =>
          rcases p1 with ⟨r1, w1⟩; rw [hC1] at hComp; dsimp only at hComp
          cases hC2 : compileIn7 defs5 id5 rhs5 [(9999, r1)] (allRegs.filter (· != r1)) a with
          | none => rw [hC2] at hComp; cases hComp
          | some p2 =>
            rcases p2 with ⟨r2, w2⟩; rw [hC2] at hComp
            simp only [Option.some.injEq, Prod.mk.injEq] at hComp; rcases hComp with ⟨rfl, rfl⟩
            simpa [FExpr.eval] using hTryOk b a true r1 w1 r2 w2 hWb hWa hIdsA hC1 hC2

-- ============================================================================
-- Section 2: `compileNormalizedFieldRaw_sound` & `compileNormalizedField_sound`
-- ============================================================================

theorem compileNormalizedFieldRaw_sound
    (envBase : BitVec 32) (valEnv : Nat → BitVec 32)
    (defs : List (Nat × FExpr)) (ret : FExpr) (rOut : Nat) (bodyWs : List (BitVec 32))
    (hDefs : DefsGood envBase valEnv defs)
    (hRetWf : ret.wf) (hRetIds : ∀ id, ret.usesVar id = true → id < 8888)
    (hComp : compileNormalizedFieldRaw defs ret = some (rOut, bodyWs)) :
    rOut < 8 ∧ 1 ≤ bodyWs.length ∧ (∀ w ∈ bodyWs, SafeFieldWord w) ∧
    (bodyWs.foldl (stepFluxGeomWord envBase) { regs := fun _ => 0#32, outVal := none }).regs rOut =
      ret.eval envBase valEnv := by
  unfold compileNormalizedFieldRaw at hComp
  dsimp only at hComp
  let allRegs : List Nat := [0, 1, 2, 3, 4, 5, 6, 7]
  generalize hzEq : defs.filter (fun d => d.2.suS [] == 4 && !d.2.hasAnyVar (defs.map Prod.fst)) = zDefs at hComp
  generalize hmEq : defs.filter (fun d => !(d.2.suS [] == 4 && !d.2.hasAnyVar (defs.map Prod.fst))) = mDefs at hComp
  let st0 : FluxGeomEvalState := { regs := fun _ => 0#32, outVal := none }
  have hZGood : DefsGood envBase valEnv zDefs := fun d hd => by rw [← hzEq] at hd; exact hDefs d (List.mem_filter.mp hd).1
  have hMGood : DefsGood envBase valEnv mDefs := fun d hd => by rw [← hmEq] at hd; exact hDefs d (List.mem_filter.mp hd).1
  have hOrdGood : DefsGood envBase valEnv (zDefs ++ mDefs) := by
    intro d hd; rcases List.mem_append.mp hd with hd | hd
    · exact hZGood d hd
    · exact hMGood d hd
  have hZWf : ∀ p ∈ zDefs, p.2.wf := fun p hp => (hZGood p hp).2.1
  have hZVal : ∀ p ∈ zDefs, valEnv p.1 = p.2.eval envBase valEnv := fun p hp => (hZGood p hp).2.2.2
  have hRetInlWf : (ret.inlineMap zDefs).wf := FExpr.inlineMap_wf zDefs ret hZWf hRetWf
  have hRetInlEv : (ret.inlineMap zDefs).eval envBase valEnv = ret.eval envBase valEnv :=
    FExpr.inlineMap_eval envBase valEnv zDefs ret hZVal
  split at hComp
  · -- Branch 1: `tryInlineZ = some res`
    rename_i res hInl
    simp only [Option.some.injEq] at hComp; subst hComp
    split at hInl
    · split at hInl
      · rename_i resD hDirect
        simp only [Option.some.injEq] at hInl; subst hInl
        let isEightZ (d : Nat × FExpr) : Bool :=
          !d.2.hasAnyVar (mDefs.map Prod.fst) && (d.2.inlineMap zDefs).suS [] == 7
        let mOrd := mDefs.filter isEightZ ++ mDefs.filter (fun d => !isEightZ d)
        let inlinedM := mOrd.map fun (id, e) => (id, e.inlineMap zDefs)
        cases hCP : compileDefsPrefix [] allRegs inlinedM with
        | none => rw [hCP] at hDirect; cases hDirect
        | some pM =>
          rcases pM with ⟨liveM, freeM, wM⟩; rw [hCP] at hDirect; dsimp only at hDirect
          cases hCR : compileDestructive [] liveM freeM (ret.inlineMap zDefs) with
          | none => rw [hCR] at hDirect; cases hDirect
          | some pR =>
            rcases pR with ⟨rr, wr⟩; rw [hCR] at hDirect
            simp only [Option.some.injEq, Prod.mk.injEq] at hDirect
            rcases hDirect with ⟨rfl, rfl⟩
            have hMOrdGood : DefsGood envBase valEnv mOrd := by
              intro d hd; rcases List.mem_append.mp hd with hd | hd
              · exact hMGood d (List.mem_filter.mp hd).1
              · exact hMGood d (List.mem_filter.mp hd).1
            have hInlMWf : ∀ d ∈ inlinedM, d.2.wf := by
              intro d hd; rcases List.mem_map.mp hd with ⟨⟨id, e⟩, hm, rfl⟩
              exact FExpr.inlineMap_wf zDefs e hZWf (hMOrdGood _ hm).2.1
            have hInlMVal : ∀ d ∈ inlinedM, valEnv d.1 = d.2.eval envBase valEnv := by
              intro d hd; rcases List.mem_map.mp hd with ⟨⟨id, e⟩, hm, rfl⟩
              rw [FExpr.inlineMap_eval envBase valEnv zDefs e hZVal, (hMOrdGood _ hm).2.2.2]
            rcases compileDefsPrefix_sound envBase valEnv inlinedM [] liveM allRegs freeM wM
              (fun _ h => by cases h) List.nodup_nil allRegs_lt8 allRegs_nodup (fun _ h => by cases h)
              hInlMWf hInlMVal hCP with ⟨hLLt, hLNodup, hFLt, hFNodup, hDisj, _, hSafeM, hEvM⟩
            have hPool : PoolsValid [] liveM freeM :=
              ⟨(fun _ h => by cases h), hLLt, hFLt, hFNodup, hLNodup,
               (fun _ h => by cases h), (fun _ h => by cases h), hDisj⟩
            rcases compileDestructive_sound envBase valEnv (ret.inlineMap zDefs) [] liveM freeM rr wr
              hPool hRetInlWf hCR with ⟨hrrLt, hSafeR, hEvR⟩
            have hPos : 1 ≤ (wM ++ wr).length := by
              cases hIM : inlinedM with
              | nil =>
                rw [hIM] at hCP; simp only [compileDefsPrefix, Option.some.injEq, Prod.mk.injEq] at hCP
                rcases hCP with ⟨rfl, rfl, rfl⟩
                have := compileDestructive_nil_nonempty (ret.inlineMap zDefs) allRegs rr wr allRegs_lt8 allRegs_nodup hRetInlWf hCR
                simp; omega
              | cons _ _ =>
                have := compileDefsPrefix_length_ge inlinedM [] liveM allRegs freeM wM hCP
                rw [hIM] at this; simp at this ⊢; omega
            refine ⟨hrrLt, hPos, (fun w hw => (List.mem_append.mp hw).elim (hSafeM w) (hSafeR w)), ?_⟩
            rw [List.foldl_append]
            rcases hEvM st0 (fun _ h => by cases h) with ⟨_, hLiveM, _⟩
            rw [(hEvR _ (fun _ h => by cases h) hLiveM).2.1, hRetInlEv]
      · -- Subcase 7C: `mDefs = [m0, m1, m2]`
        cases hM : mDefs with
        | nil => rw [hM] at hInl; cases hInl
        | cons d0 r1 =>
          cases r1 with
          | nil => rw [hM] at hInl; cases hInl
          | cons d1 r2 =>
            cases r2 with
            | nil => rw [hM] at hInl; cases hInl
            | cons d2 r3 =>
              cases r3 with
              | cons _ _ => rw [hM] at hInl; cases hInl
              | nil =>
                rcases d0 with ⟨m0, mr0⟩; rcases d1 with ⟨m1, mr1⟩; rcases d2 with ⟨m2, mr2⟩
                rw [hM] at hInl; dsimp only at hInl
                have hM0 : (m0, mr0) ∈ mDefs := by rw [hM]; simp
                have hM1 : (m1, mr1) ∈ mDefs := by rw [hM]; simp
                have hM2 : (m2, mr2) ∈ mDefs := by rw [hM]; simp
                have hPref7Good : DefsGood envBase valEnv (zDefs ++ [(m0, mr0), (m1, mr1)]) := by
                  intro d hd; rcases List.mem_append.mp hd with hd | hd
                  · exact hZGood d hd
                  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
                    rcases hd with rfl | rfl
                    · exact hMGood _ hM0
                    · exact hMGood _ hM1
                cases hCP : compileDefsPrefix [] allRegs (zDefs ++ [(m0, mr0), (m1, mr1)]) with
                | none => rw [hCP] at hInl; cases hInl
                | some pP =>
                  rcases pP with ⟨live6, free6, wPref6⟩; rw [hCP] at hInl; dsimp only at hInl
                  let keepM := live6.filter (fun p => p.1 == m0 || p.1 == m1)
                  let deadZ := live6.filter (fun p => p.1 != m0 && p.1 != m1)
                  cases hC2 : compileDestructive keepM deadZ free6 mr2 with
                  | none => rw [hC2] at hInl; cases hInl
                  | some p2raw =>
                    rcases p2raw with ⟨r2raw, w2raw⟩; rw [hC2] at hInl; dsimp only at hInl
                    cases hMat : materializeOutside keepM r2raw w2raw with
                    | none => rw [hMat] at hInl; cases hInl
                    | some p2 =>
                      rcases p2 with ⟨r2, w2⟩; rw [hMat] at hInl; dsimp only at hInl
                      let liveM := (m2, r2) :: keepM
                      let freeM := allRegs.filter (fun r => !liveM.any (fun p => p.2 == r))
                      cases hCR : compileDestructive [] liveM freeM (ret.inlineMap zDefs) with
                      | none => rw [hCR] at hInl; cases hInl
                      | some pR =>
                        rcases pR with ⟨rr, wr⟩; rw [hCR] at hInl
                        simp only [Option.some.injEq, Prod.mk.injEq] at hInl
                        rcases hInl with ⟨rfl, rfl⟩
                        rcases compileDefsPrefix_sound envBase valEnv (zDefs ++ [(m0, mr0), (m1, mr1)]) [] live6 allRegs free6 wPref6
                          (fun _ h => by cases h) List.nodup_nil allRegs_lt8 allRegs_nodup (fun _ h => by cases h)
                          (fun d hd => (hPref7Good d hd).2.1) (fun d hd => (hPref7Good d hd).2.2.2) hCP with
                          ⟨hL6Lt, hL6Nodup, hF6Lt, hF6Nodup, hDisj6, _, hSafeP6, hEvP6⟩
                        have hPool2 : PoolsValid keepM deadZ free6 := by
                          refine ⟨(fun p hp => hL6Lt p (List.mem_filter.mp hp).1),
                            (fun p hp => hL6Lt p (List.mem_filter.mp hp).1),
                            hF6Lt, hF6Nodup, nodup_map_filter_snd _ _ hL6Nodup, ?_,
                            (fun p hp => hDisj6 p (List.mem_filter.mp hp).1),
                            (fun p hp => hDisj6 p (List.mem_filter.mp hp).1)⟩
                          intro p hp hm; rcases List.mem_map.mp hm with ⟨q, hq, hEqQ⟩
                          rcases List.mem_filter.mp hp with ⟨hp6, hpK⟩
                          rcases List.mem_filter.mp hq with ⟨hq6, hqD⟩
                          have := dead_snd_inj hL6Nodup hp6 hq6 hEqQ; subst this
                          simp only [Bool.or_eq_true, beq_iff_eq] at hpK
                          simp only [Bool.and_eq_true, bne_iff_ne] at hqD
                          rcases hpK with h | h
                          · exact hqD.1 h
                          · exact hqD.2 h
                        rcases compileDestructive_sound envBase valEnv mr2 keepM deadZ free6 r2raw w2raw
                          hPool2 (hMGood _ hM2).2.1 hC2 with ⟨hr2RawLt, hSafe2Raw, hEv2Raw⟩
                        rcases materializeOutside_sound envBase keepM r2raw r2 w2raw w2 hr2RawLt hSafe2Raw hMat with
                          ⟨hr2Lt, hr2NotKM, hSafe2, hEvMat⟩
                        have hPoolR : PoolsValid [] liveM freeM := by
                          refine ⟨(fun _ h => by cases h), ?_, (fun f hf => allRegs_lt8 f (List.mem_filter.mp hf).1),
                            nodup_filter _ allRegs_nodup, ?_, (fun _ h => by cases h), (fun _ h => by cases h), ?_⟩
                          · intro p hp; rcases List.mem_cons.mp hp with rfl | hp'
                            · exact hr2Lt
                            · exact hL6Lt p (List.mem_filter.mp hp').1
                          · simp only [liveM, List.map_cons]
                            exact List.nodup_cons.mpr ⟨hr2NotKM, nodup_map_filter_snd _ _ hL6Nodup⟩
                          · intro p hp hm
                            rcases List.mem_filter.mp hm with ⟨_, hCond⟩
                            have : liveM.any (fun q => q.2 == p.2) = true := List.any_eq_true.mpr ⟨p, hp, by simp⟩
                            simp [this] at hCond
                        rcases compileDestructive_sound envBase valEnv (ret.inlineMap zDefs) [] liveM freeM rr wr
                          hPoolR hRetInlWf hCR with ⟨hrrLt, hSafeR, hEvR⟩
                        have hPosP6 : 1 ≤ (wPref6 ++ w2 ++ wr).length := by
                          have hGe := compileDefsPrefix_length_ge (zDefs ++ [(m0, mr0), (m1, mr1)]) [] live6 allRegs free6 wPref6 hCP
                          simp at hGe ⊢; omega
                        refine ⟨hrrLt, hPosP6, fun w hw => ?_, ?_⟩
                        · simp only [List.mem_append] at hw
                          rcases hw with (hw | hw) | hw
                          · exact hSafeP6 w hw
                          · exact hSafe2 w hw
                          · exact hSafeR w hw
                        · simp only [List.foldl_append]
                          rcases hEvP6 st0 (fun _ h => by cases h) with ⟨_, hLive6M, _⟩
                          let st1 := wPref6.foldl (stepFluxGeomWord envBase) st0
                          have hKM : RegsMatch valEnv keepM st1.regs := fun p hp => hLive6M p (List.mem_filter.mp hp).1
                          have hDZ : RegsMatch valEnv deadZ st1.regs := fun p hp => hLive6M p (List.mem_filter.mp hp).1
                          rcases hEv2Raw st1 hKM hDZ with ⟨_, hVal2Raw, hPres2Raw⟩
                          rcases hEvMat st1 with ⟨_, hValMat, hPresMat⟩
                          have hLiveMM : RegsMatch valEnv liveM (w2.foldl (stepFluxGeomWord envBase) st1).regs := by
                            intro p hp; rcases List.mem_cons.mp hp with rfl | hp'
                            · exact ⟨hr2Lt, fun _ => by rw [hValMat, hVal2Raw, (hMGood _ hM2).2.2.2]⟩
                            · exact ⟨(hKM p hp').1, fun hlt => by rw [hPresMat p hp', hPres2Raw p hp', (hKM p hp').2 hlt]⟩
                          rw [(hEvR _ (fun _ h => by cases h) hLiveMM).2.1, hRetInlEv]
    · cases hInl
  · -- Branch 2: `tryInlineZ = none`
    generalize hOrdEq : zDefs ++ mDefs = ordered at hComp
    have hOrdGood' : DefsGood envBase valEnv ordered := by rw [← hOrdEq]; exact hOrdGood
    have hAllDefsOk : ∀ live free wDefs rRet wRet,
        compileDefsPrefix [] allRegs ordered = some (live, free, wDefs) →
        compileDestructive [] live free ret = some (rRet, wRet) →
        rRet < 8 ∧ 1 ≤ (wDefs ++ wRet).length ∧ (∀ w ∈ wDefs ++ wRet, SafeFieldWord w) ∧
        ((wDefs ++ wRet).foldl (stepFluxGeomWord envBase) st0).regs rRet = ret.eval envBase valEnv := by
      intro live free wDefs rRet wRet hCP hCR
      rcases compileDefsPrefix_sound envBase valEnv ordered [] live allRegs free wDefs
        (fun _ h => by cases h) List.nodup_nil allRegs_lt8 allRegs_nodup (fun _ h => by cases h)
        (fun d hd => (hOrdGood' d hd).2.1) (fun d hd => (hOrdGood' d hd).2.2.2) hCP with
        ⟨hLLt, hLNodup, hFLt, hFNodup, hDisj, _, hSafeD, hEvD⟩
      have hPool : PoolsValid [] live free :=
        ⟨(fun _ h => by cases h), hLLt, hFLt, hFNodup, hLNodup,
         (fun _ h => by cases h), (fun _ h => by cases h), hDisj⟩
      rcases compileDestructive_sound envBase valEnv ret [] live free rRet wRet hPool hRetWf hCR with
        ⟨hrRetLt, hSafeR, hEvR⟩
      have hPos : 1 ≤ (wDefs ++ wRet).length := by
        cases hOrd : ordered with
        | nil =>
          rw [hOrd] at hCP
          simp only [compileDefsPrefix, Option.some.injEq, Prod.mk.injEq] at hCP
          rcases hCP with ⟨rfl, rfl, rfl⟩
          have := compileDestructive_nil_nonempty ret allRegs rRet wRet allRegs_lt8 allRegs_nodup hRetWf hCR
          simp; omega
        | cons _ _ =>
          have := compileDefsPrefix_length_ge ordered [] live allRegs free wDefs hCP
          rw [hOrd] at this; simp at this ⊢; omega
      refine ⟨hrRetLt, hPos, (fun w hw => (List.mem_append.mp hw).elim (hSafeD w) (hSafeR w)), ?_⟩
      rw [List.foldl_append]
      rcases hEvD st0 (fun _ h => by cases h) with ⟨_, hLiveM, _⟩
      exact (hEvR _ (fun _ h => by cases h) hLiveM).2.1
    split at hComp
    · cases hCP : compileDefsPrefix [] allRegs ordered with
      | none => rw [hCP] at hComp; cases hComp
      | some pP =>
        rcases pP with ⟨live, free, wDefs⟩; rw [hCP] at hComp; dsimp only at hComp
        cases hCR : compileDestructive [] live free ret with
        | none => rw [hCR] at hComp; cases hComp
        | some pR =>
          rcases pR with ⟨rRet, wRet⟩; rw [hCR] at hComp
          simp only [Option.some.injEq, Prod.mk.injEq] at hComp; rcases hComp with ⟨rfl, rfl⟩
          exact hAllDefsOk live free wDefs rRet wRet hCP hCR
    · split at hComp
      · rename_i resL7 hL7
        simp only [Option.some.injEq] at hComp; subst hComp
        cases hCP : compileDefsPrefix [] allRegs ordered with
        | none => rw [hCP] at hL7; cases hL7
        | some pP =>
          rcases pP with ⟨live7, free7, wDefs7⟩; rw [hCP] at hL7; dsimp only at hL7
          cases hCR : compileDestructive [] live7 free7 ret with
          | none => rw [hCR] at hL7; cases hL7
          | some pR =>
            rcases pR with ⟨rRet, wRet⟩; rw [hCR] at hL7
            simp only [Option.some.injEq, Prod.mk.injEq] at hL7; rcases hL7 with ⟨rfl, rfl⟩
            exact hAllDefsOk live7 free7 wDefs7 rRet wRet hCP hCR
      · let pref6 := ordered.take 6
        cases hGet6 : ordered[6]? with
        | none => rw [hGet6] at hComp; cases hComp
        | some d6 =>
          rcases d6 with ⟨id6, rhs6⟩
          cases hCP6 : compileDefsPrefix [] allRegs pref6 with
          | none => rw [hGet6, hCP6] at hComp; cases hComp
          | some pP6 =>
            rcases pP6 with ⟨live6, free6, wPref6⟩
            rw [hGet6, hCP6] at hComp; dsimp only at hComp
            have hPosPref6 : 1 ≤ wPref6.length := by
              have hLenGe := compileDefsPrefix_length_ge pref6 [] live6 allRegs free6 wPref6 hCP6
              have hOrdGe : 7 ≤ ordered.length := by
                rcases List.getElem?_eq_some_iff.mp hGet6 with ⟨hLt, _⟩; omega
              have hPrefLen : pref6.length = 6 := by simp [pref6]; omega
              omega
            have hD6Mem : (id6, rhs6) ∈ ordered := List.mem_of_getElem? hGet6
            have hPrefGood : DefsGood envBase valEnv pref6 := fun d hd => hOrdGood' d (List.mem_of_mem_take hd)
            rcases compileDefsPrefix_sound envBase valEnv pref6 [] live6 allRegs free6 wPref6
              (fun _ h => by cases h) List.nodup_nil allRegs_lt8 allRegs_nodup (fun _ h => by cases h)
              (fun d hd => (hPrefGood d hd).2.1) (fun d hd => (hPrefGood d hd).2.2.2) hCP6 with
              ⟨hL6Lt, hL6Nodup, hF6Lt, hF6Nodup, hDisj6, _, hSafeP6, hEvP6⟩
            have hL6Ids : ∀ p ∈ live6, p.1 < 8888 := by
              intro p hp
              rcases compileDefsPrefix_live_mem pref6 [] live6 allRegs free6 wPref6 hCP6 p hp with h | ⟨d, hd, hEq⟩
              · cases h
              · rw [hEq]; exact (hPrefGood d hd).1
            have hId6Good := hOrdGood' (id6, rhs6) hD6Mem
            let live6ForRet := live6.filter (fun p => ret.usesVar p.1)
            let dead6 := live6.filter (fun p => !ret.usesVar p.1)
            generalize hAtt1Def :
              (if (!ret.usesVar id6) = true then
                compileDestructive [] live6 free6 ret
              else
                match compileDestructive live6ForRet dead6 free6 rhs6 with
                | none => none
                | some (r6raw, w6raw) =>
                  match materializeOutside live6ForRet r6raw w6raw with
                  | none => none
                  | some (r6, w6) =>
                    match compileDestructive [] ((id6, r6) :: live6ForRet)
                      (allRegs.filter (fun r => r != r6 && !live6ForRet.any (fun p => p.2 == r))) ret with
                    | none => none
                    | some (rRet, wRet) => some (rRet, w6 ++ wRet)) = att1 at hComp
            cases hAtt1 : att1 with
            | some pT =>
              rcases pT with ⟨rRet, wTail⟩
              rw [hAtt1] at hComp
              simp only [Option.some.injEq, Prod.mk.injEq] at hComp
              rcases hComp with ⟨rfl, rfl⟩
              rw [hAtt1] at hAtt1Def
              have hTailOk : rRet < 8 ∧ (∀ w ∈ wTail, SafeFieldWord w) ∧
                  (∀ st, RegsMatch valEnv live6 st.regs → (wTail.foldl (stepFluxGeomWord envBase) st).regs rRet = ret.eval envBase valEnv) := by
                split at hAtt1Def
                · have hPool : PoolsValid [] live6 free6 :=
                    ⟨(fun _ h => by cases h), hL6Lt, hF6Lt, hF6Nodup, hL6Nodup,
                     (fun _ h => by cases h), (fun _ h => by cases h), hDisj6⟩
                  rcases compileDestructive_sound envBase valEnv ret [] live6 free6 rRet wTail hPool hRetWf hAtt1Def with
                    ⟨hrLt, hSafeT, hEvT⟩
                  exact ⟨hrLt, hSafeT, fun st hM => (hEvT st (fun _ h => by cases h) hM).2.1⟩
                · cases hC6 : compileDestructive live6ForRet dead6 free6 rhs6 with
                  | none => rw [hC6] at hAtt1Def; cases hAtt1Def
                  | some p6raw =>
                    rcases p6raw with ⟨r6raw, w6raw⟩; rw [hC6] at hAtt1Def; dsimp only at hAtt1Def
                    cases hMat : materializeOutside live6ForRet r6raw w6raw with
                    | none => rw [hMat] at hAtt1Def; cases hAtt1Def
                    | some p6 =>
                      rcases p6 with ⟨r6, w6⟩; rw [hMat] at hAtt1Def; dsimp only at hAtt1Def
                      let freeAfter6 := allRegs.filter (fun r => r != r6 && !live6ForRet.any (fun p => p.2 == r))
                      cases hCR : compileDestructive [] ((id6, r6) :: live6ForRet) freeAfter6 ret with
                      | none => rw [hCR] at hAtt1Def; cases hAtt1Def
                      | some pR =>
                        rcases pR with ⟨rR, wR⟩; rw [hCR] at hAtt1Def
                        simp only [Option.some.injEq, Prod.mk.injEq] at hAtt1Def
                        rcases hAtt1Def with ⟨rfl, rfl⟩
                        have hPool6 : PoolsValid live6ForRet dead6 free6 := by
                          refine ⟨(fun p hp => hL6Lt p (List.mem_filter.mp hp).1),
                            (fun p hp => hL6Lt p (List.mem_filter.mp hp).1),
                            hF6Lt, hF6Nodup, nodup_map_filter_snd _ _ hL6Nodup, ?_,
                            (fun p hp => hDisj6 p (List.mem_filter.mp hp).1),
                            (fun p hp => hDisj6 p (List.mem_filter.mp hp).1)⟩
                          intro p hp hm
                          rcases List.mem_map.mp hm with ⟨q, hq, hEqQ⟩
                          rcases List.mem_filter.mp hp with ⟨hp6, hpU⟩
                          rcases List.mem_filter.mp hq with ⟨hq6, hqNU⟩
                          have := dead_snd_inj hL6Nodup hp6 hq6 hEqQ; subst this; simp [hpU] at hqNU
                        rcases compileDestructive_sound envBase valEnv rhs6 live6ForRet dead6 free6 r6raw w6raw
                          hPool6 hId6Good.2.1 hC6 with ⟨hr6RawLt, hSafe6Raw, hEv6Raw⟩
                        rcases materializeOutside_sound envBase live6ForRet r6raw r6 w6raw w6 hr6RawLt hSafe6Raw hMat with
                          ⟨hr6Lt, hr6NotK, hSafe6, hEvMat⟩
                        have hPoolR : PoolsValid [] ((id6, r6) :: live6ForRet) freeAfter6 := by
                          refine ⟨(fun _ h => by cases h), ?_, (fun f hf => allRegs_lt8 f (List.mem_filter.mp hf).1),
                            nodup_filter _ allRegs_nodup, ?_, (fun _ h => by cases h), (fun _ h => by cases h), ?_⟩
                          · intro p hp; rcases List.mem_cons.mp hp with rfl | hp'
                            · exact hr6Lt
                            · exact hL6Lt p (List.mem_filter.mp hp').1
                          · simp only [List.map_cons]
                            exact List.nodup_cons.mpr ⟨hr6NotK, nodup_map_filter_snd _ _ hL6Nodup⟩
                          · intro p hp hm
                            rcases List.mem_filter.mp hm with ⟨_, hCond⟩
                            simp only [Bool.and_eq_true, bne_iff_ne, Bool.not_eq_true'] at hCond
                            rcases List.mem_cons.mp hp with rfl | hp'
                            · exact hCond.1 rfl
                            · have : live6ForRet.any (fun q => q.2 == p.2) = true := List.any_eq_true.mpr ⟨p, hp', by simp⟩
                              simp [this] at hCond
                        rcases compileDestructive_sound envBase valEnv ret [] ((id6, r6) :: live6ForRet) freeAfter6 rR wR
                          hPoolR hRetWf hCR with ⟨hrRLt, hSafeR, hEvR⟩
                        refine ⟨hrRLt, (fun w hw => (List.mem_append.mp hw).elim (hSafe6 w) (hSafeR w)), fun st hM6 => ?_⟩
                        rw [List.foldl_append]
                        have hK6M : RegsMatch valEnv live6ForRet st.regs := fun p hp => hM6 p (List.mem_filter.mp hp).1
                        have hD6M : RegsMatch valEnv dead6 st.regs := fun p hp => hM6 p (List.mem_filter.mp hp).1
                        rcases hEv6Raw st hK6M hD6M with ⟨_, hVal6Raw, hPres6Raw⟩
                        rcases hEvMat st with ⟨_, hValMat, hPresMat⟩
                        have hDeadRM : RegsMatch valEnv ((id6, r6) :: live6ForRet) (w6.foldl (stepFluxGeomWord envBase) st).regs := by
                          intro p hp; rcases List.mem_cons.mp hp with rfl | hp'
                          · exact ⟨hr6Lt, fun _ => by rw [hValMat, hVal6Raw, hId6Good.2.2.2]⟩
                          · exact ⟨(hK6M p hp').1, fun hlt => by rw [hPresMat p hp', hPres6Raw p hp', (hK6M p hp').2 hlt]⟩
                        exact (hEvR _ (fun _ h => by cases h) hDeadRM).2.1
              rcases hTailOk with ⟨hrRetLt, hSafeT, hEvT⟩
              refine ⟨hrRetLt, by simp; omega, (fun w hw => (List.mem_append.mp hw).elim (hSafeP6 w) (hSafeT w)), ?_⟩
              rw [List.foldl_append]
              exact hEvT _ (hEvP6 st0 (fun _ h => by cases h)).2.1
            | none =>
              rw [hAtt1] at hComp; dsimp only at hComp
              cases hPC : tryPreContract id6 rhs6 live6 free6 ret with
              | some pC =>
                rcases pC with ⟨rRet, wTail⟩; rw [hPC] at hComp
                simp only [Option.some.injEq, Prod.mk.injEq] at hComp; rcases hComp with ⟨rfl, rfl⟩
                rcases tryPreContract_sound envBase valEnv id6 rhs6 live6 free6 ret rRet wTail
                  hId6Good.1 hId6Good.2.1 hId6Good.2.2.1 hId6Good.2.2.2 hRetWf hRetIds
                  hL6Ids hL6Lt hL6Nodup hF6Lt hF6Nodup hDisj6 hPC with ⟨hrRetLt, hSafeT, hEvT⟩
                refine ⟨hrRetLt, by simp; omega, (fun w hw => (List.mem_append.mp hw).elim (hSafeP6 w) (hSafeT w)), ?_⟩
                rw [List.foldl_append]
                exact hEvT _ (hEvP6 st0 (fun _ h => by cases h)).2.1
              | none =>
                rw [hPC] at hComp; dsimp only at hComp
                cases hTS : tryTwoSplit ordered id6 rhs6 ret with
                | some resTS =>
                  rw [hTS] at hComp; simp only [Option.some.injEq] at hComp; subst hComp
                  exact tryTwoSplit_sound envBase valEnv ordered id6 rhs6 ret rOut bodyWs
                    hOrdGood' hId6Good.2.1 hId6Good.2.2.2 hRetWf hRetIds hTS
                | none =>
                  rw [hTS] at hComp; dsimp only at hComp
                  cases hVic : compileWithVictim ordered id6 rhs6 live6 free6 ret (maxTraceVmProgOps - 1 - wPref6.length) live6 with
                  | none => rw [hVic] at hComp; cases hComp
                  | some pV =>
                    rcases pV with ⟨rRet, wTail⟩; rw [hVic] at hComp
                    simp only [Option.some.injEq, Prod.mk.injEq] at hComp
                    rcases hComp with ⟨rfl, rfl⟩
                    rcases compileWithVictim_sound envBase valEnv ordered id6 rhs6 live6 free6 ret
                      (maxTraceVmProgOps - 1 - wPref6.length) live6 rRet wTail
                      hOrdGood' hL6Lt hL6Nodup hF6Lt hF6Nodup hDisj6 (fun _ h => h)
                      hId6Good.2.1 hId6Good.2.2.2 hRetWf hVic with ⟨hrRetLt, hSafeT, hEvT⟩
                    refine ⟨hrRetLt, by simp; omega, (fun w hw => (List.mem_append.mp hw).elim (hSafeP6 w) (hSafeT w)), ?_⟩
                    rw [List.foldl_append]
                    exact (hEvT _ (hEvP6 st0 (fun _ h => by cases h)).2.1).2

theorem compileNormalizedField_sound
    (envBase : BitVec 32) (valEnv : Nat → BitVec 32)
    (defs : List (Nat × FExpr)) (ret : FExpr) (ws : List (BitVec 32))
    (hDefs : DefsGood envBase valEnv defs)
    (hRetWf : ret.wf) (hRetIds : ∀ id, ret.usesVar id = true → id < 8888)
    (hComp : compileNormalizedField defs ret = some ws) :
    2 ≤ ws.length ∧ ws.length ≤ maxTraceVmProgOps ∧
    (∀ w ∈ ws, SafeFieldWord w) ∧
    evalFluxV2GeomStreamAt envBase ws = some (wgslCanonicalizeZero32 (ret.eval envBase valEnv)) := by
  unfold compileNormalizedField at hComp
  cases hRaw : compileNormalizedFieldRaw defs ret with
  | none => rw [hRaw] at hComp; cases hComp
  | some pOut =>
    rcases pOut with ⟨rOut, bodyWs⟩
    rw [hRaw] at hComp; dsimp only at hComp
    rcases compileNormalizedFieldRaw_sound envBase valEnv defs ret rOut bodyWs hDefs hRetWf hRetIds hRaw with
      ⟨hrLt, hPosB, hSafeB, hValB⟩
    split at hComp
    · rename_i hLenLe
      simp only [Option.some.injEq] at hComp; subst hComp
      refine ⟨by simp; omega, hLenLe, ?_, ?_⟩
      · intro w hw; simp only [List.mem_append, List.mem_singleton] at hw
        rcases hw with hw | rfl
        · exact hSafeB w hw
        · exact safe_mkStoreOut rOut
      · unfold evalFluxV2GeomStreamAt
        rw [List.foldl_append]; simp only [List.foldl_cons, List.foldl_nil]
        rw [step_mkStoreOut envBase _ rOut hrLt, hValB]
    · cases hComp

-- ============================================================================
-- Section 3: Lowering `WrelaExpr` / `WrelaStmt` → `FExpr` & `tryCompilePureFieldFn`
-- ============================================================================

def FEnvMatch (envBase : BitVec 32) (valEnv : Nat → BitVec 32)
    (wEnv : List (String × BitVec 32)) (fEnv : List (String × FExpr)) : Prop :=
  ∀ nm,
    (∀ v, evalWrelaFieldExpr wEnv (.var nm) = some v →
      ∃ fe, lowerFieldExpr fEnv (.var nm) = some fe ∧ fe.eval envBase valEnv = v) ∧
    (∀ fe, lowerFieldExpr fEnv (.var nm) = some fe →
      fe.wf ∧ (∀ id, fe.usesVar id = true → id < 8888) ∧
      ∃ v, evalWrelaFieldExpr wEnv (.var nm) = some v ∧ fe.eval envBase valEnv = v)

theorem lowerFieldExpr_sound (envBase : BitVec 32) (valEnv : Nat → BitVec 32)
    (wEnv : List (String × BitVec 32)) (fEnv : List (String × FExpr))
    (hEnv : FEnvMatch envBase valEnv wEnv fEnv) :
    ∀ (e : WrelaExpr) (fe : FExpr),
      lowerFieldExpr fEnv e = some fe →
      fe.wf ∧ (∀ id, fe.usesVar id = true → id < 8888) ∧
      evalWrelaFieldExpr wEnv e = some (fe.eval envBase valEnv)
  | .litF32 bits, fe, hLow => by
    simp only [lowerFieldExpr, Option.some.injEq] at hLow; subst hLow
    exact ⟨isValidF12Imm13_f32ToF12Bits bits, (fun _ h => by cases h), rfl⟩
  | .var nm, fe, hLow => by
    rcases (hEnv nm).2 fe hLow with ⟨hWf, hIds, v, hv, hEq⟩
    exact ⟨hWf, hIds, by rw [hv, hEq]⟩
  | .add a b, fe, hLow => by
    simp only [lowerFieldExpr] at hLow
    cases ha : lowerFieldExpr fEnv a with
    | none => simp [ha] at hLow
    | some fa =>
      cases hb : lowerFieldExpr fEnv b with
      | none => simp [ha, hb] at hLow
      | some fb =>
        simp only [ha, hb, Option.some.injEq] at hLow; subst hLow
        rcases lowerFieldExpr_sound envBase valEnv wEnv fEnv hEnv a fa ha with ⟨hWa, hIa, hEa⟩
        rcases lowerFieldExpr_sound envBase valEnv wEnv fEnv hEnv b fb hb with ⟨hWb, hIb, hEb⟩
        exact ⟨⟨hWa, hWb⟩, (fun id hid => by simp only [FExpr.usesVar, Bool.or_eq_true] at hid; exact hid.elim (hIa id) (hIb id)),
          by simp [evalWrelaFieldExpr, hEa, hEb, FExpr.eval, FBinOp.eval]⟩
  | .sub a b, fe, hLow => by
    simp only [lowerFieldExpr] at hLow
    cases ha : lowerFieldExpr fEnv a with
    | none => simp [ha] at hLow
    | some fa =>
      cases hb : lowerFieldExpr fEnv b with
      | none => simp [ha, hb] at hLow
      | some fb =>
        simp only [ha, hb, Option.some.injEq] at hLow; subst hLow
        rcases lowerFieldExpr_sound envBase valEnv wEnv fEnv hEnv a fa ha with ⟨hWa, hIa, hEa⟩
        rcases lowerFieldExpr_sound envBase valEnv wEnv fEnv hEnv b fb hb with ⟨hWb, hIb, hEb⟩
        exact ⟨⟨hWa, hWb⟩, (fun id hid => by simp only [FExpr.usesVar, Bool.or_eq_true] at hid; exact hid.elim (hIa id) (hIb id)),
          by simp [evalWrelaFieldExpr, hEa, hEb, FExpr.eval, FBinOp.eval]⟩
  | .mul a b, fe, hLow => by
    simp only [lowerFieldExpr] at hLow
    cases ha : lowerFieldExpr fEnv a with
    | none => simp [ha] at hLow
    | some fa =>
      cases hb : lowerFieldExpr fEnv b with
      | none => simp [ha, hb] at hLow
      | some fb =>
        simp only [ha, hb, Option.some.injEq] at hLow; subst hLow
        rcases lowerFieldExpr_sound envBase valEnv wEnv fEnv hEnv a fa ha with ⟨hWa, hIa, hEa⟩
        rcases lowerFieldExpr_sound envBase valEnv wEnv fEnv hEnv b fb hb with ⟨hWb, hIb, hEb⟩
        exact ⟨⟨hWa, hWb⟩, (fun id hid => by simp only [FExpr.usesVar, Bool.or_eq_true] at hid; exact hid.elim (hIa id) (hIb id)),
          by simp [evalWrelaFieldExpr, hEa, hEb, FExpr.eval, FBinOp.eval]⟩
  | .minExpr a b, fe, hLow => by
    simp only [lowerFieldExpr] at hLow
    cases ha : lowerFieldExpr fEnv a with
    | none => simp [ha] at hLow
    | some fa =>
      cases hb : lowerFieldExpr fEnv b with
      | none => simp [ha, hb] at hLow
      | some fb =>
        simp only [ha, hb, Option.some.injEq] at hLow; subst hLow
        rcases lowerFieldExpr_sound envBase valEnv wEnv fEnv hEnv a fa ha with ⟨hWa, hIa, hEa⟩
        rcases lowerFieldExpr_sound envBase valEnv wEnv fEnv hEnv b fb hb with ⟨hWb, hIb, hEb⟩
        exact ⟨⟨hWa, hWb⟩, (fun id hid => by simp only [FExpr.usesVar, Bool.or_eq_true] at hid; exact hid.elim (hIa id) (hIb id)),
          by simp [evalWrelaFieldExpr, hEa, hEb, FExpr.eval, FBinOp.eval]⟩
  | .callFn _ _ _ _, _, hLow | .litI32 _, _, hLow | .vec3Lit _ _ _, _, hLow
  | .fieldGet _ _, _, hLow | .structLit _ _, _, hLow | .rawSdfCall _ _, _, hLow
  | .regionLd _ _ _, _, hLow => by simp [lowerFieldExpr] at hLow

theorem lowerFieldExpr_complete (envBase : BitVec 32) (valEnv : Nat → BitVec 32)
    (wEnv : List (String × BitVec 32)) (fEnv : List (String × FExpr))
    (hEnv : FEnvMatch envBase valEnv wEnv fEnv) :
    ∀ (e : WrelaExpr) (v : BitVec 32),
      evalWrelaFieldExpr wEnv e = some v →
      ∃ fe, lowerFieldExpr fEnv e = some fe ∧ fe.eval envBase valEnv = v
  | .litF32 bits, v, hEv => by
    simp only [evalWrelaFieldExpr, Option.some.injEq] at hEv; subst hEv
    exact ⟨.lit (f32ToF12Bits bits), rfl, rfl⟩
  | .var nm, v, hEv => (hEnv nm).1 v hEv
  | .add a b, v, hEv => by
    simp only [evalWrelaFieldExpr] at hEv
    cases ha : evalWrelaFieldExpr wEnv a with
    | none => simp [ha] at hEv
    | some va =>
      cases hb : evalWrelaFieldExpr wEnv b with
      | none => simp [ha, hb] at hEv
      | some vb =>
        simp only [ha, hb, Option.some.injEq] at hEv; subst hEv
        rcases lowerFieldExpr_complete envBase valEnv wEnv fEnv hEnv a va ha with ⟨fa, hfa, hEa⟩
        rcases lowerFieldExpr_complete envBase valEnv wEnv fEnv hEnv b vb hb with ⟨fb, hfb, hEb⟩
        exact ⟨.bin .add fa fb, by simp [lowerFieldExpr, hfa, hfb], by simp [FExpr.eval, FBinOp.eval, hEa, hEb]⟩
  | .sub a b, v, hEv => by
    simp only [evalWrelaFieldExpr] at hEv
    cases ha : evalWrelaFieldExpr wEnv a with
    | none => simp [ha] at hEv
    | some va =>
      cases hb : evalWrelaFieldExpr wEnv b with
      | none => simp [ha, hb] at hEv
      | some vb =>
        simp only [ha, hb, Option.some.injEq] at hEv; subst hEv
        rcases lowerFieldExpr_complete envBase valEnv wEnv fEnv hEnv a va ha with ⟨fa, hfa, hEa⟩
        rcases lowerFieldExpr_complete envBase valEnv wEnv fEnv hEnv b vb hb with ⟨fb, hfb, hEb⟩
        exact ⟨.bin .sub fa fb, by simp [lowerFieldExpr, hfa, hfb], by simp [FExpr.eval, FBinOp.eval, hEa, hEb]⟩
  | .mul a b, v, hEv => by
    simp only [evalWrelaFieldExpr] at hEv
    cases ha : evalWrelaFieldExpr wEnv a with
    | none => simp [ha] at hEv
    | some va =>
      cases hb : evalWrelaFieldExpr wEnv b with
      | none => simp [ha, hb] at hEv
      | some vb =>
        simp only [ha, hb, Option.some.injEq] at hEv; subst hEv
        rcases lowerFieldExpr_complete envBase valEnv wEnv fEnv hEnv a va ha with ⟨fa, hfa, hEa⟩
        rcases lowerFieldExpr_complete envBase valEnv wEnv fEnv hEnv b vb hb with ⟨fb, hfb, hEb⟩
        exact ⟨.bin .mul fa fb, by simp [lowerFieldExpr, hfa, hfb], by simp [FExpr.eval, FBinOp.eval, hEa, hEb]⟩
  | .minExpr a b, v, hEv => by
    simp only [evalWrelaFieldExpr] at hEv
    cases ha : evalWrelaFieldExpr wEnv a with
    | none => simp [ha] at hEv
    | some va =>
      cases hb : evalWrelaFieldExpr wEnv b with
      | none => simp [ha, hb] at hEv
      | some vb =>
        simp only [ha, hb, Option.some.injEq] at hEv; subst hEv
        rcases lowerFieldExpr_complete envBase valEnv wEnv fEnv hEnv a va ha with ⟨fa, hfa, hEa⟩
        rcases lowerFieldExpr_complete envBase valEnv wEnv fEnv hEnv b vb hb with ⟨fb, hfb, hEb⟩
        exact ⟨.bin .min fa fb, by simp [lowerFieldExpr, hfa, hfb], by simp [FExpr.eval, FBinOp.eval, hEa, hEb]⟩
  | .callFn _ _ _ _, _, hEv | .litI32 _, _, hEv | .vec3Lit _ _ _, _, hEv
  | .fieldGet _ _, _, hEv | .structLit _ _, _, hEv | .rawSdfCall _ _, _, hEv
  | .regionLd _ _ _, _, hEv => by simp [evalWrelaFieldExpr] at hEv

theorem lowerFieldExpr_usesVar_lt (fEnv : List (String × FExpr)) (bound : Nat)
    (hFEnvIds : ∀ p ∈ fEnv, ∀ id, p.2.usesVar id = true → id < bound) :
    ∀ (e : WrelaExpr) (fe : FExpr), lowerFieldExpr fEnv e = some fe →
      ∀ id, fe.usesVar id = true → id < bound
  | .litF32 _, fe, hr => by simp [lowerFieldExpr] at hr; subst hr; intro _ h; cases h
  | .var x, fe, hr => by
    intro id hid
    have hIn : (x, fe) ∈ fEnv := by
      clear hFEnvIds
      induction fEnv with
      | nil => cases hr
      | cons hd tl iht =>
        change (if hd.1 == x then some hd.2 else _) = some fe at hr
        split at hr
        · rename_i hq; simp only [Option.some.injEq] at hr; subst hr
          have : hd.1 = x := beq_iff_eq.mp hq
          rw [← this]; exact List.mem_cons_self ..
        · exact List.mem_cons_of_mem _ (iht hr)
    exact hFEnvIds (x, fe) hIn id hid
  | .add a b, fe, hr => by
    simp only [lowerFieldExpr] at hr
    cases ha : lowerFieldExpr fEnv a <;> cases hb : lowerFieldExpr fEnv b <;> simp [ha, hb] at hr
    subst hr; intro id hid; simp only [FExpr.usesVar, Bool.or_eq_true] at hid
    exact hid.elim (lowerFieldExpr_usesVar_lt fEnv bound hFEnvIds a _ ha id)
      (lowerFieldExpr_usesVar_lt fEnv bound hFEnvIds b _ hb id)
  | .sub a b, fe, hr => by
    simp only [lowerFieldExpr] at hr
    cases ha : lowerFieldExpr fEnv a <;> cases hb : lowerFieldExpr fEnv b <;> simp [ha, hb] at hr
    subst hr; intro id hid; simp only [FExpr.usesVar, Bool.or_eq_true] at hid
    exact hid.elim (lowerFieldExpr_usesVar_lt fEnv bound hFEnvIds a _ ha id)
      (lowerFieldExpr_usesVar_lt fEnv bound hFEnvIds b _ hb id)
  | .mul a b, fe, hr => by
    simp only [lowerFieldExpr] at hr
    cases ha : lowerFieldExpr fEnv a <;> cases hb : lowerFieldExpr fEnv b <;> simp [ha, hb] at hr
    subst hr; intro id hid; simp only [FExpr.usesVar, Bool.or_eq_true] at hid
    exact hid.elim (lowerFieldExpr_usesVar_lt fEnv bound hFEnvIds a _ ha id)
      (lowerFieldExpr_usesVar_lt fEnv bound hFEnvIds b _ hb id)
  | .minExpr a b, fe, hr => by
    simp only [lowerFieldExpr] at hr
    cases ha : lowerFieldExpr fEnv a <;> cases hb : lowerFieldExpr fEnv b <;> simp [ha, hb] at hr
    subst hr; intro id hid; simp only [FExpr.usesVar, Bool.or_eq_true] at hid
    exact hid.elim (lowerFieldExpr_usesVar_lt fEnv bound hFEnvIds a _ ha id)
      (lowerFieldExpr_usesVar_lt fEnv bound hFEnvIds b _ hb id)
  | .callFn _ _ _ _, _, hr | .litI32 _, _, hr | .vec3Lit _ _ _, _, hr
  | .fieldGet _ _, _, hr | .structLit _ _, _, hr | .rawSdfCall _ _, _, hr
  | .regionLd _ _ _, _, hr => by simp [lowerFieldExpr] at hr

theorem lowerFieldStmtsAux_sound (envBase : BitVec 32)
    (stmts : List WrelaStmt) (wEnv : List (String × BitVec 32)) (fEnv : List (String × FExpr))
    (nextId : Nat) (defsAcc : List (Nat × FExpr)) (valAcc : Nat → BitVec 32)
    (defs : List (Nat × FExpr)) (ret : FExpr)
    (hBound : nextId + stmts.length ≤ 100)
    (hEnv : FEnvMatch envBase valAcc wEnv fEnv)
    (hFEnvIds : ∀ p ∈ fEnv, ∀ id, p.2.usesVar id = true → id < nextId)
    (hAccIds : ∀ d ∈ defsAcc, d.1 < nextId ∧ (∀ id, d.2.usesVar id = true → id < nextId))
    (hAccGood : DefsGood envBase valAcc defsAcc)
    (hLow : lowerFieldStmtsAux fEnv nextId defsAcc stmts = some (defs, ret)) :
    ∃ valEnv : Nat → BitVec 32,
      DefsGood envBase valEnv defs ∧
      ret.wf ∧ (∀ id, ret.usesVar id = true → id < 8888) ∧
      evalWrelaFieldStmts wEnv stmts = some (wgslCanonicalizeZero32 (ret.eval envBase valEnv)) := by
  induction stmts generalizing wEnv fEnv nextId defsAcc valAcc with
  | nil => simp [lowerFieldStmtsAux] at hLow
  | cons s rest ih =>
    cases s with
    | letBind nm ty rhs =>
      cases ty with
      | tF32 =>
        simp only [lowerFieldStmtsAux] at hLow
        cases hr : lowerFieldExpr fEnv rhs with
        | none => simp [hr] at hLow
        | some fr =>
          simp only [hr] at hLow
          rcases lowerFieldExpr_sound envBase valAcc wEnv fEnv hEnv rhs fr hr with ⟨hFrWf, hFrNo, hEvRhs⟩
          have hFrIds : ∀ id, fr.usesVar id = true → id < nextId :=
            lowerFieldExpr_usesVar_lt fEnv nextId hFEnvIds rhs fr hr
          let vr := fr.eval envBase valAcc
          let valAcc' : Nat → BitVec 32 := fun k => if k == nextId then vr else valAcc k
          have hFrEvalEq : fr.eval envBase valAcc' = vr := by
            apply FExpr.eval_congr; intro id hid
            have hNe : id ≠ nextId := by have := hFrIds id hid; omega
            simp only [valAcc', beq_false_of_ne hNe, Bool.false_eq_true, ↓reduceIte]
          have hEnv' : FEnvMatch envBase valAcc' ((nm, vr) :: wEnv) ((nm, .lvar nextId) :: fEnv) := by
            intro x
            by_cases hEq : x = nm
            · subst hEq
              constructor
              · intro v hv
                change (if x == x then some vr else _) = some v at hv
                simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hv; subst hv
                refine ⟨.lvar nextId, ?_, by simp [FExpr.eval, valAcc']⟩
                change (if x == x then some (FExpr.lvar nextId) else _) = some (FExpr.lvar nextId); simp
              · intro fe hfe
                change (if x == x then some (FExpr.lvar nextId) else _) = some fe at hfe
                simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hfe; subst hfe
                refine ⟨by simp [FExpr.wf]; omega,
                  (fun id hid => by simp only [FExpr.usesVar, beq_iff_eq] at hid; omega),
                  vr, ?_, by simp [FExpr.eval, valAcc']⟩
                change (if x == x then some vr else _) = some vr; simp
            · have hNe : (nm == x) = false := beq_false_of_ne (Ne.symm hEq)
              have hFExt : ∀ fe, lowerFieldExpr fEnv (.var x) = some fe → fe.eval envBase valAcc' = fe.eval envBase valAcc := by
                intro fe hfe
                apply FExpr.eval_congr; intro id hid
                have hLt := lowerFieldExpr_usesVar_lt fEnv nextId hFEnvIds (.var x) fe hfe id hid
                simp only [valAcc', beq_false_of_ne (by omega : id ≠ nextId), Bool.false_eq_true, ↓reduceIte]
              constructor
              · intro v hv
                change (if nm == x then some vr else evalWrelaFieldExpr wEnv (.var x)) = some v at hv
                simp only [hNe, Bool.false_eq_true, ↓reduceIte] at hv
                rcases (hEnv x).1 v hv with ⟨fe, hfe, hEvFe⟩
                refine ⟨fe, ?_, by rw [hFExt fe hfe, hEvFe]⟩
                change (if nm == x then some (.lvar nextId) else lowerFieldExpr fEnv (.var x)) = some fe
                simp [hNe, hfe]
              · intro fe hfe
                change (if nm == x then some (.lvar nextId) else lowerFieldExpr fEnv (.var x)) = some fe at hfe
                simp only [hNe, Bool.false_eq_true, ↓reduceIte] at hfe
                rcases (hEnv x).2 fe hfe with ⟨hW, hN, v, hv, hEvFe⟩
                refine ⟨hW, hN, v, ?_, by rw [hFExt fe hfe, hEvFe]⟩
                change (if nm == x then some vr else evalWrelaFieldExpr wEnv (.var x)) = some v
                simp [hNe, hv]
          have hFEnvIds' : ∀ p ∈ ((nm, .lvar nextId) :: fEnv), ∀ id, p.2.usesVar id = true → id < nextId + 1 := by
            intro p hp id hid
            rcases List.mem_cons.mp hp with rfl | hp'
            · simp only [FExpr.usesVar, beq_iff_eq] at hid; omega
            · have := hFEnvIds p hp' id hid; omega
          have hAccIds' : ∀ d ∈ (defsAcc ++ [(nextId, fr)]), d.1 < nextId + 1 ∧ (∀ id, d.2.usesVar id = true → id < nextId + 1) := by
            intro d hd; rcases List.mem_append.mp hd with hd | hd
            · rcases hAccIds d hd with ⟨h1, h2⟩; exact ⟨by omega, fun id hid => by have := h2 id hid; omega⟩
            · simp only [List.mem_singleton] at hd; subst hd
              exact ⟨by omega, fun id hid => by have := hFrIds id hid; omega⟩
          have hAccGood' : DefsGood envBase valAcc' (defsAcc ++ [(nextId, fr)]) := by
            intro d hd; rcases List.mem_append.mp hd with hd | hd
            · rcases hAccGood d hd with ⟨h1, h2, h3, h4⟩
              rcases hAccIds d hd with ⟨hLtId, hLtUses⟩
              have hNe : d.1 ≠ nextId := by omega
              have hEvEq : d.2.eval envBase valAcc' = d.2.eval envBase valAcc := by
                apply FExpr.eval_congr; intro id hid
                have := hLtUses id hid
                simp only [valAcc', beq_false_of_ne (by omega : id ≠ nextId), Bool.false_eq_true, ↓reduceIte]
              exact ⟨h1, h2, h3, by simp only [valAcc', beq_false_of_ne hNe, Bool.false_eq_true, ↓reduceIte]; rw [hEvEq, h4]⟩
            · simp only [List.mem_singleton] at hd; subst hd
              exact ⟨by omega, hFrWf, hFrNo, by
                dsimp only; rw [hFrEvalEq]; simp only [valAcc', beq_self_eq_true, ↓reduceIte]⟩
          rcases ih ((nm, vr) :: wEnv) ((nm, .lvar nextId) :: fEnv) (nextId + 1) (defsAcc ++ [(nextId, fr)]) valAcc'
            (by simp at hBound; omega) hEnv' hFEnvIds' hAccIds' hAccGood' hLow with
            ⟨valEnv, hDGood, hRWf, hRNo, hEvRest⟩
          exact ⟨valEnv, hDGood, hRWf, hRNo, by simp only [evalWrelaFieldStmts, hEvRhs]; exact hEvRest⟩
      | tI64 | tI32 | tVec3 | tVec4 | tBool | tStruct _ => simp [lowerFieldStmtsAux] at hLow
    | retExpr val =>
      simp only [lowerFieldStmtsAux] at hLow
      cases hv : lowerFieldExpr fEnv val with
      | none => simp [hv] at hLow
      | some fv =>
        simp only [hv, Option.some.injEq, Prod.mk.injEq] at hLow
        rcases hLow with ⟨rfl, rfl⟩
        rcases lowerFieldExpr_sound envBase valAcc wEnv fEnv hEnv val fv hv with ⟨hWf, hNo, hEvV⟩
        exact ⟨valAcc, hAccGood, hWf, hNo, by simp [evalWrelaFieldStmts, hEvV]⟩
    | regionSt _ _ _ | forRange _ _ _ | uiCommit _ _ => simp [lowerFieldStmtsAux] at hLow

def zipParamEnvLocal (envBase : BitVec 32) (idx : Nat) : List (String × WrelaTy) → List (String × BitVec 32)
  | [] => []
  | (nm, _) :: rest => (nm, envBase + BitVec.ofNat 32 idx) :: zipParamEnvLocal envBase (idx + 1) rest

theorem zipParam_FEnvMatch (envBase : BitVec 32) (valEnv : Nat → BitVec 32)
    (params : List (String × WrelaTy)) (idx : Nat) (hIdx : idx + params.length ≤ 100) :
    FEnvMatch envBase valEnv (zipParamEnvLocal envBase idx params) (zipParamFEnv idx params) := by
  induction params generalizing idx with
  | nil =>
    intro nm; exact ⟨(fun _ h => by cases h), (fun _ h => by cases h)⟩
  | cons p rest ih =>
    rcases p with ⟨pnm, pty⟩
    intro nm
    by_cases hEq : nm = pnm
    · subst hEq
      constructor
      · intro v hv
        change (if nm == nm then some (envBase + BitVec.ofNat 32 idx) else _) = some v at hv
        simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hv; subst hv
        refine ⟨.param idx, ?_, rfl⟩
        change (if nm == nm then some (FExpr.param idx) else _) = some (FExpr.param idx); simp
      · intro fe hfe
        change (if nm == nm then some (FExpr.param idx) else _) = some fe at hfe
        simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hfe; subst hfe
        refine ⟨by simp [FExpr.wf]; omega, (fun _ h => by cases h), envBase + BitVec.ofNat 32 idx, ?_, rfl⟩
        change (if nm == nm then some (envBase + BitVec.ofNat 32 idx) else _) = some (envBase + BitVec.ofNat 32 idx); simp
    · have hNe : (pnm == nm) = false := beq_false_of_ne (Ne.symm hEq)
      have hRest := ih (idx + 1) (by simp at hIdx; omega) nm
      constructor
      · intro v hv
        change (if pnm == nm then _ else evalWrelaFieldExpr (zipParamEnvLocal envBase (idx + 1) rest) (.var nm)) = some v at hv
        simp only [hNe, Bool.false_eq_true, ↓reduceIte] at hv
        rcases hRest.1 v hv with ⟨fe, hfe, hEv⟩
        refine ⟨fe, ?_, hEv⟩
        change (if pnm == nm then _ else lowerFieldExpr (zipParamFEnv (idx + 1) rest) (.var nm)) = some fe
        simp [hNe, hfe]
      · intro fe hfe
        change (if pnm == nm then _ else lowerFieldExpr (zipParamFEnv (idx + 1) rest) (.var nm)) = some fe at hfe
        simp only [hNe, Bool.false_eq_true, ↓reduceIte] at hfe
        rcases hRest.2 fe hfe with ⟨hW, hN, v, hv, hEv⟩
        refine ⟨hW, hN, v, ?_, hEv⟩
        change (if pnm == nm then _ else evalWrelaFieldExpr (zipParamEnvLocal envBase (idx + 1) rest) (.var nm)) = some v
        simp [hNe, hv]

theorem zipParamFEnv_no_lvar (params : List (String × WrelaTy)) (idx : Nat) :
    ∀ p ∈ zipParamFEnv idx params, ∀ id, p.2.usesVar id = true → id < 0 := by
  induction params generalizing idx with
  | nil => intro _ h; cases h
  | cons hd tl ih =>
    intro p hp id hid
    rcases List.mem_cons.mp hp with rfl | hp'
    · cases hid
    · exact ih (idx + 1) p hp' id hid

theorem tryCompilePureFieldFn_sound_and_valid
    (envBase : BitVec 32) (fn : WrelaFnDecl) (ws : List (BitVec 32))
    (hComp : tryCompilePureFieldFn fn = some ws) :
    2 ≤ ws.length ∧ ws.length ≤ maxTraceVmProgOps ∧
    (∀ w ∈ ws, SafeFieldWord w) ∧
    (evalFluxV2GeomStreamAt envBase ws).isSome = true ∧
    (∀ fieldOut, evalWrelaFieldStmts (zipParamEnvLocal envBase 0 fn.params) fn.body = some fieldOut →
      evalFluxV2GeomStreamAt envBase ws = some fieldOut) := by
  unfold tryCompilePureFieldFn at hComp
  split at hComp
  · rename_i hBnd
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hBnd
    cases hLow : lowerFieldStmtsAux (zipParamFEnv 0 fn.params) 0 [] fn.body with
    | none => rw [hLow] at hComp; cases hComp
    | some p =>
      rcases p with ⟨defs, ret⟩
      rw [hLow] at hComp; dsimp only at hComp
      split at hComp
      · rcases lowerFieldStmtsAux_sound envBase fn.body (zipParamEnvLocal envBase 0 fn.params)
          (zipParamFEnv 0 fn.params) 0 [] (fun _ => 0#32) defs ret (by omega)
          (zipParam_FEnvMatch envBase (fun _ => 0#32) fn.params 0 (by omega))
          (zipParamFEnv_no_lvar fn.params 0) (fun _ h => by cases h) (fun _ h => by cases h)
          hLow with ⟨valEnv, hDGood, hRWf, hRNo, hEvStmts⟩
        rcases compileNormalizedField_sound envBase valEnv defs ret ws hDGood hRWf hRNo hComp with
          ⟨hLenGe2, hLenLe, hSafe, hEvFlux⟩
        refine ⟨hLenGe2, hLenLe, hSafe, by rw [hEvFlux]; rfl, fun fieldOut hOut => ?_⟩
        rw [hEvStmts, Option.some.injEq] at hOut
        rw [hEvFlux, hOut]
      · cases hComp
  · cases hComp

end Wrela.Proof.Epoch2.LowerGpuFieldTop
