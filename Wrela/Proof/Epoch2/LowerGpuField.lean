/-
Epoch 2 Pure Algebraic `field fn` → `FluxV2` Full Compiler Soundness & Validity Proofs
(`Wrela.Proof.Epoch2.LowerGpuField`).

Proves (with zero `sorry` and zero custom axioms) full operational soundness and word-validity of:
- `compileDefsPrefix`, `recomputeVar`, `compileRetWithMissing`, `hoistSubtrees`,
  `materializeOutside`, `compileWithHoist`, `compileWithVictim`, `compileNormalizedFieldRaw`,
  `compileNormalizedField`, `lowerFieldExpr`, `lowerFieldStmtsAux`, and `tryCompilePureFieldFn`.
-/

import Wrela.Impl.Frontend.LowerV2
import Wrela.Proof.Epoch2.LowerGpuWords

namespace Wrela.Proof.Epoch2.LowerGpuField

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

private theorem min_self_bv (v : BitVec 32) : FBinOp.min.eval v v = v := by
  simp [FBinOp.eval]

theorem allRegs_nodup : ([0, 1, 2, 3, 4, 5, 6, 7] : List Nat).Nodup := by decide
theorem allRegs_lt8 : ∀ r ∈ ([0, 1, 2, 3, 4, 5, 6, 7] : List Nat), r < 8 := by decide

/-- Well-formed DAG invariant for `defs` with IDs `< 8888` and exact values under `valEnv`. -/
def DefsGood (envBase : BitVec 32) (valEnv : Nat → BitVec 32) (defs : List (Nat × FExpr)) : Prop :=
  ∀ d ∈ defs, d.1 < 8888 ∧ d.2.wf ∧ (∀ id, d.2.usesVar id = true → id < 8888) ∧ valEnv d.1 = d.2.eval envBase valEnv

theorem compileDefsPrefix_sound
    (envBase : BitVec 32) (valEnv : Nat → BitVec 32)
    (defs : List (Nat × FExpr)) (live liveF : List (Nat × Nat)) (avail availF : List Nat) (ws : List (BitVec 32))
    (hLiveLt : ∀ p ∈ live, p.2 < 8)
    (hLiveNodup : (live.map Prod.snd).Nodup)
    (hAvailLt : ∀ r ∈ avail, r < 8)
    (hAvailNodup : avail.Nodup)
    (hDisj : ∀ p ∈ live, p.2 ∉ avail)
    (hDefsWf : ∀ d ∈ defs, d.2.wf)
    (hDefsVal : ∀ d ∈ defs, valEnv d.1 = d.2.eval envBase valEnv)
    (hComp : compileDefsPrefix live avail defs = some (liveF, availF, ws)) :
    (∀ p ∈ liveF, p.2 < 8) ∧
    (liveF.map Prod.snd).Nodup ∧
    (∀ r ∈ availF, r < 8) ∧
    availF.Nodup ∧
    (∀ p ∈ liveF, p.2 ∉ availF) ∧
    (∀ r, r ∈ availF → r ∈ avail) ∧
    (∀ w ∈ ws, SafeFieldWord w) ∧
    (∀ st : FluxGeomEvalState, RegsMatch valEnv live st.regs →
      let st' := ws.foldl (stepFluxGeomWord envBase) st
      st'.outVal = st.outVal ∧
      RegsMatch valEnv liveF st'.regs ∧
      (∀ k, k ∉ avail → st'.regs k = st.regs k)) := by
  induction defs generalizing live avail ws with
  | nil =>
    simp only [compileDefsPrefix, Option.some.injEq, Prod.mk.injEq] at hComp
    rcases hComp with ⟨rfl, rfl, rfl⟩
    exact ⟨hLiveLt, hLiveNodup, hAvailLt, hAvailNodup, hDisj, (fun _ h => h),
      (fun _ h => by cases h), (fun st hR => ⟨rfl, hR, fun _ _ => rfl⟩)⟩
  | cons d rest ih =>
    rcases d with ⟨id, rhs⟩
    cases avail with
    | nil => simp [compileDefsPrefix] at hComp
    | cons dst restAvail =>
      simp only [compileDefsPrefix] at hComp
      cases hNC : compileNoClobber live (dst :: restAvail) rhs with
      | none => rw [hNC] at hComp; cases hComp
      | some pr =>
        rcases pr with ⟨r, w1⟩
        rw [hNC] at hComp; dsimp only at hComp
        let rDef := if w1.isEmpty then dst else r
        let wDef := if w1.isEmpty then [mkBin4 .min dst r r] else w1
        let live' := (id, rDef) :: live
        let avail' := (dst :: restAvail).filter (· != rDef)
        have hComp' : (match compileDefsPrefix live' avail' rest with
            | none => none
            | some (liveF, availF, wRest) => some (liveF, availF, wDef ++ wRest)) = some (liveF, availF, ws) := by
          cases hEmp : w1.isEmpty <;> (dsimp only [rDef, wDef, live', avail']; simp only [hEmp, Bool.false_eq_true, ↓reduceIte] at hComp ⊢; exact hComp)
        cases hRest : compileDefsPrefix live' avail' rest with
        | none => rw [hRest] at hComp'; cases hComp'
        | some pf =>
          rcases pf with ⟨lF, aF, wRest⟩
          rw [hRest] at hComp'
          simp only [Option.some.injEq, Prod.mk.injEq] at hComp'
          rcases hComp' with ⟨rfl, rfl, rfl⟩
          have hdLt : dst < 8 := hAvailLt dst (List.mem_cons_self ..)
          rcases compileNoClobber_sound envBase valEnv live (dst :: restAvail) rhs r w1
            hLiveLt hAvailLt hAvailNodup hDisj (hDefsWf (id, rhs) (List.mem_cons_self ..)) hNC with
            ⟨hrLt, _, hrInAvail, hSafe1, hEval1⟩
          have hRDefInAvail : rDef ∈ dst :: restAvail := by
            dsimp only [rDef]
            cases hEmp : w1.isEmpty
            · exact hrInAvail (by intro h; subst h; simp at hEmp)
            · exact List.mem_cons_self ..
          have hRDefLt : rDef < 8 := hAvailLt rDef hRDefInAvail
          have hLive'Lt : ∀ p ∈ live', p.2 < 8 := by
            intro p hp; rcases List.mem_cons.mp hp with rfl | hp'
            · exact hRDefLt
            · exact hLiveLt p hp'
          have hLive'Nodup : (live'.map Prod.snd).Nodup := by
            simp only [live', List.map_cons]
            refine List.nodup_cons.mpr ⟨fun hm => ?_, hLiveNodup⟩
            rcases List.mem_map.mp hm with ⟨q, hq, hEq⟩
            exact hDisj q hq (hEq ▸ hRDefInAvail)
          have hAvail'Lt : ∀ f ∈ avail', f < 8 := fun f hf => hAvailLt f (List.mem_filter.mp hf).1
          have hAvail'Nodup : avail'.Nodup := nodup_filter _ hAvailNodup
          have hDisj' : ∀ p ∈ live', p.2 ∉ avail' := by
            intro p hp hm
            rcases List.mem_filter.mp hm with ⟨hmIn, hmNe⟩
            rcases List.mem_cons.mp hp with rfl | hp'
            · simp at hmNe
            · exact hDisj p hp' hmIn
          rcases ih live' avail' wRest hLive'Lt hLive'Nodup hAvail'Lt hAvail'Nodup hDisj'
            (fun x hx => hDefsWf x (List.mem_cons_of_mem _ hx))
            (fun x hx => hDefsVal x (List.mem_cons_of_mem _ hx)) hRest with
            ⟨hFLt, hFNodup, hFALt, hFANodup, hFDisj, hFAsub, hSafeRest, hEvRest⟩
          have hSafeDef : ∀ w ∈ wDef, SafeFieldWord w := by
            dsimp only [wDef]; split
            · intro w hw; simp at hw; subst hw; exact safe_mkBin4 .min dst r r
            · exact hSafe1
          refine ⟨hFLt, hFNodup, hFALt, hFANodup, hFDisj,
            (fun x hx => (List.mem_filter.mp (hFAsub x hx)).1), ?_, (fun st hRegs => ?_)⟩
          · intro w hw; rcases List.mem_append.mp hw with hw | hw
            · exact hSafeDef w hw
            · exact hSafeRest w hw
          · dsimp only
            rw [List.foldl_append]
            have hStepDef :
                let st1 := wDef.foldl (stepFluxGeomWord envBase) st
                st1.outVal = st.outVal ∧
                RegsMatch valEnv live' st1.regs ∧
                (∀ k, k ∉ (dst :: restAvail) → st1.regs k = st.regs k) := by
              rcases hEval1 st hRegs with ⟨hOut1, hVal1, hPres1⟩
              have hIdVal : valEnv id = rhs.eval envBase valEnv := hDefsVal (id, rhs) (List.mem_cons_self ..)
              cases hEmp : w1.isEmpty
              · dsimp only [wDef, rDef]; simp only [hEmp, Bool.false_eq_true, ↓reduceIte]
                refine ⟨hOut1, ?_, hPres1⟩
                intro p hp; rcases List.mem_cons.mp hp with rfl | hp'
                · refine ⟨?_, fun _ => by simp only [rDef, hEmp, Bool.false_eq_true, ↓reduceIte]; rw [hVal1, hIdVal]⟩
                  simp only [rDef, hEmp, Bool.false_eq_true, ↓reduceIte]; exact hrLt
                · exact ⟨(hRegs p hp').1, fun hlt => by rw [hPres1 p.2 (hDisj p hp'), (hRegs p hp').2 hlt]⟩
              · have hwNil : w1 = [] := List.isEmpty_iff.mp hEmp
                subst hwNil
                dsimp only [wDef, rDef]; simp only [List.isEmpty_nil, ↓reduceIte, List.foldl_cons, List.foldl_nil]
                simp only [List.foldl_nil] at hVal1
                rcases foldl_mkBin4_step envBase st .min dst r r hdLt hrLt hrLt with ⟨hOutD, hDstD, hPresD⟩
                refine ⟨hOutD, ?_, fun k hk => hPresD k (fun he => hk (he ▸ List.mem_cons_self ..))⟩
                intro p hp; rcases List.mem_cons.mp hp with rfl | hp'
                · exact ⟨hdLt, fun _ => by simp only [rDef, List.isEmpty_nil, ↓reduceIte]; rw [hDstD, min_self_bv, hVal1, hIdVal]⟩
                · have hNe : p.2 ≠ dst := fun he => hDisj p hp' (he ▸ List.mem_cons_self ..)
                  exact ⟨(hRegs p hp').1, fun hlt => by rw [hPresD p.2 hNe, (hRegs p hp').2 hlt]⟩
            rcases hStepDef with ⟨hOut1, hRegs1, hPres1⟩
            rcases hEvRest _ hRegs1 with ⟨hOut2, hRegs2, hPres2⟩
            refine ⟨by rw [hOut2, hOut1], hRegs2, fun k hk => ?_⟩
            have hkNot' : k ∉ avail' := fun hm => hk (List.mem_filter.mp hm).1
            rw [hPres2 k hkNot', hPres1 k hk]

theorem recomputeVar_sound
    (envBase : BitVec 32) (valEnv : Nat → BitVec 32)
    (defs : List (Nat × FExpr)) (victimId : Nat)
    (keep : List (Nat × Nat)) (free : List Nat) (r : Nat) (ws : List (BitVec 32))
    (hKeepLt : ∀ p ∈ keep, p.2 < 8)
    (hFreeLt : ∀ f ∈ free, f < 8)
    (hFreeNodup : free.Nodup)
    (hDisj : ∀ p ∈ keep, p.2 ∉ free)
    (hDefsWf : ∀ d ∈ defs, d.2.wf)
    (hDefsVal : ∀ d ∈ defs, valEnv d.1 = d.2.eval envBase valEnv)
    (hComp : recomputeVar defs victimId keep free = some (r, ws)) :
    r < 8 ∧
    (∀ w ∈ ws, SafeFieldWord w) ∧
    (∀ st : FluxGeomEvalState, RegsMatch valEnv keep st.regs →
      let st' := ws.foldl (stepFluxGeomWord envBase) st
      st'.outVal = st.outVal ∧
      st'.regs r = valEnv victimId ∧
      (∀ p ∈ keep, st'.regs p.2 = st.regs p.2)) := by
  unfold recomputeVar at hComp
  let needed := neededDefsFor defs victimId
  suffices hGo : ∀ (pending : List (Nat × FExpr)) (curTemp : List (Nat × Nat))
      (curFree : List Nat) (acc : List (BitVec 32)),
      (∀ d ∈ pending, d.2.wf) →
      (∀ d ∈ pending, valEnv d.1 = d.2.eval envBase valEnv) →
      PoolsValid keep curTemp curFree →
      recomputeVar.go victimId needed pending keep curTemp curFree acc = some (r, ws) →
      ∃ tail, ws = acc ++ tail ∧ r < 8 ∧ (∀ w ∈ tail, SafeFieldWord w) ∧
      (∀ st : FluxGeomEvalState, RegsMatch valEnv keep st.regs → RegsMatch valEnv curTemp st.regs →
        let st' := tail.foldl (stepFluxGeomWord envBase) st
        st'.outVal = st.outVal ∧
        st'.regs r = valEnv victimId ∧
        (∀ p ∈ keep, st'.regs p.2 = st.regs p.2)) by
    have hPool0 : PoolsValid keep [] free :=
      ⟨hKeepLt, (fun _ h => by cases h), hFreeLt, hFreeNodup, List.nodup_nil,
       (fun _ _ h => by cases h), hDisj, (fun _ h => by cases h)⟩
    rcases hGo defs [] free [] hDefsWf hDefsVal hPool0 hComp with ⟨tail, hEq, hrLt, hSafe, hEv⟩
    simp only [List.nil_append] at hEq; subst hEq
    exact ⟨hrLt, hSafe, fun st hK => hEv st hK (fun _ h => by cases h)⟩
  intro pending
  induction pending with
  | nil =>
    intro curTemp curFree acc _ _ _ hG
    unfold recomputeVar.go at hG; cases hG
  | cons d rest ih =>
    intro curTemp curFree acc hPWf hPVal hPool hG
    rcases d with ⟨id, rhs⟩
    unfold recomputeVar.go at hG
    split at hG
    · rename_i hIdEq
      have hEq : id = victimId := beq_iff_eq.mp hIdEq
      cases hCD : compileDestructive keep curTemp curFree rhs with
      | none => rw [hCD] at hG; cases hG
      | some pr =>
        rcases pr with ⟨r0, w0⟩
        rw [hCD] at hG
        simp only [Option.some.injEq, Prod.mk.injEq] at hG
        rcases hG with ⟨rfl, rfl⟩
        rcases compileDestructive_sound envBase valEnv rhs keep curTemp curFree r0 w0
          hPool (hPWf (id, rhs) (List.mem_cons_self ..)) hCD with ⟨hr0Lt, hSafe0, hEv0⟩
        refine ⟨w0, rfl, hr0Lt, hSafe0, fun st hK hT => ?_⟩
        rcases hEv0 st hK hT with ⟨hOut, hVal, hPres⟩
        have hIdVal : valEnv victimId = rhs.eval envBase valEnv :=
          hEq ▸ hPVal (id, rhs) (List.mem_cons_self ..)
        exact ⟨hOut, by rw [hVal, hIdVal], hPres⟩
    · split at hG
      · exact ih curTemp curFree acc
          (fun x hx => hPWf x (List.mem_cons_of_mem _ hx))
          (fun x hx => hPVal x (List.mem_cons_of_mem _ hx)) hPool hG
      · cases curFree with
        | nil => cases hG
        | cons dst restFree =>
          dsimp only at hG
          cases hNC : compileNoClobber (keep ++ curTemp) (dst :: restFree) rhs with
          | none => rw [hNC] at hG; cases hG
          | some pr =>
            rcases pr with ⟨r0, w0⟩
            rw [hNC] at hG; dsimp only at hG
            let rDef := if w0.isEmpty then dst else r0
            let wDef := if w0.isEmpty then [mkBin4 .min dst r0 r0] else w0
            let curTemp' := (id, rDef) :: curTemp
            let curFree' := (dst :: restFree).filter (· != rDef)
            have hG' : recomputeVar.go victimId needed rest keep curTemp' curFree' (acc ++ wDef) = some (r, ws) := by
              cases hEmp : w0.isEmpty <;> simpa [rDef, wDef, curTemp', curFree', hEmp] using hG
            have hdLt : dst < 8 := hPool.2.2.1 dst (List.mem_cons_self ..)
            have hLiveLt : ∀ p ∈ (keep ++ curTemp), p.2 < 8 := by
              intro p hp; rcases List.mem_append.mp hp with hp | hp
              · exact hPool.1 p hp
              · exact hPool.2.1 p hp
            have hDisjKT : ∀ p ∈ (keep ++ curTemp), p.2 ∉ (dst :: restFree) := by
              intro p hp; rcases List.mem_append.mp hp with hp | hp
              · exact hPool.2.2.2.2.2.2.1 p hp
              · exact hPool.2.2.2.2.2.2.2 p hp
            rcases compileNoClobber_sound envBase valEnv (keep ++ curTemp) (dst :: restFree) rhs r0 w0
              hLiveLt hPool.2.2.1 hPool.2.2.2.1 hDisjKT (hPWf (id, rhs) (List.mem_cons_self ..)) hNC with
              ⟨hr0Lt, _, hr0InFree, hSafe0, hEv0⟩
            have hRDefInFree : rDef ∈ dst :: restFree := by
              dsimp only [rDef]; cases hEmp : w0.isEmpty
              · exact hr0InFree (by intro h; subst h; simp at hEmp)
              · exact List.mem_cons_self ..
            have hRDefLt : rDef < 8 := hPool.2.2.1 rDef hRDefInFree
            have hPool' : PoolsValid keep curTemp' curFree' := by
              refine ⟨hPool.1, ?_, (fun f hf => hPool.2.2.1 f (List.mem_filter.mp hf).1),
                nodup_filter _ hPool.2.2.2.1, ?_, ?_, (fun p hp hm => hPool.2.2.2.2.2.2.1 p hp (List.mem_filter.mp hm).1), ?_⟩
              · intro p hp; rcases List.mem_cons.mp hp with rfl | hp'
                · exact hRDefLt
                · exact hPool.2.1 p hp'
              · simp only [curTemp', List.map_cons]
                refine List.nodup_cons.mpr ⟨fun hm => ?_, hPool.2.2.2.2.1⟩
                rcases List.mem_map.mp hm with ⟨q, hq, hEq⟩
                exact hPool.2.2.2.2.2.2.2 q hq (hEq ▸ hRDefInFree)
              · intro p hp hm
                simp only [curTemp', List.map_cons] at hm
                rcases List.mem_cons.mp hm with hEq | hm'
                · exact hPool.2.2.2.2.2.2.1 p hp (hEq ▸ hRDefInFree)
                · exact hPool.2.2.2.2.2.1 p hp hm'
              · intro p hp hm
                rcases List.mem_filter.mp hm with ⟨hmIn, hmNe⟩
                rcases List.mem_cons.mp hp with rfl | hp'
                · simp at hmNe
                · exact hPool.2.2.2.2.2.2.2 p hp' hmIn
            rcases ih curTemp' curFree' (acc ++ wDef)
              (fun x hx => hPWf x (List.mem_cons_of_mem _ hx))
              (fun x hx => hPVal x (List.mem_cons_of_mem _ hx)) hPool' hG' with
              ⟨tailRest, hEqWs, hrLt, hSafeRest, hEvRest⟩
            have hSafeDef : ∀ w ∈ wDef, SafeFieldWord w := by
              dsimp only [wDef]; split
              · intro w hw; simp at hw; subst hw; exact safe_mkBin4 .min dst r0 r0
              · exact hSafe0
            refine ⟨wDef ++ tailRest, by rw [hEqWs, List.append_assoc], hrLt, ?_, fun st hK hT => ?_⟩
            · intro w hw; rcases List.mem_append.mp hw with hw | hw
              · exact hSafeDef w hw
              · exact hSafeRest w hw
            · dsimp only
              rw [List.foldl_append]
              have hAllKT : RegsMatch valEnv (keep ++ curTemp) st.regs := by
                intro p hp; rcases List.mem_append.mp hp with hp | hp
                · exact hK p hp
                · exact hT p hp
              have hStepDef :
                  let st1 := wDef.foldl (stepFluxGeomWord envBase) st
                  st1.outVal = st.outVal ∧
                  RegsMatch valEnv keep st1.regs ∧
                  RegsMatch valEnv curTemp' st1.regs ∧
                  (∀ p ∈ keep, st1.regs p.2 = st.regs p.2) := by
                rcases hEv0 st hAllKT with ⟨hOut0, hVal0, hPres0⟩
                have hIdVal : valEnv id = rhs.eval envBase valEnv := hPVal (id, rhs) (List.mem_cons_self ..)
                cases hEmp : w0.isEmpty
                · dsimp only [wDef, rDef]; simp only [hEmp, Bool.false_eq_true, ↓reduceIte]
                  refine ⟨hOut0, ?_, ?_, fun p hp => hPres0 p.2 (hPool.2.2.2.2.2.2.1 p hp)⟩
                  · intro p hp
                    exact ⟨(hK p hp).1, fun hlt => by rw [hPres0 p.2 (hPool.2.2.2.2.2.2.1 p hp), (hK p hp).2 hlt]⟩
                  · intro p hp; rcases List.mem_cons.mp hp with rfl | hp'
                    · refine ⟨?_, fun _ => by simp only [rDef, hEmp, Bool.false_eq_true, ↓reduceIte]; rw [hVal0, hIdVal]⟩
                      simp only [rDef, hEmp, Bool.false_eq_true, ↓reduceIte]; exact hr0Lt
                    · exact ⟨(hT p hp').1, fun hlt => by rw [hPres0 p.2 (hPool.2.2.2.2.2.2.2 p hp'), (hT p hp').2 hlt]⟩
                · have hwNil : w0 = [] := List.isEmpty_iff.mp hEmp
                  subst hwNil
                  dsimp only [wDef, rDef]; simp only [List.isEmpty_nil, ↓reduceIte, List.foldl_cons, List.foldl_nil]
                  simp only [List.foldl_nil] at hVal0
                  rcases foldl_mkBin4_step envBase st .min dst r0 r0 hdLt hr0Lt hr0Lt with ⟨hOutD, hDstD, hPresD⟩
                  refine ⟨hOutD, ?_, ?_, fun p hp => hPresD p.2 (fun he => hPool.2.2.2.2.2.2.1 p hp (he ▸ List.mem_cons_self ..))⟩
                  · intro p hp
                    have hNe : p.2 ≠ dst := fun he => hPool.2.2.2.2.2.2.1 p hp (he ▸ List.mem_cons_self ..)
                    exact ⟨(hK p hp).1, fun hlt => by rw [hPresD p.2 hNe, (hK p hp).2 hlt]⟩
                  · intro p hp; rcases List.mem_cons.mp hp with rfl | hp'
                    · exact ⟨hdLt, fun _ => by simp only [rDef, List.isEmpty_nil, ↓reduceIte]; rw [hDstD, min_self_bv, hVal0, hIdVal]⟩
                    · have hNe : p.2 ≠ dst := fun he => hPool.2.2.2.2.2.2.2 p hp' (he ▸ List.mem_cons_self ..)
                      exact ⟨(hT p hp').1, fun hlt => by rw [hPresD p.2 hNe, (hT p hp').2 hlt]⟩
              rcases hStepDef with ⟨hOut1, hK1, hT1, hPres1⟩
              rcases hEvRest _ hK1 hT1 with ⟨hOut2, hVal2, hPres2⟩
              exact ⟨by rw [hOut2, hOut1], hVal2, fun p hp => by rw [hPres2 p hp, hPres1 p hp]⟩

private theorem compileDefsPrefix_split_sound
    (envBase : BitVec 32) (valEnv : Nat → BitVec 32)
    (defs : List (Nat × FExpr)) (live liveF : List (Nat × Nat))
    (avail availF : List Nat) (ws : List (BitVec 32))
    (hLiveLt : ∀ p ∈ live, p.2 < 8)
    (hAvailLt : ∀ r ∈ avail, r < 8)
    (hAvailNodup : avail.Nodup)
    (hDisj : ∀ p ∈ live, p.2 ∉ avail)
    (hDefsWf : ∀ d ∈ defs, d.2.wf)
    (hDefsVal : ∀ d ∈ defs, valEnv d.1 = d.2.eval envBase valEnv)
    (hComp : compileDefsPrefix live avail defs = some (liveF, availF, ws)) :
    (∃ newLive, liveF = newLive ++ live ∧
      (newLive.map Prod.snd).Nodup ∧
      (∀ p ∈ newLive, p.2 ∈ avail)) ∧
    (∀ r ∈ availF, r < 8) ∧
    availF.Nodup ∧
    (∀ p ∈ liveF, p.2 ∉ availF) ∧
    (∀ r, r ∈ availF → r ∈ avail) ∧
    (∀ w ∈ ws, SafeFieldWord w) ∧
    (∀ st : FluxGeomEvalState, RegsMatch valEnv live st.regs →
      let st' := ws.foldl (stepFluxGeomWord envBase) st
      st'.outVal = st.outVal ∧
      RegsMatch valEnv liveF st'.regs ∧
      (∀ k, k ∉ avail → st'.regs k = st.regs k)) := by
  induction defs generalizing live avail ws with
  | nil =>
    simp only [compileDefsPrefix, Option.some.injEq, Prod.mk.injEq] at hComp
    rcases hComp with ⟨rfl, rfl, rfl⟩
    exact ⟨⟨[], rfl, List.nodup_nil, fun _ h => by cases h⟩,
      hAvailLt, hAvailNodup, hDisj, (fun _ h => h),
      (fun _ h => by cases h), (fun st hR => ⟨rfl, hR, fun _ _ => rfl⟩)⟩
  | cons d rest ih =>
    rcases d with ⟨id, rhs⟩
    cases avail with
    | nil => simp [compileDefsPrefix] at hComp
    | cons dst restAvail =>
      simp only [compileDefsPrefix] at hComp
      cases hNC : compileNoClobber live (dst :: restAvail) rhs with
      | none => rw [hNC] at hComp; cases hComp
      | some pr =>
        rcases pr with ⟨r, w1⟩
        rw [hNC] at hComp; dsimp only at hComp
        let rDef := if w1.isEmpty then dst else r
        let wDef := if w1.isEmpty then [mkBin4 .min dst r r] else w1
        let live' := (id, rDef) :: live
        let avail' := (dst :: restAvail).filter (· != rDef)
        have hComp' : (match compileDefsPrefix live' avail' rest with
            | none => none
            | some (liveF, availF, wRest) => some (liveF, availF, wDef ++ wRest)) = some (liveF, availF, ws) := by
          cases hEmp : w1.isEmpty <;> (dsimp only [rDef, wDef, live', avail']; simp only [hEmp, Bool.false_eq_true, ↓reduceIte] at hComp ⊢; exact hComp)
        cases hRest : compileDefsPrefix live' avail' rest with
        | none => rw [hRest] at hComp'; cases hComp'
        | some pf =>
          rcases pf with ⟨lF, aF, wRest⟩
          rw [hRest] at hComp'
          simp only [Option.some.injEq, Prod.mk.injEq] at hComp'
          rcases hComp' with ⟨rfl, rfl, rfl⟩
          have hdLt : dst < 8 := hAvailLt dst (List.mem_cons_self ..)
          rcases compileNoClobber_sound envBase valEnv live (dst :: restAvail) rhs r w1
            hLiveLt hAvailLt hAvailNodup hDisj (hDefsWf (id, rhs) (List.mem_cons_self ..)) hNC with
            ⟨hrLt, _, hrInAvail, hSafe1, hEval1⟩
          have hRDefInAvail : rDef ∈ dst :: restAvail := by
            dsimp only [rDef]; cases hEmp : w1.isEmpty
            · exact hrInAvail (by intro h; subst h; simp at hEmp)
            · exact List.mem_cons_self ..
          have hRDefLt : rDef < 8 := hAvailLt rDef hRDefInAvail
          have hLive'Lt : ∀ p ∈ live', p.2 < 8 := by
            intro p hp; rcases List.mem_cons.mp hp with rfl | hp'
            · exact hRDefLt
            · exact hLiveLt p hp'
          have hAvail'Lt : ∀ f ∈ avail', f < 8 := fun f hf => hAvailLt f (List.mem_filter.mp hf).1
          have hAvail'Nodup : avail'.Nodup := nodup_filter _ hAvailNodup
          have hDisj' : ∀ p ∈ live', p.2 ∉ avail' := by
            intro p hp hm
            rcases List.mem_filter.mp hm with ⟨hmIn, hmNe⟩
            rcases List.mem_cons.mp hp with rfl | hp'
            · simp at hmNe
            · exact hDisj p hp' hmIn
          rcases ih live' avail' wRest hLive'Lt hAvail'Lt hAvail'Nodup hDisj'
            (fun x hx => hDefsWf x (List.mem_cons_of_mem _ hx))
            (fun x hx => hDefsVal x (List.mem_cons_of_mem _ hx)) hRest with
            ⟨⟨newRest, hEqLF, hNewNodup, hNewInAvail'⟩, hFALt, hFANodup, hFDisj, hFAsub, hSafeRest, hEvRest⟩
          have hSafeDef : ∀ w ∈ wDef, SafeFieldWord w := by
            dsimp only [wDef]; split
            · intro w hw; simp at hw; subst hw; exact safe_mkBin4 .min dst r r
            · exact hSafe1
          refine ⟨⟨newRest ++ [(id, rDef)], by simp [hEqLF, live'], ?_, ?_⟩,
            hFALt, hFANodup, hFDisj, (fun x hx => (List.mem_filter.mp (hFAsub x hx)).1), ?_, (fun st hRegs => ?_)⟩
          · rw [List.map_append]
            refine nodup_append_of_disj hNewNodup (by simp) ?_
            intro x hx hm
            simp only [List.map_cons, List.map_nil, List.mem_singleton] at hm; subst hm
            rcases List.mem_map.mp hx with ⟨q, hq, hEq⟩
            have hqIn := hNewInAvail' q hq
            rw [hEq] at hqIn
            exact absurd (List.mem_filter.mp hqIn).2 (by simp)
          · intro p hp
            rcases List.mem_append.mp hp with hp | hp
            · exact (List.mem_filter.mp (hNewInAvail' p hp)).1
            · simp only [List.mem_singleton] at hp; subst hp; exact hRDefInAvail
          · intro w hw; rcases List.mem_append.mp hw with hw | hw
            · exact hSafeDef w hw
            · exact hSafeRest w hw
          · dsimp only
            rw [List.foldl_append]
            have hStepDef :
                let st1 := wDef.foldl (stepFluxGeomWord envBase) st
                st1.outVal = st.outVal ∧
                RegsMatch valEnv live' st1.regs ∧
                (∀ k, k ∉ (dst :: restAvail) → st1.regs k = st.regs k) := by
              rcases hEval1 st hRegs with ⟨hOut1, hVal1, hPres1⟩
              have hIdVal : valEnv id = rhs.eval envBase valEnv := hDefsVal (id, rhs) (List.mem_cons_self ..)
              cases hEmp : w1.isEmpty
              · dsimp only [wDef, rDef]; simp only [hEmp, Bool.false_eq_true, ↓reduceIte]
                refine ⟨hOut1, ?_, hPres1⟩
                intro p hp; rcases List.mem_cons.mp hp with rfl | hp'
                · refine ⟨?_, fun _ => by simp only [rDef, hEmp, Bool.false_eq_true, ↓reduceIte]; rw [hVal1, hIdVal]⟩
                  simp only [rDef, hEmp, Bool.false_eq_true, ↓reduceIte]; exact hrLt
                · exact ⟨(hRegs p hp').1, fun hlt => by rw [hPres1 p.2 (hDisj p hp'), (hRegs p hp').2 hlt]⟩
              · have hwNil : w1 = [] := List.isEmpty_iff.mp hEmp
                subst hwNil
                dsimp only [wDef, rDef]; simp only [List.isEmpty_nil, ↓reduceIte, List.foldl_cons, List.foldl_nil]
                simp only [List.foldl_nil] at hVal1
                rcases foldl_mkBin4_step envBase st .min dst r r hdLt hrLt hrLt with ⟨hOutD, hDstD, hPresD⟩
                refine ⟨hOutD, ?_, fun k hk => hPresD k (fun he => hk (he ▸ List.mem_cons_self ..))⟩
                intro p hp; rcases List.mem_cons.mp hp with rfl | hp'
                · exact ⟨hdLt, fun _ => by simp only [rDef, List.isEmpty_nil, ↓reduceIte]; rw [hDstD, min_self_bv, hVal1, hIdVal]⟩
                · have hNe : p.2 ≠ dst := fun he => hDisj p hp' (he ▸ List.mem_cons_self ..)
                  exact ⟨(hRegs p hp').1, fun hlt => by rw [hPresD p.2 hNe, (hRegs p hp').2 hlt]⟩
            rcases hStepDef with ⟨hOut1, hRegs1, hPres1⟩
            rcases hEvRest _ hRegs1 with ⟨hOut2, hRegs2, hPres2⟩
            refine ⟨by rw [hOut2, hOut1], hRegs2, fun k hk => ?_⟩
            have hkNot' : k ∉ avail' := fun hm => hk (List.mem_filter.mp hm).1
            rw [hPres2 k hkNot', hPres1 k hk]

private theorem two_child_pool_step_drop
    (envBase : BitVec 32) (valEnv : Nat → BitVec 32)
    (first second : FExpr) (keep dead deadUsed : List (Nat × Nat)) (free' : List Nat)
    (hPoolK : ∀ p ∈ keep, p.2 < 8)
    (hPoolD : ∀ p ∈ dead, p.2 < 8)
    (hFree'Lt : ∀ f ∈ free', f < 8)
    (hFree'Nodup : free'.Nodup)
    (hKeepDeadDisj : ∀ p ∈ keep, p.2 ∉ dead.map Prod.snd)
    (hDisjAll : ∀ p ∈ (keep ++ deadUsed), p.2 ∉ free')
    (hDeadUsedSub : ∀ p ∈ deadUsed, p ∈ dead)
    (hDeadUsedNodup : (deadUsed.map Prod.snd).Nodup)
    (r1 r2 dst : Nat) (w1 w2 : List (BitVec 32))
    (hPick : (if !(keep.map Prod.snd).contains r1 then some r1
              else if !(keep.map Prod.snd).contains r2 then some r2
              else ((deadUsed.map Prod.snd ++ free').filter (fun r => !(keep.map Prod.snd).contains r)).head?) = some dst)
    (hRun1 :
      PoolsValid keep (deadUsed.filter (fun p => !second.usesVar p.1))
        (free' ++ (deadUsed.filter (fun p => second.usesVar p.1)).map Prod.snd) →
      r1 < 8 ∧ (∀ w ∈ w1, SafeFieldWord w) ∧
      (∀ st : FluxGeomEvalState,
        RegsMatch valEnv keep st.regs →
        RegsMatch valEnv (deadUsed.filter (fun p => !second.usesVar p.1)) st.regs →
        let st' := w1.foldl (stepFluxGeomWord envBase) st
        st'.outVal = st.outVal ∧ st'.regs r1 = first.eval envBase valEnv ∧
        (∀ p ∈ keep, st'.regs p.2 = st.regs p.2)))
    (hRun2 :
      PoolsValid
        (keep ++ [] ++ (if (keep ++ []).any (fun p => p.2 == r1) then [] else [(9999, r1)]))
        ([] : List (Nat × Nat))
        (((deadUsed.filter (fun p => !second.usesVar p.1)).map Prod.snd ++
          (free' ++ (deadUsed.filter (fun p => second.usesVar p.1)).map Prod.snd)).filter (· != r1)) →
      r2 < 8 ∧ (∀ w ∈ w2, SafeFieldWord w) ∧
      (∀ st : FluxGeomEvalState,
        RegsMatch valEnv (keep ++ [] ++ (if (keep ++ []).any (fun p => p.2 == r1) then [] else [(9999, r1)])) st.regs →
        RegsMatch valEnv [] st.regs →
        let st' := w2.foldl (stepFluxGeomWord envBase) st
        st'.outVal = st.outVal ∧ st'.regs r2 = second.eval envBase valEnv ∧
        (∀ p ∈ (keep ++ [] ++ (if (keep ++ []).any (fun p => p.2 == r1) then [] else [(9999, r1)])),
          st'.regs p.2 = st.regs p.2))) :
    r1 < 8 ∧ r2 < 8 ∧ dst < 8 ∧ dst ∉ keep.map Prod.snd ∧
    (∀ w ∈ w1, SafeFieldWord w) ∧ (∀ w ∈ w2, SafeFieldWord w) ∧
    (∀ st : FluxGeomEvalState, RegsMatch valEnv keep st.regs → RegsMatch valEnv dead st.regs →
      let st2 := (w1 ++ w2).foldl (stepFluxGeomWord envBase) st
      st2.outVal = st.outVal ∧
      st2.regs r1 = first.eval envBase valEnv ∧
      st2.regs r2 = second.eval envBase valEnv ∧
      (∀ p ∈ keep, st2.regs p.2 = st.regs p.2)) := by
  let deadKeep2 := deadUsed.filter (fun p => second.usesVar p.1)
  let deadOnly1 := deadUsed.filter (fun p => !second.usesVar p.1)
  let free1 := free' ++ deadKeep2.map Prod.snd
  have hFree1Lt : ∀ f ∈ free1, f < 8 := by
    intro f hf; rcases List.mem_append.mp hf with hf | hf
    · exact hFree'Lt f hf
    · rcases List.mem_map.mp hf with ⟨q, hq, rfl⟩
      exact hPoolD q (hDeadUsedSub q (List.mem_filter.mp hq).1)
  have hFree1Nodup : free1.Nodup := by
    refine nodup_append_of_disj hFree'Nodup (nodup_map_filter_snd _ _ hDeadUsedNodup) ?_
    intro x hx hm
    rcases List.mem_map.mp hm with ⟨q, hq, rfl⟩
    exact hDisjAll q (List.mem_append_right _ (List.mem_filter.mp hq).1) hx
  have hPool1 : PoolsValid keep deadOnly1 free1 := by
    refine ⟨hPoolK, (fun p hp => hPoolD p (hDeadUsedSub p (List.mem_filter.mp hp).1)),
      hFree1Lt, hFree1Nodup, nodup_map_filter_snd _ _ hDeadUsedNodup, ?_, ?_, ?_⟩
    · intro p hp hm
      rcases List.mem_map.mp hm with ⟨q, hq, hEq⟩
      exact hKeepDeadDisj p hp (List.mem_map.mpr ⟨q, hDeadUsedSub q (List.mem_filter.mp hq).1, hEq⟩)
    · intro p hp hm
      rcases List.mem_append.mp hm with hm | hm
      · exact hDisjAll p (List.mem_append_left _ hp) hm
      · rcases List.mem_map.mp hm with ⟨q, hq, hEq⟩
        exact hKeepDeadDisj p hp (List.mem_map.mpr ⟨q, hDeadUsedSub q (List.mem_filter.mp hq).1, hEq⟩)
    · intro p hp hm
      rcases List.mem_filter.mp hp with ⟨hpDU, hpNU⟩
      rcases List.mem_append.mp hm with hm | hm
      · exact hDisjAll p (List.mem_append_right _ hpDU) hm
      · rcases List.mem_map.mp hm with ⟨q, hq, hEq⟩
        rcases List.mem_filter.mp hq with ⟨hqDU, hqU⟩
        have := dead_snd_inj hDeadUsedNodup hpDU hqDU hEq; subst this; simp [hqU] at hpNU
  rcases hRun1 hPool1 with ⟨hr1Lt, hSafe1, hEv1⟩
  let keepFor2 := keep ++ [] ++ (if (keep ++ []).any (fun p => p.2 == r1) then [] else [(9999, r1)])
  let reclaimed := (deadOnly1.map Prod.snd ++ free1).filter (· != r1)
  have hPool2 : PoolsValid keepFor2 [] reclaimed := by
    refine ⟨?_, (fun _ h => by cases h), ?_, ?_, List.nodup_nil,
      (fun _ _ h => by cases h), ?_, (fun _ h => by cases h)⟩
    · intro p hp; rcases List.mem_append.mp hp with hp | hp
      · rcases List.mem_append.mp hp with hp | hp
        · exact hPoolK p hp
        · cases hp
      · split at hp
        · cases hp
        · simp at hp; subst hp; exact hr1Lt
    · intro f hf
      rcases List.mem_append.mp (List.mem_filter.mp hf).1 with hf | hf
      · rcases List.mem_map.mp hf with ⟨q, hq, rfl⟩
        exact hPoolD q (hDeadUsedSub q (List.mem_filter.mp hq).1)
      · exact hFree1Lt f hf
    · refine nodup_filter _ (nodup_append_of_disj hPool1.2.2.2.2.1 hFree1Nodup ?_)
      intro x hx hm
      rcases List.mem_map.mp hx with ⟨q, hq, rfl⟩
      exact hPool1.2.2.2.2.2.2.2 q hq hm
    · intro p hp hm
      rcases List.mem_filter.mp hm with ⟨hmIn, hmNeR1⟩
      rcases List.mem_append.mp hp with hp | hp
      · rcases List.mem_append.mp hp with hp | hp
        · rcases List.mem_append.mp hmIn with hmIn | hmIn
          · exact hPool1.2.2.2.2.2.1 p hp hmIn
          · exact hPool1.2.2.2.2.2.2.1 p hp hmIn
        · cases hp
      · split at hp
        · cases hp
        · simp only [List.mem_singleton] at hp; subst hp; simp at hmNeR1
  rcases hRun2 hPool2 with ⟨hr2Lt, hSafe2, hEv2⟩
  have hDstSpec : dst < 8 ∧ dst ∉ keep.map Prod.snd := by
    split at hPick
    · rename_i hNx; simp only [Option.some.injEq] at hPick; subst hPick
      exact ⟨hr1Lt, by simpa [List.contains_iff_mem] using hNx⟩
    · split at hPick
      · rename_i hNy; simp only [Option.some.injEq] at hPick; subst hPick
        exact ⟨hr2Lt, by simpa [List.contains_iff_mem] using hNy⟩
      · have hMem := List.mem_of_head? hPick
        rcases List.mem_filter.mp hMem with ⟨hIn, hNk⟩
        refine ⟨?_, by simpa [List.contains_iff_mem] using hNk⟩
        rcases List.mem_append.mp hIn with hIn | hIn
        · rcases List.mem_map.mp hIn with ⟨q, hq, rfl⟩
          exact hPoolD q (hDeadUsedSub q hq)
        · exact hFree'Lt dst hIn
  refine ⟨hr1Lt, hr2Lt, hDstSpec.1, hDstSpec.2, hSafe1, hSafe2, fun st hKeep hDead => ?_⟩
  dsimp only; rw [List.foldl_append]
  have hDead1 : RegsMatch valEnv deadOnly1 st.regs := fun p hp =>
    hDead p (hDeadUsedSub p (List.mem_filter.mp hp).1)
  rcases hEv1 st hKeep hDead1 with ⟨hOut1, hVal1, hPres1⟩
  have hKeep2 : RegsMatch valEnv keepFor2 (w1.foldl (stepFluxGeomWord envBase) st).regs := by
    intro p hp; rcases List.mem_append.mp hp with hp | hp
    · rcases List.mem_append.mp hp with hp | hp
      · exact ⟨(hKeep p hp).1, fun hlt => by rw [hPres1 p hp, (hKeep p hp).2 hlt]⟩
      · cases hp
    · split at hp
      · cases hp
      · simp only [List.mem_singleton] at hp; subst hp
        exact ⟨hr1Lt, fun hlt => by omega⟩
  rcases hEv2 _ hKeep2 (fun _ h => by cases h) with ⟨hOut2, hVal2, hPres2⟩
  have hR1InKeepFor2 : ∃ p ∈ keepFor2, p.2 = r1 := by
    by_cases hAny : (keep ++ []).any (fun p => p.2 == r1) = true
    · rcases List.any_eq_true.mp hAny with ⟨p, hpIn, hpEq⟩
      exact ⟨p, List.mem_append_left _ hpIn, beq_iff_eq.mp hpEq⟩
    · simp only [Bool.not_eq_true] at hAny
      refine ⟨(9999, r1), List.mem_append_right _ ?_, rfl⟩
      simp only [hAny, Bool.false_eq_true, ↓reduceIte, List.mem_singleton]
  rcases hR1InKeepFor2 with ⟨pr1, hPr1Mem, hPr1Eq⟩
  refine ⟨by rw [hOut2, hOut1], ?_, hVal2, fun p hp => ?_⟩
  · rw [← hPr1Eq, hPres2 pr1 hPr1Mem, hPr1Eq, hVal1]
  · rw [hPres2 p (List.mem_append_left _ (List.mem_append_left _ hp)), hPres1 p hp]

theorem materializeOutside_sound (envBase : BitVec 32)
    (keep : List (Nat × Nat)) (r0 r1 : Nat) (w0 w1 : List (BitVec 32))
    (hr0 : r0 < 8) (hSafe0 : ∀ w ∈ w0, SafeFieldWord w)
    (hMat : materializeOutside keep r0 w0 = some (r1, w1)) :
    r1 < 8 ∧
    r1 ∉ keep.map Prod.snd ∧
    (∀ w ∈ w1, SafeFieldWord w) ∧
    (∀ st : FluxGeomEvalState,
      let st0 := w0.foldl (stepFluxGeomWord envBase) st
      let st1 := w1.foldl (stepFluxGeomWord envBase) st
      st1.outVal = st0.outVal ∧
      st1.regs r1 = st0.regs r0 ∧
      (∀ p ∈ keep, st1.regs p.2 = st0.regs p.2)) := by
  unfold materializeOutside at hMat
  by_cases hAny : keep.any (fun p => p.2 == r0) = true
  · simp only [hAny, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hMat
    cases hHd : ([0, 1, 2, 3, 4, 5, 6, 7].filter (fun r => !keep.any (fun p => p.2 == r))).head? with
    | none => rw [hHd] at hMat; cases hMat
    | some dst =>
      rw [hHd] at hMat; simp only [Option.some.injEq, Prod.mk.injEq] at hMat
      rcases hMat with ⟨rfl, rfl⟩
      have hMem := List.mem_of_head? hHd
      rcases List.mem_filter.mp hMem with ⟨hIn8, hNotKeep⟩
      have hDstLt : dst < 8 := allRegs_lt8 dst hIn8
      have hDstNot : dst ∉ keep.map Prod.snd := by
        intro hm
        rcases List.mem_map.mp hm with ⟨q, hq, hEq⟩
        have : keep.any (fun p => p.2 == dst) = true := List.any_eq_true.mpr ⟨q, hq, by simp [hEq]⟩
        simp [this] at hNotKeep
      refine ⟨hDstLt, hDstNot, ?_, fun st => ?_⟩
      · intro w hw; simp only [List.mem_append, List.mem_singleton] at hw
        rcases hw with hw | rfl
        · exact hSafe0 w hw
        · exact safe_mkBin4 .min dst r0 r0
      · dsimp only
        rw [List.foldl_append]; simp only [List.foldl_cons, List.foldl_nil]
        rcases foldl_mkBin4_step envBase (w0.foldl (stepFluxGeomWord envBase) st) .min dst r0 r0 hDstLt hr0 hr0 with
          ⟨hOut, hDst, hPres⟩
        refine ⟨hOut, by rw [hDst, min_self_bv], fun p hp => ?_⟩
        exact hPres p.2 (fun he => hDstNot (he ▸ List.mem_map.mpr ⟨p, hp, rfl⟩))
  · simp only [Bool.not_eq_true] at hAny
    simp only [hAny, Bool.not_false, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hMat
    rcases hMat with ⟨rfl, rfl⟩
    have hNot : r0 ∉ keep.map Prod.snd := by
      intro hm
      rcases List.mem_map.mp hm with ⟨q, hq, hEq⟩
      have : keep.any (fun p => p.2 == r0) = true := List.any_eq_true.mpr ⟨q, hq, by simp [hEq]⟩
      simp [this] at hAny
    exact ⟨hr0, hNot, hSafe0, fun _ => ⟨rfl, rfl, fun _ _ => rfl⟩⟩

private theorem mem_takeWhile_of_mem {α : Type} (p : α → Bool) :
    ∀ {xs : List α} {x : α}, x ∈ xs.takeWhile p → x ∈ xs
  | [], _, h => by simp at h
  | hd :: tl, x, h => by
    simp only [List.takeWhile_cons] at h
    split at h
    · rcases List.mem_cons.mp h with rfl | h'
      · exact List.mem_cons_self ..
      · exact List.mem_cons_of_mem _ (mem_takeWhile_of_mem p h')
    · cases h

private theorem fbinop_beq_eq : ∀ (x y : FBinOp), (x == y) = true → x = y
  | .add, .add, _ => rfl
  | .sub, .sub, _ => rfl
  | .mul, .mul, _ => rfl
  | .min, .min, _ => rfl
  | .add, .sub, h | .add, .mul, h | .add, .min, h
  | .sub, .add, h | .sub, .mul, h | .sub, .min, h
  | .mul, .add, h | .mul, .sub, h | .mul, .min, h
  | .min, .add, h | .min, .sub, h | .min, .mul, h => by cases h

private theorem fexpr_beq_eq : ∀ (x y : FExpr), (x == y) = true → x = y
  | .lit c1, .lit c2, h => by
    have : (c1 == c2) = true := h
    rw [beq_iff_eq.mp this]
  | .param i1, .param i2, h => by
    have : (i1 == i2) = true := h
    rw [beq_iff_eq.mp this]
  | .lvar i1, .lvar i2, h => by
    have : (i1 == i2) = true := h
    rw [beq_iff_eq.mp this]
  | .bin op1 a1 b1, .bin op2 a2 b2, h => by
    change (op1 == op2 && (a1 == a2 && b1 == b2)) = true at h
    simp only [Bool.and_eq_true] at h
    rw [fbinop_beq_eq _ _ h.1, fexpr_beq_eq _ _ h.2.1, fexpr_beq_eq _ _ h.2.2]
  | .lit _, .param _, h | .lit _, .lvar _, h | .lit _, .bin _ _ _, h
  | .param _, .lit _, h | .param _, .lvar _, h | .param _, .bin _ _ _, h
  | .lvar _, .lit _, h | .lvar _, .param _, h | .lvar _, .bin _ _ _, h
  | .bin _ _ _, .lit _, h | .bin _ _ _, .param _, h | .bin _ _ _, .lvar _, h => by cases h

private theorem compileRetGeneral_bin_step
    (envBase : BitVec 32) (valEnv : Nat → BitVec 32)
    (fuel : Nat) (defs : List (Nat × FExpr)) (op : FBinOp) (a b : FExpr)
    (keep dead : List (Nat × Nat)) (free : List Nat) (r : Nat) (ws : List (BitVec 32))
    (hPool : PoolsValid keep dead free) (hWf : (FExpr.bin op a b).wf)
    (iha : ∀ keep dead free r ws, PoolsValid keep dead free → a.wf →
      compileRetGeneral fuel defs keep dead free a = some (r, ws) →
      r < 8 ∧ (∀ w ∈ ws, SafeFieldWord w) ∧
      (∀ st : FluxGeomEvalState, RegsMatch valEnv keep st.regs → RegsMatch valEnv dead st.regs →
        let st' := ws.foldl (stepFluxGeomWord envBase) st
        st'.outVal = st.outVal ∧ st'.regs r = a.eval envBase valEnv ∧
        (∀ p ∈ keep, st'.regs p.2 = st.regs p.2)))
    (ihb : ∀ keep dead free r ws, PoolsValid keep dead free → b.wf →
      compileRetGeneral fuel defs keep dead free b = some (r, ws) →
      r < 8 ∧ (∀ w ∈ ws, SafeFieldWord w) ∧
      (∀ st : FluxGeomEvalState, RegsMatch valEnv keep st.regs → RegsMatch valEnv dead st.regs →
        let st' := ws.foldl (stepFluxGeomWord envBase) st
        st'.outVal = st.outVal ∧ st'.regs r = b.eval envBase valEnv ∧
        (∀ p ∈ keep, st'.regs p.2 = st.regs p.2)))
    (hComp : compileRetGeneral fuel defs keep dead free (.bin op a b) = some (r, ws)) :
    r < 8 ∧
    (∀ w ∈ ws, SafeFieldWord w) ∧
    (∀ st : FluxGeomEvalState,
      RegsMatch valEnv keep st.regs → RegsMatch valEnv dead st.regs →
      let st' := ws.foldl (stepFluxGeomWord envBase) st
      st'.outVal = st.outVal ∧
      st'.regs r = (FExpr.bin op a b).eval envBase valEnv ∧
      (∀ p ∈ keep, st'.regs p.2 = st.regs p.2)) := by
  unfold compileRetGeneral at hComp
  cases hCD : compileDestructive keep dead free (.bin op a b) with
  | some res =>
    rw [hCD] at hComp; simp only [Option.some.injEq] at hComp; subst hComp
    exact compileDestructive_sound envBase valEnv (.bin op a b) keep dead free r ws hPool hWf hCD
  | none =>
    rw [hCD] at hComp; dsimp only at hComp
    let deadUsed := dead.filter (fun p => (FExpr.bin op a b).usesVar p.1)
    let deadUnusedRegs := (dead.filter (fun p => !(FExpr.bin op a b).usesVar p.1)).map Prod.snd
    let free' := free ++ deadUnusedRegs
    have hFree'Lt : ∀ f ∈ free', f < 8 := by
      intro f hf; rcases List.mem_append.mp hf with hf | hf
      · exact hPool.2.2.1 f hf
      · rcases List.mem_map.mp hf with ⟨q, hq, rfl⟩; exact hPool.2.1 q (List.mem_filter.mp hq).1
    have hFree'Nodup : free'.Nodup := by
      refine nodup_append_of_disj hPool.2.2.2.1 (nodup_map_filter_snd _ _ hPool.2.2.2.2.1) ?_
      intro x hx hm; rcases List.mem_map.mp hm with ⟨q, hq, rfl⟩
      exact hPool.2.2.2.2.2.2.2 q (List.mem_filter.mp hq).1 hx
    have hDisjAll : ∀ p ∈ (keep ++ deadUsed), p.2 ∉ free' := by
      intro p hp hm; rcases List.mem_append.mp hp with hp | hp
      · rcases List.mem_append.mp hm with hm | hm
        · exact hPool.2.2.2.2.2.2.1 p hp hm
        · rcases List.mem_map.mp hm with ⟨q, hq, hEq⟩
          exact hPool.2.2.2.2.2.1 p hp (List.mem_map.mpr ⟨q, (List.mem_filter.mp hq).1, hEq⟩)
      · rcases List.mem_filter.mp hp with ⟨hpD, hpU⟩
        rcases List.mem_append.mp hm with hm | hm
        · exact hPool.2.2.2.2.2.2.2 p hpD hm
        · rcases List.mem_map.mp hm with ⟨q, hq, hEq⟩
          rcases List.mem_filter.mp hq with ⟨hqD, hqNU⟩
          have := dead_snd_inj hPool.2.2.2.2.1 hpD hqD hEq; subst this; simp [hpU] at hqNU
    have hDUsub : ∀ p ∈ deadUsed, p ∈ dead := fun p hp => (List.mem_filter.mp hp).1
    have hDUnodup : (deadUsed.map Prod.snd).Nodup := nodup_map_filter_snd _ _ hPool.2.2.2.2.1
    have hSameOk : ∀ t, t = (if (a == b) = true then
        match compileRetGeneral fuel defs keep dead free a with
        | none => none
        | some (r1, w1) =>
          match (if !(keep.map Prod.snd).contains r1 then some r1
                 else if !(keep.map Prod.snd).contains r1 then some r1
                 else ((deadUsed.map Prod.snd ++ free').filter (fun rr => !(keep.map Prod.snd).contains rr)).head?) with
          | none => none
          | some dst => if (w1 ++ [mkBin4 op dst r1 r1]).length < maxTraceVmProgOps then some (dst, w1 ++ [mkBin4 op dst r1 r1]) else none
        else none) → t = some (r, ws) →
        r < 8 ∧ (∀ w ∈ ws, SafeFieldWord w) ∧
        (∀ st : FluxGeomEvalState, RegsMatch valEnv keep st.regs → RegsMatch valEnv dead st.regs →
          let st' := ws.foldl (stepFluxGeomWord envBase) st
          st'.outVal = st.outVal ∧ st'.regs r = (FExpr.bin op a b).eval envBase valEnv ∧
          (∀ p ∈ keep, st'.regs p.2 = st.regs p.2)) := by
      intro t hDef hEq; subst hDef
      split at hEq
      · rename_i hABeq
        have hEqB : a = b := fexpr_beq_eq a b hABeq
        cases hC1 : compileRetGeneral fuel defs keep dead free a with
        | none => rw [hC1] at hEq; cases hEq
        | some p1 =>
          rcases p1 with ⟨r1, w1⟩; rw [hC1] at hEq; dsimp only at hEq
          cases hPk : (if !(keep.map Prod.snd).contains r1 then some r1
                       else if !(keep.map Prod.snd).contains r1 then some r1
                       else ((deadUsed.map Prod.snd ++ free').filter (fun rr => !(keep.map Prod.snd).contains rr)).head?) with
          | none => rw [hPk] at hEq; cases hEq
          | some dst =>
            rw [hPk] at hEq; dsimp only at hEq
            split at hEq
            · simp only [Option.some.injEq, Prod.mk.injEq] at hEq; rcases hEq with ⟨rfl, rfl⟩
              rcases iha keep dead free r1 w1 hPool hWf.1 hC1 with ⟨hr1Lt, hSafe1, hEv1⟩
              have hDstSpec : dst < 8 ∧ dst ∉ keep.map Prod.snd := by
                split at hPk
                · rename_i hNx; simp only [Option.some.injEq] at hPk; subst hPk
                  exact ⟨hr1Lt, by simpa [List.contains_iff_mem] using hNx⟩
                · have hMem := List.mem_of_head? hPk
                  rcases List.mem_filter.mp hMem with ⟨hIn, hNk⟩
                  refine ⟨?_, by simpa [List.contains_iff_mem] using hNk⟩
                  rcases List.mem_append.mp hIn with hIn | hIn
                  · rcases List.mem_map.mp hIn with ⟨q, hq, rfl⟩; exact hPool.2.1 q (hDUsub q hq)
                  · exact hFree'Lt dst hIn
              refine ⟨hDstSpec.1, ?_, fun st hK hD => ?_⟩
              · intro w hw; simp only [List.mem_append, List.mem_singleton] at hw
                rcases hw with hw | rfl
                · exact hSafe1 w hw
                · exact safe_mkBin4 op dst r1 r1
              · dsimp only; rw [List.foldl_append]; simp only [List.foldl_cons, List.foldl_nil]
                rcases hEv1 st hK hD with ⟨hOut1, hVal1, hPres1⟩
                rcases foldl_mkBin4_step envBase _ op dst r1 r1 hDstSpec.1 hr1Lt hr1Lt with ⟨hOut2, hDst2, hPres2⟩
                refine ⟨by rw [hOut2, hOut1], by rw [hDst2, hVal1, ← hEqB]; rfl, fun p hp => ?_⟩
                exact (hPres2 p.2 (fun he => hDstSpec.2 (he ▸ List.mem_map.mpr ⟨p, hp, rfl⟩))).trans (hPres1 p hp)
            · cases hEq
      · cases hEq
    have hABOk : ∀ dropKeep t, t = (
        let deadKeep2 := deadUsed.filter (fun p => b.usesVar p.1)
        if (dropKeep && deadKeep2.isEmpty) = true then none else
        let deadOnly1 := deadUsed.filter (fun p => !b.usesVar p.1)
        let keep1 := if dropKeep = true then keep else keep ++ deadKeep2
        let free1 := if dropKeep = true then free' ++ deadKeep2.map Prod.snd else free'
        match compileRetGeneral fuel defs keep1 deadOnly1 free1 a with
        | none => none
        | some (r1, w1) =>
          let deadKeep2Live := if dropKeep = true then [] else deadKeep2
          let reclaimed := (deadOnly1.map Prod.snd ++ free1).filter (· != r1)
          let deadKeep2' := deadKeep2Live.filter (fun p => p.2 != r1)
          let keepFor2 := keep ++ deadKeep2Live.filter (fun p => p.2 == r1) ++
            (if (keep ++ deadKeep2Live).any (fun p => p.2 == r1) then [] else [(9999, r1)])
          match compileRetGeneral fuel defs keepFor2 deadKeep2' reclaimed b with
          | none => none
          | some (r2, w2) =>
            match (if !(keep.map Prod.snd).contains r1 then some r1
                   else if !(keep.map Prod.snd).contains r2 then some r2
                   else ((deadUsed.map Prod.snd ++ free').filter (fun rr => !(keep.map Prod.snd).contains rr)).head?) with
            | none => none
            | some dst =>
              if (w1 ++ w2 ++ [mkBin4 op dst r1 r2]).length < maxTraceVmProgOps then
                some (dst, w1 ++ w2 ++ [mkBin4 op dst r1 r2])
              else none) → t = some (r, ws) →
        r < 8 ∧ (∀ w ∈ ws, SafeFieldWord w) ∧
        (∀ st : FluxGeomEvalState, RegsMatch valEnv keep st.regs → RegsMatch valEnv dead st.regs →
          let st' := ws.foldl (stepFluxGeomWord envBase) st
          st'.outVal = st.outVal ∧ st'.regs r = (FExpr.bin op a b).eval envBase valEnv ∧
          (∀ p ∈ keep, st'.regs p.2 = st.regs p.2)) := by
      intro dropKeep t hDef hEq; subst hDef; dsimp only at hEq
      cases dropKeep
      · simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hEq
        cases hC1 : compileRetGeneral fuel defs (keep ++ deadUsed.filter (fun p => b.usesVar p.1))
            (deadUsed.filter (fun p => !b.usesVar p.1)) free' a with
        | none => rw [hC1] at hEq; cases hEq
        | some p1 =>
          rcases p1 with ⟨r1, w1⟩; rw [hC1] at hEq; dsimp only at hEq
          cases hC2 : compileRetGeneral fuel defs _ _ _ b with
          | none => rw [hC2] at hEq; cases hEq
          | some p2 =>
            rcases p2 with ⟨r2, w2⟩; rw [hC2] at hEq; dsimp only at hEq
            cases hPk : (if !(keep.map Prod.snd).contains r1 then some r1
                         else if !(keep.map Prod.snd).contains r2 then some r2
                         else ((deadUsed.map Prod.snd ++ free').filter (fun rr => !(keep.map Prod.snd).contains rr)).head?) with
            | none => rw [hPk] at hEq; cases hEq
            | some dst =>
              rw [hPk] at hEq; dsimp only at hEq; split at hEq
              · simp only [Option.some.injEq, Prod.mk.injEq] at hEq; rcases hEq with ⟨rfl, rfl⟩
                rcases two_child_pool_step envBase valEnv a b keep dead deadUsed free'
                  hPool.1 hPool.2.1 hFree'Lt hFree'Nodup hPool.2.2.2.2.1 hPool.2.2.2.2.2.1
                  hDisjAll hDUsub hDUnodup r1 r2 dst w1 w2 hPk
                  (fun hp1 => iha _ _ _ r1 w1 hp1 hWf.1 hC1)
                  (fun hp2 => ihb _ _ _ r2 w2 hp2 hWf.2 hC2) with
                  ⟨hr1Lt, hr2Lt, hdstLt, hdstNotK, hSafe1, hSafe2, hEv12⟩
                refine ⟨hdstLt, ?_, fun st hKeep hDead => ?_⟩
                · intro w hw; simp only [List.mem_append, List.mem_singleton] at hw
                  rcases hw with (hw | hw) | rfl
                  · exact hSafe1 w hw
                  · exact hSafe2 w hw
                  · exact safe_mkBin4 op dst r1 r2
                · dsimp only; rw [List.foldl_append]; simp only [List.foldl_cons, List.foldl_nil]
                  rcases hEv12 st hKeep hDead with ⟨hOut12, hV1, hV2, hPres12⟩
                  rcases foldl_mkBin4_step envBase _ op dst r1 r2 hdstLt hr1Lt hr2Lt with ⟨hOut3, hDst3, hPres3⟩
                  refine ⟨by rw [hOut3, hOut12], by rw [hDst3, hV1, hV2]; rfl, fun p hp => ?_⟩
                  exact (hPres3 p.2 (fun he => hdstNotK (he ▸ List.mem_map.mpr ⟨p, hp, rfl⟩))).trans (hPres12 p hp)
              · cases hEq
      · simp only [Bool.true_and, ↓reduceIte, List.filter_nil] at hEq
        split at hEq
        · cases hEq
        · cases hC1 : compileRetGeneral fuel defs keep (deadUsed.filter (fun p => !b.usesVar p.1))
              (free' ++ (deadUsed.filter (fun p => b.usesVar p.1)).map Prod.snd) a with
          | none => rw [hC1] at hEq; cases hEq
          | some p1 =>
            rcases p1 with ⟨r1, w1⟩; rw [hC1] at hEq; dsimp only at hEq
            cases hC2 : compileRetGeneral fuel defs _ [] _ b with
            | none => rw [hC2] at hEq; cases hEq
            | some p2 =>
              rcases p2 with ⟨r2, w2⟩; rw [hC2] at hEq; dsimp only at hEq
              cases hPk : (if !(keep.map Prod.snd).contains r1 then some r1
                           else if !(keep.map Prod.snd).contains r2 then some r2
                           else ((deadUsed.map Prod.snd ++ free').filter (fun rr => !(keep.map Prod.snd).contains rr)).head?) with
              | none => rw [hPk] at hEq; cases hEq
              | some dst =>
                rw [hPk] at hEq; dsimp only at hEq; split at hEq
                · simp only [Option.some.injEq, Prod.mk.injEq] at hEq; rcases hEq with ⟨rfl, rfl⟩
                  rcases two_child_pool_step_drop envBase valEnv a b keep dead deadUsed free'
                    hPool.1 hPool.2.1 hFree'Lt hFree'Nodup hPool.2.2.2.2.2.1
                    hDisjAll hDUsub hDUnodup r1 r2 dst w1 w2 hPk
                    (fun hp1 => iha _ _ _ r1 w1 hp1 hWf.1 hC1)
                    (fun hp2 => ihb _ _ _ r2 w2 hp2 hWf.2 hC2) with
                    ⟨hr1Lt, hr2Lt, hdstLt, hdstNotK, hSafe1, hSafe2, hEv12⟩
                  refine ⟨hdstLt, ?_, fun st hKeep hDead => ?_⟩
                  · intro w hw; simp only [List.mem_append, List.mem_singleton] at hw
                    rcases hw with (hw | hw) | rfl
                    · exact hSafe1 w hw
                    · exact hSafe2 w hw
                    · exact safe_mkBin4 op dst r1 r2
                  · dsimp only; rw [List.foldl_append]; simp only [List.foldl_cons, List.foldl_nil]
                    rcases hEv12 st hKeep hDead with ⟨hOut12, hV1, hV2, hPres12⟩
                    rcases foldl_mkBin4_step envBase _ op dst r1 r2 hdstLt hr1Lt hr2Lt with ⟨hOut3, hDst3, hPres3⟩
                    refine ⟨by rw [hOut3, hOut12], by rw [hDst3, hV1, hV2]; rfl, fun p hp => ?_⟩
                    exact (hPres3 p.2 (fun he => hdstNotK (he ▸ List.mem_map.mpr ⟨p, hp, rfl⟩))).trans (hPres12 p hp)
                · cases hEq
    have hBAOk : ∀ dropKeep t, t = (
        let deadKeep2 := deadUsed.filter (fun p => a.usesVar p.1)
        if (dropKeep && deadKeep2.isEmpty) = true then none else
        let deadOnly1 := deadUsed.filter (fun p => !a.usesVar p.1)
        let keep1 := if dropKeep = true then keep else keep ++ deadKeep2
        let free1 := if dropKeep = true then free' ++ deadKeep2.map Prod.snd else free'
        match compileRetGeneral fuel defs keep1 deadOnly1 free1 b with
        | none => none
        | some (r2, w2) =>
          let deadKeep2Live := if dropKeep = true then [] else deadKeep2
          let reclaimed := (deadOnly1.map Prod.snd ++ free1).filter (· != r2)
          let deadKeep2' := deadKeep2Live.filter (fun p => p.2 != r2)
          let keepFor2 := keep ++ deadKeep2Live.filter (fun p => p.2 == r2) ++
            (if (keep ++ deadKeep2Live).any (fun p => p.2 == r2) then [] else [(9999, r2)])
          match compileRetGeneral fuel defs keepFor2 deadKeep2' reclaimed a with
          | none => none
          | some (r1, w1) =>
            match (if !(keep.map Prod.snd).contains r2 then some r2
                   else if !(keep.map Prod.snd).contains r1 then some r1
                   else ((deadUsed.map Prod.snd ++ free').filter (fun rr => !(keep.map Prod.snd).contains rr)).head?) with
            | none => none
            | some dst =>
              if (w2 ++ w1 ++ [mkBin4 op dst r1 r2]).length < maxTraceVmProgOps then
                some (dst, w2 ++ w1 ++ [mkBin4 op dst r1 r2])
              else none) → t = some (r, ws) →
        r < 8 ∧ (∀ w ∈ ws, SafeFieldWord w) ∧
        (∀ st : FluxGeomEvalState, RegsMatch valEnv keep st.regs → RegsMatch valEnv dead st.regs →
          let st' := ws.foldl (stepFluxGeomWord envBase) st
          st'.outVal = st.outVal ∧ st'.regs r = (FExpr.bin op a b).eval envBase valEnv ∧
          (∀ p ∈ keep, st'.regs p.2 = st.regs p.2)) := by
      intro dropKeep t hDef hEq; subst hDef; dsimp only at hEq
      cases dropKeep
      · simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hEq
        cases hC1 : compileRetGeneral fuel defs (keep ++ deadUsed.filter (fun p => a.usesVar p.1))
            (deadUsed.filter (fun p => !a.usesVar p.1)) free' b with
        | none => rw [hC1] at hEq; cases hEq
        | some p1 =>
          rcases p1 with ⟨r2, w2⟩; rw [hC1] at hEq; dsimp only at hEq
          cases hC2 : compileRetGeneral fuel defs _ _ _ a with
          | none => rw [hC2] at hEq; cases hEq
          | some p2 =>
            rcases p2 with ⟨r1, w1⟩; rw [hC2] at hEq; dsimp only at hEq
            cases hPk : (if !(keep.map Prod.snd).contains r2 then some r2
                         else if !(keep.map Prod.snd).contains r1 then some r1
                         else ((deadUsed.map Prod.snd ++ free').filter (fun rr => !(keep.map Prod.snd).contains rr)).head?) with
            | none => rw [hPk] at hEq; cases hEq
            | some dst =>
              rw [hPk] at hEq; dsimp only at hEq; split at hEq
              · simp only [Option.some.injEq, Prod.mk.injEq] at hEq; rcases hEq with ⟨rfl, rfl⟩
                rcases two_child_pool_step envBase valEnv b a keep dead deadUsed free'
                  hPool.1 hPool.2.1 hFree'Lt hFree'Nodup hPool.2.2.2.2.1 hPool.2.2.2.2.2.1
                  hDisjAll hDUsub hDUnodup r2 r1 dst w2 w1 hPk
                  (fun hp1 => ihb _ _ _ r2 w2 hp1 hWf.2 hC1)
                  (fun hp2 => iha _ _ _ r1 w1 hp2 hWf.1 hC2) with
                  ⟨hr2Lt, hr1Lt, hdstLt, hdstNotK, hSafe2, hSafe1, hEv21⟩
                refine ⟨hdstLt, ?_, fun st hKeep hDead => ?_⟩
                · intro w hw; simp only [List.mem_append, List.mem_singleton] at hw
                  rcases hw with (hw | hw) | rfl
                  · exact hSafe2 w hw
                  · exact hSafe1 w hw
                  · exact safe_mkBin4 op dst r1 r2
                · dsimp only; rw [List.foldl_append]; simp only [List.foldl_cons, List.foldl_nil]
                  rcases hEv21 st hKeep hDead with ⟨hOut21, hV2, hV1, hPres21⟩
                  rcases foldl_mkBin4_step envBase _ op dst r1 r2 hdstLt hr1Lt hr2Lt with ⟨hOut3, hDst3, hPres3⟩
                  refine ⟨by rw [hOut3, hOut21], by rw [hDst3, hV1, hV2]; rfl, fun p hp => ?_⟩
                  exact (hPres3 p.2 (fun he => hdstNotK (he ▸ List.mem_map.mpr ⟨p, hp, rfl⟩))).trans (hPres21 p hp)
              · cases hEq
      · simp only [Bool.true_and, ↓reduceIte, List.filter_nil] at hEq
        split at hEq
        · cases hEq
        · cases hC1 : compileRetGeneral fuel defs keep (deadUsed.filter (fun p => !a.usesVar p.1))
              (free' ++ (deadUsed.filter (fun p => a.usesVar p.1)).map Prod.snd) b with
          | none => rw [hC1] at hEq; cases hEq
          | some p1 =>
            rcases p1 with ⟨r2, w2⟩; rw [hC1] at hEq; dsimp only at hEq
            cases hC2 : compileRetGeneral fuel defs _ [] _ a with
            | none => rw [hC2] at hEq; cases hEq
            | some p2 =>
              rcases p2 with ⟨r1, w1⟩; rw [hC2] at hEq; dsimp only at hEq
              cases hPk : (if !(keep.map Prod.snd).contains r2 then some r2
                           else if !(keep.map Prod.snd).contains r1 then some r1
                           else ((deadUsed.map Prod.snd ++ free').filter (fun rr => !(keep.map Prod.snd).contains rr)).head?) with
              | none => rw [hPk] at hEq; cases hEq
              | some dst =>
                rw [hPk] at hEq; dsimp only at hEq; split at hEq
                · simp only [Option.some.injEq, Prod.mk.injEq] at hEq; rcases hEq with ⟨rfl, rfl⟩
                  rcases two_child_pool_step_drop envBase valEnv b a keep dead deadUsed free'
                    hPool.1 hPool.2.1 hFree'Lt hFree'Nodup hPool.2.2.2.2.2.1
                    hDisjAll hDUsub hDUnodup r2 r1 dst w2 w1 hPk
                    (fun hp1 => ihb _ _ _ r2 w2 hp1 hWf.2 hC1)
                    (fun hp2 => iha _ _ _ r1 w1 hp2 hWf.1 hC2) with
                    ⟨hr2Lt, hr1Lt, hdstLt, hdstNotK, hSafe2, hSafe1, hEv21⟩
                  refine ⟨hdstLt, ?_, fun st hKeep hDead => ?_⟩
                  · intro w hw; simp only [List.mem_append, List.mem_singleton] at hw
                    rcases hw with (hw | hw) | rfl
                    · exact hSafe2 w hw
                    · exact hSafe1 w hw
                    · exact safe_mkBin4 op dst r1 r2
                  · dsimp only; rw [List.foldl_append]; simp only [List.foldl_cons, List.foldl_nil]
                    rcases hEv21 st hKeep hDead with ⟨hOut21, hV2, hV1, hPres21⟩
                    rcases foldl_mkBin4_step envBase _ op dst r1 r2 hdstLt hr1Lt hr2Lt with ⟨hOut3, hDst3, hPres3⟩
                    refine ⟨by rw [hOut3, hOut21], by rw [hDst3, hV1, hV2]; rfl, fun p hp => ?_⟩
                    exact (hPres3 p.2 (fun he => hdstNotK (he ▸ List.mem_map.mpr ⟨p, hp, rfl⟩))).trans (hPres21 p hp)
                · cases hEq
    split at hComp
    · rename_i res hRes; simp only [Option.some.injEq] at hComp; subst hComp; exact hSameOk _ rfl hRes
    · split at hComp
      · rename_i res hRes; simp only [Option.some.injEq] at hComp; subst hComp; exact hABOk false _ rfl hRes
      · split at hComp
        · rename_i res hRes; simp only [Option.some.injEq] at hComp; subst hComp; exact hBAOk false _ rfl hRes
        · split at hComp
          · rename_i res hRes; simp only [Option.some.injEq] at hComp; subst hComp; exact hABOk true _ rfl hRes
          · exact hBAOk true _ rfl hComp

theorem compileRetGeneral_sound
    (envBase : BitVec 32) (valEnv : Nat → BitVec 32)
    (fuel : Nat) (defs : List (Nat × FExpr))
    (hDefsWf : ∀ d ∈ defs, d.2.wf)
    (hDefsVal : ∀ d ∈ defs, valEnv d.1 = d.2.eval envBase valEnv)
    (e : FExpr) (keep dead : List (Nat × Nat)) (free : List Nat) (r : Nat) (ws : List (BitVec 32))
    (hPool : PoolsValid keep dead free)
    (hWf : e.wf)
    (hComp : compileRetGeneral fuel defs keep dead free e = some (r, ws)) :
    r < 8 ∧
    (∀ w ∈ ws, SafeFieldWord w) ∧
    (∀ st : FluxGeomEvalState,
      RegsMatch valEnv keep st.regs → RegsMatch valEnv dead st.regs →
      let st' := ws.foldl (stepFluxGeomWord envBase) st
      st'.outVal = st.outVal ∧
      st'.regs r = e.eval envBase valEnv ∧
      (∀ p ∈ keep, st'.regs p.2 = st.regs p.2)) := by
  induction fuel generalizing defs e keep dead free r ws with
  | zero =>
    induction e generalizing keep dead free r ws with
    | lit _ | param _ =>
      unfold compileRetGeneral at hComp
      cases hCD : compileDestructive keep dead free _ with
      | some res =>
        rw [hCD] at hComp; simp only [Option.some.injEq] at hComp; subst hComp
        exact compileDestructive_sound envBase valEnv _ keep dead free r ws hPool hWf hCD
      | none => rw [hCD] at hComp; cases hComp
    | lvar id =>
      unfold compileRetGeneral at hComp
      cases hCD : compileDestructive keep dead free (.lvar id) with
      | some res =>
        rw [hCD] at hComp; simp only [Option.some.injEq] at hComp; subst hComp
        exact compileDestructive_sound envBase valEnv (.lvar id) keep dead free r ws hPool hWf hCD
      | none =>
        rw [hCD] at hComp; dsimp only at hComp
        cases hLk : lookupReg (keep ++ dead) id with
        | some r0 =>
          rw [hLk] at hComp; simp only [Option.some.injEq, Prod.mk.injEq] at hComp
          rcases hComp with ⟨rfl, rfl⟩
          have hMem := lookupReg_mem (keep ++ dead) id r0 (by simpa [lookupReg] using hLk)
          refine ⟨?_, (fun _ h => by cases h), fun st hK hD => ?_⟩
          · rcases List.mem_append.mp hMem with hm | hm
            · exact hPool.1 _ hm
            · exact hPool.2.1 _ hm
          · dsimp only
            refine ⟨rfl, ?_, fun _ _ => rfl⟩
            simp only [List.foldl_nil, FExpr.eval]
            rcases List.mem_append.mp hMem with hm | hm
            · exact (hK _ hm).2 hWf
            · exact (hD _ hm).2 hWf
        | none =>
          rw [hLk] at hComp; dsimp only at hComp
          let deadUsed := dead.filter (fun p => (FExpr.lvar id).usesVar p.1)
          let deadUnusedRegs := (dead.filter (fun p => !(FExpr.lvar id).usesVar p.1)).map Prod.snd
          let allFree := deadUsed.map Prod.snd ++ (free ++ deadUnusedRegs)
          have hFreeLt : ∀ f ∈ allFree, f < 8 := by
            intro f hf; rcases List.mem_append.mp hf with hf | hf
            · rcases List.mem_map.mp hf with ⟨q, hq, rfl⟩; exact hPool.2.1 q (List.mem_filter.mp hq).1
            · rcases List.mem_append.mp hf with hf | hf
              · exact hPool.2.2.1 f hf
              · rcases List.mem_map.mp hf with ⟨q, hq, rfl⟩; exact hPool.2.1 q (List.mem_filter.mp hq).1
          have hFreeNodup : allFree.Nodup := by
            have hF'Nodup : (free ++ deadUnusedRegs).Nodup := by
              refine nodup_append_of_disj hPool.2.2.2.1 (nodup_map_filter_snd _ _ hPool.2.2.2.2.1) ?_
              intro x hx hm; rcases List.mem_map.mp hm with ⟨q, hq, rfl⟩
              exact hPool.2.2.2.2.2.2.2 q (List.mem_filter.mp hq).1 hx
            refine nodup_append_of_disj (nodup_map_filter_snd _ _ hPool.2.2.2.2.1) hF'Nodup ?_
            intro x hx hm; rcases List.mem_map.mp hx with ⟨p, hp, rfl⟩
            rcases List.mem_filter.mp hp with ⟨hpD, hpU⟩
            rcases List.mem_append.mp hm with hm | hm
            · exact hPool.2.2.2.2.2.2.2 p hpD hm
            · rcases List.mem_map.mp hm with ⟨q, hq, hEq⟩
              rcases List.mem_filter.mp hq with ⟨hqD, hqNU⟩
              have := dead_snd_inj hPool.2.2.2.2.1 hpD hqD hEq; subst this; simp [hpU] at hqNU
          have hDisj : ∀ p ∈ keep, p.2 ∉ allFree := by
            intro p hp hm; rcases List.mem_append.mp hm with hm | hm
            · rcases List.mem_map.mp hm with ⟨q, hq, hEq⟩
              exact hPool.2.2.2.2.2.1 p hp (List.mem_map.mpr ⟨q, (List.mem_filter.mp hq).1, hEq⟩)
            · rcases List.mem_append.mp hm with hm | hm
              · exact hPool.2.2.2.2.2.2.1 p hp hm
              · rcases List.mem_map.mp hm with ⟨q, hq, hEq⟩
                exact hPool.2.2.2.2.2.1 p hp (List.mem_map.mpr ⟨q, (List.mem_filter.mp hq).1, hEq⟩)
          cases hRec : recomputeVar defs id keep allFree with
          | some res =>
            rw [hRec] at hComp; simp only [Option.some.injEq] at hComp; subst hComp
            rcases recomputeVar_sound envBase valEnv defs id keep allFree r ws
              hPool.1 hFreeLt hFreeNodup hDisj hDefsWf hDefsVal hRec with ⟨hrLt, hSafe, hEv⟩
            exact ⟨hrLt, hSafe, fun st hK _ => by rcases hEv st hK with ⟨h1, h2, h3⟩; exact ⟨h1, by simp [FExpr.eval, h2], h3⟩⟩
          | none =>
            rw [hRec] at hComp; dsimp only at hComp
            cases hFind : defs.find? (fun d => d.1 == id) with
            | none => rw [hFind] at hComp; cases hComp
            | some dFound =>
              rcases dFound with ⟨idF, rhsF⟩; rw [hFind] at hComp; dsimp only at hComp
              have hMemF := List.mem_of_find?_eq_some hFind
              have hIdEq : idF = id := beq_iff_eq.mp (List.find?_some (p := fun d : Nat × FExpr => d.1 == id) hFind)
              let zDefs := defs.filter (fun d => d.2.suS [] == 4 && !d.2.hasAnyVar (defs.map Prod.fst))
              cases hNC : compileNoClobber keep allFree (rhsF.inlineMap zDefs) with
              | some res =>
                rw [hNC] at hComp; simp only [Option.some.injEq] at hComp; subst hComp
                have hInlWf := FExpr.inlineMap_wf zDefs rhsF (fun p hp => hDefsWf p (List.mem_filter.mp hp).1) (hDefsWf _ hMemF)
                have hInlEv := FExpr.inlineMap_eval envBase valEnv zDefs rhsF (fun p hp => hDefsVal p (List.mem_filter.mp hp).1)
                rcases compileNoClobber_sound envBase valEnv keep allFree (rhsF.inlineMap zDefs) r ws
                  hPool.1 hFreeLt hFreeNodup hDisj hInlWf hNC with ⟨hrLt, _, _, hSafe, hEv⟩
                refine ⟨hrLt, hSafe, fun st hK _ => ?_⟩
                rcases hEv st hK with ⟨hOut, hVal, hPres⟩
                exact ⟨hOut, by simp only [FExpr.eval, ← hIdEq]; rw [hVal, hInlEv, ← hDefsVal _ hMemF],
                  fun p hp => hPres p.2 (hDisj p hp)⟩
              | none => rw [hNC] at hComp; cases hComp
    | bin op a b iha ihb =>
      exact compileRetGeneral_bin_step envBase valEnv 0 defs op a b keep dead free r ws hPool hWf iha ihb hComp
  | succ fuel' ihFuel =>
    induction e generalizing keep dead free r ws with
    | lit _ | param _ =>
      unfold compileRetGeneral at hComp
      cases hCD : compileDestructive keep dead free _ with
      | some res =>
        rw [hCD] at hComp; simp only [Option.some.injEq] at hComp; subst hComp
        exact compileDestructive_sound envBase valEnv _ keep dead free r ws hPool hWf hCD
      | none => rw [hCD] at hComp; cases hComp
    | lvar id =>
      unfold compileRetGeneral at hComp
      cases hCD : compileDestructive keep dead free (.lvar id) with
      | some res =>
        rw [hCD] at hComp; simp only [Option.some.injEq] at hComp; subst hComp
        exact compileDestructive_sound envBase valEnv (.lvar id) keep dead free r ws hPool hWf hCD
      | none =>
        rw [hCD] at hComp; dsimp only at hComp
        cases hLk : lookupReg (keep ++ dead) id with
        | some r0 =>
          rw [hLk] at hComp; simp only [Option.some.injEq, Prod.mk.injEq] at hComp
          rcases hComp with ⟨rfl, rfl⟩
          have hMem := lookupReg_mem (keep ++ dead) id r0 (by simpa [lookupReg] using hLk)
          refine ⟨?_, (fun _ h => by cases h), fun st hK hD => ?_⟩
          · rcases List.mem_append.mp hMem with hm | hm
            · exact hPool.1 _ hm
            · exact hPool.2.1 _ hm
          · dsimp only
            refine ⟨rfl, ?_, fun _ _ => rfl⟩
            simp only [List.foldl_nil, FExpr.eval]
            rcases List.mem_append.mp hMem with hm | hm
            · exact (hK _ hm).2 hWf
            · exact (hD _ hm).2 hWf
        | none =>
          rw [hLk] at hComp; dsimp only at hComp
          let deadUsed := dead.filter (fun p => (FExpr.lvar id).usesVar p.1)
          let deadUnusedRegs := (dead.filter (fun p => !(FExpr.lvar id).usesVar p.1)).map Prod.snd
          let allFree := deadUsed.map Prod.snd ++ (free ++ deadUnusedRegs)
          have hFreeLt : ∀ f ∈ allFree, f < 8 := by
            intro f hf; rcases List.mem_append.mp hf with hf | hf
            · rcases List.mem_map.mp hf with ⟨q, hq, rfl⟩; exact hPool.2.1 q (List.mem_filter.mp hq).1
            · rcases List.mem_append.mp hf with hf | hf
              · exact hPool.2.2.1 f hf
              · rcases List.mem_map.mp hf with ⟨q, hq, rfl⟩; exact hPool.2.1 q (List.mem_filter.mp hq).1
          have hFreeNodup : allFree.Nodup := by
            have hF'Nodup : (free ++ deadUnusedRegs).Nodup := by
              refine nodup_append_of_disj hPool.2.2.2.1 (nodup_map_filter_snd _ _ hPool.2.2.2.2.1) ?_
              intro x hx hm; rcases List.mem_map.mp hm with ⟨q, hq, rfl⟩
              exact hPool.2.2.2.2.2.2.2 q (List.mem_filter.mp hq).1 hx
            refine nodup_append_of_disj (nodup_map_filter_snd _ _ hPool.2.2.2.2.1) hF'Nodup ?_
            intro x hx hm; rcases List.mem_map.mp hx with ⟨p, hp, rfl⟩
            rcases List.mem_filter.mp hp with ⟨hpD, hpU⟩
            rcases List.mem_append.mp hm with hm | hm
            · exact hPool.2.2.2.2.2.2.2 p hpD hm
            · rcases List.mem_map.mp hm with ⟨q, hq, hEq⟩
              rcases List.mem_filter.mp hq with ⟨hqD, hqNU⟩
              have := dead_snd_inj hPool.2.2.2.2.1 hpD hqD hEq; subst this; simp [hpU] at hqNU
          have hDisj : ∀ p ∈ keep, p.2 ∉ allFree := by
            intro p hp hm; rcases List.mem_append.mp hm with hm | hm
            · rcases List.mem_map.mp hm with ⟨q, hq, hEq⟩
              exact hPool.2.2.2.2.2.1 p hp (List.mem_map.mpr ⟨q, (List.mem_filter.mp hq).1, hEq⟩)
            · rcases List.mem_append.mp hm with hm | hm
              · exact hPool.2.2.2.2.2.2.1 p hp hm
              · rcases List.mem_map.mp hm with ⟨q, hq, hEq⟩
                exact hPool.2.2.2.2.2.1 p hp (List.mem_map.mpr ⟨q, (List.mem_filter.mp hq).1, hEq⟩)
          cases hRec : recomputeVar defs id keep allFree with
          | some res =>
            rw [hRec] at hComp; simp only [Option.some.injEq] at hComp; subst hComp
            rcases recomputeVar_sound envBase valEnv defs id keep allFree r ws
              hPool.1 hFreeLt hFreeNodup hDisj hDefsWf hDefsVal hRec with ⟨hrLt, hSafe, hEv⟩
            exact ⟨hrLt, hSafe, fun st hK _ => by rcases hEv st hK with ⟨h1, h2, h3⟩; exact ⟨h1, by simp [FExpr.eval, h2], h3⟩⟩
          | none =>
            rw [hRec] at hComp; dsimp only at hComp
            cases hFind : defs.find? (fun d => d.1 == id) with
            | none => rw [hFind] at hComp; cases hComp
            | some dFound =>
              rcases dFound with ⟨idF, rhsF⟩; rw [hFind] at hComp; dsimp only at hComp
              have hMemF := List.mem_of_find?_eq_some hFind
              have hIdEq : idF = id := beq_iff_eq.mp (List.find?_some (p := fun d : Nat × FExpr => d.1 == id) hFind)
              let zDefs := defs.filter (fun d => d.2.suS [] == 4 && !d.2.hasAnyVar (defs.map Prod.fst))
              cases hNC : compileNoClobber keep allFree (rhsF.inlineMap zDefs) with
              | some res =>
                rw [hNC] at hComp; simp only [Option.some.injEq] at hComp; subst hComp
                have hInlWf := FExpr.inlineMap_wf zDefs rhsF (fun p hp => hDefsWf p (List.mem_filter.mp hp).1) (hDefsWf _ hMemF)
                have hInlEv := FExpr.inlineMap_eval envBase valEnv zDefs rhsF (fun p hp => hDefsVal p (List.mem_filter.mp hp).1)
                rcases compileNoClobber_sound envBase valEnv keep allFree (rhsF.inlineMap zDefs) r ws
                  hPool.1 hFreeLt hFreeNodup hDisj hInlWf hNC with ⟨hrLt, _, _, hSafe, hEv⟩
                refine ⟨hrLt, hSafe, fun st hK _ => ?_⟩
                rcases hEv st hK with ⟨hOut, hVal, hPres⟩
                exact ⟨hOut, by simp only [FExpr.eval, ← hIdEq]; rw [hVal, hInlEv, ← hDefsVal _ hMemF],
                  fun p hp => hPres p.2 (hDisj p hp)⟩
              | none =>
                rw [hNC] at hComp; dsimp only at hComp
                let prior := defs.takeWhile (fun d => d.1 != id)
                have hPriorSub : ∀ d ∈ prior, d ∈ defs := fun d hd => mem_takeWhile_of_mem _ hd
                have hPriorWf : ∀ d ∈ prior, d.2.wf := fun d hd => hDefsWf d (hPriorSub d hd)
                have hPriorVal : ∀ d ∈ prior, valEnv d.1 = d.2.eval envBase valEnv := fun d hd => hDefsVal d (hPriorSub d hd)
                split at hComp
                · rename_i res hEvict
                  simp only [Option.some.injEq] at hComp; subst hComp
                  split at hEvict
                  · rename_i hLen1
                    let pref := prior.take (prior.length - 1)
                    cases hLast : prior[prior.length - 1]? with
                    | none => rw [hLast] at hEvict; cases hEvict
                    | some dLast =>
                      rcases dLast with ⟨idLast, rhsLast⟩
                      cases hCP : compileDefsPrefix keep allFree pref with
                      | none => rw [hLast, hCP] at hEvict; cases hEvict
                      | some pP =>
                        rcases pP with ⟨liveP, freeP, wP⟩
                        rw [hLast, hCP] at hEvict; dsimp only at hEvict
                        have hLastMem : (idLast, rhsLast) ∈ prior := List.mem_of_getElem? hLast
                        have hPrefWf : ∀ d ∈ pref, d.2.wf := fun d hd => hPriorWf d (List.mem_of_mem_take hd)
                        have hPrefVal : ∀ d ∈ pref, valEnv d.1 = d.2.eval envBase valEnv :=
                          fun d hd => hPriorVal d (List.mem_of_mem_take hd)
                        rcases compileDefsPrefix_split_sound envBase valEnv pref keep liveP allFree freeP wP
                          hPool.1 hFreeLt hFreeNodup hDisj hPrefWf hPrefVal hCP with
                          ⟨⟨newLive, hEqLP, hNewNodup, hNewInAF⟩, hFPLt, hFPNodup, hFPDisj, hFPSub, hSafeP, hEvP⟩
                        let temps := liveP.filter (fun p => !keep.any (fun k => k.2 == p.2))
                        have hTempsEq : temps = newLive := by
                          simp only [temps, hEqLP, List.filter_append]
                          have h1 : newLive.filter (fun p => !keep.any (fun k => k.2 == p.2)) = newLive := by
                            apply List.filter_eq_self.mpr; intro p hp
                            simp only [Bool.not_eq_true', Bool.eq_false_iff]
                            intro hAny; rcases List.any_eq_true.mp hAny with ⟨k, hk, hEqK⟩
                            exact hDisj k hk (beq_iff_eq.mp hEqK ▸ hNewInAF p hp)
                          have h2 : keep.filter (fun p => !keep.any (fun k => k.2 == p.2)) = [] := by
                            apply List.filter_eq_nil_iff.mpr; intro p hp hTrue
                            have hAny : keep.any (fun k => k.2 == p.2) = true := List.any_eq_true.mpr ⟨p, hp, by simp⟩
                            simp [hAny] at hTrue
                          rw [h1, h2, List.append_nil]
                        rcases List.findSome?_eq_some_iff.mp hEvict with ⟨l1, tv_tr, l2, hSplit, hBody, _⟩
                        rcases tv_tr with ⟨tv, tr⟩
                        have hTvMem : (tv, tr) ∈ temps := by dsimp only [temps]; rw [hSplit]; simp
                        have hTvNew : (tv, tr) ∈ newLive := hTempsEq ▸ hTvMem
                        let keepT := keep ++ temps.filter (fun p => p.2 != tr)
                        cases hCL : compileDestructive keepT [(tv, tr)] freeP rhsLast with
                        | none => rw [hCL] at hBody; cases hBody
                        | some pLraw =>
                          rcases pLraw with ⟨rLraw, wLraw⟩; rw [hCL] at hBody; dsimp only at hBody
                          cases hMat : materializeOutside keepT rLraw wLraw with
                          | none => rw [hMat] at hBody; cases hBody
                          | some pL =>
                            rcases pL with ⟨rL, wL⟩; rw [hMat] at hBody; dsimp only at hBody
                            let temps' := (idLast, rL) :: temps.filter (fun p => p.2 != tr)
                            let freeAfter := allFree.filter (fun reg => reg != rL && !temps.any (fun p => p.2 != tr && p.2 == reg))
                            cases hCV : compileRetGeneral fuel' prior keep temps' freeAfter rhsF with
                            | none => rw [hCV] at hBody; cases hBody
                            | some pV =>
                              rcases pV with ⟨rV, wV⟩; rw [hCV] at hBody; dsimp only at hBody
                              split at hBody
                              · simp only [Option.some.injEq, Prod.mk.injEq] at hBody
                                rcases hBody with ⟨rfl, rfl⟩
                                have hTempsLt : ∀ p ∈ temps, p.2 < 8 := fun p hp => hFreeLt p.2 (hNewInAF p (hTempsEq ▸ hp))
                                have hTempsNodup : (temps.map Prod.snd).Nodup := hTempsEq ▸ hNewNodup
                                have hKeepTempsDisj : ∀ p ∈ keep, p.2 ∉ temps.map Prod.snd := by
                                  intro p hp hm; rcases List.mem_map.mp hm with ⟨q, hq, hEqQ⟩
                                  exact hDisj p hp (hEqQ ▸ hNewInAF q (hTempsEq ▸ hq))
                                have hPoolL : PoolsValid keepT [(tv, tr)] freeP := by
                                  refine ⟨?_, (fun p hp => by simp at hp; subst hp; exact hTempsLt _ hTvMem),
                                    hFPLt, hFPNodup, (by simp), ?_, ?_,
                                    (fun p hp => by simp at hp; subst hp; exact hFPDisj (tv, tr) (by rw [hEqLP]; exact List.mem_append_left _ hTvNew))⟩
                                  · intro p hp; rcases List.mem_append.mp hp with hp | hp
                                    · exact hPool.1 p hp
                                    · exact hTempsLt p (List.mem_filter.mp hp).1
                                  · intro p hp hm; simp only [List.map_cons, List.map_nil, List.mem_singleton] at hm
                                    rcases List.mem_append.mp hp with hp | hp
                                    · exact hKeepTempsDisj p hp (List.mem_map.mpr ⟨(tv, tr), hTvMem, hm.symm⟩)
                                    · have hNe := (List.mem_filter.mp hp).2; rw [hm] at hNe; simp at hNe
                                  · intro p hp hm; rcases List.mem_append.mp hp with hp | hp
                                    · exact hFPDisj p (by rw [hEqLP]; exact List.mem_append_right _ hp) hm
                                    · exact hFPDisj p (by rw [hEqLP]; exact List.mem_append_left _ (hTempsEq ▸ (List.mem_filter.mp hp).1)) hm
                                rcases compileDestructive_sound envBase valEnv rhsLast keepT [(tv, tr)] freeP rLraw wLraw
                                  hPoolL (hPriorWf _ hLastMem) hCL with ⟨hrLRawLt, hSafeLRaw, hEvLRaw⟩
                                rcases materializeOutside_sound envBase keepT rLraw rL wLraw wL hrLRawLt hSafeLRaw hMat with
                                  ⟨hrLLt, hrLNotKT, hSafeL, hEvMat⟩
                                have hPoolV : PoolsValid keep temps' freeAfter := by
                                  refine ⟨hPool.1, ?_, (fun f hf => hFreeLt f (List.mem_filter.mp hf).1),
                                    nodup_filter _ hFreeNodup, ?_, ?_,
                                    (fun p hp hm => hDisj p hp (List.mem_filter.mp hm).1), ?_⟩
                                  · intro p hp; rcases List.mem_cons.mp hp with rfl | hp'
                                    · exact hrLLt
                                    · exact hTempsLt p (List.mem_filter.mp hp').1
                                  · simp only [temps', List.map_cons]
                                    refine List.nodup_cons.mpr ⟨fun hm => ?_, nodup_map_filter_snd _ _ hTempsNodup⟩
                                    rcases List.mem_map.mp hm with ⟨q, hq, hEqQ⟩
                                    exact hrLNotKT (List.mem_map.mpr ⟨q, List.mem_append_right _ hq, hEqQ⟩)
                                  · intro p hp hm; simp only [temps', List.map_cons, List.mem_cons] at hm
                                    rcases hm with hEq | hm
                                    · exact hrLNotKT (List.mem_map.mpr ⟨p, List.mem_append_left _ hp, hEq⟩)
                                    · rcases List.mem_map.mp hm with ⟨q, hq, hEqQ⟩
                                      exact hKeepTempsDisj p hp (List.mem_map.mpr ⟨q, (List.mem_filter.mp hq).1, hEqQ⟩)
                                  · intro p hp hm
                                    rcases List.mem_filter.mp hm with ⟨_, hCond⟩
                                    simp only [Bool.and_eq_true, bne_iff_ne, Bool.not_eq_true'] at hCond
                                    rcases List.mem_cons.mp hp with rfl | hp'
                                    · exact hCond.1 rfl
                                    · rcases List.mem_filter.mp hp' with ⟨hpT, hpNe⟩
                                      have : temps.any (fun q => q.2 != tr && q.2 == p.2) = true :=
                                        List.any_eq_true.mpr ⟨p, hpT, by simp [hpNe]⟩
                                      simp [this] at hCond
                                rcases ihFuel prior hPriorWf hPriorVal rhsF keep temps' freeAfter rV wV
                                  hPoolV (hDefsWf _ hMemF) hCV with ⟨hrVLt, hSafeV, hEvV⟩
                                refine ⟨hrVLt, ?_, fun st hK _ => ?_⟩
                                · intro w hw; simp only [List.mem_append] at hw
                                  rcases hw with (hw | hw) | hw
                                  · exact hSafeP w hw
                                  · exact hSafeL w hw
                                  · exact hSafeV w hw
                                · dsimp only; simp only [List.foldl_append]
                                  rcases hEvP st hK with ⟨hOutP, hLivePM, hPresP⟩
                                  let st1 := wP.foldl (stepFluxGeomWord envBase) st
                                  have hKTM : RegsMatch valEnv keepT st1.regs := by
                                    intro p hp; rcases List.mem_append.mp hp with hp | hp
                                    · exact hLivePM p (by rw [hEqLP]; exact List.mem_append_right _ hp)
                                    · exact hLivePM p (by rw [hEqLP]; exact List.mem_append_left _ (hTempsEq ▸ (List.mem_filter.mp hp).1))
                                  have hTvM : RegsMatch valEnv [(tv, tr)] st1.regs := by
                                    intro p hp; simp at hp; subst hp
                                    exact hLivePM _ (by rw [hEqLP]; exact List.mem_append_left _ hTvNew)
                                  rcases hEvLRaw st1 hKTM hTvM with ⟨hOutLR, hValLR, hPresLR⟩
                                  rcases hEvMat st1 with ⟨hOutMat, hValMat, hPresMat⟩
                                  let st2 := wL.foldl (stepFluxGeomWord envBase) st1
                                  have hKM2 : RegsMatch valEnv keep st2.regs := by
                                    intro p hp
                                    have hInKT : p ∈ keepT := List.mem_append_left _ hp
                                    exact ⟨(hK p hp).1, fun hlt => by
                                      rw [hPresMat p hInKT, hPresLR p hInKT, hPresP p.2 (hDisj p hp), (hK p hp).2 hlt]⟩
                                  have hTM2 : RegsMatch valEnv temps' st2.regs := by
                                    intro p hp; rcases List.mem_cons.mp hp with rfl | hp'
                                    · exact ⟨hrLLt, fun _ => by rw [hValMat, hValLR, ← hPriorVal _ hLastMem]⟩
                                    · have hInKT : p ∈ keepT := List.mem_append_right _ hp'
                                      exact ⟨(hKTM p hInKT).1, fun hlt => by rw [hPresMat p hInKT, hPresLR p hInKT, (hKTM p hInKT).2 hlt]⟩
                                  rcases hEvV st2 hKM2 hTM2 with ⟨hOutV, hValV, hPresV⟩
                                  refine ⟨by rw [hOutV, hOutMat, hOutLR, hOutP], ?_, fun p hp => ?_⟩
                                  · simp only [FExpr.eval, ← hIdEq]; rw [hValV, ← hDefsVal _ hMemF]
                                  · have hInKT : p ∈ keepT := List.mem_append_left _ hp
                                    rw [hPresV p hp, hPresMat p hInKT, hPresLR p hInKT, hPresP p.2 (hDisj p hp)]
                              · cases hBody
                  · cases hEvict
                · have hPoolEmpty : PoolsValid keep [] allFree :=
                    ⟨hPool.1, (fun _ h => by cases h), hFreeLt, hFreeNodup, List.nodup_nil,
                     (fun _ _ h => by cases h), hDisj, (fun _ h => by cases h)⟩
                  rcases ihFuel prior hPriorWf hPriorVal rhsF keep [] allFree r ws
                    hPoolEmpty (hDefsWf _ hMemF) hComp with ⟨hrLt, hSafe, hEv⟩
                  refine ⟨hrLt, hSafe, fun st hK _ => ?_⟩
                  rcases hEv st hK (fun _ h => by cases h) with ⟨hOut, hVal, hPres⟩
                  exact ⟨hOut, by simp only [FExpr.eval, ← hIdEq]; rw [hVal, ← hDefsVal _ hMemF], hPres⟩
    | bin op a b iha ihb =>
      exact compileRetGeneral_bin_step envBase valEnv (fuel' + 1) defs op a b keep dead free r ws hPool hWf iha ihb hComp

theorem compileWithVictim_sound
    (envBase : BitVec 32) (valEnv : Nat → BitVec 32)
    (ordered : List (Nat × FExpr)) (id6 : Nat) (rhs6 : FExpr)
    (live6 : List (Nat × Nat)) (free6 : List Nat) (ret : FExpr) (budget : Nat)
    (vList : List (Nat × Nat)) (r : Nat) (ws : List (BitVec 32))
    (hOrdGood : DefsGood envBase valEnv ordered)
    (hLive6Lt : ∀ p ∈ live6, p.2 < 8)
    (hLive6Nodup : (live6.map Prod.snd).Nodup)
    (hFree6Lt : ∀ f ∈ free6, f < 8)
    (hFree6Nodup : free6.Nodup)
    (hDisj6 : ∀ p ∈ live6, p.2 ∉ free6)
    (hVSub : ∀ v ∈ vList, v ∈ live6)
    (hRhs6Wf : rhs6.wf) (hRhs6Val : valEnv id6 = rhs6.eval envBase valEnv)
    (hRetWf : ret.wf)
    (hComp : compileWithVictim ordered id6 rhs6 live6 free6 ret budget vList = some (r, ws)) :
    r < 8 ∧
    (∀ w ∈ ws, SafeFieldWord w) ∧
    (∀ st : FluxGeomEvalState, RegsMatch valEnv live6 st.regs →
      let st' := ws.foldl (stepFluxGeomWord envBase) st
      st'.outVal = st.outVal ∧ st'.regs r = ret.eval envBase valEnv) := by
  induction vList with
  | nil => simp [compileWithVictim] at hComp
  | cons v vrest ih =>
    rcases v with ⟨vid, vr⟩
    unfold compileWithVictim at hComp; dsimp only at hComp
    let keep5 := live6.filter (fun p => p.1 != vid)
    cases hC6 : compileDestructive keep5 [(vid, vr)] free6 rhs6 with
    | none => rw [hC6] at hComp; exact ih (fun x hx => hVSub x (List.mem_cons_of_mem _ hx)) hComp
    | some p6raw =>
      rcases p6raw with ⟨r6raw, w6raw⟩; rw [hC6] at hComp; dsimp only at hComp
      cases hMat : materializeOutside keep5 r6raw w6raw with
      | none => rw [hMat] at hComp; exact ih (fun x hx => hVSub x (List.mem_cons_of_mem _ hx)) hComp
      | some p6 =>
        rcases p6 with ⟨r6, w6⟩; rw [hMat] at hComp; dsimp only at hComp
        let freeAfter6 := [0, 1, 2, 3, 4, 5, 6, 7].filter (fun reg => reg != r6 && !keep5.any (fun p => p.2 == reg))
        cases hCR : compileRetGeneral 2 ordered [] ((id6, r6) :: keep5) freeAfter6 ret with
        | none => rw [hCR] at hComp; exact ih (fun x hx => hVSub x (List.mem_cons_of_mem _ hx)) hComp
        | some pr =>
          rcases pr with ⟨rRet, wRet⟩; rw [hCR] at hComp; dsimp only at hComp
          split at hComp
          · simp only [Option.some.injEq, Prod.mk.injEq] at hComp
            rcases hComp with ⟨rfl, rfl⟩
            have hVMem : (vid, vr) ∈ live6 := hVSub (vid, vr) (List.mem_cons_self ..)
            have hVrLt : vr < 8 := hLive6Lt (vid, vr) hVMem
            have hPool6 : PoolsValid keep5 [(vid, vr)] free6 := by
              refine ⟨(fun p hp => hLive6Lt p (List.mem_filter.mp hp).1),
                (fun p hp => by simp at hp; subst hp; exact hVrLt),
                hFree6Lt, hFree6Nodup, (by simp), ?_,
                (fun p hp => hDisj6 p (List.mem_filter.mp hp).1),
                (fun p hp => by simp at hp; subst hp; exact hDisj6 (vid, vr) hVMem)⟩
              intro p hp hm
              simp only [List.map_cons, List.map_nil, List.mem_singleton] at hm
              rcases List.mem_filter.mp hp with ⟨hp6, hpNe⟩
              have hEq := dead_snd_inj hLive6Nodup hp6 hVMem hm.symm
              rw [hEq] at hpNe; simp at hpNe
            rcases compileDestructive_sound envBase valEnv rhs6 keep5 [(vid, vr)] free6 r6raw w6raw
              hPool6 hRhs6Wf hC6 with ⟨hr6RawLt, hSafe6Raw, hEv6Raw⟩
            rcases materializeOutside_sound envBase keep5 r6raw r6 w6raw w6 hr6RawLt hSafe6Raw hMat with
              ⟨hr6Lt, hr6NotK5, hSafe6, hEvMat⟩
            have hPoolRet : PoolsValid [] ((id6, r6) :: keep5) freeAfter6 := by
              refine ⟨(fun _ h => by cases h), ?_, (fun f hf => allRegs_lt8 f (List.mem_filter.mp hf).1),
                nodup_filter _ allRegs_nodup, ?_, (fun _ h => by cases h), (fun _ h => by cases h), ?_⟩
              · intro p hp; rcases List.mem_cons.mp hp with rfl | hp'
                · exact hr6Lt
                · exact hLive6Lt p (List.mem_filter.mp hp').1
              · simp only [List.map_cons]
                exact List.nodup_cons.mpr ⟨hr6NotK5, nodup_map_filter_snd _ _ hLive6Nodup⟩
              · intro p hp hm
                rcases List.mem_filter.mp hm with ⟨_, hCond⟩
                simp only [Bool.and_eq_true, bne_iff_ne, Bool.not_eq_true'] at hCond
                rcases List.mem_cons.mp hp with rfl | hp'
                · exact hCond.1 rfl
                · have : keep5.any (fun q => q.2 == p.2) = true := List.any_eq_true.mpr ⟨p, hp', by simp⟩
                  simp [this] at hCond
            rcases compileRetGeneral_sound envBase valEnv 2 ordered
              (fun d hd => (hOrdGood d hd).2.1) (fun d hd => (hOrdGood d hd).2.2.2)
              ret [] ((id6, r6) :: keep5) freeAfter6 rRet wRet hPoolRet hRetWf hCR with ⟨hrRetLt, hSafeRet, hEvRet⟩
            refine ⟨hrRetLt, ?_, fun st hRegs6 => ?_⟩
            · intro w hw; rcases List.mem_append.mp hw with hw | hw
              · exact hSafe6 w hw
              · exact hSafeRet w hw
            · dsimp only
              rw [List.foldl_append]
              have hK5Match : RegsMatch valEnv keep5 st.regs := fun p hp => hRegs6 p (List.mem_filter.mp hp).1
              have hVMatch : RegsMatch valEnv [(vid, vr)] st.regs := fun p hp => by simp at hp; subst hp; exact hRegs6 (vid, vr) hVMem
              rcases hEv6Raw st hK5Match hVMatch with ⟨hOut6Raw, hVal6Raw, hPres6Raw⟩
              rcases hEvMat st with ⟨hOutMat, hValMat, hPresMat⟩
              have hDeadRetMatch : RegsMatch valEnv ((id6, r6) :: keep5) (w6.foldl (stepFluxGeomWord envBase) st).regs := by
                intro p hp; rcases List.mem_cons.mp hp with rfl | hp'
                · exact ⟨hr6Lt, fun _ => by rw [hValMat, hVal6Raw, hRhs6Val]⟩
                · exact ⟨(hK5Match p hp').1, fun hlt => by rw [hPresMat p hp', hPres6Raw p hp', (hK5Match p hp').2 hlt]⟩
              rcases hEvRet _ (fun _ h => by cases h) hDeadRetMatch with ⟨hOutR, hValR, _⟩
              exact ⟨by rw [hOutR, hOutMat, hOut6Raw], hValR⟩
          · exact ih (fun x hx => hVSub x (List.mem_cons_of_mem _ hx)) hComp

private theorem compileDefsPrefix_fst_sub
    (defs : List (Nat × FExpr)) (live liveF : List (Nat × Nat)) (avail availF : List Nat) (ws : List (BitVec 32))
    (hComp : compileDefsPrefix live avail defs = some (liveF, availF, ws)) :
    ∀ p ∈ liveF, p ∈ live ∨ p.1 ∈ defs.map Prod.fst := by
  induction defs generalizing live avail ws with
  | nil =>
    simp only [compileDefsPrefix, Option.some.injEq, Prod.mk.injEq] at hComp
    rcases hComp with ⟨rfl, rfl, rfl⟩; intro p hp; exact Or.inl hp
  | cons d rest ih =>
    rcases d with ⟨id, rhs⟩
    cases avail with
    | nil => simp [compileDefsPrefix] at hComp
    | cons dst restAvail =>
      simp only [compileDefsPrefix] at hComp
      cases hNC : compileNoClobber live (dst :: restAvail) rhs with
      | none => rw [hNC] at hComp; cases hComp
      | some pr =>
        rcases pr with ⟨r, w1⟩; rw [hNC] at hComp; dsimp only at hComp
        let rDef := if w1.isEmpty then dst else r
        let wDef := if w1.isEmpty then [mkBin4 .min dst r r] else w1
        have hComp' : (match compileDefsPrefix ((id, rDef) :: live) ((dst :: restAvail).filter (· != rDef)) rest with
            | none => none
            | some (liveF, availF, wRest) => some (liveF, availF, wDef ++ wRest)) = some (liveF, availF, ws) := by
          cases hEmp : w1.isEmpty <;> (dsimp only [rDef, wDef]; simp only [hEmp, Bool.false_eq_true, ↓reduceIte] at hComp ⊢; exact hComp)
        cases hRest : compileDefsPrefix ((id, rDef) :: live) ((dst :: restAvail).filter (· != rDef)) rest with
        | none => rw [hRest] at hComp'; cases hComp'
        | some pf =>
          rcases pf with ⟨lF, aF, wRest⟩; rw [hRest] at hComp'
          simp only [Option.some.injEq, Prod.mk.injEq] at hComp'
          rcases hComp' with ⟨rfl, rfl, rfl⟩
          intro p hp
          rcases ih _ _ _ hRest p hp with hIn | hIn
          · rcases List.mem_cons.mp hIn with rfl | hInL
            · exact Or.inr (List.mem_cons_self ..)
            · exact Or.inl hInL
          · exact Or.inr (List.mem_cons_of_mem _ hIn)

theorem compileDefsPrefix_length_ge (defs : List (Nat × FExpr))
    (live liveF : List (Nat × Nat)) (avail availF : List Nat) (ws : List (BitVec 32))
    (hComp : compileDefsPrefix live avail defs = some (liveF, availF, ws)) :
    defs.length ≤ ws.length := by
  induction defs generalizing live avail ws with
  | nil => simp
  | cons d rest ih =>
    rcases d with ⟨id, rhs⟩
    cases avail with
    | nil => simp [compileDefsPrefix] at hComp
    | cons dst restAvail =>
      simp only [compileDefsPrefix] at hComp
      cases hNC : compileNoClobber live (dst :: restAvail) rhs with
      | none => rw [hNC] at hComp; cases hComp
      | some pr =>
        rcases pr with ⟨r, w1⟩; rw [hNC] at hComp; dsimp only at hComp
        let rDef := if w1.isEmpty then dst else r
        let wDef := if w1.isEmpty then [mkBin4 .min dst r r] else w1
        have hComp' : (match compileDefsPrefix ((id, rDef) :: live) ((dst :: restAvail).filter (· != rDef)) rest with
            | none => none
            | some (liveF, availF, wRest) => some (liveF, availF, wDef ++ wRest)) = some (liveF, availF, ws) := by
          cases hEmp : w1.isEmpty <;> (dsimp only [rDef, wDef]; simp only [hEmp, Bool.false_eq_true, ↓reduceIte] at hComp ⊢; exact hComp)
        cases hRest : compileDefsPrefix ((id, rDef) :: live) ((dst :: restAvail).filter (· != rDef)) rest with
        | none => rw [hRest] at hComp'; cases hComp'
        | some pf =>
          rcases pf with ⟨lF, aF, wRest⟩; rw [hRest] at hComp'
          simp only [Option.some.injEq, Prod.mk.injEq] at hComp'
          rcases hComp' with ⟨rfl, rfl, rfl⟩
          have hR := ih _ _ _ hRest
          have hWDef : 1 ≤ wDef.length := by
            dsimp only [wDef]
            cases hE : w1.isEmpty
            · cases w1 with | nil => simp at hE | cons _ _ => simp
            · simp
          simp only [List.length_cons, List.length_append]; omega

theorem compileDestructive_nil_nonempty (e : FExpr) (free : List Nat) (r : Nat) (ws : List (BitVec 32))
    (hFreeLt : ∀ f ∈ free, f < 8) (hFreeNodup : free.Nodup) (hWf : e.wf)
    (hComp : compileDestructive [] [] free e = some (r, ws)) :
    1 ≤ ws.length := by
  unfold compileDestructive at hComp
  simp only [List.filter_nil, List.map_nil, List.append_nil, List.nil_append] at hComp
  cases hNC : compileNoClobber [] free e with
  | some res =>
    rw [hNC] at hComp; simp only [Option.some.injEq] at hComp; subst hComp
    rcases compileNoClobber_sound 0#32 (fun _ => 0#32) [] free e r ws
      (fun _ h => by cases h) hFreeLt hFreeNodup (fun _ h => by cases h) hWf hNC with ⟨_, hNil, _, _, _⟩
    cases ws with
    | nil => rcases hNil rfl with ⟨_, h⟩; cases h
    | cons _ _ => simp
  | none =>
    rw [hNC] at hComp; dsimp only at hComp
    cases e with
    | lit _ | param _ | lvar _ => cases hComp
    | bin op a b =>
      dsimp only at hComp
      split at hComp
      · rename_i res hAB; simp only [Option.some.injEq] at hComp; subst hComp
        cases hC1 : compileDestructive [] [] free a with
        | none => rw [hC1] at hAB; cases hAB
        | some p1 =>
          rcases p1 with ⟨r1, w1⟩; rw [hC1] at hAB
          simp only [List.any_nil, Bool.false_eq_true, ↓reduceIte] at hAB
          cases hC2 : compileDestructive [(9999, r1)] [] (free.filter (· != r1)) b with
          | none => rw [hC2] at hAB; cases hAB
          | some p2 =>
            rcases p2 with ⟨r2, w2⟩; rw [hC2] at hAB
            simp only [List.contains_nil, Bool.not_false, ↓reduceIte,
              Option.some.injEq, Prod.mk.injEq] at hAB
            rcases hAB with ⟨rfl, rfl⟩; simp; omega
      · cases hC1 : compileDestructive [] [] free b with
        | none => rw [hC1] at hComp; cases hComp
        | some p1 =>
          rcases p1 with ⟨r2, w2⟩; rw [hC1] at hComp
          simp only [List.any_nil, Bool.false_eq_true, ↓reduceIte] at hComp
          cases hC2 : compileDestructive [(9999, r2)] [] (free.filter (· != r2)) a with
          | none => rw [hC2] at hComp; cases hComp
          | some p2 =>
            rcases p2 with ⟨r1, w1⟩; rw [hC2] at hComp
            simp only [List.contains_nil, Bool.not_false, ↓reduceIte,
              Option.some.injEq, Prod.mk.injEq] at hComp
            rcases hComp with ⟨rfl, rfl⟩; simp; omega

theorem compileDefsPrefix_live_mem
    (defs : List (Nat × FExpr)) (live liveF : List (Nat × Nat)) (avail availF : List Nat) (ws : List (BitVec 32))
    (hComp : compileDefsPrefix live avail defs = some (liveF, availF, ws)) :
    ∀ p ∈ liveF, p ∈ live ∨ ∃ d ∈ defs, p.1 = d.1 := by
  induction defs generalizing live avail ws with
  | nil =>
    simp only [compileDefsPrefix, Option.some.injEq, Prod.mk.injEq] at hComp
    rcases hComp with ⟨rfl, rfl, rfl⟩
    intro p hp; exact Or.inl hp
  | cons d rest ih =>
    rcases d with ⟨id, rhs⟩
    cases avail with
    | nil => simp [compileDefsPrefix] at hComp
    | cons dst restAvail =>
      simp only [compileDefsPrefix] at hComp
      cases hNC : compileNoClobber live (dst :: restAvail) rhs with
      | none => rw [hNC] at hComp; cases hComp
      | some pr =>
        rcases pr with ⟨r, w1⟩
        rw [hNC] at hComp; dsimp only at hComp
        let rDef := if w1.isEmpty then dst else r
        have hComp' : (match compileDefsPrefix ((id, rDef) :: live) ((dst :: restAvail).filter (· != rDef)) rest with
            | none => none
            | some (lF, aF, wR) => some (lF, aF, (if w1.isEmpty then [mkBin4 .min dst r r] else w1) ++ wR)) =
            some (liveF, availF, ws) := by
          cases hEmp : w1.isEmpty <;> (dsimp only [rDef]; simp only [hEmp, Bool.false_eq_true, ↓reduceIte] at hComp ⊢; exact hComp)
        cases hRest : compileDefsPrefix ((id, rDef) :: live) ((dst :: restAvail).filter (· != rDef)) rest with
        | none => rw [hRest] at hComp'; cases hComp'
        | some pf =>
          rcases pf with ⟨lF, aF, wRest⟩
          rw [hRest] at hComp'; simp only [Option.some.injEq, Prod.mk.injEq] at hComp'
          rcases hComp' with ⟨rfl, rfl, rfl⟩
          intro p hp
          rcases ih ((id, rDef) :: live) ((dst :: restAvail).filter (· != rDef)) wRest hRest p hp with hp' | ⟨d', hd', hEq⟩
          · rcases List.mem_cons.mp hp' with rfl | hpl
            · exact Or.inr ⟨(id, rhs), List.mem_cons_self .., rfl⟩
            · exact Or.inl hpl
          · exact Or.inr ⟨d', List.mem_cons_of_mem _ hd', hEq⟩

theorem compileDefsPrefix_live_regs_subset
    (envBase : BitVec 32) (valEnv : Nat → BitVec 32)
    (defs : List (Nat × FExpr)) (live liveF : List (Nat × Nat)) (avail availF : List Nat) (ws : List (BitVec 32))
    (hLiveLt : ∀ p ∈ live, p.2 < 8)
    (hAvailLt : ∀ r ∈ avail, r < 8)
    (hAvailNodup : avail.Nodup)
    (hDisj : ∀ p ∈ live, p.2 ∉ avail)
    (hDefsWf : ∀ d ∈ defs, d.2.wf)
    (hComp : compileDefsPrefix live avail defs = some (liveF, availF, ws)) :
    (∀ p ∈ liveF, p ∈ live ∨ p.2 ∈ avail) ∧ (∀ p ∈ live, p ∈ liveF) := by
  induction defs generalizing live avail ws with
  | nil =>
    simp only [compileDefsPrefix, Option.some.injEq, Prod.mk.injEq] at hComp
    rcases hComp with ⟨rfl, rfl, rfl⟩
    exact ⟨fun p hp => Or.inl hp, fun _ h => h⟩
  | cons d rest ih =>
    rcases d with ⟨id, rhs⟩
    cases avail with
    | nil => simp [compileDefsPrefix] at hComp
    | cons dst restAvail =>
      simp only [compileDefsPrefix] at hComp
      cases hNC : compileNoClobber live (dst :: restAvail) rhs with
      | none => rw [hNC] at hComp; cases hComp
      | some pr =>
        rcases pr with ⟨r, w1⟩
        rw [hNC] at hComp; dsimp only at hComp
        let rDef := if w1.isEmpty then dst else r
        have hComp' : (match compileDefsPrefix ((id, rDef) :: live) ((dst :: restAvail).filter (· != rDef)) rest with
            | none => none
            | some (lF, aF, wR) => some (lF, aF, (if w1.isEmpty then [mkBin4 .min dst r r] else w1) ++ wR)) =
            some (liveF, availF, ws) := by
          cases hEmp : w1.isEmpty <;> (dsimp only [rDef]; simp only [hEmp, Bool.false_eq_true, ↓reduceIte] at hComp ⊢; exact hComp)
        cases hRest : compileDefsPrefix ((id, rDef) :: live) ((dst :: restAvail).filter (· != rDef)) rest with
        | none => rw [hRest] at hComp'; cases hComp'
        | some pf =>
          rcases pf with ⟨lF, aF, wRest⟩
          rw [hRest] at hComp'; simp only [Option.some.injEq, Prod.mk.injEq] at hComp'
          rcases hComp' with ⟨rfl, rfl, rfl⟩
          rcases compileNoClobber_sound envBase valEnv live (dst :: restAvail) rhs r w1
            hLiveLt hAvailLt hAvailNodup hDisj (hDefsWf (id, rhs) (List.mem_cons_self ..)) hNC with
            ⟨_, _, hrInAvail, _, _⟩
          have hRDefIn : rDef ∈ dst :: restAvail := by
            dsimp only [rDef]
            cases hEmp : w1.isEmpty
            · exact hrInAvail (by intro h; subst h; simp at hEmp)
            · exact List.mem_cons_self ..
          have hLiveLt' : ∀ p ∈ (id, rDef) :: live, p.2 < 8 := by
            intro p hp; rcases List.mem_cons.mp hp with rfl | hp'
            · exact hAvailLt rDef hRDefIn
            · exact hLiveLt p hp'
          have hDisj' : ∀ p ∈ (id, rDef) :: live, p.2 ∉ (dst :: restAvail).filter (· != rDef) := by
            intro p hp hm
            rcases List.mem_filter.mp hm with ⟨hmIn, hNe⟩
            rcases List.mem_cons.mp hp with rfl | hp'
            · simp at hNe
            · exact hDisj p hp' hmIn
          rcases ih ((id, rDef) :: live) ((dst :: restAvail).filter (· != rDef)) wRest hLiveLt'
            (fun r hr => hAvailLt r (List.mem_filter.mp hr).1) (nodup_filter _ hAvailNodup) hDisj'
            (fun d hd => hDefsWf d (List.mem_cons_of_mem _ hd)) hRest with ⟨hSub, hKeep⟩
          refine ⟨fun p hp => ?_, fun p hp => hKeep p (List.mem_cons_of_mem _ hp)⟩
          rcases hSub p hp with hp' | hpA
          · rcases List.mem_cons.mp hp' with rfl | hpl
            · exact Or.inr hRDefIn
            · exact Or.inl hpl
          · exact Or.inr (List.mem_filter.mp hpA).1

end Wrela.Proof.Epoch2.LowerGpuField
