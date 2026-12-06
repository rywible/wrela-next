/-
Pure-Kernel Dual RVSDG Compiler, PGO, & Context-Keyed TV Soundness Proofs
(`Wrela.Proof.CompilerTV`).

Pure-Kernel Tier (zero `bv_decide`, checked by `leanchecker-paranoid` + `nanoda_bin`).
Directly imports `Wrela.Impl.Ir.Compiler` and instantiates non-bypassable `VerifiedCompilerTV`
over `backendCompilerImpl`, proving:
- Soundness of all 15 `FluxIR`/`PhaseIR` rewrite rules (including `ValueFact`-guarded select
  and `@exact` FMA exclusion)
- Soundness of `optimizePhaseExpr` (bottom-up `PhaseIR` optimizer)
- Soundness of `tvStepEquiv` and multi-step `tvTraceEquiv`
- `CacheValid` preservation AND soundness of context-keyed `tvCheckCached`
- Self-validation (`pgoSelfValidates`), semantic preservation (`pgoPreservesSem`), and
  `Genesis.WcetHalts` termination of `runPgoWithTrace` honoring both `maxSteps` & `maxConflicts`
- `Genesis.ExactBitDet` and lossless 64-bit `GenesisObs`.
-/

import Wrela.Spec.CompilerTV
import Wrela.Impl.Ir.Compiler

namespace Wrela.Proof.CompilerTV

open Wrela.Spec.Genesis
open Wrela.Spec.CompilerTV
open Wrela.Impl.Ir.Compiler

theorem allRewriteRules_complete (r : RewriteRule) : r ∈ allRewriteRules := by
  cases r <;> simp [allRewriteRules]

private theorem factProvesPos_sound (facts : List ValueFact) (idx : Nat) (env : List Int)
    (hfacts : envSatisfiesFacts facts env) (hpos : factProvesPos facts idx = true) :
    env.getD idx 0 ≠ 0 := by
  unfold factProvesPos at hpos
  rw [List.any_eq_true] at hpos
  obtain ⟨vf, hmem, hcond⟩ := hpos
  simp only [Bool.and_eq_true] at hcond
  have hidx : vf.varIdx = idx := eq_of_beq hcond.1
  have hlo : vf.lo > 0 := of_decide_eq_true hcond.2
  have hsat := (hfacts vf hmem).1
  rw [hidx] at hsat
  omega

theorem applyFluxRule_sound (ctx : TvContext) (r : RewriteRule) (src dst : FluxExpr)
    (env : List Int) (hfacts : envSatisfiesFacts ctx.valueFacts env)
    (h : applyFluxRule ctx r src = some dst) :
    evalFlux ctx.accuracy env src = evalFlux ctx.accuracy env dst := by
  unfold applyFluxRule at h
  cases hall : r.allowedUnder ctx.accuracy
  · rw [hall] at h; simp at h
  rw [hall] at h
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
  cases r with
  | fluxAddZeroRight =>
    cases src with
    | add a b =>
      cases b with
      | const v =>
        by_cases hv : v = 0
        · subst hv; simp at h; subst h; simp [evalFlux]
        · simp [hv] at h
      | _ => simp at h
    | _ => simp at h
  | fluxAddZeroLeft =>
    cases src with
    | add a b =>
      cases a with
      | const v =>
        by_cases hv : v = 0
        · subst hv; simp at h; subst h; simp [evalFlux]
        · simp [hv] at h
      | _ => simp at h
    | _ => simp at h
  | fluxSubZeroRight =>
    cases src with
    | sub a b =>
      cases b with
      | const v =>
        by_cases hv : v = 0
        · subst hv; simp at h; subst h; simp [evalFlux]
        · simp [hv] at h
      | _ => simp at h
    | _ => simp at h
  | fluxSubSelf =>
    cases src with
    | sub a b =>
      dsimp only at h
      cases heq : (a == b)
      · simp [heq] at h
      · have hab : a = b := eq_of_beq heq
        subst hab; simp at h; subst h; simp [evalFlux]
    | _ => simp at h
  | fluxNegNeg =>
    cases src with
    | neg a =>
      cases a with
      | neg x => simp at h; subst h; simp [evalFlux]
      | _ => simp at h
    | _ => simp at h
  | fluxMinSelf =>
    cases src with
    | min a b =>
      dsimp only at h
      cases heq : (a == b)
      · simp [heq] at h
      · have hab : a = b := eq_of_beq heq
        subst hab; simp at h; subst h; simp [evalFlux]
    | _ => simp at h
  | fluxMaxSelf =>
    cases src with
    | max a b =>
      dsimp only at h
      cases heq : (a == b)
      · simp [heq] at h
      · have hab : a = b := eq_of_beq heq
        subst hab; simp at h; subst h; simp [evalFlux]
    | _ => simp at h
  | fluxSelectPosFromFact =>
    cases src with
    | select c t f =>
      cases c with
      | var i =>
        dsimp only at h
        cases hpos : factProvesPos ctx.valueFacts i
        · simp [hpos] at h
        · simp [hpos] at h; subst h
          have hnz := factProvesPos_sound ctx.valueFacts i env hfacts hpos
          have hcond : (env.getD i 0 != 0) = true := bne_iff_ne.mpr hnz
          simp only [evalFlux]
          simp only [hcond, ↓reduceIte]
      | _ => simp at h
    | _ => simp at h
  | fluxFuseFmaFastOnly =>
    have hfast : ctx.accuracy = .fast := by
      cases hacc : ctx.accuracy with
      | exact => rw [hacc] at hall; exact absurd hall (by decide)
      | fast => rfl
    cases src with
    | add a b =>
      cases a with
      | mul x y => simp at h; subst h; simp [evalFlux, hfast]
      | _ =>
        cases b with
        | mul x y => simp at h; subst h; simp [evalFlux, hfast, Int.add_comm]
        | _ => simp at h
    | _ => simp at h
  | phaseAddZeroRight | phaseSubSelf | phaseXorSelf | phaseAndIdem | phaseOrIdem | phaseThetaFold =>
    cases src <;> simp at h

private theorem tvStepEquiv_root_sound (ctx : TvContext) (src dst : FluxExpr) (env : List Int)
    (hfacts : envSatisfiesFacts ctx.valueFacts env)
    (hroot : allRewriteRules.any (fun r => applyFluxRule ctx r src == some dst) = true) :
    evalFlux ctx.accuracy env src = evalFlux ctx.accuracy env dst := by
  rw [List.any_eq_true] at hroot
  obtain ⟨r, _, hr⟩ := hroot
  exact applyFluxRule_sound ctx r src dst env hfacts (eq_of_beq hr)

theorem tvStepEquiv_sound :
    ∀ (src dst : FluxExpr) (ctx : TvContext) (env : List Int),
    envSatisfiesFacts ctx.valueFacts env →
    tvStepEquiv ctx src dst = true →
    evalFlux ctx.accuracy env src = evalFlux ctx.accuracy env dst := by
  intro src
  induction src with
  | const v =>
    intro dst ctx env hfacts h
    unfold tvStepEquiv at h
    cases heq : (FluxExpr.const v == dst)
    · rw [heq] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h
      cases hroot : allRewriteRules.any (fun r => applyFluxRule ctx r (.const v) == some dst)
      · rw [hroot] at h; simp at h
      · exact tvStepEquiv_root_sound ctx (.const v) dst env hfacts hroot
    · rw [eq_of_beq heq]
  | var i =>
    intro dst ctx env hfacts h
    unfold tvStepEquiv at h
    cases heq : (FluxExpr.var i == dst)
    · rw [heq] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h
      cases hroot : allRewriteRules.any (fun r => applyFluxRule ctx r (.var i) == some dst)
      · rw [hroot] at h; simp at h
      · exact tvStepEquiv_root_sound ctx (.var i) dst env hfacts hroot
    · rw [eq_of_beq heq]
  | add a b iha ihb =>
    intro dst ctx env hfacts h
    unfold tvStepEquiv at h
    cases heq : (FluxExpr.add a b == dst)
    · rw [heq] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h
      cases hroot : allRewriteRules.any (fun r => applyFluxRule ctx r (.add a b) == some dst)
      · rw [hroot] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h
        cases dst with
        | add a2 b2 =>
          simp only [Bool.and_eq_true] at h
          simp [evalFlux, iha a2 ctx env hfacts h.1, ihb b2 ctx env hfacts h.2]
        | _ => simp at h
      · exact tvStepEquiv_root_sound ctx (.add a b) dst env hfacts hroot
    · rw [eq_of_beq heq]
  | sub a b iha ihb =>
    intro dst ctx env hfacts h
    unfold tvStepEquiv at h
    cases heq : (FluxExpr.sub a b == dst)
    · rw [heq] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h
      cases hroot : allRewriteRules.any (fun r => applyFluxRule ctx r (.sub a b) == some dst)
      · rw [hroot] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h
        cases dst with
        | sub a2 b2 =>
          simp only [Bool.and_eq_true] at h
          simp [evalFlux, iha a2 ctx env hfacts h.1, ihb b2 ctx env hfacts h.2]
        | _ => simp at h
      · exact tvStepEquiv_root_sound ctx (.sub a b) dst env hfacts hroot
    · rw [eq_of_beq heq]
  | mul a b iha ihb =>
    intro dst ctx env hfacts h
    unfold tvStepEquiv at h
    cases heq : (FluxExpr.mul a b == dst)
    · rw [heq] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h
      cases hroot : allRewriteRules.any (fun r => applyFluxRule ctx r (.mul a b) == some dst)
      · rw [hroot] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h
        cases dst with
        | mul a2 b2 =>
          simp only [Bool.and_eq_true] at h
          simp [evalFlux, iha a2 ctx env hfacts h.1, ihb b2 ctx env hfacts h.2]
        | _ => simp at h
      · exact tvStepEquiv_root_sound ctx (.mul a b) dst env hfacts hroot
    · rw [eq_of_beq heq]
  | fma a b c iha ihb ihc =>
    intro dst ctx env hfacts h
    unfold tvStepEquiv at h
    cases heq : (FluxExpr.fma a b c == dst)
    · rw [heq] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h
      cases hroot : allRewriteRules.any (fun r => applyFluxRule ctx r (.fma a b c) == some dst)
      · rw [hroot] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h
        cases dst with
        | fma a2 b2 c2 =>
          simp only [Bool.and_eq_true] at h
          simp [evalFlux, iha a2 ctx env hfacts h.1.1, ihb b2 ctx env hfacts h.1.2, ihc c2 ctx env hfacts h.2]
        | _ => simp at h
      · exact tvStepEquiv_root_sound ctx (.fma a b c) dst env hfacts hroot
    · rw [eq_of_beq heq]
  | neg a iha =>
    intro dst ctx env hfacts h
    unfold tvStepEquiv at h
    cases heq : (FluxExpr.neg a == dst)
    · rw [heq] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h
      cases hroot : allRewriteRules.any (fun r => applyFluxRule ctx r (.neg a) == some dst)
      · rw [hroot] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h
        cases dst with
        | neg a2 => simp [evalFlux, iha a2 ctx env hfacts h]
        | _ => simp at h
      · exact tvStepEquiv_root_sound ctx (.neg a) dst env hfacts hroot
    · rw [eq_of_beq heq]
  | min a b iha ihb =>
    intro dst ctx env hfacts h
    unfold tvStepEquiv at h
    cases heq : (FluxExpr.min a b == dst)
    · rw [heq] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h
      cases hroot : allRewriteRules.any (fun r => applyFluxRule ctx r (.min a b) == some dst)
      · rw [hroot] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h
        cases dst with
        | min a2 b2 =>
          simp only [Bool.and_eq_true] at h
          simp [evalFlux, iha a2 ctx env hfacts h.1, ihb b2 ctx env hfacts h.2]
        | _ => simp at h
      · exact tvStepEquiv_root_sound ctx (.min a b) dst env hfacts hroot
    · rw [eq_of_beq heq]
  | max a b iha ihb =>
    intro dst ctx env hfacts h
    unfold tvStepEquiv at h
    cases heq : (FluxExpr.max a b == dst)
    · rw [heq] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h
      cases hroot : allRewriteRules.any (fun r => applyFluxRule ctx r (.max a b) == some dst)
      · rw [hroot] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h
        cases dst with
        | max a2 b2 =>
          simp only [Bool.and_eq_true] at h
          simp [evalFlux, iha a2 ctx env hfacts h.1, ihb b2 ctx env hfacts h.2]
        | _ => simp at h
      · exact tvStepEquiv_root_sound ctx (.max a b) dst env hfacts hroot
    · rw [eq_of_beq heq]
  | select c t f ihc iht ihf =>
    intro dst ctx env hfacts h
    unfold tvStepEquiv at h
    cases heq : (FluxExpr.select c t f == dst)
    · rw [heq] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h
      cases hroot : allRewriteRules.any (fun r => applyFluxRule ctx r (.select c t f) == some dst)
      · rw [hroot] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h
        cases dst with
        | select c2 t2 f2 =>
          simp only [Bool.and_eq_true] at h
          simp [evalFlux, ihc c2 ctx env hfacts h.1.1, iht t2 ctx env hfacts h.1.2, ihf f2 ctx env hfacts h.2]
        | _ => simp at h
      · exact tvStepEquiv_root_sound ctx (.select c t f) dst env hfacts hroot
    · rw [eq_of_beq heq]
  | letShare b body ihb ihbody =>
    intro dst ctx env hfacts h
    unfold tvStepEquiv at h
    cases heq : (FluxExpr.letShare b body == dst)
    · rw [heq] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h
      cases hroot : allRewriteRules.any (fun r => applyFluxRule ctx r (.letShare b body) == some dst)
      · rw [hroot] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h
        cases dst with
        | letShare b2 body2 =>
          simp only [Bool.and_eq_true] at h
          simp only [evalFlux]
          rw [ihb b2 ctx env hfacts h.1]
          have hEmpty : envSatisfiesFacts [] (evalFlux ctx.accuracy env b2 :: env) := by
            intro vf hmem; cases hmem
          exact ihbody body2 { ctx with valueFacts := [] } (evalFlux ctx.accuracy env b2 :: env) hEmpty h.2
        | _ => simp at h
      · exact tvStepEquiv_root_sound ctx (.letShare b body) dst env hfacts hroot
    · rw [eq_of_beq heq]

theorem tvTraceEquiv_sound (ctx : TvContext) :
    ∀ (tr : List FluxExpr) (cur dst : FluxExpr) (env : List Int),
    envSatisfiesFacts ctx.valueFacts env →
    tvTraceEquiv ctx cur dst tr = true →
    evalFlux ctx.accuracy env cur = evalFlux ctx.accuracy env dst := by
  intro tr
  induction tr with
  | nil =>
    intro cur dst env hfacts h
    exact tvStepEquiv_sound cur dst ctx env hfacts h
  | cons mid rest ih =>
    intro cur dst env hfacts h
    unfold tvTraceEquiv at h
    simp only [Bool.and_eq_true] at h
    rw [tvStepEquiv_sound cur mid ctx env hfacts h.1]
    exact ih mid dst env hfacts h.2

theorem applyPhaseRule_sound (r : RewriteRule) (src dst : PhaseExpr)
    (env : List (BitVec 32)) (h : applyPhaseRule r src = some dst) :
    evalPhase env src = evalPhase env dst := by
  unfold applyPhaseRule at h
  cases r with
  | phaseAddZeroRight =>
    cases src with
    | add32 a b =>
      cases b with
      | const32 v =>
        by_cases hv : v = 0#32
        · subst hv; simp at h; subst h; simp [evalPhase]
        · simp [hv] at h
      | _ => simp at h
    | _ => simp at h
  | phaseSubSelf =>
    cases src with
    | sub32 a b =>
      dsimp only at h
      cases heq : (a == b)
      · simp [heq] at h
      · have hab : a = b := eq_of_beq heq
        subst hab; simp at h; subst h; simp [evalPhase]
    | _ => simp at h
  | phaseXorSelf =>
    cases src with
    | xor32 a b =>
      dsimp only at h
      cases heq : (a == b)
      · simp [heq] at h
      · have hab : a = b := eq_of_beq heq
        subst hab; simp at h; subst h; simp [evalPhase]
    | _ => simp at h
  | phaseAndIdem =>
    cases src with
    | and32 a b =>
      dsimp only at h
      cases heq : (a == b)
      · simp [heq] at h
      · have hab : a = b := eq_of_beq heq
        subst hab; simp at h; subst h; simp [evalPhase]
    | _ => simp at h
  | phaseOrIdem =>
    cases src with
    | or32 a b =>
      dsimp only at h
      cases heq : (a == b)
      · simp [heq] at h
      · have hab : a = b := eq_of_beq heq
        subst hab; simp at h; subst h; simp [evalPhase]
    | _ => simp at h
  | phaseThetaFold =>
    cases src with
    | theta init delta trips =>
      cases init with
      | const32 v => simp at h; subst h; simp [evalPhase]
      | _ => simp at h
    | _ => simp at h
  | fluxAddZeroRight | fluxAddZeroLeft | fluxSubZeroRight | fluxSubSelf | fluxNegNeg
  | fluxMinSelf | fluxMaxSelf | fluxSelectPosFromFact | fluxFuseFmaFastOnly =>
    cases src <;> simp at h

private theorem applyPhaseRule_getD_sound (r : RewriteRule) (e : PhaseExpr) (env : List (BitVec 32)) :
    evalPhase env ((applyPhaseRule r e).getD e) = evalPhase env e := by
  cases h : applyPhaseRule r e with
  | none => rfl
  | some dst => exact (applyPhaseRule_sound r e dst env h).symm

theorem optimizePhaseExpr_sound : ∀ (src : PhaseExpr) (env : List (BitVec 32)),
    evalPhase env (optimizePhaseExpr src) = evalPhase env src := by
  intro src
  induction src with
  | const32 v => intro env; rfl
  | var32 i => intro env; rfl
  | add32 a b iha ihb =>
    intro env; unfold optimizePhaseExpr
    rw [applyPhaseRule_getD_sound]; simp [evalPhase, iha env, ihb env]
  | sub32 a b iha ihb =>
    intro env; unfold optimizePhaseExpr
    rw [applyPhaseRule_getD_sound]; simp [evalPhase, iha env, ihb env]
  | mul32 a b iha ihb =>
    intro env; unfold optimizePhaseExpr; simp [evalPhase, iha env, ihb env]
  | divS32 a b iha ihb =>
    intro env; unfold optimizePhaseExpr; simp [evalPhase, iha env, ihb env]
  | remS32 a b iha ihb =>
    intro env; unfold optimizePhaseExpr; simp [evalPhase, iha env, ihb env]
  | and32 a b iha ihb =>
    intro env; unfold optimizePhaseExpr
    rw [applyPhaseRule_getD_sound]; simp [evalPhase, iha env, ihb env]
  | or32 a b iha ihb =>
    intro env; unfold optimizePhaseExpr
    rw [applyPhaseRule_getD_sound]; simp [evalPhase, iha env, ihb env]
  | xor32 a b iha ihb =>
    intro env; unfold optimizePhaseExpr
    rw [applyPhaseRule_getD_sound]; simp [evalPhase, iha env, ihb env]
  | eq32 a b iha ihb =>
    intro env; unfold optimizePhaseExpr; simp [evalPhase, iha env, ihb env]
  | ltS32 a b iha ihb =>
    intro env; unfold optimizePhaseExpr; simp [evalPhase, iha env, ihb env]
  | gamma c t f ihc iht ihf =>
    intro env; unfold optimizePhaseExpr; simp [evalPhase, ihc env, iht env, ihf env]
  | theta init d n ihi =>
    intro env; unfold optimizePhaseExpr
    rw [applyPhaseRule_getD_sound]; simp [evalPhase, ihi env]

theorem tvCheckCached_preserves_valid (cache : List TvCacheEntry) (ctx : TvContext)
    (src dst : FluxExpr) (tr : List FluxExpr) (ok : Bool) (cache' : List TvCacheEntry)
    (hvalid : CacheValid cache)
    (h : tvCheckCached cache ctx src dst tr = (ok, cache')) :
    CacheValid cache' := by
  unfold tvCheckCached at h
  cases hhit : tvCacheHit cache ctx src dst
  · rw [hhit] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h
    cases htr : tvTraceEquiv ctx src dst tr
    · rw [htr] at h; simp at h; cases h.2; exact hvalid
    · rw [htr] at h; simp at h; cases h.2
      intro e heMem
      cases heMem with
      | head =>
        exact ⟨rfl, rfl, rfl, fun env hf => tvTraceEquiv_sound ctx tr src dst env hf htr⟩
      | tail _ htail =>
        exact hvalid e htail
  · rw [hhit] at h; simp at h; cases h.2; exact hvalid

theorem tvCheckCached_sound (cache : List TvCacheEntry) (ctx : TvContext) (src dst : FluxExpr)
    (tr : List FluxExpr) (cache' : List TvCacheEntry) (env : List Int)
    (hvalid : CacheValid cache) (hfacts : envSatisfiesFacts ctx.valueFacts env)
    (h : tvCheckCached cache ctx src dst tr = (true, cache')) :
    evalFlux ctx.accuracy env src = evalFlux ctx.accuracy env dst := by
  unfold tvCheckCached at h
  cases hhit : tvCacheHit cache ctx src dst
  · rw [hhit] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h
    cases htr : tvTraceEquiv ctx src dst tr
    · rw [htr] at h; simp at h
    · exact tvTraceEquiv_sound ctx tr src dst env hfacts htr
  · unfold tvCacheHit at hhit
    rw [List.any_eq_true] at hhit
    obtain ⟨e, heMem, heEq⟩ := hhit
    simp only [Bool.and_eq_true] at heEq
    have hsrc : e.src = src := eq_of_beq heEq.1.1.2
    have hdst : e.dst = dst := eq_of_beq heEq.1.2
    have hctx : e.ctx = ctx := eq_of_beq heEq.2
    have hsem := (hvalid e heMem).2.2.2 env
    rw [hsrc, hdst, hctx] at hsem
    exact hsem hfacts

private theorem tvStepEquiv_refl (ctx : TvContext) (e : FluxExpr) :
    tvStepEquiv ctx e e = true := by
  unfold tvStepEquiv
  simp

private theorem tvTraceEquiv_append (ctx : TvContext) :
    ∀ (tr1 : List FluxExpr) (a b c : FluxExpr),
    tvTraceEquiv ctx a b tr1 = true →
    tvStepEquiv ctx b c = true →
    tvTraceEquiv ctx a c (tr1 ++ [b]) = true := by
  intro tr1
  induction tr1 with
  | nil =>
    intro a b c h1 h2
    simp [tvTraceEquiv] at h1 ⊢
    exact ⟨h1, h2⟩
  | cons m rest ih =>
    intro a b c h1 h2
    unfold tvTraceEquiv at h1
    simp only [Bool.and_eq_true] at h1
    simp only [List.cons_append, tvTraceEquiv, Bool.and_eq_true]
    exact ⟨h1.1, ih m b c h1.2 h2⟩

private theorem pgoStep_maintains_trace (src : FluxExpr) (st st' : PgoExecState)
    (htr : tvTraceEquiv st.ctx src st.expr st.trace = true)
    (h : pgoStep st = some st') :
    tvTraceEquiv st'.ctx src st'.expr st'.trace = true ∧ st'.ctx = st.ctx := by
  unfold pgoStep at h
  cases hz : (st.stepsLeft == 0 || st.conflictsLeft == 0)
  · rw [hz] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h
    cases hr : st.remaining with
    | nil => rw [hr] at h; cases h
    | cons r rs =>
      rw [hr] at h; dsimp only at h
      cases ha : applyFluxRule st.ctx r st.expr with
      | none =>
        rw [ha] at h; cases h; exact ⟨htr, rfl⟩
      | some e' =>
        rw [ha] at h; dsimp only at h
        cases htv : tvStepEquiv st.ctx st.expr e'
        · rw [htv] at h; simp at h; cases h; exact ⟨htr, rfl⟩
        · rw [htv] at h; simp at h; cases h
          exact ⟨tvTraceEquiv_append st.ctx st.trace src st.expr e' htr htv, rfl⟩
  · rw [hz] at h; simp at h

private theorem runPgoAux_trace_valid (src : FluxExpr) :
    ∀ (fuel : Nat) (st : PgoExecState),
    tvTraceEquiv st.ctx src st.expr st.trace = true →
    tvTraceEquiv st.ctx src (runPgoAux st fuel).1 (runPgoAux st fuel).2 = true := by
  intro fuel
  induction fuel with
  | zero => intro st h; exact h
  | succ k ih =>
    intro st h
    unfold runPgoAux
    cases hs : pgoStep st with
    | none => exact h
    | some st' =>
      have ⟨htr', hctx⟩ := pgoStep_maintains_trace src st st' h hs
      have hres := ih st' htr'
      rw [hctx] at hres
      exact hres

theorem runPgoWithTrace_self_validates (b : PgoBudget) (ctx : TvContext) (src : FluxExpr) :
    let (dst, tr) := runPgoWithTrace b ctx src
    (tvCheckCached [] ctx src dst tr).1 = true := by
  have hinit : tvTraceEquiv ctx src src [] = true := tvStepEquiv_refl ctx src
  have hvalid := runPgoAux_trace_valid src (b.maxSteps + 1)
    { expr := src, trace := [], ctx := ctx, remaining := allRewriteRules,
      stepsLeft := b.maxSteps, conflictsLeft := b.maxConflicts } hinit
  dsimp only [runPgoWithTrace] at hvalid ⊢
  simp [tvCheckCached, tvCacheHit, hvalid]

theorem runPgoWithTrace_preserves_sem (b : PgoBudget) (ctx : TvContext) (src : FluxExpr)
    (env : List Int) (hfacts : envSatisfiesFacts ctx.valueFacts env) :
    evalFlux ctx.accuracy env (runPgoWithTrace b ctx src).1 = evalFlux ctx.accuracy env src := by
  have hinit : tvTraceEquiv ctx src src [] = true := tvStepEquiv_refl ctx src
  have hvalid := runPgoAux_trace_valid src (b.maxSteps + 1)
    { expr := src, trace := [], ctx := ctx, remaining := allRewriteRules,
      stepsLeft := b.maxSteps, conflictsLeft := b.maxConflicts } hinit
  exact (tvTraceEquiv_sound ctx _ src _ env hfacts hvalid).symm

private theorem pgo_halts_aux : ∀ (steps : Nat) (conflicts : Nat) (expr : FluxExpr)
    (tr : List FluxExpr) (ctx : TvContext) (rem : List RewriteRule),
    WcetHalts pgoStep (steps + 1)
      { expr := expr, trace := tr, ctx := ctx, remaining := rem,
        stepsLeft := steps, conflictsLeft := conflicts } := by
  intro steps
  induction steps with
  | zero =>
    intro conflicts expr tr ctx rem
    refine ⟨0, Nat.zero_le _,
      { expr := expr, trace := tr, ctx := ctx, remaining := rem,
        stepsLeft := 0, conflictsLeft := conflicts }, rfl, ?_⟩
    simp [pgoStep]
  | succ k ih =>
    intro conflicts expr tr ctx rem
    cases conflicts with
    | zero =>
      refine ⟨0, Nat.zero_le _,
        { expr := expr, trace := tr, ctx := ctx, remaining := rem,
          stepsLeft := k + 1, conflictsLeft := 0 }, rfl, ?_⟩
      simp [pgoStep]
    | succ c =>
      cases rem with
      | nil =>
        refine ⟨0, Nat.zero_le _,
          { expr := expr, trace := tr, ctx := ctx, remaining := [],
            stepsLeft := k + 1, conflictsLeft := c + 1 }, rfl, ?_⟩
        simp [pgoStep]
      | cons r rs =>
        cases ha : applyFluxRule ctx r expr with
        | none =>
          obtain ⟨n, hn, sf, hiter, hhalt⟩ := ih c expr tr ctx rs
          refine ⟨n + 1, by omega, sf, ?_, hhalt⟩
          let s0 : PgoExecState := { expr := expr, trace := tr, ctx := ctx, remaining := r :: rs, stepsLeft := k + 1, conflictsLeft := c + 1 }
          let s1 : PgoExecState := { expr := expr, trace := tr, ctx := ctx, remaining := rs, stepsLeft := k, conflictsLeft := c }
          have hstep : pgoStep s0 = some s1 := by simp [s0, s1, pgoStep, ha]
          simpa [s0, s1, iterateStep, hstep] using hiter
        | some e' =>
          cases htv : tvStepEquiv ctx expr e'
          · obtain ⟨n, hn, sf, hiter, hhalt⟩ := ih c expr tr ctx rs
            refine ⟨n + 1, by omega, sf, ?_, hhalt⟩
            let s0 : PgoExecState := { expr := expr, trace := tr, ctx := ctx, remaining := r :: rs, stepsLeft := k + 1, conflictsLeft := c + 1 }
            let s1 : PgoExecState := { expr := expr, trace := tr, ctx := ctx, remaining := rs, stepsLeft := k, conflictsLeft := c }
            have hstep : pgoStep s0 = some s1 := by simp [s0, s1, pgoStep, ha, htv]
            simpa [s0, s1, iterateStep, hstep] using hiter
          · obtain ⟨n, hn, sf, hiter, hhalt⟩ := ih (c + 1) e' (tr ++ [expr]) ctx rs
            refine ⟨n + 1, by omega, sf, ?_, hhalt⟩
            let s0 : PgoExecState := { expr := expr, trace := tr, ctx := ctx, remaining := r :: rs, stepsLeft := k + 1, conflictsLeft := c + 1 }
            let s1 : PgoExecState := { expr := e', trace := tr ++ [expr], ctx := ctx, remaining := rs, stepsLeft := k, conflictsLeft := c + 1 }
            have hstep : pgoStep s0 = some s1 := by simp [s0, s1, pgoStep, ha, htv]
            simpa [s0, s1, iterateStep, hstep] using hiter

theorem verifiedCompilerTvWitness : VerifiedCompilerTV backendCompilerImpl := {
  allRulesExact := rfl
  allRulesComplete := allRewriteRules_complete
  optimizeFluxMatches := fun _ _ _ => rfl
  verifyFluxMatches := fun _ _ _ _ _ => rfl
  applyPhaseMatches := fun _ _ => rfl
  stepPgoMatches := fun _ => rfl
  phaseRuleSound := applyPhaseRule_sound
  phaseOptPreservesSem := optimizePhaseExpr_sound
  phaseOptNonVacuous := by decide
  cachePreservesValid := tvCheckCached_preserves_valid
  cacheSound := tvCheckCached_sound
  pgoSelfValidates := runPgoWithTrace_self_validates
  pgoPreservesSem := runPgoWithTrace_preserves_sem
  pgoHalts := fun b ctx src => pgo_halts_aux b.maxSteps b.maxConflicts src [] ctx allRewriteRules
  obsExact := fun _ _ _ _ => rfl
  obsDet := fun _ _ _ => rfl
}

end Wrela.Proof.CompilerTV
