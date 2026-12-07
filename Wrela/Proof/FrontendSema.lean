/-
Pure-Kernel Frontend & Decidable Verifier Soundness Proofs (`Wrela.Proof.FrontendSema`).

Pure-Kernel Tier (zero Mathlib, zero `bv_decide`, checked by `leanchecker-paranoid` + `nanoda_bin`).
Directly proves `VerifiedFrontendSema runtimeFrontendImpl` (including masked `SimStore` read-back,
lowering refinement, `WcetHalts`, soundness of `.proved` and `.refutedConcrete cex`, and non-vacuity).
-/

import Wrela.Spec.FrontendSema
import Wrela.Impl.Frontend.Sema
import Wrela.Impl.Frontend.VcGen

namespace Wrela.Proof.FrontendSema

open Wrela.Spec.Genesis
open Wrela.Spec.FrontendSema
open Wrela.Impl.Frontend.Sema
open Wrela.Impl.Frontend.VcGen

private theorem freeVars_bin_split (xs ys : List Nat)
    (h : (xs ++ ys.filter (fun y => !xs.contains y)).isEmpty = true) :
    xs.isEmpty = true ∧ ys.isEmpty = true := by
  cases xs with
  | nil =>
    simp only [List.nil_append, List.contains_nil, Bool.not_false] at h
    cases ys with
    | nil => exact ⟨rfl, rfl⟩
    | cons _ _ => simp at h
  | cons _ _ => simp at h

private theorem evalVcInt_closed (vc : VcExpr) (hclosed : (vcFreeVars vc).isEmpty = true)
    (env : List (Nat × Int)) :
    evalVcInt env vc = evalVcInt [] vc := by
  induction vc with
  | litBool _ => rfl
  | litInt _ => rfl
  | var _ => simp [vcFreeVars] at hclosed
  | add a b iha ihb =>
    have ⟨ha, hb⟩ := freeVars_bin_split _ _ hclosed
    simp only [evalVcInt, iha ha, ihb hb]
  | sub a b iha ihb =>
    have ⟨ha, hb⟩ := freeVars_bin_split _ _ hclosed
    simp only [evalVcInt, iha ha, ihb hb]
  | mulConst k a iha =>
    simp only [evalVcInt, iha hclosed]
  | eq a b iha ihb =>
    have ⟨ha, hb⟩ := freeVars_bin_split _ _ hclosed
    simp only [evalVcInt, iha ha, ihb hb]
  | le a b iha ihb =>
    have ⟨ha, hb⟩ := freeVars_bin_split _ _ hclosed
    simp only [evalVcInt, iha ha, ihb hb]
  | lt a b iha ihb =>
    have ⟨ha, hb⟩ := freeVars_bin_split _ _ hclosed
    simp only [evalVcInt, iha ha, ihb hb]
  | not a iha =>
    simp only [evalVcInt, iha hclosed]
  | and a b iha ihb =>
    have ⟨ha, hb⟩ := freeVars_bin_split _ _ hclosed
    simp only [evalVcInt, iha ha, ihb hb]
  | or a b iha ihb =>
    have ⟨ha, hb⟩ := freeVars_bin_split _ _ hclosed
    simp only [evalVcInt, iha ha, ihb hb]
  | implies a b iha ihb =>
    have ⟨ha, hb⟩ := freeVars_bin_split _ _ hclosed
    simp only [evalVcInt, iha ha, ihb hb]
  | modNat a m iha =>
    simp only [evalVcInt, iha hclosed]

private theorem evalVc_closed (vc : VcExpr) (hclosed : (vcFreeVars vc).isEmpty = true)
    (env : List (Nat × Int)) :
    evalVc vc env = evalVc vc [] := by
  induction vc with
  | litBool _ => rfl
  | litInt _ => rfl
  | var _ => simp [vcFreeVars] at hclosed
  | add a b _ _ =>
    have ⟨ha, hb⟩ := freeVars_bin_split _ _ hclosed
    simp only [evalVc, evalVcInt_closed a ha env, evalVcInt_closed b hb env]
  | sub a b _ _ =>
    have ⟨ha, hb⟩ := freeVars_bin_split _ _ hclosed
    simp only [evalVc, evalVcInt_closed a ha env, evalVcInt_closed b hb env]
  | mulConst k a _ =>
    simp only [evalVc, evalVcInt_closed a hclosed env]
  | eq a b _ _ =>
    have ⟨ha, hb⟩ := freeVars_bin_split _ _ hclosed
    simp only [evalVc, evalVcInt_closed a ha env, evalVcInt_closed b hb env]
  | le a b _ _ =>
    have ⟨ha, hb⟩ := freeVars_bin_split _ _ hclosed
    simp only [evalVc, evalVcInt_closed a ha env, evalVcInt_closed b hb env]
  | lt a b _ _ =>
    have ⟨ha, hb⟩ := freeVars_bin_split _ _ hclosed
    simp only [evalVc, evalVcInt_closed a ha env, evalVcInt_closed b hb env]
  | not a iha =>
    simp only [evalVc, iha hclosed]
  | and a b iha ihb =>
    have ⟨ha, hb⟩ := freeVars_bin_split _ _ hclosed
    simp only [evalVc, iha ha, ihb hb]
  | or a b iha ihb =>
    have ⟨ha, hb⟩ := freeVars_bin_split _ _ hclosed
    simp only [evalVc, iha ha, ihb hb]
  | implies a b iha ihb =>
    have ⟨ha, hb⟩ := freeVars_bin_split _ _ hclosed
    simp only [evalVc, iha ha, ihb hb]
  | modNat a m _ =>
    simp only [evalVc, evalVcInt_closed a hclosed env]

private theorem isImpliesLtLe_sound (a b : VcExpr) (h : isImpliesLtLe a b = true)
    (env : List (Nat × Int)) : evalVc (.implies a b) env = true := by
  cases a with
  | lt x1 y1 =>
    cases b with
    | le x2 y2 =>
      simp only [isImpliesLtLe, Bool.and_eq_true, beq_iff_eq] at h
      rcases h with ⟨hx, hy⟩
      subst hx; subst hy
      simp only [evalVc, Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq]
      omega
    | litBool _ | litInt _ | var _ | add _ _ | sub _ _ | mulConst _ _
    | eq _ _ | lt _ _ | not _ | and _ _ | or _ _ | implies _ _ | modNat _ _ =>
      simp [isImpliesLtLe] at h
  | litBool _ | litInt _ | var _ | add _ _ | sub _ _ | mulConst _ _
  | eq _ _ | le _ _ | not _ | and _ _ | or _ _ | implies _ _ | modNat _ _ =>
    simp [isImpliesLtLe] at h

private theorem isExcludedMiddle_sound (a b : VcExpr) (h : isExcludedMiddle a b = true)
    (env : List (Nat × Int)) : evalVc (.or a b) env = true := by
  unfold isExcludedMiddle at h
  simp only [Bool.or_eq_true] at h
  cases h with
  | inl hb =>
    cases b with
    | not b' =>
      simp only [beq_iff_eq] at hb
      subst hb
      simp only [evalVc]
      cases evalVc a env <;> rfl
    | litBool _ | litInt _ | var _ | add _ _ | sub _ _ | mulConst _ _
    | eq _ _ | le _ _ | lt _ _ | and _ _ | or _ _ | implies _ _ | modNat _ _ =>
      simp at hb
  | inr ha =>
    cases a with
    | not a' =>
      simp only [beq_iff_eq] at ha
      subst ha
      simp only [evalVc]
      cases evalVc a' env <;> rfl
    | litBool _ | litInt _ | var _ | add _ _ | sub _ _ | mulConst _ _
    | eq _ _ | le _ _ | lt _ _ | and _ _ | or _ _ | implies _ _ | modNat _ _ =>
      simp at ha

private theorem isLtAddPos_sound (a b : VcExpr) (h : isLtAddPos a b = true)
    (env : List (Nat × Int)) : evalVc (.lt a b) env = true := by
  cases b with
  | add x y =>
    cases y with
    | litInt k =>
      simp only [isLtAddPos, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
      rcases h with ⟨hax, hk⟩
      subst hax
      simp only [evalVc, evalVcInt]
      exact decide_eq_true (by omega)
    | litBool _ | var _ | add _ _ | sub _ _ | mulConst _ _
    | eq _ _ | le _ _ | lt _ _ | not _ | and _ _ | or _ _ | implies _ _ | modNat _ _ =>
      simp [isLtAddPos] at h
  | litBool _ | litInt _ | var _ | sub _ _ | mulConst _ _
  | eq _ _ | le _ _ | lt _ _ | not _ | and _ _ | or _ _ | implies _ _ | modNat _ _ =>
    simp [isLtAddPos] at h

private theorem isStructuralTautology_sound (vc : VcExpr)
    (ht : isStructuralTautology vc = true) (env : List (Nat × Int)) :
    evalVc vc env = true := by
  induction vc with
  | litBool b =>
    cases b <;> simp [isStructuralTautology, evalVc] at ht ⊢
  | litInt _ | var _ | add _ _ | sub _ _ | mulConst _ _ | not _ | modNat _ _ =>
    simp [isStructuralTautology] at ht
  | eq a b _ _ =>
    simp only [isStructuralTautology, beq_iff_eq] at ht
    subst ht
    simp [evalVc]
  | le a b _ _ =>
    simp only [isStructuralTautology, beq_iff_eq] at ht
    subst ht
    simp [evalVc]
  | lt a b _ _ =>
    exact isLtAddPos_sound a b ht env
  | and a b iha ihb =>
    simp only [isStructuralTautology, Bool.and_eq_true] at ht
    simp [evalVc, iha ht.1, ihb ht.2]
  | or a b iha ihb =>
    simp only [isStructuralTautology, Bool.or_eq_true] at ht
    rcases ht with (ha | hb) | hem
    · simp [evalVc, iha ha]
    · simp [evalVc, ihb hb]
    · exact isExcludedMiddle_sound a b hem env
  | implies a b _ _ =>
    simp only [isStructuralTautology, Bool.or_eq_true] at ht
    rcases ht with ((heq | hbtrue) | hafalse) | hltle
    · have h := eq_of_beq heq
      subst h
      simp only [evalVc]
      cases evalVc a env <;> rfl
    · cases b with
      | litBool bb =>
        cases bb
        · simp at hbtrue
        · simp [evalVc]
      | litInt _ | var _ | add _ _ | sub _ _ | mulConst _ _ | eq _ _ | le _ _
      | lt _ _ | not _ | and _ _ | or _ _ | implies _ _ | modNat _ _ =>
        simp at hbtrue
    · cases a with
      | litBool ba =>
        cases ba
        · simp [evalVc]
        · simp at hafalse
      | litInt _ | var _ | add _ _ | sub _ _ | mulConst _ _ | eq _ _ | le _ _
      | lt _ _ | not _ | and _ _ | or _ _ | implies _ _ | modNat _ _ =>
        simp at hafalse
    · exact isImpliesLtLe_sound a b hltle env

theorem verifyVcSound_proved (vc : VcExpr) (hp : verifyVcSound vc = .proved)
    (env : List (Nat × Int)) : evalVc vc env = true := by
  unfold verifyVcSound at hp
  cases ht : isStructuralTautology vc
  · simp only [ht, Bool.false_eq_true, ↓reduceIte] at hp
    cases hc : (vcFreeVars vc).isEmpty
    · simp only [hc, Bool.false_eq_true, ↓reduceIte] at hp
      cases hcex : findConcreteCex vc with
      | none => simp [hcex] at hp
      | some c =>
        simp only [hcex] at hp
        cases hchk : (evalVc vc c == false) <;> simp [hchk] at hp
    · simp only [hc, ↓reduceIte] at hp
      cases hev : evalVc vc []
      · simp [hev] at hp
      · rw [evalVc_closed vc hc env, hev]
  · exact isStructuralTautology_sound vc ht env

theorem verifyVcSound_refuted (vc : VcExpr) (cex : List (Nat × Int))
    (hr : verifyVcSound vc = .refutedConcrete cex) : evalVc vc cex = false := by
  unfold verifyVcSound at hr
  cases ht : isStructuralTautology vc
  · simp only [ht, Bool.false_eq_true, ↓reduceIte] at hr
    cases hc : (vcFreeVars vc).isEmpty
    · simp only [hc, Bool.false_eq_true, ↓reduceIte] at hr
      cases hcex : findConcreteCex vc with
      | none => simp [hcex] at hr
      | some c =>
        simp only [hcex] at hr
        cases hchk : (evalVc vc c == false)
        · simp [hchk] at hr
        · simp only [hchk, ↓reduceIte, VerifyResult.refutedConcrete.injEq] at hr
          subst hr
          exact eq_of_beq hchk
    · simp only [hc, ↓reduceIte] at hr
      cases hev : evalVc vc []
      · simp only [hev, Bool.false_eq_true, ↓reduceIte, VerifyResult.refutedConcrete.injEq] at hr
        subst hr
        exact hev
      · simp [hev] at hr
  · simp [ht] at hr

private theorem simWriteMasked_readBack (st : SimStore) (mods : List Nat) (b o w : Nat)
    (v : Int) (st' : SimStore) (h : simWriteMasked st mods b o w v = some st') :
    simReadMasked st' b o w = v := by
  unfold simWriteMasked at h
  by_cases hc : mods.contains (simMaskedAddr b o st.simMask w) = true
  · simp only [hc, ↓reduceIte, Option.some.injEq] at h
    subst h
    simp [simReadMasked, lookupEnv]
  · simp only [hc] at h
    cases h

private theorem vcWorkStep_halts (vcs : List VcExpr) :
    WcetHalts vcWorkStep vcs.length vcs := by
  induction vcs with
  | nil => exact ⟨0, Nat.le_refl 0, [], rfl, rfl⟩
  | cons _ rest ih =>
    rcases ih with ⟨n, hle, sf, hiter, hhalt⟩
    exact ⟨n + 1, Nat.succ_le_succ hle, sf, hiter, hhalt⟩

theorem verifiedFrontendSemaWitness : VerifiedFrontendSema runtimeFrontendImpl := {
  allSolversExact := rfl
  semaExact := fun _ => rfl
  simWriteExact := fun _ _ _ _ _ _ => rfl
  simWriteReadBack := simWriteMasked_readBack
  lowerExact := fun _ => rfl
  verifyProvedSound := verifyVcSound_proved
  verifyRefutedSound := verifyVcSound_refuted
  acceptsExact := fun _ => rfl
  failedAbstractHardErr := fun _ => rfl
  cacheKeyExact := fun _ => rfl
  cacheKeyInjective := fun m1 m2 hne heq => by
    unfold runtimeFrontendImpl vcCacheKey at heq
    dsimp only at heq
    injection heq with h1 h2
    cases hne with
    | inl hm => exact hm h1
    | inr hc => exact hc h2
  nonVacuousProvedLit := rfl
  nonVacuousProvedImp := by decide
  nonVacuousProvedArith := by decide
  nonVacuousRefutedLit := ⟨[], rfl⟩
  nonVacuousRefutedCiph := ⟨[(0, 1)], by decide⟩
  vcQueueWcet := vcWorkStep_halts
  obsExact := fun _ => rfl
  obsDet := fun _ => rfl
}

/-- Valuation mapping shifted LIA difference variable indices (`0` = zero origin, `id + 1` =
    user variable `id`) back to the `VcExpr` environment `env`. -/
def evalLiaVar (env : List (Nat × Int)) : Nat → Int
  | 0 => 0
  | n + 1 => lookupEnv env n

/-- Exact Pure-Kernel soundness & completeness of `VcGen.vcToLiaDiff?`: every extracted
    difference constraint `(u, v, c)` is logically equivalent to `evalVc vc env = true`
    under the shifted valuation `evalLiaVar` (preventing any collision with LIA var `0`). -/
theorem vcToLiaDiff_sound (vc : VcExpr) (u v : Nat) (c : Int)
    (h : vcToLiaDiff? vc = some (u, v, c)) (env : List (Nat × Int)) :
    evalVc vc env = true ↔ evalLiaVar env u - evalLiaVar env v ≤ c := by
  cases vc with
  | le a b =>
    unfold vcToLiaDiff? at h
    dsimp only at h
    cases a with
    | var ia =>
      cases b with
      | var ib =>
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl, rfl⟩
        simp only [evalVc, decide_eq_true_eq]; simp [evalVcInt, evalLiaVar]; try (constructor <;> intro h' <;> omega)
      | litInt kb =>
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl, rfl⟩
        simp only [evalVc, decide_eq_true_eq]; simp [evalVcInt, evalLiaVar]; try (constructor <;> intro h' <;> omega)
      | add ba bb =>
        cases ba with
        | var ib =>
          cases bb with
          | litInt kb =>
            simp only [Option.some.injEq, Prod.mk.injEq] at h
            rcases h with ⟨rfl, rfl, rfl⟩
            simp only [evalVc, decide_eq_true_eq]; simp [evalVcInt, evalLiaVar]; try (constructor <;> intro h' <;> omega)
          | litBool _ | var _ | add _ _ | sub _ _ | mulConst _ _ | eq _ _ | le _ _
          | lt _ _ | not _ | and _ _ | or _ _ | implies _ _ | modNat _ _ => cases h
        | litInt kb =>
          cases bb with
          | var ib =>
            simp only [Option.some.injEq, Prod.mk.injEq] at h
            rcases h with ⟨rfl, rfl, rfl⟩
            simp only [evalVc, decide_eq_true_eq]; simp [evalVcInt, evalLiaVar]; try (constructor <;> intro h' <;> omega)
          | litBool _ | litInt _ | add _ _ | sub _ _ | mulConst _ _ | eq _ _ | le _ _
          | lt _ _ | not _ | and _ _ | or _ _ | implies _ _ | modNat _ _ => cases h
        | litBool _ | add _ _ | sub _ _ | mulConst _ _ | eq _ _ | le _ _
        | lt _ _ | not _ | and _ _ | or _ _ | implies _ _ | modNat _ _ => cases h
      | sub ba bb =>
        cases ba with
        | var ib =>
          cases bb with
          | litInt kb =>
            simp only [Option.some.injEq, Prod.mk.injEq] at h
            rcases h with ⟨rfl, rfl, rfl⟩
            simp only [evalVc, decide_eq_true_eq]; simp [evalVcInt, evalLiaVar]; try (constructor <;> intro h' <;> omega)
          | litBool _ | var _ | add _ _ | sub _ _ | mulConst _ _ | eq _ _ | le _ _
          | lt _ _ | not _ | and _ _ | or _ _ | implies _ _ | modNat _ _ => cases h
        | litBool _ | litInt _ | add _ _ | sub _ _ | mulConst _ _ | eq _ _ | le _ _
        | lt _ _ | not _ | and _ _ | or _ _ | implies _ _ | modNat _ _ => cases h
      | litBool _ | mulConst _ _ | eq _ _ | le _ _
      | lt _ _ | not _ | and _ _ | or _ _ | implies _ _ | modNat _ _ => cases h
    | litInt ka =>
      cases b with
      | var ib =>
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl, rfl⟩
        simp only [evalVc, decide_eq_true_eq]; simp [evalVcInt, evalLiaVar]; try (constructor <;> intro h' <;> omega)
      | litBool _ | litInt _ | add _ _ | sub _ _ | mulConst _ _ | eq _ _ | le _ _
      | lt _ _ | not _ | and _ _ | or _ _ | implies _ _ | modNat _ _ => cases h
    | add aa ab =>
      cases b with
      | var ib =>
        cases aa with
        | var ia =>
          cases ab with
          | litInt ka =>
            simp only [Option.some.injEq, Prod.mk.injEq] at h
            rcases h with ⟨rfl, rfl, rfl⟩
            simp only [evalVc, decide_eq_true_eq]; simp [evalVcInt, evalLiaVar]; try (constructor <;> intro h' <;> omega)
          | litBool _ | var _ | add _ _ | sub _ _ | mulConst _ _ | eq _ _ | le _ _
          | lt _ _ | not _ | and _ _ | or _ _ | implies _ _ | modNat _ _ => cases h
        | litInt ka =>
          cases ab with
          | var ia =>
            simp only [Option.some.injEq, Prod.mk.injEq] at h
            rcases h with ⟨rfl, rfl, rfl⟩
            simp only [evalVc, decide_eq_true_eq]; simp [evalVcInt, evalLiaVar]; try (constructor <;> intro h' <;> omega)
          | litBool _ | litInt _ | add _ _ | sub _ _ | mulConst _ _ | eq _ _ | le _ _
          | lt _ _ | not _ | and _ _ | or _ _ | implies _ _ | modNat _ _ => cases h
        | litBool _ | add _ _ | sub _ _ | mulConst _ _ | eq _ _ | le _ _
        | lt _ _ | not _ | and _ _ | or _ _ | implies _ _ | modNat _ _ => cases h
      | litBool _ | litInt _ | add _ _ | sub _ _ | mulConst _ _ | eq _ _ | le _ _
      | lt _ _ | not _ | and _ _ | or _ _ | implies _ _ | modNat _ _ => cases h
    | sub aa ab =>
      cases aa with
      | var ia =>
        cases ab with
        | var ib =>
          cases b with
          | litInt kb =>
            simp only [Option.some.injEq, Prod.mk.injEq] at h
            rcases h with ⟨rfl, rfl, rfl⟩
            simp only [evalVc, decide_eq_true_eq]; simp [evalVcInt, evalLiaVar]; try (constructor <;> intro h' <;> omega)
          | litBool _ | var _ | add _ _ | sub _ _ | mulConst _ _ | eq _ _ | le _ _
          | lt _ _ | not _ | and _ _ | or _ _ | implies _ _ | modNat _ _ => cases h
        | litInt ka =>
          cases b with
          | var ib =>
            simp only [Option.some.injEq, Prod.mk.injEq] at h
            rcases h with ⟨rfl, rfl, rfl⟩
            simp only [evalVc, decide_eq_true_eq]; simp [evalVcInt, evalLiaVar]; try (constructor <;> intro h' <;> omega)
          | litInt kb =>
            simp only [Option.some.injEq, Prod.mk.injEq] at h
            rcases h with ⟨rfl, rfl, rfl⟩
            simp only [evalVc, decide_eq_true_eq]; simp [evalVcInt, evalLiaVar]; try (constructor <;> intro h' <;> omega)
          | litBool _ | add _ _ | sub _ _ | mulConst _ _ | eq _ _ | le _ _
          | lt _ _ | not _ | and _ _ | or _ _ | implies _ _ | modNat _ _ => cases h
        | litBool _ | add _ _ | sub _ _ | mulConst _ _ | eq _ _ | le _ _
        | lt _ _ | not _ | and _ _ | or _ _ | implies _ _ | modNat _ _ => cases h
      | litBool _ | litInt _ | add _ _ | sub _ _ | mulConst _ _ | eq _ _ | le _ _
      | lt _ _ | not _ | and _ _ | or _ _ | implies _ _ | modNat _ _ => cases h
    | litBool _ | mulConst _ _ | eq _ _ | le _ _
    | lt _ _ | not _ | and _ _ | or _ _ | implies _ _ | modNat _ _ => cases h
  | lt a b =>
    unfold vcToLiaDiff? at h
    dsimp only at h
    cases a with
    | var ia =>
      cases b with
      | var ib =>
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl, rfl⟩
        simp only [evalVc, decide_eq_true_eq]; simp [evalVcInt, evalLiaVar]; try (constructor <;> intro h' <;> omega)
      | litInt kb =>
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl, rfl⟩
        simp only [evalVc, decide_eq_true_eq]; simp [evalVcInt, evalLiaVar]; try (constructor <;> intro h' <;> omega)
      | add ba bb =>
        cases ba with
        | var ib =>
          cases bb with
          | litInt kb =>
            simp only [Option.some.injEq, Prod.mk.injEq] at h
            rcases h with ⟨rfl, rfl, rfl⟩
            simp only [evalVc, decide_eq_true_eq]; simp [evalVcInt, evalLiaVar]; try (constructor <;> intro h' <;> omega)
          | litBool _ | var _ | add _ _ | sub _ _ | mulConst _ _ | eq _ _ | le _ _
          | lt _ _ | not _ | and _ _ | or _ _ | implies _ _ | modNat _ _ => cases h
        | litInt kb =>
          cases bb with
          | var ib =>
            simp only [Option.some.injEq, Prod.mk.injEq] at h
            rcases h with ⟨rfl, rfl, rfl⟩
            simp only [evalVc, decide_eq_true_eq]; simp [evalVcInt, evalLiaVar]; try (constructor <;> intro h' <;> omega)
          | litBool _ | litInt _ | add _ _ | sub _ _ | mulConst _ _ | eq _ _ | le _ _
          | lt _ _ | not _ | and _ _ | or _ _ | implies _ _ | modNat _ _ => cases h
        | litBool _ | add _ _ | sub _ _ | mulConst _ _ | eq _ _ | le _ _
        | lt _ _ | not _ | and _ _ | or _ _ | implies _ _ | modNat _ _ => cases h
      | sub ba bb =>
        cases ba with
        | var ib =>
          cases bb with
          | litInt kb =>
            simp only [Option.some.injEq, Prod.mk.injEq] at h
            rcases h with ⟨rfl, rfl, rfl⟩
            simp only [evalVc, decide_eq_true_eq]; simp [evalVcInt, evalLiaVar]; try (constructor <;> intro h' <;> omega)
          | litBool _ | var _ | add _ _ | sub _ _ | mulConst _ _ | eq _ _ | le _ _
          | lt _ _ | not _ | and _ _ | or _ _ | implies _ _ | modNat _ _ => cases h
        | litBool _ | litInt _ | add _ _ | sub _ _ | mulConst _ _ | eq _ _ | le _ _
        | lt _ _ | not _ | and _ _ | or _ _ | implies _ _ | modNat _ _ => cases h
      | litBool _ | mulConst _ _ | eq _ _ | le _ _
      | lt _ _ | not _ | and _ _ | or _ _ | implies _ _ | modNat _ _ => cases h
    | litInt ka =>
      cases b with
      | var ib =>
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl, rfl⟩
        simp only [evalVc, decide_eq_true_eq]; simp [evalVcInt, evalLiaVar]; try (constructor <;> intro h' <;> omega)
      | litBool _ | litInt _ | add _ _ | sub _ _ | mulConst _ _ | eq _ _ | le _ _
      | lt _ _ | not _ | and _ _ | or _ _ | implies _ _ | modNat _ _ => cases h
    | add aa ab =>
      cases b with
      | var ib =>
        cases aa with
        | var ia =>
          cases ab with
          | litInt ka =>
            simp only [Option.some.injEq, Prod.mk.injEq] at h
            rcases h with ⟨rfl, rfl, rfl⟩
            simp only [evalVc, decide_eq_true_eq]; simp [evalVcInt, evalLiaVar]; try (constructor <;> intro h' <;> omega)
          | litBool _ | var _ | add _ _ | sub _ _ | mulConst _ _ | eq _ _ | le _ _
          | lt _ _ | not _ | and _ _ | or _ _ | implies _ _ | modNat _ _ => cases h
        | litInt ka =>
          cases ab with
          | var ia =>
            simp only [Option.some.injEq, Prod.mk.injEq] at h
            rcases h with ⟨rfl, rfl, rfl⟩
            simp only [evalVc, decide_eq_true_eq]; simp [evalVcInt, evalLiaVar]; try (constructor <;> intro h' <;> omega)
          | litBool _ | litInt _ | add _ _ | sub _ _ | mulConst _ _ | eq _ _ | le _ _
          | lt _ _ | not _ | and _ _ | or _ _ | implies _ _ | modNat _ _ => cases h
        | litBool _ | add _ _ | sub _ _ | mulConst _ _ | eq _ _ | le _ _
        | lt _ _ | not _ | and _ _ | or _ _ | implies _ _ | modNat _ _ => cases h
      | litBool _ | litInt _ | add _ _ | sub _ _ | mulConst _ _ | eq _ _ | le _ _
      | lt _ _ | not _ | and _ _ | or _ _ | implies _ _ | modNat _ _ => cases h
    | sub aa ab =>
      cases aa with
      | var ia =>
        cases ab with
        | var ib =>
          cases b with
          | litInt kb =>
            simp only [Option.some.injEq, Prod.mk.injEq] at h
            rcases h with ⟨rfl, rfl, rfl⟩
            simp only [evalVc, decide_eq_true_eq]; simp [evalVcInt, evalLiaVar]; try (constructor <;> intro h' <;> omega)
          | litBool _ | var _ | add _ _ | sub _ _ | mulConst _ _ | eq _ _ | le _ _
          | lt _ _ | not _ | and _ _ | or _ _ | implies _ _ | modNat _ _ => cases h
        | litInt ka =>
          cases b with
          | var ib =>
            simp only [Option.some.injEq, Prod.mk.injEq] at h
            rcases h with ⟨rfl, rfl, rfl⟩
            simp only [evalVc, decide_eq_true_eq]; simp [evalVcInt, evalLiaVar]; try (constructor <;> intro h' <;> omega)
          | litInt kb =>
            simp only [Option.some.injEq, Prod.mk.injEq] at h
            rcases h with ⟨rfl, rfl, rfl⟩
            simp only [evalVc, decide_eq_true_eq]; simp [evalVcInt, evalLiaVar]; try (constructor <;> intro h' <;> omega)
          | litBool _ | add _ _ | sub _ _ | mulConst _ _ | eq _ _ | le _ _
          | lt _ _ | not _ | and _ _ | or _ _ | implies _ _ | modNat _ _ => cases h
        | litBool _ | add _ _ | sub _ _ | mulConst _ _ | eq _ _ | le _ _
        | lt _ _ | not _ | and _ _ | or _ _ | implies _ _ | modNat _ _ => cases h
      | litBool _ | litInt _ | add _ _ | sub _ _ | mulConst _ _ | eq _ _ | le _ _
      | lt _ _ | not _ | and _ _ | or _ _ | implies _ _ | modNat _ _ => cases h
    | litBool _ | mulConst _ _ | eq _ _ | le _ _
    | lt _ _ | not _ | and _ _ | or _ _ | implies _ _ | modNat _ _ => cases h
  | litBool _ | litInt _ | var _ | add _ _ | sub _ _ | mulConst _ _
  | eq _ _ | not _ | and _ _ | or _ _ | implies _ _ | modNat _ _ => cases h

end Wrela.Proof.FrontendSema
