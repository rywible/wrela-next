/-
Epoch 3 Dual-RVSDG Rewrite Soundness Proof (`Wrela.Proof.Epoch3.RvsdgRewrites`).

Proves Link 2 of `VerifiedRvsdgCompiler` with `0` sorry and `0` custom axioms:
1. Structural `BEq` soundness (`rvsdgNodeBeq_eq`, `fullCoreTyBeq_eq`), `evalRvsdg` determinism,
   purity state-preservation (`evalRvsdg_pure_st`), and full static type safety
   (progress + preservation: `evalRvsdg_progress_preservation`).
2. `tierARewriteBidirectional_proof`: exact bidirectional operational equivalence for all 24
   typed Tier A rewrite rules, transitivity, `congSimple` (including scoped `.letIn`), and
   `congGamma`.
3. `evalRvsdgInterval_encloses` & `tierCRewriteEnclosed_proof`: outward-rounded `MicroInterval`
   enclosure for Tier C float rewrites directly via `Wrela.Proof.Epoch3.FluxDomain.microIntervalHom`.
-/

import Wrela.Spec.Epoch3.FluxDomain
import Wrela.Spec.Epoch3.RvsdgCompiler
import Wrela.Proof.Epoch3.FluxDomain
import Wrela.Impl.Ir.EGraphOpt

namespace Wrela.Proof.Epoch3.RvsdgRewrites

open Wrela.Spec.Epoch2.ApproxConst
open Wrela.Spec.Epoch2.FluxV2Isa
open Wrela.Spec.Epoch3.FluxDomain
open Wrela.Spec.Epoch3.RvsdgCompiler
open Wrela.Proof.Epoch3.FluxDomain

-- ============================================================================
-- Section 1: `BEq` Equality Soundness for `FullCoreTy` & `RvsdgNode`
-- ============================================================================

mutual
theorem fullCoreTyBeq_eq : ∀ (a b : FullCoreTy), fullCoreTyBeq a b = true → a = b
  | .tyI64, .tyI64, _ => rfl
  | .tyU32, .tyU32, _ => rfl
  | .tyF32, .tyF32, _ => rfl
  | .tyBool, .tyBool, _ => rfl
  | .tyVec2, .tyVec2, _ => rfl
  | .tyVec3, .tyVec3, _ => rfl
  | .tyVec4, .tyVec4, _ => rfl
  | .tyArray e1 n1, .tyArray e2 n2, h => by
    simp only [fullCoreTyBeq, Bool.and_eq_true, beq_iff_eq] at h
    rw [h.1, fullCoreTyBeq_eq e1 e2 h.2]
  | .tyEnum n1 c1, .tyEnum n2 c2, h => by
    simp only [fullCoreTyBeq, Bool.and_eq_true, beq_iff_eq] at h
    rw [h.1, h.2]
  | .tyStruct n1 f1, .tyStruct n2 f2, h => by
    simp only [fullCoreTyBeq, Bool.and_eq_true, beq_iff_eq] at h
    rw [h.1, fullCoreFieldListBeq_eq f1 f2 h.2]
  | .tyRegionPtr r1, .tyRegionPtr r2, h => by
    simp only [fullCoreTyBeq, beq_iff_eq] at h
    rw [h]
  | .tyI64, .tyU32, h | .tyI64, .tyF32, h | .tyI64, .tyBool, h | .tyI64, .tyVec2, h | .tyI64, .tyVec3, h | .tyI64, .tyVec4, h | .tyI64, .tyArray _ _, h | .tyI64, .tyEnum _ _, h | .tyI64, .tyStruct _ _, h | .tyI64, .tyRegionPtr _, h
  | .tyU32, .tyI64, h | .tyU32, .tyF32, h | .tyU32, .tyBool, h | .tyU32, .tyVec2, h | .tyU32, .tyVec3, h | .tyU32, .tyVec4, h | .tyU32, .tyArray _ _, h | .tyU32, .tyEnum _ _, h | .tyU32, .tyStruct _ _, h | .tyU32, .tyRegionPtr _, h
  | .tyF32, .tyI64, h | .tyF32, .tyU32, h | .tyF32, .tyBool, h | .tyF32, .tyVec2, h | .tyF32, .tyVec3, h | .tyF32, .tyVec4, h | .tyF32, .tyArray _ _, h | .tyF32, .tyEnum _ _, h | .tyF32, .tyStruct _ _, h | .tyF32, .tyRegionPtr _, h
  | .tyBool, .tyI64, h | .tyBool, .tyU32, h | .tyBool, .tyF32, h | .tyBool, .tyVec2, h | .tyBool, .tyVec3, h | .tyBool, .tyVec4, h | .tyBool, .tyArray _ _, h | .tyBool, .tyEnum _ _, h | .tyBool, .tyStruct _ _, h | .tyBool, .tyRegionPtr _, h
  | .tyVec2, .tyI64, h | .tyVec2, .tyU32, h | .tyVec2, .tyF32, h | .tyVec2, .tyBool, h | .tyVec2, .tyVec3, h | .tyVec2, .tyVec4, h | .tyVec2, .tyArray _ _, h | .tyVec2, .tyEnum _ _, h | .tyVec2, .tyStruct _ _, h | .tyVec2, .tyRegionPtr _, h
  | .tyVec3, .tyI64, h | .tyVec3, .tyU32, h | .tyVec3, .tyF32, h | .tyVec3, .tyBool, h | .tyVec3, .tyVec2, h | .tyVec3, .tyVec4, h | .tyVec3, .tyArray _ _, h | .tyVec3, .tyEnum _ _, h | .tyVec3, .tyStruct _ _, h | .tyVec3, .tyRegionPtr _, h
  | .tyVec4, .tyI64, h | .tyVec4, .tyU32, h | .tyVec4, .tyF32, h | .tyVec4, .tyBool, h | .tyVec4, .tyVec2, h | .tyVec4, .tyVec3, h | .tyVec4, .tyArray _ _, h | .tyVec4, .tyEnum _ _, h | .tyVec4, .tyStruct _ _, h | .tyVec4, .tyRegionPtr _, h
  | .tyArray _ _, .tyI64, h | .tyArray _ _, .tyU32, h | .tyArray _ _, .tyF32, h | .tyArray _ _, .tyBool, h | .tyArray _ _, .tyVec2, h | .tyArray _ _, .tyVec3, h | .tyArray _ _, .tyVec4, h | .tyArray _ _, .tyEnum _ _, h | .tyArray _ _, .tyStruct _ _, h | .tyArray _ _, .tyRegionPtr _, h
  | .tyEnum _ _, .tyI64, h | .tyEnum _ _, .tyU32, h | .tyEnum _ _, .tyF32, h | .tyEnum _ _, .tyBool, h | .tyEnum _ _, .tyVec2, h | .tyEnum _ _, .tyVec3, h | .tyEnum _ _, .tyVec4, h | .tyEnum _ _, .tyArray _ _, h | .tyEnum _ _, .tyStruct _ _, h | .tyEnum _ _, .tyRegionPtr _, h
  | .tyStruct _ _, .tyI64, h | .tyStruct _ _, .tyU32, h | .tyStruct _ _, .tyF32, h | .tyStruct _ _, .tyBool, h | .tyStruct _ _, .tyVec2, h | .tyStruct _ _, .tyVec3, h | .tyStruct _ _, .tyVec4, h | .tyStruct _ _, .tyArray _ _, h | .tyStruct _ _, .tyEnum _ _, h | .tyStruct _ _, .tyRegionPtr _, h
  | .tyRegionPtr _, .tyI64, h | .tyRegionPtr _, .tyU32, h | .tyRegionPtr _, .tyF32, h | .tyRegionPtr _, .tyBool, h | .tyRegionPtr _, .tyVec2, h | .tyRegionPtr _, .tyVec3, h | .tyRegionPtr _, .tyVec4, h | .tyRegionPtr _, .tyArray _ _, h | .tyRegionPtr _, .tyEnum _ _, h | .tyRegionPtr _, .tyStruct _ _, h => by
    simp [fullCoreTyBeq] at h

theorem fullCoreFieldListBeq_eq : ∀ (a b : List (String × FullCoreTy)), fullCoreFieldListBeq a b = true → a = b
  | [], [], _ => rfl
  | (n1, t1) :: r1, (n2, t2) :: r2, h => by
    simp only [fullCoreFieldListBeq, Bool.and_eq_true, beq_iff_eq] at h
    rw [h.1.1, fullCoreTyBeq_eq t1 t2 h.1.2, fullCoreFieldListBeq_eq r1 r2 h.2]
  | [], _ :: _, h | _ :: _, [], h => by simp [fullCoreFieldListBeq] at h
end

theorem fullCoreTy_beq_eq {a b : FullCoreTy} (h : (a == b) = true) : a = b :=
  fullCoreTyBeq_eq a b h

theorem optFullCoreTy_beq_some {o : Option FullCoreTy} {t : FullCoreTy} (h : (o == some t) = true) :
    o = some t := by
  cases o with
  | none => cases h
  | some t' => rw [fullCoreTy_beq_eq h]

private theorem fullCoreOp_beq_eq {a b : FullCoreOp} (h : (a == b) = true) : a = b := by
  cases a <;> cases b <;> first | rfl | cases h

private theorem rvsdgSimpleOp_beq_eq {a b : RvsdgSimpleOp} (h : (a == b) = true) : a = b := by
  cases a <;> cases b <;> first
    | rfl
    | cases h
    | (simp only [BEq.beq] at h; rw [fullCoreOp_beq_eq h])
    | (simp only [BEq.beq] at h; have := eq_of_beq h; subst this; rfl)

private theorem rvsdgSimpleOp_bne_false_eq {a b : RvsdgSimpleOp} (h : (a != b) = false) : a = b := by
  simp only [bne, Bool.not_eq_false'] at h
  exact rvsdgSimpleOp_beq_eq h

private theorem rvsdgSimpleOp_beq_refl (a : RvsdgSimpleOp) : (a == a) = true := by
  cases a with
  | litI64 x => exact beq_self_eq_true x
  | litU32 x => exact beq_self_eq_true x
  | litF12 x => exact beq_self_eq_true x
  | litBool x => exact beq_self_eq_true x
  | litEnum x => exact beq_self_eq_true x
  | param x => exact beq_self_eq_true x
  | prim pop => cases pop <;> rfl
  | mkStruct => rfl
  | proj x => exact beq_self_eq_true x
  | simLoad x => exact beq_self_eq_true x
  | simStore x => exact beq_self_eq_true x
  | outboxEmit x => exact beq_self_eq_true x
  | letIn x => exact beq_self_eq_true x
  | seq => rfl

private theorem rvsdgSimpleOp_bne_self (a : RvsdgSimpleOp) : (a != a) = false := by
  simp [bne, rvsdgSimpleOp_beq_refl]

mutual
theorem rvsdgNodeBeq_eq : ∀ (a b : RvsdgNode), rvsdgNodeBeq a b = true → a = b
  | .simple o1 a1, .simple o2 a2, h => by
    simp only [rvsdgNodeBeq, Bool.and_eq_true] at h
    rw [rvsdgSimpleOp_beq_eq h.1, rvsdgNodeListBeq_eq a1 a2 h.2]
  | .gamma c1 t1 e1, .gamma c2 t2 e2, h => by
    simp only [rvsdgNodeBeq, Bool.and_eq_true] at h
    rw [rvsdgNodeBeq_eq c1 c2 h.1.1, rvsdgNodeBeq_eq t1 t2 h.1.2, rvsdgNodeBeq_eq e1 e2 h.2]
  | .theta m1 v1 i1 c1 b1, .theta m2 v2 i2 c2 b2, h => by
    simp only [rvsdgNodeBeq, Bool.and_eq_true, beq_iff_eq] at h
    rw [h.1.1.1.1, h.1.1.1.2, rvsdgNodeBeq_eq i1 i2 h.1.1.2,
        rvsdgNodeBeq_eq c1 c2 h.1.2, rvsdgNodeBeq_eq b1 b2 h.2]
  | .lambda n1 p1 r1 b1, .lambda n2 p2 r2 b2, h => by
    simp only [rvsdgNodeBeq, Bool.and_eq_true, beq_iff_eq] at h
    rw [h.1.1.1, fullCoreFieldListBeq_eq p1 p2 h.1.1.2, fullCoreTyBeq_eq r1 r2 h.1.2,
        rvsdgNodeBeq_eq b1 b2 h.2]
  | .simple _ _, .gamma _ _ _, h | .simple _ _, .theta _ _ _ _ _, h | .simple _ _, .lambda _ _ _ _, h
  | .gamma _ _ _, .simple _ _, h | .gamma _ _ _, .theta _ _ _ _ _, h | .gamma _ _ _, .lambda _ _ _ _, h
  | .theta _ _ _ _ _, .simple _ _, h | .theta _ _ _ _ _, .gamma _ _ _ , h | .theta _ _ _ _ _, .lambda _ _ _ _, h
  | .lambda _ _ _ _, .simple _ _, h | .lambda _ _ _ _, .gamma _ _ _, h | .lambda _ _ _ _, .theta _ _ _ _ _, h => by
    simp [rvsdgNodeBeq] at h

theorem rvsdgNodeListBeq_eq : ∀ (a b : List RvsdgNode), rvsdgNodeListBeq a b = true → a = b
  | [], [], _ => rfl
  | x :: r1, y :: r2, h => by
    simp only [rvsdgNodeListBeq, Bool.and_eq_true] at h
    rw [rvsdgNodeBeq_eq x y h.1, rvsdgNodeListBeq_eq r1 r2 h.2]
  | [], _ :: _, h | _ :: _, [], h => by simp [rvsdgNodeListBeq] at h
end

theorem rvsdgNode_beq_eq {a b : RvsdgNode} (h : (a == b) = true) : a = b :=
  rvsdgNodeBeq_eq a b h

-- ============================================================================
-- Section 2: `evalRvsdg` Determinism & Purity State Preservation
-- ============================================================================

private theorem evalRvsdg_mono {f1 f2 : Nat} (hle : f1 ≤ f2)
    (env : Nat → CoreVal) (st : RvsdgSimState) (n : RvsdgNode) (res : CoreVal × RvsdgSimState)
    (h : evalRvsdg f1 env st n = some res) : evalRvsdg f2 env st n = some res :=
  evalRvsdg_fuel_mono f1 f2 env st n res hle h

theorem evalRvsdg_det {f1 f2 : Nat} {env : Nat → CoreVal} {st : RvsdgSimState} {n : RvsdgNode}
    {r1 r2 : CoreVal × RvsdgSimState}
    (h1 : evalRvsdg f1 env st n = some r1) (h2 : evalRvsdg f2 env st n = some r2) : r1 = r2 := by
  have hm1 := evalRvsdg_mono (Nat.le_max_left f1 f2) env st n r1 h1
  have hm2 := evalRvsdg_mono (Nat.le_max_right f1 f2) env st n r2 h2
  rw [hm1] at hm2
  exact Option.some.inj hm2

private theorem evalRvsdgArgs_pure_st
    {ev : (Nat → CoreVal) → RvsdgSimState → RvsdgNode → Option (CoreVal × RvsdgSimState)}
    (ih : ∀ env st n v st', n.isPure = true → ev env st n = some (v, st') → st' = st)
    (env : Nat → CoreVal) :
    ∀ args st vs st',
      rvsdgListPure args = true →
      evalRvsdgArgs ev env args st = some (vs, st') →
      st' = st := by
  intro args
  induction args with
  | nil =>
    intro st vs st' _ h
    simp only [evalRvsdgArgs, Option.some.injEq, Prod.mk.injEq] at h
    exact h.2.symm
  | cons a rest ihR =>
    intro st vs st' hp h
    simp only [rvsdgListPure, Bool.and_eq_true] at hp
    simp only [evalRvsdgArgs] at h
    cases ha : ev env st a with
    | none => rw [ha] at h; cases h
    | some pa =>
      rcases pa with ⟨va, s1⟩
      rw [ha] at h; dsimp only at h
      have hst1 := ih env st a va s1 hp.1 ha
      cases hr : evalRvsdgArgs ev env rest s1 with
      | none => rw [hr] at h; cases h
      | some pr =>
        rcases pr with ⟨vr, s2⟩
        rw [hr] at h; dsimp only at h
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        have hst2 := ihR s1 vr s2 hp.2 hr
        rw [← h.2, hst2, hst1]

private theorem evalRvsdgThetaLoop_pure_st
    {ev : (Nat → CoreVal) → RvsdgSimState → RvsdgNode → Option (CoreVal × RvsdgSimState)}
    (ih : ∀ env st n v st', n.isPure = true → ev env st n = some (v, st') → st' = st)
    (env : Nat → CoreVal) (varIdx : Nat) (cond body : RvsdgNode)
    (hc : cond.isPure = true) (hb : body.isPure = true) :
    ∀ rem curV curS v st',
      evalRvsdgThetaLoop ev env varIdx cond body rem curV curS = some (v, st') →
      st' = curS := by
  intro rem
  induction rem with
  | zero =>
    intro curV curS v st' h
    simp only [evalRvsdgThetaLoop, Option.some.injEq, Prod.mk.injEq] at h
    exact h.2.symm
  | succ rem' ihR =>
    intro curV curS v st' h
    simp only [evalRvsdgThetaLoop] at h
    cases hce : ev (fun i => if i == varIdx then curV else env i) curS cond with
    | none => rw [hce] at h; cases h
    | some pc =>
      rcases pc with ⟨vc, s1⟩
      rw [hce] at h; dsimp only at h
      have hs1 := ih _ curS cond vc s1 hc hce
      by_cases hct : vc.asBool = true
      · simp only [hct, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
        cases hbe : ev (fun i => if i == varIdx then curV else env i) s1 body with
        | none => rw [hbe] at h; cases h
        | some pb =>
          rcases pb with ⟨vb, s2⟩
          rw [hbe] at h; dsimp only at h
          have hs2 := ih _ s1 body vb s2 hb hbe
          have hs3 := ihR vb s2 v st' h
          rw [hs3, hs2, hs1]
      · simp only [hct, Bool.not_false, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
        rw [← h.2, hs1]

theorem evalRvsdg_pure_st : ∀ (fuel : Nat) (env : Nat → CoreVal) (st : RvsdgSimState)
    (n : RvsdgNode) (v : CoreVal) (st' : RvsdgSimState),
    n.isPure = true → evalRvsdg fuel env st n = some (v, st') → st' = st := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _ _ _ _ h; cases h
  | succ fuel' ih =>
    intro env st n v st' hp h
    cases n with
    | simple op args =>
      simp only [RvsdgNode.isPure, Bool.and_eq_true] at hp
      simp only [evalRvsdg] at h
      cases op with
      | letIn varIdx =>
        dsimp only at h
        cases args with
        | nil => cases h
        | cons rhs tl =>
          cases tl with
          | nil => cases h
          | cons body tl2 =>
            cases tl2 with
            | cons _ _ => cases h
            | nil =>
              dsimp only at h
              simp only [rvsdgListPure, Bool.and_eq_true] at hp
              cases hr : evalRvsdg fuel' env st rhs with
              | none => rw [hr] at h; cases h
              | some pr =>
                rcases pr with ⟨vr, s1⟩
                rw [hr] at h; dsimp only at h
                have hs1 := ih env st rhs vr s1 hp.2.1 hr
                have hs2 := ih _ s1 body v st' hp.2.2.1 h
                rw [hs2, hs1]
      | simStore _ | outboxEmit _ =>
        simp at hp
      | proj fieldIdx =>
        dsimp only at h
        cases ha : evalRvsdgArgs (evalRvsdg fuel') env args st with
        | none => rw [ha] at h; cases h
        | some pa =>
          rcases pa with ⟨vs, s1⟩
          rw [ha] at h; dsimp only at h
          have hs1 := evalRvsdgArgs_pure_st ih env args st vs s1 hp.2 ha
          cases vs with
          | nil => dsimp only at h; cases h
          | cons x xs =>
            cases xs with
            | cons _ _ => simp at h
            | nil =>
              cases x with
              | vStruct fs =>
                dsimp only at h
                cases hf : fs[fieldIdx]? with
                | none => rw [hf] at h; cases h
                | some fv => rw [hf] at h; simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h; rw [← h.2, hs1]
              | vI64 _ | vU32 _ | vF32 _ | vBool _ | vVec4 _ _ _ _ | vEnum _ => dsimp only at h; cases h
      | seq =>
        dsimp only at h
        cases ha : evalRvsdgArgs (evalRvsdg fuel') env args st with
        | none => rw [ha] at h; cases h
        | some pa =>
          rcases pa with ⟨vs, s1⟩
          rw [ha] at h; dsimp only at h
          have hs1 := evalRvsdgArgs_pure_st ih env args st vs s1 hp.2 ha
          cases hvr : vs.reverse with
          | nil => rw [hvr] at h; cases h
          | cons _ _ => rw [hvr] at h; simp only [Option.some.injEq, Prod.mk.injEq] at h; rw [← h.2, hs1]
      | litI64 _ | litU32 _ | litF12 _ | litBool _ | litEnum _ | param _
      | prim _ | mkStruct | simLoad _ =>
        dsimp only at h
        cases ha : evalRvsdgArgs (evalRvsdg fuel') env args st with
        | none => rw [ha] at h; cases h
        | some pa =>
          rcases pa with ⟨vs, s1⟩
          rw [ha] at h; dsimp only at h
          have hs1 := evalRvsdgArgs_pure_st ih env args st vs s1 hp.2 ha
          first
            | (split at h <;> cases h; exact hs1)
            | (cases h; exact hs1)
            | (cases hm : evalFullCoreOp _ vs <;> rw [hm] at h <;> cases h; exact hs1)
    | gamma c t e =>
      simp only [RvsdgNode.isPure, Bool.and_eq_true] at hp
      simp only [evalRvsdg] at h
      cases hc : evalRvsdg fuel' env st c with
      | none => rw [hc] at h; cases h
      | some pc =>
        rcases pc with ⟨vc, s1⟩
        rw [hc] at h; dsimp only at h
        have hs1 := ih env st c vc s1 hp.1.1 hc
        by_cases hct : vc.asBool = true
        · simp only [hct, ↓reduceIte] at h
          rw [ih env s1 t v st' hp.1.2 h, hs1]
        · simp only [hct] at h
          rw [ih env s1 e v st' hp.2 h, hs1]
    | theta maxTrips varIdx init cond body =>
      simp only [RvsdgNode.isPure, Bool.and_eq_true] at hp
      simp only [evalRvsdg] at h
      by_cases hbad : (maxTrips == 0 || decide (maxTrips > maxRvsdgThetaTrips)) = true
      · simp [hbad] at h
      · simp only [hbad] at h
        cases hi : evalRvsdg fuel' env st init with
        | none => rw [hi] at h; cases h
        | some pi =>
          rcases pi with ⟨vi, s0⟩
          rw [hi] at h; dsimp only at h
          have hs1 := ih env st init vi s0 hp.1.1 hi
          have hs2 := evalRvsdgThetaLoop_pure_st ih env varIdx cond body hp.1.2 hp.2 maxTrips vi s0 v st' h
          rw [hs2, hs1]
    | lambda _ _ _ body =>
      simp only [RvsdgNode.isPure] at hp
      simp only [evalRvsdg] at h
      exact ih env st body v st' hp h

-- ============================================================================
-- Section 3: Static Type Safety (Progress + Preservation for `inferRvsdgTy`)
-- ============================================================================

theorem coreVal_hasTy_i64 {v : CoreVal} (h : v.hasTy .tyI64 = true) : ∃ x, v = .vI64 x := by
  cases v with
  | vI64 x => exact ⟨x, rfl⟩
  | vU32 _ | vF32 _ | vBool _ | vVec4 _ _ _ _ | vEnum _ | vStruct _ => simp [CoreVal.hasTy, coreValHasTy] at h

theorem coreVal_hasTy_u32 {v : CoreVal} (h : v.hasTy .tyU32 = true) : ∃ x, v = .vU32 x := by
  cases v with
  | vU32 x => exact ⟨x, rfl⟩
  | vI64 _ | vF32 _ | vBool _ | vVec4 _ _ _ _ | vEnum _ | vStruct _ => simp [CoreVal.hasTy, coreValHasTy] at h

theorem coreVal_hasTy_f32 {v : CoreVal} (h : v.hasTy .tyF32 = true) : ∃ x, v = .vF32 x := by
  cases v with
  | vF32 x => exact ⟨x, rfl⟩
  | vI64 _ | vU32 _ | vBool _ | vVec4 _ _ _ _ | vEnum _ | vStruct _ => simp [CoreVal.hasTy, coreValHasTy] at h

theorem coreVal_hasTy_bool {v : CoreVal} (h : v.hasTy .tyBool = true) : ∃ b, v = .vBool b := by
  cases v with
  | vBool b => exact ⟨b, rfl⟩
  | vI64 _ | vU32 _ | vF32 _ | vVec4 _ _ _ _ | vEnum _ | vStruct _ => simp [CoreVal.hasTy, coreValHasTy] at h

theorem coreVal_hasTy_struct {v : CoreVal} {nm : String} {fts : List (String × FullCoreTy)}
    (h : v.hasTy (.tyStruct nm fts) = true) :
    ∃ vs, v = .vStruct vs ∧ coreValFieldsHasTy vs fts = true := by
  cases v with
  | vStruct vs => exact ⟨vs, rfl, h⟩
  | vI64 _ | vU32 _ | vF32 _ | vBool _ | vVec4 _ _ _ _ | vEnum _ => simp [CoreVal.hasTy, coreValHasTy] at h

theorem coreValFieldsHasTy_get {vs : List CoreVal} {fts : List (String × FullCoreTy)}
    (h : coreValFieldsHasTy vs fts = true) :
    ∀ (idx : Nat) (fnm : String) (t : FullCoreTy), fts[idx]? = some (fnm, t) →
      ∃ v, vs[idx]? = some v ∧ v.hasTy t = true := by
  induction vs generalizing fts with
  | nil =>
    cases fts with
    | nil => intro idx _ _ hg; simp at hg
    | cons _ _ => simp [coreValFieldsHasTy] at h
  | cons v rest ih =>
    cases fts with
    | nil => simp [coreValFieldsHasTy] at h
    | cons ft restF =>
      simp only [coreValFieldsHasTy, Bool.and_eq_true] at h
      intro idx fnm t hg
      cases idx with
      | zero =>
        rcases ft with ⟨fnm', t'⟩
        simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hg ⊢
        rcases hg with ⟨rfl, rfl⟩
        exact ⟨v, rfl, h.1⟩
      | succ k =>
        simp only [List.getElem?_cons_succ] at hg ⊢
        exact ih h.2 k fnm t hg

inductive ValTyMatch : List CoreVal → List FullCoreTy → Prop where
  | nil : ValTyMatch [] []
  | cons {v t vs ts} : v.hasTy t = true → ValTyMatch vs ts → ValTyMatch (v :: vs) (t :: ts)

private theorem coreValFieldsHasTy_map (vs : List CoreVal) (ts : List FullCoreTy)
    (h : ValTyMatch vs ts) :
    coreValFieldsHasTy vs (ts.map (fun t => ("f", t))) = true := by
  induction h with
  | nil => rfl
  | cons hv _ ih => simp [coreValFieldsHasTy, CoreVal.hasTy] at hv ⊢; exact ⟨hv, ih⟩

private theorem evalFullCoreOp_sound (op : FullCoreOp) (vs : List CoreVal) (ts : List FullCoreTy) (t : FullCoreTy)
    (hty : ValTyMatch vs ts)
    (hop : inferFullCoreOpTy op ts = some t) :
    ∃ v, evalFullCoreOp op vs = some v ∧ v.hasTy t = true := by
  cases op with
  | addI64 | subI64 | mulI64 | minI64 | maxI64 =>
    cases ts with | nil => simp [inferFullCoreOpTy] at hop | cons t1 r1 =>
    cases r1 with | nil => simp [inferFullCoreOpTy] at hop | cons t2 r2 =>
    cases r2 with | cons _ _ => simp [inferFullCoreOpTy] at hop | nil =>
    cases t1 <;> cases t2 <;> simp [inferFullCoreOpTy] at hop
    subst hop
    cases hty with | cons h1 hty2 => cases hty2 with | cons h2 hty3 => cases hty3 with | nil =>
    rcases coreVal_hasTy_i64 h1 with ⟨a, rfl⟩
    rcases coreVal_hasTy_i64 h2 with ⟨b, rfl⟩
    exact ⟨_, rfl, rfl⟩
  | addU32 | subU32 | mulU32 =>
    cases ts with | nil => simp [inferFullCoreOpTy] at hop | cons t1 r1 =>
    cases r1 with | nil => simp [inferFullCoreOpTy] at hop | cons t2 r2 =>
    cases r2 with | cons _ _ => simp [inferFullCoreOpTy] at hop | nil =>
    cases t1 <;> cases t2 <;> simp [inferFullCoreOpTy] at hop
    subst hop
    cases hty with | cons h1 hty2 => cases hty2 with | cons h2 hty3 => cases hty3 with | nil =>
    rcases coreVal_hasTy_u32 h1 with ⟨a, rfl⟩
    rcases coreVal_hasTy_u32 h2 with ⟨b, rfl⟩
    exact ⟨_, rfl, rfl⟩
  | addF32 | subF32 | mulF32 | minF32 | maxF32 | polarWaveF32 =>
    cases ts with | nil => simp [inferFullCoreOpTy] at hop | cons t1 r1 =>
    cases r1 with | nil => simp [inferFullCoreOpTy] at hop | cons t2 r2 =>
    cases r2 with | cons _ _ => simp [inferFullCoreOpTy] at hop | nil =>
    cases t1 <;> cases t2 <;> simp [inferFullCoreOpTy] at hop
    subst hop
    cases hty with | cons h1 hty2 => cases hty2 with | cons h2 hty3 => cases hty3 with | nil =>
    rcases coreVal_hasTy_f32 h1 with ⟨a, rfl⟩
    rcases coreVal_hasTy_f32 h2 with ⟨b, rfl⟩
    exact ⟨_, rfl, rfl⟩
  | absF32 | sqrtF32 =>
    cases ts with | nil => simp [inferFullCoreOpTy] at hop | cons t1 r1 =>
    cases r1 with | cons _ _ => simp [inferFullCoreOpTy] at hop | nil =>
    cases t1 <;> simp [inferFullCoreOpTy] at hop
    subst hop
    cases hty with | cons h1 hty2 => cases hty2 with | nil =>
    rcases coreVal_hasTy_f32 h1 with ⟨a, rfl⟩
    exact ⟨_, rfl, rfl⟩
  | norm3F32 | sminF32 =>
    cases ts with | nil => simp [inferFullCoreOpTy] at hop | cons t1 r1 =>
    cases r1 with | nil => simp [inferFullCoreOpTy] at hop | cons t2 r2 =>
    cases r2 with | nil => simp [inferFullCoreOpTy] at hop | cons t3 r3 =>
    cases r3 with | cons _ _ => simp [inferFullCoreOpTy] at hop | nil =>
    cases t1 with
    | tyF32 =>
      cases t2 with
      | tyF32 =>
        cases t3 with
        | tyF32 =>
          simp only [inferFullCoreOpTy, Option.some.injEq] at hop; subst hop
          cases hty with | cons h1 hty2 => cases hty2 with | cons h2 hty3 => cases hty3 with | cons h3 hty4 => cases hty4 with | nil =>
          rcases coreVal_hasTy_f32 h1 with ⟨a, rfl⟩
          rcases coreVal_hasTy_f32 h2 with ⟨b, rfl⟩
          rcases coreVal_hasTy_f32 h3 with ⟨c, rfl⟩
          exact ⟨_, rfl, rfl⟩
        | tyI64 | tyU32 | tyBool | tyVec2 | tyVec3 | tyVec4 | tyArray _ _ | tyStruct _ _ | tyEnum _ _ | tyRegionPtr _ => simp [inferFullCoreOpTy] at hop
      | tyI64 | tyU32 | tyBool | tyVec2 | tyVec3 | tyVec4 | tyArray _ _ | tyStruct _ _ | tyEnum _ _ | tyRegionPtr _ => simp [inferFullCoreOpTy] at hop
    | tyI64 | tyU32 | tyBool | tyVec2 | tyVec3 | tyVec4 | tyArray _ _ | tyStruct _ _ | tyEnum _ _ | tyRegionPtr _ => simp [inferFullCoreOpTy] at hop
  | eqOp =>
    cases ts with | nil => simp [inferFullCoreOpTy] at hop | cons t1 r1 =>
    cases r1 with | nil => simp [inferFullCoreOpTy] at hop | cons t2 r2 =>
    cases r2 with | cons _ _ => simp [inferFullCoreOpTy] at hop | nil =>
    simp only [inferFullCoreOpTy] at hop
    split at hop
    · simp only [Option.some.injEq] at hop; subst hop
      cases hty with | cons _ hty2 => cases hty2 with | cons _ hty3 => cases hty3 with | nil =>
      exact ⟨_, rfl, rfl⟩
    · cases hop
  | ltI64 | leI64 =>
    cases ts with | nil => simp [inferFullCoreOpTy] at hop | cons t1 r1 =>
    cases r1 with | nil => simp [inferFullCoreOpTy] at hop | cons t2 r2 =>
    cases r2 with | cons _ _ => simp [inferFullCoreOpTy] at hop | nil =>
    cases t1 <;> cases t2 <;> simp [inferFullCoreOpTy] at hop
    subst hop
    cases hty with | cons h1 hty2 => cases hty2 with | cons h2 hty3 => cases hty3 with | nil =>
    rcases coreVal_hasTy_i64 h1 with ⟨a, rfl⟩
    rcases coreVal_hasTy_i64 h2 with ⟨b, rfl⟩
    exact ⟨_, rfl, rfl⟩
  | andBool | orBool =>
    cases ts with | nil => simp [inferFullCoreOpTy] at hop | cons t1 r1 =>
    cases r1 with | nil => simp [inferFullCoreOpTy] at hop | cons t2 r2 =>
    cases r2 with | cons _ _ => simp [inferFullCoreOpTy] at hop | nil =>
    cases t1 <;> cases t2 <;> simp [inferFullCoreOpTy] at hop
    subst hop
    cases hty with | cons h1 hty2 => cases hty2 with | cons h2 hty3 => cases hty3 with | nil =>
    rcases coreVal_hasTy_bool h1 with ⟨a, rfl⟩
    rcases coreVal_hasTy_bool h2 with ⟨b, rfl⟩
    exact ⟨_, rfl, rfl⟩
  | notBool =>
    cases ts with | nil => simp [inferFullCoreOpTy] at hop | cons t1 r1 =>
    cases r1 with | cons _ _ => simp [inferFullCoreOpTy] at hop | nil =>
    cases t1 <;> simp [inferFullCoreOpTy] at hop
    subst hop
    cases hty with | cons h1 hty2 => cases hty2 with | nil =>
    rcases coreVal_hasTy_bool h1 with ⟨a, rfl⟩
    exact ⟨_, rfl, rfl⟩
  | slp4SumI64 | slp4MinI64 | slp4MaxI64 =>
    cases ts with | nil => simp [inferFullCoreOpTy] at hop | cons t1 r1 =>
    cases r1 with | nil => simp [inferFullCoreOpTy] at hop | cons t2 r2 =>
    cases r2 with | nil => simp [inferFullCoreOpTy] at hop | cons t3 r3 =>
    cases r3 with | nil => simp [inferFullCoreOpTy] at hop | cons t4 r4 =>
    cases r4 with | cons _ _ => simp [inferFullCoreOpTy] at hop | nil =>
    cases t1 with
    | tyI64 =>
      cases t2 with
      | tyI64 =>
        cases t3 with
        | tyI64 =>
          cases t4 with
          | tyI64 =>
            simp only [inferFullCoreOpTy, Option.some.injEq] at hop; subst hop
            cases hty with | cons h1 hty2 => cases hty2 with | cons h2 hty3 =>
            cases hty3 with | cons h3 hty4 => cases hty4 with | cons h4 hty5 => cases hty5 with | nil =>
            rcases coreVal_hasTy_i64 h1 with ⟨a, rfl⟩
            rcases coreVal_hasTy_i64 h2 with ⟨b, rfl⟩
            rcases coreVal_hasTy_i64 h3 with ⟨c, rfl⟩
            rcases coreVal_hasTy_i64 h4 with ⟨d, rfl⟩
            exact ⟨_, rfl, rfl⟩
          | tyU32 | tyF32 | tyBool | tyVec2 | tyVec3 | tyVec4 | tyArray _ _ | tyStruct _ _ | tyEnum _ _ | tyRegionPtr _ => simp [inferFullCoreOpTy] at hop
        | tyU32 | tyF32 | tyBool | tyVec2 | tyVec3 | tyVec4 | tyArray _ _ | tyStruct _ _ | tyEnum _ _ | tyRegionPtr _ => simp [inferFullCoreOpTy] at hop
      | tyU32 | tyF32 | tyBool | tyVec2 | tyVec3 | tyVec4 | tyArray _ _ | tyStruct _ _ | tyEnum _ _ | tyRegionPtr _ => simp [inferFullCoreOpTy] at hop
    | tyU32 | tyF32 | tyBool | tyVec2 | tyVec3 | tyVec4 | tyArray _ _ | tyStruct _ _ | tyEnum _ _ | tyRegionPtr _ => simp [inferFullCoreOpTy] at hop

private theorem evalRvsdgArgs_step_mono {f1 f2 : Nat} (hle : f1 ≤ f2)
    (env : Nat → CoreVal) (args : List RvsdgNode) (st : RvsdgSimState) (res : List CoreVal × RvsdgSimState)
    (h : evalRvsdgArgs (evalRvsdg f1) env args st = some res) :
    evalRvsdgArgs (evalRvsdg f2) env args st = some res := by
  induction args generalizing st res with
  | nil => exact h
  | cons a rest ih =>
    simp only [evalRvsdgArgs] at h ⊢
    cases ha : evalRvsdg f1 env st a with
    | none => rw [ha] at h; cases h
    | some pa =>
      rcases pa with ⟨va, s1⟩
      rw [ha] at h; dsimp only at h
      rw [evalRvsdg_mono hle env st a (va, s1) ha]; dsimp only
      cases hr : evalRvsdgArgs (evalRvsdg f1) env rest s1 with
      | none => rw [hr] at h; cases h
      | some pr =>
        rcases pr with ⟨vr, s2⟩
        rw [hr] at h; dsimp only at h
        rw [ih s1 (vr, s2) hr]
        exact h

private theorem evalRvsdgThetaLoop_step_mono {f1 f2 : Nat} (hle : f1 ≤ f2)
    (env : Nat → CoreVal) (varIdx : Nat) (cond body : RvsdgNode) :
    ∀ rem curV curS res,
      evalRvsdgThetaLoop (evalRvsdg f1) env varIdx cond body rem curV curS = some res →
      evalRvsdgThetaLoop (evalRvsdg f2) env varIdx cond body rem curV curS = some res := by
  intro rem
  induction rem with
  | zero => intro _ _ _ h; exact h
  | succ k ihk =>
    intro curV curS res h
    simp only [evalRvsdgThetaLoop] at h ⊢
    cases h1 : evalRvsdg f1 _ curS cond with
    | none => rw [h1] at h; cases h
    | some p1 =>
      rcases p1 with ⟨vc1, s1⟩
      rw [h1] at h; dsimp only at h
      rw [evalRvsdg_mono hle _ _ _ _ h1]; dsimp only
      by_cases hb1 : vc1.asBool = true
      · simp only [hb1, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h ⊢
        cases h2 : evalRvsdg f1 _ s1 body with
        | none => rw [h2] at h; cases h
        | some p2 =>
          rcases p2 with ⟨vb2, s2⟩
          rw [h2] at h; dsimp only at h
          rw [evalRvsdg_mono hle _ _ _ _ h2]; dsimp only
          exact ihk vb2 s2 res h
      · simp only [hb1, Bool.not_false, ↓reduceIte] at h ⊢; exact h

private theorem evalRvsdgThetaLoop_progress
    (tyEnv : Nat → FullCoreTy) (varIdx : Nat) (ti : FullCoreTy) (cond body : RvsdgNode)
    (ihC : ∀ (env : Nat → CoreVal) (st : RvsdgSimState),
      envWellTyped (fun i => if i == varIdx then ti else tyEnv i) env →
      ∃ f v st', evalRvsdg f env st cond = some (v, st') ∧ v.hasTy .tyBool = true)
    (ihB : ∀ (env : Nat → CoreVal) (st : RvsdgSimState),
      envWellTyped (fun i => if i == varIdx then ti else tyEnv i) env →
      ∃ f v st', evalRvsdg f env st body = some (v, st') ∧ v.hasTy ti = true)
    (env : Nat → CoreVal) (henv : envWellTyped tyEnv env) :
    ∀ rem curV curS, curV.hasTy ti = true →
      ∃ f v st', evalRvsdgThetaLoop (evalRvsdg f) env varIdx cond body rem curV curS = some (v, st') ∧
                 v.hasTy ti = true := by
  intro rem
  induction rem with
  | zero =>
    intro curV curS hcur
    exact ⟨0, curV, curS, rfl, hcur⟩
  | succ rem' ihR =>
    intro curV curS hcur
    have henv' : envWellTyped (fun i => if i == varIdx then ti else tyEnv i)
        (fun i => if i == varIdx then curV else env i) := by
      intro i; by_cases h : (i == varIdx) = true <;> simp [h, hcur, henv i]
    rcases ihC _ curS henv' with ⟨fc, vc, st1, hce, hcty⟩
    by_cases hct : vc.asBool = true
    · rcases ihB _ st1 henv' with ⟨fb, vb, st2, hbe, hbty⟩
      rcases ihR vb st2 hbty with ⟨fr, vr, st3, hre, hrty⟩
      let fm := max (max fc fb) fr
      have hce' := evalRvsdg_mono (Nat.le_trans (Nat.le_max_left fc fb) (Nat.le_max_left _ fr)) _ _ _ _ hce
      have hbe' := evalRvsdg_mono (Nat.le_trans (Nat.le_max_right fc fb) (Nat.le_max_left _ fr)) _ _ _ _ hbe
      have hre' := evalRvsdgThetaLoop_step_mono (Nat.le_max_right (max fc fb) fr) env varIdx cond body rem' vb st2 (vr, st3) hre
      refine ⟨fm, vr, st3, ?_, hrty⟩
      simp only [evalRvsdgThetaLoop]
      rw [hce']; dsimp only
      simp only [hct, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      rw [hbe']; exact hre'
    · refine ⟨fc, curV, st1, ?_, hcur⟩
      simp only [evalRvsdgThetaLoop]
      rw [hce]; dsimp only
      simp only [hct, Bool.not_false, ↓reduceIte]

private theorem valTyMatch_append {vs1 vs2 : List CoreVal} {ts1 ts2 : List FullCoreTy}
    (h1 : ValTyMatch vs1 ts1) (h2 : ValTyMatch vs2 ts2) :
    ValTyMatch (vs1 ++ vs2) (ts1 ++ ts2) := by
  induction h1 with
  | nil => exact h2
  | cons hv _ ih => exact ValTyMatch.cons hv ih

private theorem valTyMatch_reverse {vs : List CoreVal} {ts : List FullCoreTy}
    (h : ValTyMatch vs ts) : ValTyMatch vs.reverse ts.reverse := by
  induction h with
  | nil => exact ValTyMatch.nil
  | cons hv _ ih =>
    simp only [List.reverse_cons]
    exact valTyMatch_append ih (ValTyMatch.cons hv ValTyMatch.nil)

private theorem forall2_reverse_head {vs : List CoreVal} {ts : List FullCoreTy} {lastT : FullCoreTy} {restT : List FullCoreTy}
    (h : ValTyMatch vs ts)
    (hrev : ts.reverse = lastT :: restT) :
    ∃ lastV restV, vs.reverse = lastV :: restV ∧ lastV.hasTy lastT = true := by
  have hrev2 : ValTyMatch vs.reverse ts.reverse := valTyMatch_reverse h
  rw [hrev] at hrev2
  cases hvr : vs.reverse with
  | nil => rw [hvr] at hrev2; cases hrev2
  | cons lastV restV =>
    rw [hvr] at hrev2
    cases hrev2 with
    | cons hv _ => exact ⟨lastV, restV, rfl, hv⟩

private theorem inferRvsdgTyList_nil_of_empty {tyEnv : Nat → FullCoreTy} {args : List RvsdgNode}
    {argTys : List FullCoreTy} (hts : inferRvsdgTyList tyEnv args = some argTys)
    (he : argTys.isEmpty = true) : args = [] := by
  cases args with
  | nil => rfl
  | cons a r =>
    simp only [inferRvsdgTyList] at hts
    cases ha : inferRvsdgTy tyEnv a with
    | none => rw [ha] at hts; cases hts
    | some ta =>
      cases hr : inferRvsdgTyList tyEnv r with
      | none => rw [ha, hr] at hts; cases hts
      | some tr =>
        rw [ha, hr] at hts; simp only [Option.some.injEq] at hts; subst hts; cases he

mutual
theorem evalRvsdg_progress_preservation (n : RvsdgNode) :
    ∀ (tyEnv : Nat → FullCoreTy) (env : Nat → CoreVal) (st : RvsdgSimState) (t : FullCoreTy),
      envWellTyped tyEnv env →
      inferRvsdgTy tyEnv n = some t →
      ∃ f v st', evalRvsdg f env st n = some (v, st') ∧ v.hasTy t = true := by
  cases n with
  | simple op args =>
    intro tyEnv env st t henv hty
    cases op with
    | letIn varIdx =>
      cases args with
      | nil => cases hty
      | cons rhs tl =>
        cases tl with
        | nil => cases hty
        | cons body tl2 =>
          cases tl2 with
          | cons _ _ => cases hty
          | nil =>
            simp only [inferRvsdgTy] at hty
            cases htr : inferRvsdgTy tyEnv rhs with
            | none => rw [htr] at hty; cases hty
            | some tr =>
              rw [htr] at hty; dsimp only at hty
              rcases evalRvsdg_progress_preservation rhs tyEnv env st tr henv htr with ⟨fr, vr, st1, hre, hvr⟩
              have henv' : envWellTyped (fun i => if i == varIdx then tr else tyEnv i)
                  (fun i => if i == varIdx then vr else env i) := by
                intro i; by_cases hi : (i == varIdx) = true <;> simp [hi, hvr, henv i]
              rcases evalRvsdg_progress_preservation body _ _ st1 t henv' hty with ⟨fb, vb, st2, hbe, hvb⟩
              let fm := max fr fb
              refine ⟨fm + 1, vb, st2, ?_, hvb⟩
              simp only [evalRvsdg]
              rw [evalRvsdg_mono (Nat.le_max_left fr fb) _ _ _ _ hre]
              exact evalRvsdg_mono (Nat.le_max_right fr fb) _ _ _ _ hbe
    | litI64 v =>
      simp only [inferRvsdgTy] at hty
      cases hts : inferRvsdgTyList tyEnv args with
      | none => rw [hts] at hty; cases hty
      | some argTys =>
        rw [hts] at hty; dsimp only at hty
        by_cases he : argTys.isEmpty = true
        · simp only [he, ↓reduceIte, Option.some.injEq] at hty; subst hty
          have hnil := inferRvsdgTyList_nil_of_empty hts he; subst hnil
          exact ⟨1, .vI64 v, st, rfl, rfl⟩
        · simp [he] at hty
    | litU32 v =>
      simp only [inferRvsdgTy] at hty
      cases hts : inferRvsdgTyList tyEnv args with
      | none => rw [hts] at hty; cases hty
      | some argTys =>
        rw [hts] at hty; dsimp only at hty
        by_cases he : argTys.isEmpty = true
        · simp only [he, ↓reduceIte, Option.some.injEq] at hty; subst hty
          have hnil := inferRvsdgTyList_nil_of_empty hts he; subst hnil
          exact ⟨1, .vU32 v, st, rfl, rfl⟩
        · simp [he] at hty
    | litF12 imm =>
      simp only [inferRvsdgTy] at hty
      cases hts : inferRvsdgTyList tyEnv args with
      | none => rw [hts] at hty; cases hty
      | some argTys =>
        rw [hts] at hty; dsimp only at hty
        by_cases hf : (isFiniteF12 imm && argTys.isEmpty) = true
        · simp only [hf, ↓reduceIte, Option.some.injEq] at hty; subst hty
          simp only [Bool.and_eq_true] at hf
          have hnil := inferRvsdgTyList_nil_of_empty hts hf.2; subst hnil
          exact ⟨1, .vF32 (FluxDomain.constF12 imm), st, rfl, rfl⟩
        · simp [hf] at hty
    | litBool b =>
      simp only [inferRvsdgTy] at hty
      cases hts : inferRvsdgTyList tyEnv args with
      | none => rw [hts] at hty; cases hty
      | some argTys =>
        rw [hts] at hty; dsimp only at hty
        by_cases he : argTys.isEmpty = true
        · simp only [he, ↓reduceIte, Option.some.injEq] at hty; subst hty
          have hnil := inferRvsdgTyList_nil_of_empty hts he; subst hnil
          exact ⟨1, .vBool b, st, rfl, rfl⟩
        · simp [he] at hty
    | litEnum tag =>
      simp only [inferRvsdgTy] at hty
      cases hts : inferRvsdgTyList tyEnv args with
      | none => rw [hts] at hty; cases hty
      | some argTys =>
        rw [hts] at hty; dsimp only at hty
        by_cases ht64 : (decide (tag < 64) && argTys.isEmpty) = true
        · simp only [ht64, ↓reduceIte, Option.some.injEq] at hty; subst hty
          simp only [Bool.and_eq_true, decide_eq_true_eq] at ht64
          have hnil := inferRvsdgTyList_nil_of_empty hts ht64.2; subst hnil
          exact ⟨1, .vEnum tag, st, rfl, by simp [CoreVal.hasTy, coreValHasTy, ht64.1]⟩
        · simp [ht64] at hty
    | param idx =>
      simp only [inferRvsdgTy] at hty
      cases hts : inferRvsdgTyList tyEnv args with
      | none => rw [hts] at hty; cases hty
      | some argTys =>
        rw [hts] at hty; dsimp only at hty
        by_cases he : argTys.isEmpty = true
        · simp only [he, ↓reduceIte, Option.some.injEq] at hty; subst hty
          have hnil := inferRvsdgTyList_nil_of_empty hts he; subst hnil
          exact ⟨1, env idx, st, rfl, henv idx⟩
        · simp [he] at hty
    | prim pop =>
      simp only [inferRvsdgTy] at hty
      cases hts : inferRvsdgTyList tyEnv args with
      | none => rw [hts] at hty; cases hty
      | some argTys =>
        rw [hts] at hty; dsimp only at hty
        rcases evalRvsdgArgs_progress_preservation args tyEnv env st argTys henv hts with ⟨fa, vs, st1, hae, hvt⟩
        rcases evalFullCoreOp_sound pop vs argTys t hvt hty with ⟨v, hve, hvty⟩
        exact ⟨fa + 1, v, st1, by simp [evalRvsdg, hae, hve], hvty⟩
    | mkStruct =>
      simp only [inferRvsdgTy] at hty
      cases hts : inferRvsdgTyList tyEnv args with
      | none => rw [hts] at hty; cases hty
      | some argTys =>
        rw [hts] at hty; dsimp only at hty
        simp only [Option.some.injEq] at hty; subst hty
        rcases evalRvsdgArgs_progress_preservation args tyEnv env st argTys henv hts with ⟨fa, vs, st1, hae, hvt⟩
        exact ⟨fa + 1, .vStruct vs, st1, by simp [evalRvsdg, hae], coreValFieldsHasTy_map vs argTys hvt⟩
    | proj idx =>
      simp only [inferRvsdgTy] at hty
      cases hts : inferRvsdgTyList tyEnv args with
      | none => rw [hts] at hty; cases hty
      | some argTys =>
        rw [hts] at hty; dsimp only at hty
        cases argTys with
        | nil => simp at hty
        | cons t0 restT =>
          cases restT with
          | cons _ _ => simp at hty
          | nil =>
            cases t0 with
            | tyStruct nm fts =>
              cases hg : fts[idx]? with
              | none => simp [hg] at hty
              | some ft =>
                simp only [hg, Option.map_some, Option.some.injEq] at hty; subst hty
                rcases evalRvsdgArgs_progress_preservation args tyEnv env st [.tyStruct nm fts] henv hts with
                  ⟨fa, vs, st1, hae, hvt⟩
                cases hvt with
                | cons h1 hnil =>
                  cases hnil with
                  | nil =>
                    rcases coreVal_hasTy_struct h1 with ⟨fvs, rfl, hfvs⟩
                    rcases coreValFieldsHasTy_get hfvs idx ft.1 ft.2 hg with ⟨fv, hfvGet, hfvTy⟩
                    exact ⟨fa + 1, fv, st1, by simp [evalRvsdg, hae, hfvGet], hfvTy⟩
            | tyI64 | tyU32 | tyF32 | tyBool | tyVec2 | tyVec3 | tyVec4 | tyArray _ _ | tyEnum _ _ | tyRegionPtr _ => simp at hty
    | simLoad off =>
      simp only [inferRvsdgTy] at hty
      cases hts : inferRvsdgTyList tyEnv args with
      | none => rw [hts] at hty; cases hty
      | some argTys =>
        rw [hts] at hty; dsimp only at hty
        by_cases hok : (argTys.isEmpty && simReadAccessValid off 4) = true
        · simp only [hok, ↓reduceIte, Option.some.injEq] at hty; subst hty
          simp only [Bool.and_eq_true] at hok
          have hnil := inferRvsdgTyList_nil_of_empty hts hok.1; subst hnil
          exact ⟨1, .vU32 (st off), st, by simp [evalRvsdg, evalRvsdgArgs, hok.2], rfl⟩
        · simp [hok] at hty
    | simStore off =>
      simp only [inferRvsdgTy] at hty
      cases hts : inferRvsdgTyList tyEnv args with
      | none => rw [hts] at hty; cases hty
      | some argTys =>
        rw [hts] at hty; dsimp only at hty
        cases argTys with
        | nil => simp at hty
        | cons t0 restT =>
          cases restT with
          | cons _ _ => simp at hty
          | nil =>
            by_cases hok : simDataAccessValid off 4 = true
            · simp only [hok, ↓reduceIte, Option.some.injEq] at hty; subst hty
              rcases evalRvsdgArgs_progress_preservation args tyEnv env st [t0] henv hts with
                ⟨fa, vs, st1, hae, hvt⟩
              cases hvt with
              | cons hv0 hnil =>
                cases hnil with
                | nil =>
                  rename_i v0
                  exact ⟨fa + 1, v0, fun k => if k == off then BitVec.ofInt 32 v0.asInt else st1 k,
                         by simp [evalRvsdg, hae, hok], hv0⟩
            · simp [hok] at hty
    | outboxEmit off =>
      simp only [inferRvsdgTy] at hty
      cases hts : inferRvsdgTyList tyEnv args with
      | none => rw [hts] at hty; cases hty
      | some argTys =>
        rw [hts] at hty; dsimp only at hty
        cases argTys with
        | nil => simp at hty
        | cons t0 restT =>
          cases restT with
          | cons _ _ => simp at hty
          | nil =>
            by_cases hok : simOutboxAccessValid off 4 = true
            · simp only [hok, ↓reduceIte, Option.some.injEq] at hty; subst hty
              rcases evalRvsdgArgs_progress_preservation args tyEnv env st [t0] henv hts with
                ⟨fa, vs, st1, hae, hvt⟩
              cases hvt with
              | cons hv0 hnil =>
                cases hnil with
                | nil =>
                  rename_i v0
                  exact ⟨fa + 1, v0, fun k => if k == off then BitVec.ofInt 32 v0.asInt else st1 k,
                         by simp [evalRvsdg, hae, hok], hv0⟩
            · simp [hok] at hty
    | seq =>
      simp only [inferRvsdgTy] at hty
      cases hts : inferRvsdgTyList tyEnv args with
      | none => rw [hts] at hty; cases hty
      | some argTys =>
        rw [hts] at hty; dsimp only at hty
        cases hrev : argTys.reverse with
        | nil => rw [hrev] at hty; cases hty
        | cons lastT restT =>
          rw [hrev] at hty; dsimp only at hty
          simp only [Option.some.injEq] at hty; subst hty
          rcases evalRvsdgArgs_progress_preservation args tyEnv env st argTys henv hts with
            ⟨fa, vs, st1, hae, hvt⟩
          rcases forall2_reverse_head hvt hrev with ⟨lastV, restV, hvrev, hlastTy⟩
          exact ⟨fa + 1, lastV, st1, by simp [evalRvsdg, hae, hvrev], hlastTy⟩
  | gamma c t e =>
    intro tyEnv env st ty henv hty
    simp only [inferRvsdgTy] at hty
    cases hc : inferRvsdgTy tyEnv c with
    | none => rw [hc] at hty; simp at hty
    | some tc =>
      cases ht : inferRvsdgTy tyEnv t with
      | none => rw [hc, ht] at hty; simp at hty
      | some tt =>
        cases he : inferRvsdgTy tyEnv e with
        | none => rw [hc, ht, he] at hty; simp at hty
        | some te =>
          rw [hc, ht, he] at hty
          cases tc with
          | tyBool =>
            by_cases hteq : (tt == te) = true
            · simp only [hteq, ↓reduceIte, Option.some.injEq] at hty; subst hty
              have hte_eq : tt = te := fullCoreTy_beq_eq hteq
              rcases evalRvsdg_progress_preservation c tyEnv env st .tyBool henv hc with ⟨fc, vc, st1, hce, _⟩
              by_cases hct : vc.asBool = true
              · rcases evalRvsdg_progress_preservation t tyEnv env st1 tt henv ht with ⟨ft, vt, st2, hte, hvty⟩
                let fm := max fc ft
                have hce' : evalRvsdg fm env st c = some (vc, st1) := evalRvsdg_mono (Nat.le_max_left fc ft) _ _ _ _ hce
                have hte' : evalRvsdg fm env st1 t = some (vt, st2) := evalRvsdg_mono (Nat.le_max_right fc ft) _ _ _ _ hte
                refine ⟨fm + 1, vt, st2, ?_, hvty⟩
                simp only [evalRvsdg]; rw [hce']; dsimp only; simp only [hct, ↓reduceIte]; exact hte'
              · subst hte_eq
                rcases evalRvsdg_progress_preservation e tyEnv env st1 tt henv he with ⟨fe, ve, st2, hee, hvty⟩
                let fm := max fc fe
                have hce' : evalRvsdg fm env st c = some (vc, st1) := evalRvsdg_mono (Nat.le_max_left fc fe) _ _ _ _ hce
                have hee' : evalRvsdg fm env st1 e = some (ve, st2) := evalRvsdg_mono (Nat.le_max_right fc fe) _ _ _ _ hee
                refine ⟨fm + 1, ve, st2, ?_, hvty⟩
                simp only [evalRvsdg]; rw [hce']; dsimp only; simp only [hct]; exact hee'
            · simp [hteq] at hty
          | tyI64 | tyU32 | tyF32 | tyVec2 | tyVec3 | tyVec4 | tyArray _ _ | tyEnum _ _ | tyStruct _ _ | tyRegionPtr _ => cases hty
  | theta maxTrips varIdx init cond body =>
    intro tyEnv env st ty henv hty
    simp only [inferRvsdgTy] at hty
    by_cases hbad : (maxTrips == 0 || decide (maxTrips > maxRvsdgThetaTrips)) = true
    · simp [hbad] at hty
    · have hbadF : (maxTrips == 0 || decide (maxTrips > maxRvsdgThetaTrips)) = false := Bool.eq_false_iff.mpr hbad
      simp only [hbadF, Bool.false_eq_true, ↓reduceIte] at hty
      cases hi : inferRvsdgTy tyEnv init with
      | none => rw [hi] at hty; simp at hty
      | some ti =>
        rw [hi] at hty; dsimp only at hty
        cases hc : inferRvsdgTy (fun i => if i == varIdx then ti else tyEnv i) cond with
        | none => rw [hc] at hty; simp at hty
        | some tc =>
          cases hb : inferRvsdgTy (fun i => if i == varIdx then ti else tyEnv i) body with
          | none => rw [hc, hb] at hty; simp at hty
          | some tb =>
            rw [hc, hb] at hty
            cases tc with
            | tyBool =>
              by_cases hteq : (tb == ti) = true
              · simp only [hteq, ↓reduceIte, Option.some.injEq] at hty; subst hty
                have htb_eq : tb = ti := fullCoreTy_beq_eq hteq
                subst htb_eq
                rcases evalRvsdg_progress_preservation init tyEnv env st tb henv hi with ⟨fi, vi, st0, hie, hv0⟩
                have ihC : ∀ (e1 : Nat → CoreVal) (s1 : RvsdgSimState),
                    envWellTyped (fun i => if i == varIdx then tb else tyEnv i) e1 →
                    ∃ f v s', evalRvsdg f e1 s1 cond = some (v, s') ∧ v.hasTy .tyBool = true :=
                  fun e1 s1 he1 => evalRvsdg_progress_preservation cond _ e1 s1 .tyBool he1 hc
                have ihB : ∀ (e1 : Nat → CoreVal) (s1 : RvsdgSimState),
                    envWellTyped (fun i => if i == varIdx then tb else tyEnv i) e1 →
                    ∃ f v s', evalRvsdg f e1 s1 body = some (v, s') ∧ v.hasTy tb = true :=
                  fun e1 s1 he1 => evalRvsdg_progress_preservation body _ e1 s1 tb he1 hb
                rcases evalRvsdgThetaLoop_progress tyEnv varIdx tb cond body ihC ihB env henv maxTrips vi st0 hv0 with
                  ⟨fl, vl, stL, hle, hvl⟩
                let fm := max fi fl
                refine ⟨fm + 1, vl, stL, ?_, hvl⟩
                simp only [evalRvsdg, hbad]
                rw [evalRvsdg_mono (Nat.le_max_left fi fl) _ _ _ _ hie]; dsimp only
                exact evalRvsdgThetaLoop_step_mono (Nat.le_max_right fi fl) env varIdx cond body maxTrips vi st0 (vl, stL) hle
              · simp [hteq] at hty
            | tyI64 | tyU32 | tyF32 | tyVec2 | tyVec3 | tyVec4 | tyArray _ _ | tyEnum _ _ | tyStruct _ _ | tyRegionPtr _ => cases hty
  | lambda _ _ retTy body =>
    intro tyEnv env st ty henv hty
    simp only [inferRvsdgTy] at hty
    cases hb : inferRvsdgTy tyEnv body with
    | none => rw [hb] at hty; cases hty
    | some tb =>
      rw [hb] at hty; dsimp only at hty
      by_cases hteq : (tb == retTy) = true
      · simp only [hteq, ↓reduceIte, Option.some.injEq] at hty; subst hty
        have htb_eq : tb = retTy := fullCoreTy_beq_eq hteq
        subst htb_eq
        rcases evalRvsdg_progress_preservation body tyEnv env st tb henv hb with ⟨fb, vb, st1, hbe, hvb⟩
        exact ⟨fb + 1, vb, st1, hbe, hvb⟩
      · simp [hteq] at hty

theorem evalRvsdgArgs_progress_preservation (args : List RvsdgNode) :
    ∀ (tyEnv : Nat → FullCoreTy) (env : Nat → CoreVal) (st : RvsdgSimState) (ts : List FullCoreTy),
      envWellTyped tyEnv env →
      inferRvsdgTyList tyEnv args = some ts →
      ∃ f vs st', evalRvsdgArgs (evalRvsdg f) env args st = some (vs, st') ∧
                  ValTyMatch vs ts := by
  cases args with
  | nil =>
    intro tyEnv env st ts _ hts
    simp only [inferRvsdgTyList, Option.some.injEq] at hts; subst hts
    exact ⟨0, [], st, rfl, ValTyMatch.nil⟩
  | cons a rest =>
    intro tyEnv env st ts henv hts
    simp only [inferRvsdgTyList] at hts
    cases ha : inferRvsdgTy tyEnv a with
    | none => rw [ha] at hts; cases hts
    | some ta =>
      cases hr : inferRvsdgTyList tyEnv rest with
      | none => rw [ha, hr] at hts; cases hts
      | some tr =>
        rw [ha, hr] at hts; dsimp only at hts
        simp only [Option.some.injEq] at hts; subst hts
        rcases evalRvsdg_progress_preservation a tyEnv env st ta henv ha with ⟨fa, va, st1, hae, hva⟩
        rcases evalRvsdgArgs_progress_preservation rest tyEnv env st1 tr henv hr with ⟨fr, vr, st2, hre, hvr⟩
        let fm := max fa fr
        refine ⟨fm, va :: vr, st2, ?_, ValTyMatch.cons hva hvr⟩
        simp only [evalRvsdgArgs]
        rw [evalRvsdg_mono (Nat.le_max_left fa fr) _ _ _ _ hae]; dsimp only
        rw [evalRvsdgArgs_step_mono (Nat.le_max_right fa fr) _ _ _ _ hre]
end

/-- Corollary: any evaluation of a well-typed node produces a value of its inferred type! -/
theorem evalRvsdg_ty_sound {tyEnv : Nat → FullCoreTy} {env : Nat → CoreVal} {st : RvsdgSimState}
    {n : RvsdgNode} {t : FullCoreTy} {f : Nat} {v : CoreVal} {st' : RvsdgSimState}
    (henv : envWellTyped tyEnv env) (hty : inferRvsdgTy tyEnv n = some t)
    (heval : evalRvsdg f env st n = some (v, st')) : v.hasTy t = true := by
  rcases evalRvsdg_progress_preservation n tyEnv env st t henv hty with ⟨f', v', st'', he', hv'⟩
  have heq := evalRvsdg_det heval he'
  rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
  exact hv'

/-- Corollary: a pure, well-typed node evaluates deterministically to a unique `(v, st)`. -/
theorem evalRvsdg_pure_eval {tyEnv : Nat → FullCoreTy} {env : Nat → CoreVal} {st : RvsdgSimState}
    {n : RvsdgNode} {t : FullCoreTy}
    (henv : envWellTyped tyEnv env) (hp : n.isPure = true) (hty : inferRvsdgTy tyEnv n = some t) :
    ∃ f v, evalRvsdg f env st n = some (v, st) ∧ v.hasTy t = true := by
  rcases evalRvsdg_progress_preservation n tyEnv env st t henv hty with ⟨f, v, st', he, hvt⟩
  have hst := evalRvsdg_pure_st f env st n v st' hp he
  subst hst
  exact ⟨f, v, he, hvt⟩

-- ============================================================================
-- Section 4: Typed Tier A Rewrite Bidirectional Equivalence
-- ============================================================================

private theorem eval_bin_prim_of_pure {env : Nat → CoreVal} {st : RvsdgSimState} {op : FullCoreOp}
    {a b : RvsdgNode} {fa fb : Nat} {va vb vr : CoreVal}
    (ha : evalRvsdg fa env st a = some (va, st))
    (hb : evalRvsdg fb env st b = some (vb, st))
    (hop : evalFullCoreOp op [va, vb] = some vr) :
    ∃ f, evalRvsdg f env st (.simple (.prim op) [a, b]) = some (vr, st) := by
  let fm := max fa fb
  have h1 : evalRvsdg fm env st a = some (va, st) := evalRvsdg_mono (Nat.le_max_left fa fb) _ _ _ _ ha
  have h2 : evalRvsdg fm env st b = some (vb, st) := evalRvsdg_mono (Nat.le_max_right fa fb) _ _ _ _ hb
  refine ⟨fm + 1, ?_⟩
  simp only [evalRvsdg, evalRvsdgArgs]
  rw [h1]; dsimp only; rw [h2]; simp only [hop, Option.map_some]

private theorem eval_un_prim_of_pure {env : Nat → CoreVal} {st : RvsdgSimState} {op : FullCoreOp}
    {a : RvsdgNode} {fa : Nat} {va vr : CoreVal}
    (ha : evalRvsdg fa env st a = some (va, st))
    (hop : evalFullCoreOp op [va] = some vr) :
    ∃ f, evalRvsdg f env st (.simple (.prim op) [a]) = some (vr, st) := by
  refine ⟨fa + 1, ?_⟩
  simp only [evalRvsdg, evalRvsdgArgs, ha, hop, Option.map_some]

private theorem eval_slp4_of_pure {env : Nat → CoreVal} {st : RvsdgSimState} {op : FullCoreOp}
    {a b c d : RvsdgNode} {fa fb fc fd : Nat} {va vb vc vd vr : CoreVal}
    (ha : evalRvsdg fa env st a = some (va, st))
    (hb : evalRvsdg fb env st b = some (vb, st))
    (hc : evalRvsdg fc env st c = some (vc, st))
    (hd : evalRvsdg fd env st d = some (vd, st))
    (hop : evalFullCoreOp op [va, vb, vc, vd] = some vr) :
    ∃ f, evalRvsdg f env st (.simple (.prim op) [a, b, c, d]) = some (vr, st) := by
  let fm := max (max fa fb) (max fc fd)
  have h1 : evalRvsdg fm env st a = some (va, st) :=
    evalRvsdg_mono (Nat.le_trans (Nat.le_max_left fa fb) (Nat.le_max_left (max fa fb) (max fc fd))) _ _ _ _ ha
  have h2 : evalRvsdg fm env st b = some (vb, st) :=
    evalRvsdg_mono (Nat.le_trans (Nat.le_max_right fa fb) (Nat.le_max_left (max fa fb) (max fc fd))) _ _ _ _ hb
  have h3 : evalRvsdg fm env st c = some (vc, st) :=
    evalRvsdg_mono (Nat.le_trans (Nat.le_max_left fc fd) (Nat.le_max_right (max fa fb) (max fc fd))) _ _ _ _ hc
  have h4 : evalRvsdg fm env st d = some (vd, st) :=
    evalRvsdg_mono (Nat.le_trans (Nat.le_max_right fc fd) (Nat.le_max_right (max fa fb) (max fc fd))) _ _ _ _ hd
  refine ⟨fm + 1, ?_⟩
  simp only [evalRvsdg, evalRvsdgArgs]
  rw [h1]; dsimp only; rw [h2]; dsimp only; rw [h3]; dsimp only; rw [h4]; simp only [hop, Option.map_some]

private theorem bidir_of_same_eval {env : Nat → CoreVal} {st : RvsdgSimState} {a b : RvsdgNode}
    {fa fb : Nat} {res : CoreVal × RvsdgSimState}
    (ha : evalRvsdg fa env st a = some res) (hb : evalRvsdg fb env st b = some res) :
    (∀ f1 r, evalRvsdg f1 env st a = some r → ∃ f2, evalRvsdg f2 env st b = some r) ∧
    (∀ f2 r, evalRvsdg f2 env st b = some r → ∃ f1, evalRvsdg f1 env st a = some r) := by
  constructor
  · intro f1 r h1; rw [evalRvsdg_det h1 ha]; exact ⟨fb, hb⟩
  · intro f2 r h2; rw [evalRvsdg_det h2 hb]; exact ⟨fa, ha⟩

private theorem asBinPrim_some {op : FullCoreOp} {n a b : RvsdgNode}
    (h : (match n with | .simple op' [x, y] => if op' == .prim op then some (x, y) else none | _ => none) = some (a, b)) :
    n = .simple (.prim op) [a, b] := by
  cases n with
  | simple op' args =>
    cases args with
    | nil => cases h
    | cons x tl =>
      cases tl with
      | nil => cases h
      | cons y tl2 =>
        cases tl2 with
        | cons _ _ => cases h
        | nil =>
          dsimp only at h
          split at h
          · rename_i heq
            have hopEq := rvsdgSimpleOp_beq_eq heq
            simp only [Option.some.injEq, Prod.mk.injEq] at h
            rw [hopEq, h.1, h.2]
          · cases h
  | gamma _ _ _ | theta _ _ _ _ _ | lambda _ _ _ _ => cases h

private theorem asUnPrim_some {op : FullCoreOp} {n a : RvsdgNode}
    (h : (match n with | .simple op' [x] => if op' == .prim op then some x else none | _ => none) = some a) :
    n = .simple (.prim op) [a] := by
  cases n with
  | simple op' args =>
    cases args with
    | nil => cases h
    | cons x tl =>
      cases tl with
      | cons _ _ => cases h
      | nil =>
        dsimp only at h
        split at h
        · rename_i heq
          have hopEq := rvsdgSimpleOp_beq_eq heq
          simp only [Option.some.injEq] at h
          rw [hopEq, h]
        · cases h
  | gamma _ _ _ | theta _ _ _ _ _ | lambda _ _ _ _ => cases h

private theorem asProj_some {n arg : RvsdgNode} {idx : Nat}
    (h : (match n with
      | .simple op [x] =>
        match op with
        | .proj i => some (i, x)
        | .litI64 _ | .litU32 _ | .litF12 _ | .litBool _ | .litEnum _ | .param _
        | .prim _ | .mkStruct | .simLoad _ | .simStore _ | .outboxEmit _ | .letIn _ | .seq => none
      | _ => none) = some (idx, arg)) :
    n = .simple (.proj idx) [arg] := by
  cases n with
  | simple op args =>
    cases args with
    | nil => cases h
    | cons x tl =>
      cases tl with
      | cons _ _ => cases h
      | nil =>
        cases op with
        | proj i => simp only [Option.some.injEq, Prod.mk.injEq] at h; rw [h.1, h.2]
        | litI64 _ | litU32 _ | litF12 _ | litBool _ | litEnum _ | param _
        | prim _ | mkStruct | simLoad _ | simStore _ | outboxEmit _ | letIn _ | seq => cases h
  | gamma _ _ _ | theta _ _ _ _ _ | lambda _ _ _ _ => cases h

private theorem asMkStruct_some {n : RvsdgNode} {fs : List RvsdgNode}
    (h : (match n with | .simple op xs => if op == .mkStruct then some xs else none | _ => none) = some fs) :
    n = .simple .mkStruct fs := by
  cases n with
  | simple op args =>
    dsimp only at h
    split at h
    · rename_i heq
      have hopEq := rvsdgSimpleOp_beq_eq heq
      simp only [Option.some.injEq] at h
      rw [hopEq, h]
    · cases h
  | gamma _ _ _ | theta _ _ _ _ _ | lambda _ _ _ _ => cases h

private theorem asLitI64_some {n : RvsdgNode} {v : Int}
    (h : (match n with
      | .simple op [] =>
        match op with
        | .litI64 x => some x
        | .litU32 _ | .litF12 _ | .litBool _ | .litEnum _ | .param _
        | .prim _ | .mkStruct | .proj _ | .simLoad _ | .simStore _ | .outboxEmit _ | .letIn _ | .seq => none
      | _ => none) = some v) :
    n = .simple (.litI64 v) [] := by
  cases n with
  | simple op args =>
    cases args with
    | cons _ _ => cases h
    | nil =>
      cases op with
      | litI64 x => simp only [Option.some.injEq] at h; rw [h]
      | litU32 _ | litF12 _ | litBool _ | litEnum _ | param _
      | prim _ | mkStruct | proj _ | simLoad _ | simStore _ | outboxEmit _ | letIn _ | seq => cases h
  | gamma _ _ _ | theta _ _ _ _ _ | lambda _ _ _ _ => cases h

private theorem asLitBool_some {n : RvsdgNode} {b : Bool}
    (h : (match n with
      | .simple op [] =>
        match op with
        | .litBool x => some x
        | .litI64 _ | .litU32 _ | .litF12 _ | .litEnum _ | .param _
        | .prim _ | .mkStruct | .proj _ | .simLoad _ | .simStore _ | .outboxEmit _ | .letIn _ | .seq => none
      | _ => none) = some b) :
    n = .simple (.litBool b) [] := by
  cases n with
  | simple op args =>
    cases args with
    | cons _ _ => cases h
    | nil =>
      cases op with
      | litBool x => simp only [Option.some.injEq] at h; rw [h]
      | litI64 _ | litU32 _ | litF12 _ | litEnum _ | param _
      | prim _ | mkStruct | proj _ | simLoad _ | simStore _ | outboxEmit _ | letIn _ | seq => cases h
  | gamma _ _ _ | theta _ _ _ _ _ | lambda _ _ _ _ => cases h

private theorem checkComm_bidir
    (tyEnv : Nat → FullCoreTy) (env : Nat → CoreVal) (st : RvsdgSimState)
    (op : FullCoreOp) (t : FullCoreTy) (a b : RvsdgNode)
    (henv : envWellTyped tyEnv env)
    (hpa : a.isPure = true) (hpb : b.isPure = true)
    (hta : inferRvsdgTy tyEnv a = some t) (htb : inferRvsdgTy tyEnv b = some t)
    (hcomm : ∀ va vb, va.hasTy t = true → vb.hasTy t = true →
      ∃ vr, evalFullCoreOp op [va, vb] = some vr ∧ evalFullCoreOp op [vb, va] = some vr) :
    (∀ f1 r, evalRvsdg f1 env st (.simple (.prim op) [a, b]) = some r →
      ∃ f2, evalRvsdg f2 env st (.simple (.prim op) [b, a]) = some r) ∧
    (∀ f2 r, evalRvsdg f2 env st (.simple (.prim op) [b, a]) = some r →
      ∃ f1, evalRvsdg f1 env st (.simple (.prim op) [a, b]) = some r) := by
  rcases evalRvsdg_pure_eval henv hpa hta with ⟨fa, va, hae, hvat⟩
  rcases evalRvsdg_pure_eval henv hpb htb with ⟨fb, vb, hbe, hvbt⟩
  rcases hcomm va vb hvat hvbt with ⟨vr, hab, hba⟩
  rcases eval_bin_prim_of_pure hae hbe hab with ⟨f1, h1⟩
  rcases eval_bin_prim_of_pure hbe hae hba with ⟨f2, h2⟩
  exact bidir_of_same_eval h1 h2

private theorem checkAssoc_bidir
    (tyEnv : Nat → FullCoreTy) (env : Nat → CoreVal) (st : RvsdgSimState)
    (op : FullCoreOp) (t : FullCoreTy) (a b c : RvsdgNode)
    (henv : envWellTyped tyEnv env)
    (hpa : a.isPure = true) (hpb : b.isPure = true) (hpc : c.isPure = true)
    (hta : inferRvsdgTy tyEnv a = some t) (htb : inferRvsdgTy tyEnv b = some t) (htc : inferRvsdgTy tyEnv c = some t)
    (hassoc : ∀ va vb vc, va.hasTy t = true → vb.hasTy t = true → vc.hasTy t = true →
      ∃ vab vbc vr,
        evalFullCoreOp op [va, vb] = some vab ∧ evalFullCoreOp op [vab, vc] = some vr ∧
        evalFullCoreOp op [vb, vc] = some vbc ∧ evalFullCoreOp op [va, vbc] = some vr) :
    (∀ f1 r, evalRvsdg f1 env st (.simple (.prim op) [.simple (.prim op) [a, b], c]) = some r →
      ∃ f2, evalRvsdg f2 env st (.simple (.prim op) [a, .simple (.prim op) [b, c]]) = some r) ∧
    (∀ f2 r, evalRvsdg f2 env st (.simple (.prim op) [a, .simple (.prim op) [b, c]]) = some r →
      ∃ f1, evalRvsdg f1 env st (.simple (.prim op) [.simple (.prim op) [a, b], c]) = some r) := by
  rcases evalRvsdg_pure_eval henv hpa hta with ⟨fa, va, hae, hvat⟩
  rcases evalRvsdg_pure_eval henv hpb htb with ⟨fb, vb, hbe, hvbt⟩
  rcases evalRvsdg_pure_eval henv hpc htc with ⟨fc, vc, hce, hvct⟩
  rcases hassoc va vb vc hvat hvbt hvct with ⟨vab, vbc, vr, h1, h2, h3, h4⟩
  rcases eval_bin_prim_of_pure hae hbe h1 with ⟨fab, hab⟩
  rcases eval_bin_prim_of_pure hab hce h2 with ⟨fl, hl⟩
  rcases eval_bin_prim_of_pure hbe hce h3 with ⟨fbc, hbc⟩
  rcases eval_bin_prim_of_pure hae hbc h4 with ⟨fr, hr⟩
  exact bidir_of_same_eval hl hr

private theorem checkSlp4_bidir
    (tyEnv : Nat → FullCoreTy) (env : Nat → CoreVal) (st : RvsdgSimState)
    (binOp slpOp : FullCoreOp) (a b c d : RvsdgNode)
    (henv : envWellTyped tyEnv env)
    (hpa : a.isPure = true) (hpb : b.isPure = true) (hpc : c.isPure = true) (hpd : d.isPure = true)
    (hta : inferRvsdgTy tyEnv a = some .tyI64) (htb : inferRvsdgTy tyEnv b = some .tyI64)
    (htc : inferRvsdgTy tyEnv c = some .tyI64) (htd : inferRvsdgTy tyEnv d = some .tyI64)
    (hslp : ∀ x y z w : Int, ∃ vab vabc vr,
      evalFullCoreOp binOp [.vI64 x, .vI64 y] = some vab ∧
      evalFullCoreOp binOp [vab, .vI64 z] = some vabc ∧
      evalFullCoreOp binOp [vabc, .vI64 w] = some vr ∧
      evalFullCoreOp slpOp [.vI64 x, .vI64 y, .vI64 z, .vI64 w] = some vr) :
    (∀ f1 r, evalRvsdg f1 env st (.simple (.prim binOp) [.simple (.prim binOp) [.simple (.prim binOp) [a, b], c], d]) = some r →
      ∃ f2, evalRvsdg f2 env st (.simple (.prim slpOp) [a, b, c, d]) = some r) ∧
    (∀ f2 r, evalRvsdg f2 env st (.simple (.prim slpOp) [a, b, c, d]) = some r →
      ∃ f1, evalRvsdg f1 env st (.simple (.prim binOp) [.simple (.prim binOp) [.simple (.prim binOp) [a, b], c], d]) = some r) := by
  rcases evalRvsdg_pure_eval henv hpa hta with ⟨fa, va, hae, hvat⟩
  rcases evalRvsdg_pure_eval henv hpb htb with ⟨fb, vb, hbe, hvbt⟩
  rcases evalRvsdg_pure_eval henv hpc htc with ⟨fc, vc, hce, hvct⟩
  rcases evalRvsdg_pure_eval henv hpd htd with ⟨fd, vd, hde, hvdt⟩
  rcases coreVal_hasTy_i64 hvat with ⟨x, rfl⟩
  rcases coreVal_hasTy_i64 hvbt with ⟨y, rfl⟩
  rcases coreVal_hasTy_i64 hvct with ⟨z, rfl⟩
  rcases coreVal_hasTy_i64 hvdt with ⟨w, rfl⟩
  rcases hslp x y z w with ⟨vab, vabc, vr, h1, h2, h3, h4⟩
  rcases eval_bin_prim_of_pure hae hbe h1 with ⟨fab, hab⟩
  rcases eval_bin_prim_of_pure hab hce h2 with ⟨fabc, habc⟩
  rcases eval_bin_prim_of_pure habc hde h3 with ⟨fl, hl⟩
  rcases eval_slp4_of_pure hae hbe hce hde h4 with ⟨fr, hr⟩
  exact bidir_of_same_eval hl hr

private theorem pure_list_elem {xs : List RvsdgNode} (hp : rvsdgListPure xs = true) :
    ∀ (idx : Nat) (x : RvsdgNode), xs[idx]? = some x → x.isPure = true := by
  induction xs with
  | nil => intro _ _ h; simp at h
  | cons a rest ih =>
    simp only [rvsdgListPure, Bool.and_eq_true] at hp
    intro idx x h
    cases idx with
    | zero => simp only [List.getElem?_cons_zero, Option.some.injEq] at h; rw [← h]; exact hp.1
    | succ k => exact ih hp.2 k x h

private theorem evalRvsdgArgs_pure_get {env : Nat → CoreVal} {st : RvsdgSimState}
    {args : List RvsdgNode} {f : Nat} {vs : List CoreVal} {st' : RvsdgSimState}
    (hp : rvsdgListPure args = true)
    (he : evalRvsdgArgs (evalRvsdg f) env args st = some (vs, st')) :
    st' = st ∧ ∀ (idx : Nat) (a : RvsdgNode), args[idx]? = some a →
      ∃ v, vs[idx]? = some v ∧ evalRvsdg f env st a = some (v, st) := by
  induction args generalizing st vs st' with
  | nil =>
    simp only [evalRvsdgArgs, Option.some.injEq, Prod.mk.injEq] at he
    rcases he with ⟨rfl, rfl⟩
    exact ⟨rfl, fun _ _ h => by simp at h⟩
  | cons a rest ih =>
    simp only [rvsdgListPure, Bool.and_eq_true] at hp
    simp only [evalRvsdgArgs] at he
    cases ha : evalRvsdg f env st a with
    | none => rw [ha] at he; cases he
    | some pa =>
      rcases pa with ⟨va, s1⟩
      rw [ha] at he; dsimp only at he
      have hst1 : s1 = st := evalRvsdg_pure_st f env st a va s1 hp.1 ha
      rw [hst1] at ha he
      cases hr : evalRvsdgArgs (evalRvsdg f) env rest st with
      | none => rw [hr] at he; cases he
      | some pr =>
        rcases pr with ⟨vr, s2⟩
        rw [hr] at he; dsimp only at he
        simp only [Option.some.injEq, Prod.mk.injEq] at he
        rcases he with ⟨rfl, rfl⟩
        rcases ih hp.2 hr with ⟨hst2, hget⟩
        refine ⟨hst2, ?_⟩
        intro idx x hidx
        cases idx with
        | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at hidx ⊢
          subst hidx
          exact ⟨va, rfl, ha⟩
        | succ k =>
          simp only [List.getElem?_cons_succ] at hidx ⊢
          exact hget k x hidx

private theorem pure_of_ne_refl {b : Bool} {r : TierARewriteRule}
    (h : (b || (r == .refl)) = true) (hne : (r == .refl) = false) : b = true := by
  rw [hne, Bool.or_false] at h; exact h

theorem checkTierARule_bidir (tyEnv : Nat → FullCoreTy) (rule : TierARewriteRule)
    (before after : RvsdgNode) (env : Nat → CoreVal) (st : RvsdgSimState)
    (henv : envWellTyped tyEnv env)
    (hpure : (before.isPure || rule == .refl) = true)
    (hchk : checkTierARule tyEnv rule before after = true) :
    (∀ f1 res, evalRvsdg f1 env st before = some res → ∃ f2, evalRvsdg f2 env st after = some res) ∧
    (∀ f2 res, evalRvsdg f2 env st after = some res → ∃ f1, evalRvsdg f1 env st before = some res) := by
  cases rule with
  | refl =>
    unfold checkTierARule at hchk
    simp only [Bool.and_eq_true] at hchk
    have heq := rvsdgNode_beq_eq hchk.1
    subst heq
    exact ⟨fun f1 res h => ⟨f1, h⟩, fun f2 res h => ⟨f2, h⟩⟩
  | addCommI64 =>
    replace hpure := pure_of_ne_refl hpure rfl
    unfold checkTierARule at hchk; dsimp only at hchk
    split at hchk
    · rename_i a b b' a' hB hA
      have hBeq := asBinPrim_some hB; have hAeq := asBinPrim_some hA
      subst hBeq; subst hAeq
      simp only [Bool.and_eq_true] at hchk
      have haEq := rvsdgNode_beq_eq hchk.1.1.1; have hbEq := rvsdgNode_beq_eq hchk.1.1.2
      subst haEq; subst hbEq
      simp only [RvsdgNode.isPure, rvsdgListPure, Bool.and_eq_true] at hpure
      exact checkComm_bidir tyEnv env st .addI64 .tyI64 a b henv hpure.2.1 hpure.2.2.1
        (optFullCoreTy_beq_some hchk.1.2) (optFullCoreTy_beq_some hchk.2)
        (fun va vb ha hb => by
          rcases coreVal_hasTy_i64 ha with ⟨x, rfl⟩; rcases coreVal_hasTy_i64 hb with ⟨y, rfl⟩
          exact ⟨.vI64 (x + y), rfl, by simp [evalFullCoreOp, Int.add_comm]⟩)
    · cases hchk
  | addAssocI64 =>
    replace hpure := pure_of_ne_refl hpure rfl
    unfold checkTierARule at hchk; dsimp only at hchk
    split at hchk
    · rename_i ab c a' bc' hB hA
      split at hchk
      · rename_i a b b' c' hAB hBC
        have hBeq := asBinPrim_some hB; have hAeq := asBinPrim_some hA
        have hABeq := asBinPrim_some hAB; have hBCeq := asBinPrim_some hBC
        subst hBeq; subst hAeq; subst hABeq; subst hBCeq
        simp only [Bool.and_eq_true] at hchk
        have haEq := rvsdgNode_beq_eq hchk.1.1.1.1.1
        have hbEq := rvsdgNode_beq_eq hchk.1.1.1.1.2
        have hcEq := rvsdgNode_beq_eq hchk.1.1.1.2
        subst haEq; subst hbEq; subst hcEq
        simp only [RvsdgNode.isPure, rvsdgListPure, Bool.and_eq_true] at hpure
        exact checkAssoc_bidir tyEnv env st .addI64 .tyI64 a b c henv
          hpure.2.1.2.1 hpure.2.1.2.2.1 hpure.2.2.1
          (optFullCoreTy_beq_some hchk.1.1.2) (optFullCoreTy_beq_some hchk.1.2) (optFullCoreTy_beq_some hchk.2)
          (fun va vb vc ha hb hc => by
            rcases coreVal_hasTy_i64 ha with ⟨x, rfl⟩
            rcases coreVal_hasTy_i64 hb with ⟨y, rfl⟩
            rcases coreVal_hasTy_i64 hc with ⟨z, rfl⟩
            exact ⟨.vI64 (x + y), .vI64 (y + z), .vI64 (x + y + z), rfl, rfl, rfl,
                   by simp [evalFullCoreOp, Int.add_assoc]⟩)
      · cases hchk
    · cases hchk
  | addZeroI64 =>
    replace hpure := pure_of_ne_refl hpure rfl
    unfold checkTierARule at hchk; dsimp only at hchk
    split at hchk
    · rename_i a b hB
      have hBeq := asBinPrim_some hB; subst hBeq
      simp only [RvsdgNode.isPure, rvsdgListPure, Bool.and_eq_true] at hpure
      simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hchk
      rcases hchk with ⟨⟨hLit, hEq⟩, hTy⟩ | ⟨⟨hLit, hEq⟩, hTy⟩
      · have hb0 := asLitI64_some hLit; subst hb0
        have haEq := rvsdgNode_beq_eq hEq; subst haEq
        rcases evalRvsdg_pure_eval henv hpure.2.1 (optFullCoreTy_beq_some hTy) with ⟨fa, va, hae, hvat⟩
        rcases coreVal_hasTy_i64 hvat with ⟨x, rfl⟩
        rcases eval_bin_prim_of_pure hae (show evalRvsdg 1 env st (.simple (.litI64 0) []) = some (.vI64 0, st) from rfl)
          (show evalFullCoreOp .addI64 [.vI64 x, .vI64 0] = some (.vI64 x) by simp [evalFullCoreOp]) with ⟨fl, hl⟩
        exact bidir_of_same_eval hl hae
      · have ha0 := asLitI64_some hLit; subst ha0
        have hbEq := rvsdgNode_beq_eq hEq; subst hbEq
        rcases evalRvsdg_pure_eval henv hpure.2.2.1 (optFullCoreTy_beq_some hTy) with ⟨fb, vb, hbe, hvbt⟩
        rcases coreVal_hasTy_i64 hvbt with ⟨x, rfl⟩
        rcases eval_bin_prim_of_pure (show evalRvsdg 1 env st (.simple (.litI64 0) []) = some (.vI64 0, st) from rfl) hbe
          (show evalFullCoreOp .addI64 [.vI64 0, .vI64 x] = some (.vI64 x) by simp [evalFullCoreOp]) with ⟨fl, hl⟩
        exact bidir_of_same_eval hl hbe
    · cases hchk
  | mulCommI64 =>
    replace hpure := pure_of_ne_refl hpure rfl
    unfold checkTierARule at hchk; dsimp only at hchk
    split at hchk
    · rename_i a b b' a' hB hA
      have hBeq := asBinPrim_some hB; have hAeq := asBinPrim_some hA
      subst hBeq; subst hAeq
      simp only [Bool.and_eq_true] at hchk
      have haEq := rvsdgNode_beq_eq hchk.1.1.1; have hbEq := rvsdgNode_beq_eq hchk.1.1.2
      subst haEq; subst hbEq
      simp only [RvsdgNode.isPure, rvsdgListPure, Bool.and_eq_true] at hpure
      exact checkComm_bidir tyEnv env st .mulI64 .tyI64 a b henv hpure.2.1 hpure.2.2.1
        (optFullCoreTy_beq_some hchk.1.2) (optFullCoreTy_beq_some hchk.2)
        (fun va vb ha hb => by
          rcases coreVal_hasTy_i64 ha with ⟨x, rfl⟩; rcases coreVal_hasTy_i64 hb with ⟨y, rfl⟩
          exact ⟨.vI64 (x * y), rfl, by simp [evalFullCoreOp, Int.mul_comm]⟩)
    · cases hchk
  | mulAssocI64 =>
    replace hpure := pure_of_ne_refl hpure rfl
    unfold checkTierARule at hchk; dsimp only at hchk
    split at hchk
    · rename_i ab c a' bc' hB hA
      split at hchk
      · rename_i a b b' c' hAB hBC
        have hBeq := asBinPrim_some hB; have hAeq := asBinPrim_some hA
        have hABeq := asBinPrim_some hAB; have hBCeq := asBinPrim_some hBC
        subst hBeq; subst hAeq; subst hABeq; subst hBCeq
        simp only [Bool.and_eq_true] at hchk
        have haEq := rvsdgNode_beq_eq hchk.1.1.1.1.1
        have hbEq := rvsdgNode_beq_eq hchk.1.1.1.1.2
        have hcEq := rvsdgNode_beq_eq hchk.1.1.1.2
        subst haEq; subst hbEq; subst hcEq
        simp only [RvsdgNode.isPure, rvsdgListPure, Bool.and_eq_true] at hpure
        exact checkAssoc_bidir tyEnv env st .mulI64 .tyI64 a b c henv
          hpure.2.1.2.1 hpure.2.1.2.2.1 hpure.2.2.1
          (optFullCoreTy_beq_some hchk.1.1.2) (optFullCoreTy_beq_some hchk.1.2) (optFullCoreTy_beq_some hchk.2)
          (fun va vb vc ha hb hc => by
            rcases coreVal_hasTy_i64 ha with ⟨x, rfl⟩
            rcases coreVal_hasTy_i64 hb with ⟨y, rfl⟩
            rcases coreVal_hasTy_i64 hc with ⟨z, rfl⟩
            exact ⟨.vI64 (x * y), .vI64 (y * z), .vI64 (x * y * z), rfl, rfl, rfl,
                   by simp [evalFullCoreOp, Int.mul_assoc]⟩)
      · cases hchk
    · cases hchk
  | mulOneI64 =>
    replace hpure := pure_of_ne_refl hpure rfl
    unfold checkTierARule at hchk; dsimp only at hchk
    split at hchk
    · rename_i a b hB
      have hBeq := asBinPrim_some hB; subst hBeq
      simp only [RvsdgNode.isPure, rvsdgListPure, Bool.and_eq_true] at hpure
      simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hchk
      rcases hchk with ⟨⟨hLit, hEq⟩, hTy⟩ | ⟨⟨hLit, hEq⟩, hTy⟩
      · have hb1 := asLitI64_some hLit; subst hb1
        have haEq := rvsdgNode_beq_eq hEq; subst haEq
        rcases evalRvsdg_pure_eval henv hpure.2.1 (optFullCoreTy_beq_some hTy) with ⟨fa, va, hae, hvat⟩
        rcases coreVal_hasTy_i64 hvat with ⟨x, rfl⟩
        rcases eval_bin_prim_of_pure hae (show evalRvsdg 1 env st (.simple (.litI64 1) []) = some (.vI64 1, st) from rfl)
          (show evalFullCoreOp .mulI64 [.vI64 x, .vI64 1] = some (.vI64 x) by simp [evalFullCoreOp]) with ⟨fl, hl⟩
        exact bidir_of_same_eval hl hae
      · have ha1 := asLitI64_some hLit; subst ha1
        have hbEq := rvsdgNode_beq_eq hEq; subst hbEq
        rcases evalRvsdg_pure_eval henv hpure.2.2.1 (optFullCoreTy_beq_some hTy) with ⟨fb, vb, hbe, hvbt⟩
        rcases coreVal_hasTy_i64 hvbt with ⟨x, rfl⟩
        rcases eval_bin_prim_of_pure (show evalRvsdg 1 env st (.simple (.litI64 1) []) = some (.vI64 1, st) from rfl) hbe
          (show evalFullCoreOp .mulI64 [.vI64 1, .vI64 x] = some (.vI64 x) by simp [evalFullCoreOp]) with ⟨fl, hl⟩
        exact bidir_of_same_eval hl hbe
    · cases hchk
  | mulZeroI64 =>
    replace hpure := pure_of_ne_refl hpure rfl
    unfold checkTierARule at hchk; dsimp only at hchk
    split at hchk
    · rename_i a b hB
      have hBeq := asBinPrim_some hB; subst hBeq
      simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hchk
      have hA0 := asLitI64_some hchk.1; subst hA0
      rcases hchk.2 with ⟨hLa, hLb0⟩ | ⟨hLa0, hLb⟩
      · rcases Option.isSome_iff_exists.mp hLa with ⟨xa, hxa⟩
        have haEq := asLitI64_some hxa; subst haEq
        have hbEq := asLitI64_some hLb0; subst hbEq
        exact bidir_of_same_eval
          (show evalRvsdg 2 env st (.simple (.prim .mulI64) [.simple (.litI64 xa) [], .simple (.litI64 0) []]) = some (.vI64 0, st) by
            simp [evalRvsdg, evalRvsdgArgs, evalFullCoreOp])
          (show evalRvsdg 1 env st (.simple (.litI64 0) []) = some (.vI64 0, st) from rfl)
      · rcases Option.isSome_iff_exists.mp hLb with ⟨xb, hxb⟩
        have haEq := asLitI64_some hLa0; subst haEq
        have hbEq := asLitI64_some hxb; subst hbEq
        exact bidir_of_same_eval
          (show evalRvsdg 2 env st (.simple (.prim .mulI64) [.simple (.litI64 0) [], .simple (.litI64 xb) []]) = some (.vI64 0, st) by
            simp [evalRvsdg, evalRvsdgArgs, evalFullCoreOp])
          (show evalRvsdg 1 env st (.simple (.litI64 0) []) = some (.vI64 0, st) from rfl)
    · cases hchk
  | minCommI64 =>
    replace hpure := pure_of_ne_refl hpure rfl
    unfold checkTierARule at hchk; dsimp only at hchk
    split at hchk
    · rename_i a b b' a' hB hA
      have hBeq := asBinPrim_some hB; have hAeq := asBinPrim_some hA
      subst hBeq; subst hAeq
      simp only [Bool.and_eq_true] at hchk
      have haEq := rvsdgNode_beq_eq hchk.1.1.1; have hbEq := rvsdgNode_beq_eq hchk.1.1.2
      subst haEq; subst hbEq
      simp only [RvsdgNode.isPure, rvsdgListPure, Bool.and_eq_true] at hpure
      exact checkComm_bidir tyEnv env st .minI64 .tyI64 a b henv hpure.2.1 hpure.2.2.1
        (optFullCoreTy_beq_some hchk.1.2) (optFullCoreTy_beq_some hchk.2)
        (fun va vb ha hb => by
          rcases coreVal_hasTy_i64 ha with ⟨x, rfl⟩; rcases coreVal_hasTy_i64 hb with ⟨y, rfl⟩
          exact ⟨.vI64 (if x ≤ y then x else y), rfl, by
            simp only [evalFullCoreOp]; congr 2; split <;> split <;> omega⟩)
    · cases hchk
  | minAssocI64 =>
    replace hpure := pure_of_ne_refl hpure rfl
    unfold checkTierARule at hchk; dsimp only at hchk
    split at hchk
    · rename_i ab c a' bc' hB hA
      split at hchk
      · rename_i a b b' c' hAB hBC
        have hBeq := asBinPrim_some hB; have hAeq := asBinPrim_some hA
        have hABeq := asBinPrim_some hAB; have hBCeq := asBinPrim_some hBC
        subst hBeq; subst hAeq; subst hABeq; subst hBCeq
        simp only [Bool.and_eq_true] at hchk
        have haEq := rvsdgNode_beq_eq hchk.1.1.1.1.1
        have hbEq := rvsdgNode_beq_eq hchk.1.1.1.1.2
        have hcEq := rvsdgNode_beq_eq hchk.1.1.1.2
        subst haEq; subst hbEq; subst hcEq
        simp only [RvsdgNode.isPure, rvsdgListPure, Bool.and_eq_true] at hpure
        exact checkAssoc_bidir tyEnv env st .minI64 .tyI64 a b c henv
          hpure.2.1.2.1 hpure.2.1.2.2.1 hpure.2.2.1
          (optFullCoreTy_beq_some hchk.1.1.2) (optFullCoreTy_beq_some hchk.1.2) (optFullCoreTy_beq_some hchk.2)
          (fun va vb vc ha hb hc => by
            rcases coreVal_hasTy_i64 ha with ⟨x, rfl⟩
            rcases coreVal_hasTy_i64 hb with ⟨y, rfl⟩
            rcases coreVal_hasTy_i64 hc with ⟨z, rfl⟩
            refine ⟨.vI64 (if x ≤ y then x else y), .vI64 (if y ≤ z then y else z),
                    .vI64 (if (if x ≤ y then x else y) ≤ z then (if x ≤ y then x else y) else z),
                    rfl, rfl, rfl, ?_⟩
            simp only [evalFullCoreOp]; congr 2
            by_cases hxy : x ≤ y <;> by_cases hyz : y ≤ z <;> by_cases hxz : x ≤ z <;> simp [hxy, hyz, hxz] <;> omega)
      · cases hchk
    · cases hchk
  | minIdemI64 =>
    replace hpure := pure_of_ne_refl hpure rfl
    unfold checkTierARule at hchk; dsimp only at hchk
    split at hchk
    · rename_i a b hB
      have hBeq := asBinPrim_some hB; subst hBeq
      simp only [Bool.and_eq_true] at hchk
      have hab := rvsdgNode_beq_eq hchk.1.1; subst hab
      have haa := rvsdgNode_beq_eq hchk.1.2; subst haa
      simp only [RvsdgNode.isPure, rvsdgListPure, Bool.and_eq_true] at hpure
      rcases evalRvsdg_pure_eval henv hpure.2.1 (optFullCoreTy_beq_some hchk.2) with ⟨fa, va, hae, hvat⟩
      rcases coreVal_hasTy_i64 hvat with ⟨x, rfl⟩
      rcases eval_bin_prim_of_pure hae hae
        (show evalFullCoreOp .minI64 [.vI64 x, .vI64 x] = some (.vI64 x) by simp [evalFullCoreOp]) with ⟨fl, hl⟩
      exact bidir_of_same_eval hl hae
    · cases hchk
  | maxCommI64 =>
    replace hpure := pure_of_ne_refl hpure rfl
    unfold checkTierARule at hchk; dsimp only at hchk
    split at hchk
    · rename_i a b b' a' hB hA
      have hBeq := asBinPrim_some hB; have hAeq := asBinPrim_some hA
      subst hBeq; subst hAeq
      simp only [Bool.and_eq_true] at hchk
      have haEq := rvsdgNode_beq_eq hchk.1.1.1; have hbEq := rvsdgNode_beq_eq hchk.1.1.2
      subst haEq; subst hbEq
      simp only [RvsdgNode.isPure, rvsdgListPure, Bool.and_eq_true] at hpure
      exact checkComm_bidir tyEnv env st .maxI64 .tyI64 a b henv hpure.2.1 hpure.2.2.1
        (optFullCoreTy_beq_some hchk.1.2) (optFullCoreTy_beq_some hchk.2)
        (fun va vb ha hb => by
          rcases coreVal_hasTy_i64 ha with ⟨x, rfl⟩; rcases coreVal_hasTy_i64 hb with ⟨y, rfl⟩
          exact ⟨.vI64 (if x ≥ y then x else y), rfl, by
            simp only [evalFullCoreOp]; congr 2; split <;> split <;> omega⟩)
    · cases hchk
  | maxAssocI64 =>
    replace hpure := pure_of_ne_refl hpure rfl
    unfold checkTierARule at hchk; dsimp only at hchk
    split at hchk
    · rename_i ab c a' bc' hB hA
      split at hchk
      · rename_i a b b' c' hAB hBC
        have hBeq := asBinPrim_some hB; have hAeq := asBinPrim_some hA
        have hABeq := asBinPrim_some hAB; have hBCeq := asBinPrim_some hBC
        subst hBeq; subst hAeq; subst hABeq; subst hBCeq
        simp only [Bool.and_eq_true] at hchk
        have haEq := rvsdgNode_beq_eq hchk.1.1.1.1.1
        have hbEq := rvsdgNode_beq_eq hchk.1.1.1.1.2
        have hcEq := rvsdgNode_beq_eq hchk.1.1.1.2
        subst haEq; subst hbEq; subst hcEq
        simp only [RvsdgNode.isPure, rvsdgListPure, Bool.and_eq_true] at hpure
        exact checkAssoc_bidir tyEnv env st .maxI64 .tyI64 a b c henv
          hpure.2.1.2.1 hpure.2.1.2.2.1 hpure.2.2.1
          (optFullCoreTy_beq_some hchk.1.1.2) (optFullCoreTy_beq_some hchk.1.2) (optFullCoreTy_beq_some hchk.2)
          (fun va vb vc ha hb hc => by
            rcases coreVal_hasTy_i64 ha with ⟨x, rfl⟩
            rcases coreVal_hasTy_i64 hb with ⟨y, rfl⟩
            rcases coreVal_hasTy_i64 hc with ⟨z, rfl⟩
            refine ⟨.vI64 (if x ≥ y then x else y), .vI64 (if y ≥ z then y else z),
                    .vI64 (if (if x ≥ y then x else y) ≥ z then (if x ≥ y then x else y) else z),
                    rfl, rfl, rfl, ?_⟩
            simp only [evalFullCoreOp]; congr 2
            by_cases hxy : x ≥ y <;> by_cases hyz : y ≥ z <;> by_cases hxz : x ≥ z <;> simp [hxy, hyz, hxz] <;> omega)
      · cases hchk
    · cases hchk
  | maxIdemI64 =>
    replace hpure := pure_of_ne_refl hpure rfl
    unfold checkTierARule at hchk; dsimp only at hchk
    split at hchk
    · rename_i a b hB
      have hBeq := asBinPrim_some hB; subst hBeq
      simp only [Bool.and_eq_true] at hchk
      have hab := rvsdgNode_beq_eq hchk.1.1; subst hab
      have haa := rvsdgNode_beq_eq hchk.1.2; subst haa
      simp only [RvsdgNode.isPure, rvsdgListPure, Bool.and_eq_true] at hpure
      rcases evalRvsdg_pure_eval henv hpure.2.1 (optFullCoreTy_beq_some hchk.2) with ⟨fa, va, hae, hvat⟩
      rcases coreVal_hasTy_i64 hvat with ⟨x, rfl⟩
      rcases eval_bin_prim_of_pure hae hae
        (show evalFullCoreOp .maxI64 [.vI64 x, .vI64 x] = some (.vI64 x) by simp [evalFullCoreOp]) with ⟨fl, hl⟩
      exact bidir_of_same_eval hl hae
    · cases hchk
  | andCommBool =>
    replace hpure := pure_of_ne_refl hpure rfl
    unfold checkTierARule at hchk; dsimp only at hchk
    split at hchk
    · rename_i a b b' a' hB hA
      have hBeq := asBinPrim_some hB; have hAeq := asBinPrim_some hA
      subst hBeq; subst hAeq
      simp only [Bool.and_eq_true] at hchk
      have haEq := rvsdgNode_beq_eq hchk.1.1.1; have hbEq := rvsdgNode_beq_eq hchk.1.1.2
      subst haEq; subst hbEq
      simp only [RvsdgNode.isPure, rvsdgListPure, Bool.and_eq_true] at hpure
      exact checkComm_bidir tyEnv env st .andBool .tyBool a b henv hpure.2.1 hpure.2.2.1
        (optFullCoreTy_beq_some hchk.1.2) (optFullCoreTy_beq_some hchk.2)
        (fun va vb ha hb => by
          rcases coreVal_hasTy_bool ha with ⟨x, rfl⟩; rcases coreVal_hasTy_bool hb with ⟨y, rfl⟩
          exact ⟨.vBool (x && y), rfl, by simp [evalFullCoreOp, Bool.and_comm]⟩)
    · cases hchk
  | orCommBool =>
    replace hpure := pure_of_ne_refl hpure rfl
    unfold checkTierARule at hchk; dsimp only at hchk
    split at hchk
    · rename_i a b b' a' hB hA
      have hBeq := asBinPrim_some hB; have hAeq := asBinPrim_some hA
      subst hBeq; subst hAeq
      simp only [Bool.and_eq_true] at hchk
      have haEq := rvsdgNode_beq_eq hchk.1.1.1; have hbEq := rvsdgNode_beq_eq hchk.1.1.2
      subst haEq; subst hbEq
      simp only [RvsdgNode.isPure, rvsdgListPure, Bool.and_eq_true] at hpure
      exact checkComm_bidir tyEnv env st .orBool .tyBool a b henv hpure.2.1 hpure.2.2.1
        (optFullCoreTy_beq_some hchk.1.2) (optFullCoreTy_beq_some hchk.2)
        (fun va vb ha hb => by
          rcases coreVal_hasTy_bool ha with ⟨x, rfl⟩; rcases coreVal_hasTy_bool hb with ⟨y, rfl⟩
          exact ⟨.vBool (x || y), rfl, by simp [evalFullCoreOp, Bool.or_comm]⟩)
    · cases hchk
  | notNotBool =>
    replace hpure := pure_of_ne_refl hpure rfl
    unfold checkTierARule at hchk; dsimp only at hchk
    split at hchk
    · rename_i inner h1
      split at hchk
      · rename_i a h2
        have h1eq := asUnPrim_some h1; have h2eq := asUnPrim_some h2
        subst h1eq; subst h2eq
        simp only [Bool.and_eq_true] at hchk
        have haEq := rvsdgNode_beq_eq hchk.1; subst haEq
        simp only [RvsdgNode.isPure, rvsdgListPure, Bool.and_eq_true] at hpure
        rcases evalRvsdg_pure_eval henv hpure.2.1.2.1 (optFullCoreTy_beq_some hchk.2) with ⟨fa, va, hae, hvat⟩
        rcases coreVal_hasTy_bool hvat with ⟨x, rfl⟩
        rcases eval_un_prim_of_pure hae (show evalFullCoreOp .notBool [.vBool x] = some (.vBool (!x)) from rfl) with ⟨f1, h1'⟩
        rcases eval_un_prim_of_pure h1' (show evalFullCoreOp .notBool [.vBool (!x)] = some (.vBool x) by simp [evalFullCoreOp]) with ⟨f2, h2'⟩
        exact bidir_of_same_eval h2' hae
      · cases hchk
    · cases hchk
  | gammaConstTrue =>
    replace hpure := pure_of_ne_refl hpure rfl
    unfold checkTierARule at hchk; dsimp only at hchk
    cases before with
    | gamma c t e =>
      simp only [Bool.and_eq_true, beq_iff_eq] at hchk
      have hcEq := asLitBool_some hchk.1.1.1; subst hcEq
      have htEq := rvsdgNode_beq_eq hchk.1.1.2; subst htEq
      cases hty : inferRvsdgTy tyEnv t with
      | none => simp [hty] at hchk
      | some tt =>
        simp only [RvsdgNode.isPure, Bool.and_eq_true] at hpure
        rcases evalRvsdg_pure_eval henv hpure.1.2 hty with ⟨ft, vt, hte, _⟩
        have hgam : evalRvsdg (ft + 1) env st (.gamma (.simple (.litBool true) []) t e) = some (vt, st) := by
          cases ft with
          | zero => cases hte
          | succ k =>
            simp only [evalRvsdg]; exact hte
        exact bidir_of_same_eval hgam hte
    | simple _ _ | theta _ _ _ _ _ | lambda _ _ _ _ => cases hchk
  | gammaConstFalse =>
    replace hpure := pure_of_ne_refl hpure rfl
    unfold checkTierARule at hchk; dsimp only at hchk
    cases before with
    | gamma c t e =>
      simp only [Bool.and_eq_true, beq_iff_eq] at hchk
      have hcEq := asLitBool_some hchk.1.1.1; subst hcEq
      have heEq := rvsdgNode_beq_eq hchk.1.1.2; subst heEq
      cases hty : inferRvsdgTy tyEnv e with
      | none => simp [hty] at hchk
      | some te =>
        simp only [RvsdgNode.isPure, Bool.and_eq_true] at hpure
        rcases evalRvsdg_pure_eval henv hpure.2 hty with ⟨fe, ve, hee, _⟩
        have hgam : evalRvsdg (fe + 1) env st (.gamma (.simple (.litBool false) []) t e) = some (ve, st) := by
          cases fe with
          | zero => cases hee
          | succ k =>
            simp only [evalRvsdg]; exact hee
        exact bidir_of_same_eval hgam hee
    | simple _ _ | theta _ _ _ _ _ | lambda _ _ _ _ => cases hchk
  | gammaSameBranch =>
    replace hpure := pure_of_ne_refl hpure rfl
    unfold checkTierARule at hchk; dsimp only at hchk
    cases before with
    | gamma c t e =>
      simp only [Bool.and_eq_true] at hchk
      rcases Option.isSome_iff_exists.mp hchk.1.1.1 with ⟨b, hcb⟩
      have hcEq := asLitBool_some hcb; subst hcEq
      have hteEq := rvsdgNode_beq_eq hchk.1.1.2; subst hteEq
      have htaEq := rvsdgNode_beq_eq hchk.1.2; subst htaEq
      cases hty : inferRvsdgTy tyEnv t with
      | none => simp [hty] at hchk
      | some tt =>
        simp only [RvsdgNode.isPure, Bool.and_eq_true] at hpure
        rcases evalRvsdg_pure_eval henv hpure.1.2 hty with ⟨ft, vt, hte, _⟩
        have hgam : evalRvsdg (ft + 1) env st (.gamma (.simple (.litBool b) []) t t) = some (vt, st) := by
          cases ft with
          | zero => cases hte
          | succ k =>
            cases b
            · simp only [evalRvsdg]; exact hte
            · simp only [evalRvsdg]; exact hte
        exact bidir_of_same_eval hgam hte
    | simple _ _ | theta _ _ _ _ _ | lambda _ _ _ _ => cases hchk
  | structProjElim =>
    replace hpure := pure_of_ne_refl hpure rfl
    unfold checkTierARule at hchk; dsimp only at hchk
    split at hchk
    · rename_i idx arg hP
      split at hchk
      · rename_i fs hM
        have hPeq := asProj_some hP; have hMeq := asMkStruct_some hM
        subst hPeq; subst hMeq
        simp only [Bool.and_eq_true] at hchk
        cases hfts : inferRvsdgTyList tyEnv fs with
        | none => rw [hfts] at hchk; simp at hchk
        | some fts =>
          cases hget : fs[idx]? with
          | none => rw [hget] at hchk; cases hchk.2
          | some f =>
            rw [hget] at hchk
            have hfEq := rvsdgNode_beq_eq hchk.2; subst hfEq
            simp only [RvsdgNode.isPure, rvsdgListPure, Bool.and_eq_true] at hpure
            rcases evalRvsdgArgs_progress_preservation fs tyEnv env st fts henv hfts with
              ⟨fa, vs, st1, hae, _⟩
            rcases evalRvsdgArgs_pure_get hpure.2.1.2 hae with ⟨hst1, hgetEval⟩
            rw [hst1] at hae
            rcases hgetEval idx f hget with ⟨fv, hfvGet, hfvEval⟩
            have hprojEval : evalRvsdg (fa + 2) env st (.simple (.proj idx) [.simple .mkStruct fs]) = some (fv, st) := by
              simp only [evalRvsdg, evalRvsdgArgs, hae, hfvGet, Option.map_some]
            exact bidir_of_same_eval hprojEval hfvEval
      · cases hchk
    · cases hchk
  | slp4SumPackI64 =>
    replace hpure := pure_of_ne_refl hpure rfl
    unfold checkTierARule at hchk; dsimp only at hchk
    split at hchk
    · rename_i abc d opA a' b' c' d' hB
      by_cases hopA : (opA != .prim .slp4SumI64) = true
      · simp [hopA] at hchk
      · have hopEq : opA = .prim .slp4SumI64 :=
          rvsdgSimpleOp_bne_false_eq (Bool.eq_false_iff.mpr hopA)
        subst hopEq
        simp only [rvsdgSimpleOp_bne_self, Bool.false_eq_true, ↓reduceIte] at hchk
        split at hchk
        · rename_i ab c hABC
          split at hchk
          · rename_i a b hAB
            have hBeq := asBinPrim_some hB; have hABCeq := asBinPrim_some hABC; have hABeq := asBinPrim_some hAB
            subst hBeq; subst hABCeq; subst hABeq
            simp only [Bool.and_eq_true] at hchk
            have haEq := rvsdgNode_beq_eq hchk.1.1.1.1.1.1.1
            have hbEq := rvsdgNode_beq_eq hchk.1.1.1.1.1.1.2
            have hcEq := rvsdgNode_beq_eq hchk.1.1.1.1.1.2
            have hdEq := rvsdgNode_beq_eq hchk.1.1.1.1.2
            subst haEq; subst hbEq; subst hcEq; subst hdEq
            simp only [RvsdgNode.isPure, rvsdgListPure, Bool.and_eq_true] at hpure
            exact checkSlp4_bidir tyEnv env st .addI64 .slp4SumI64 a b c d henv
              hpure.2.1.2.1.2.1 hpure.2.1.2.1.2.2.1 hpure.2.1.2.2.1 hpure.2.2.1
              (optFullCoreTy_beq_some hchk.1.1.1.2) (optFullCoreTy_beq_some hchk.1.1.2)
              (optFullCoreTy_beq_some hchk.1.2) (optFullCoreTy_beq_some hchk.2)
              (fun x y z w => ⟨.vI64 (x + y), .vI64 (x + y + z), .vI64 (x + y + z + w),
                rfl, rfl, rfl, by simp only [evalFullCoreOp]; congr 2; omega⟩)
          · cases hchk
        · cases hchk
    · cases hchk
  | slp4MinPackI64 =>
    replace hpure := pure_of_ne_refl hpure rfl
    unfold checkTierARule at hchk; dsimp only at hchk
    split at hchk
    · rename_i abc d opA a' b' c' d' hB
      by_cases hopA : (opA != .prim .slp4MinI64) = true
      · simp [hopA] at hchk
      · have hopEq : opA = .prim .slp4MinI64 :=
          rvsdgSimpleOp_bne_false_eq (Bool.eq_false_iff.mpr hopA)
        subst hopEq
        simp only [rvsdgSimpleOp_bne_self, Bool.false_eq_true, ↓reduceIte] at hchk
        split at hchk
        · rename_i ab c hABC
          split at hchk
          · rename_i a b hAB
            have hBeq := asBinPrim_some hB; have hABCeq := asBinPrim_some hABC; have hABeq := asBinPrim_some hAB
            subst hBeq; subst hABCeq; subst hABeq
            simp only [Bool.and_eq_true] at hchk
            have haEq := rvsdgNode_beq_eq hchk.1.1.1.1.1.1.1
            have hbEq := rvsdgNode_beq_eq hchk.1.1.1.1.1.1.2
            have hcEq := rvsdgNode_beq_eq hchk.1.1.1.1.1.2
            have hdEq := rvsdgNode_beq_eq hchk.1.1.1.1.2
            subst haEq; subst hbEq; subst hcEq; subst hdEq
            simp only [RvsdgNode.isPure, rvsdgListPure, Bool.and_eq_true] at hpure
            exact checkSlp4_bidir tyEnv env st .minI64 .slp4MinI64 a b c d henv
              hpure.2.1.2.1.2.1 hpure.2.1.2.1.2.2.1 hpure.2.1.2.2.1 hpure.2.2.1
              (optFullCoreTy_beq_some hchk.1.1.1.2) (optFullCoreTy_beq_some hchk.1.1.2)
              (optFullCoreTy_beq_some hchk.1.2) (optFullCoreTy_beq_some hchk.2)
              (fun x y z w => by
                let m1 := if x ≤ y then x else y
                let m2 := if m1 ≤ z then m1 else z
                let m3 := if m2 ≤ w then m2 else w
                refine ⟨.vI64 m1, .vI64 m2, .vI64 m3, rfl, rfl, rfl, ?_⟩
                simp only [evalFullCoreOp]; congr 2; dsimp only [m3, m2, m1]
                by_cases h1 : x ≤ y <;> by_cases h2 : z ≤ w <;> simp [h1, h2] <;>
                  (try split) <;> (try split) <;> (try split) <;> omega)
          · cases hchk
        · cases hchk
    · cases hchk
  | slp4MaxPackI64 =>
    replace hpure := pure_of_ne_refl hpure rfl
    unfold checkTierARule at hchk; dsimp only at hchk
    split at hchk
    · rename_i abc d opA a' b' c' d' hB
      by_cases hopA : (opA != .prim .slp4MaxI64) = true
      · simp [hopA] at hchk
      · have hopEq : opA = .prim .slp4MaxI64 :=
          rvsdgSimpleOp_bne_false_eq (Bool.eq_false_iff.mpr hopA)
        subst hopEq
        simp only [rvsdgSimpleOp_bne_self, Bool.false_eq_true, ↓reduceIte] at hchk
        split at hchk
        · rename_i ab c hABC
          split at hchk
          · rename_i a b hAB
            have hBeq := asBinPrim_some hB; have hABCeq := asBinPrim_some hABC; have hABeq := asBinPrim_some hAB
            subst hBeq; subst hABCeq; subst hABeq
            simp only [Bool.and_eq_true] at hchk
            have haEq := rvsdgNode_beq_eq hchk.1.1.1.1.1.1.1
            have hbEq := rvsdgNode_beq_eq hchk.1.1.1.1.1.1.2
            have hcEq := rvsdgNode_beq_eq hchk.1.1.1.1.1.2
            have hdEq := rvsdgNode_beq_eq hchk.1.1.1.1.2
            subst haEq; subst hbEq; subst hcEq; subst hdEq
            simp only [RvsdgNode.isPure, rvsdgListPure, Bool.and_eq_true] at hpure
            exact checkSlp4_bidir tyEnv env st .maxI64 .slp4MaxI64 a b c d henv
              hpure.2.1.2.1.2.1 hpure.2.1.2.1.2.2.1 hpure.2.1.2.2.1 hpure.2.2.1
              (optFullCoreTy_beq_some hchk.1.1.1.2) (optFullCoreTy_beq_some hchk.1.1.2)
              (optFullCoreTy_beq_some hchk.1.2) (optFullCoreTy_beq_some hchk.2)
              (fun x y z w => by
                let m1 := if x ≥ y then x else y
                let m2 := if m1 ≥ z then m1 else z
                let m3 := if m2 ≥ w then m2 else w
                refine ⟨.vI64 m1, .vI64 m2, .vI64 m3, rfl, rfl, rfl, ?_⟩
                simp only [evalFullCoreOp]; congr 2; dsimp only [m3, m2, m1]
                by_cases h1 : x ≥ y <;> by_cases h2 : z ≥ w <;> simp [h1, h2] <;>
                  (try split) <;> (try split) <;> (try split) <;> omega)
          · cases hchk
        · cases hchk
    · cases hchk

mutual
theorem tierARewriteBidirectional_proof (c : RvsdgRewriteCert) :
    ∀ (tyEnv : Nat → FullCoreTy) (a b : RvsdgNode) (env : Nat → CoreVal) (st : RvsdgSimState),
      c.isPureTierA = true →
      envWellTyped tyEnv env →
      checkRvsdgRewriteCert tyEnv c a b = true →
      (∀ f1 res, evalRvsdg f1 env st a = some res → ∃ f2, evalRvsdg f2 env st b = some res) ∧
      (∀ f2 res, evalRvsdg f2 env st b = some res → ∃ f1, evalRvsdg f1 env st a = some res) := by
  cases c with
  | tierA rule =>
    intro tyEnv a b env st _ henv hchk
    simp only [checkRvsdgRewriteCert] at hchk
    split at hchk
    · cases hchk
    · simp only [Bool.and_eq_true] at hchk
      exact checkTierARule_bidir tyEnv rule a b env st henv hchk.1 hchk.2
  | tierC _ =>
    intro _ _ _ _ _ hp; simp [RvsdgRewriteCert.isPureTierA] at hp
  | trans mid c1 c2 =>
    intro tyEnv a b env st hp henv hchk
    simp only [RvsdgRewriteCert.isPureTierA, Bool.and_eq_true] at hp
    simp only [checkRvsdgRewriteCert] at hchk
    split at hchk
    · cases hchk
    · simp only [Bool.and_eq_true] at hchk
      have h1 := tierARewriteBidirectional_proof c1 tyEnv a mid env st hp.1 henv hchk.1.2
      have h2 := tierARewriteBidirectional_proof c2 tyEnv mid b env st hp.2 henv hchk.2
      exact ⟨fun f1 res h => let ⟨fm, hm⟩ := h1.1 f1 res h; h2.1 fm res hm,
             fun f2 res h => let ⟨fm, hm⟩ := h2.2 f2 res h; h1.2 fm res hm⟩
  | congGamma cc tc ec =>
    intro tyEnv a b env st hp henv hchk
    simp only [RvsdgRewriteCert.isPureTierA, Bool.and_eq_true] at hp
    simp only [checkRvsdgRewriteCert] at hchk
    split at hchk
    · cases hchk
    · cases a with
      | gamma c1 t1 e1 =>
        cases b with
        | gamma c2 t2 e2 =>
          simp only [Bool.and_eq_true] at hchk
          constructor
          · intro f1 res h1
            cases f1 with
            | zero => cases h1
            | succ f1' =>
              simp only [evalRvsdg] at h1
              cases hc1 : evalRvsdg f1' env st c1 with
              | none => rw [hc1] at h1; cases h1
              | some pc =>
                rcases pc with ⟨vc, s1⟩
                rw [hc1] at h1; dsimp only at h1
                rcases (tierARewriteBidirectional_proof cc tyEnv c1 c2 env st hp.1.1 henv hchk.1.1).1 f1' (vc, s1) hc1 with ⟨f2c, hc2⟩
                by_cases hct : vc.asBool = true
                · simp only [hct, ↓reduceIte] at h1
                  rcases (tierARewriteBidirectional_proof tc tyEnv t1 t2 env s1 hp.1.2 henv hchk.1.2).1 f1' res h1 with ⟨f2t, ht2⟩
                  let fm := max f2c f2t
                  have hc2' : evalRvsdg fm env st c2 = some (vc, s1) := evalRvsdg_mono (Nat.le_max_left f2c f2t) _ _ _ _ hc2
                  have ht2' : evalRvsdg fm env s1 t2 = some res := evalRvsdg_mono (Nat.le_max_right f2c f2t) _ _ _ _ ht2
                  refine ⟨fm + 1, ?_⟩
                  simp only [evalRvsdg]; rw [hc2']; dsimp only; simp only [hct, ↓reduceIte]; exact ht2'
                · simp only [hct] at h1
                  rcases (tierARewriteBidirectional_proof ec tyEnv e1 e2 env s1 hp.2 henv hchk.2).1 f1' res h1 with ⟨f2e, he2⟩
                  let fm := max f2c f2e
                  have hc2' : evalRvsdg fm env st c2 = some (vc, s1) := evalRvsdg_mono (Nat.le_max_left f2c f2e) _ _ _ _ hc2
                  have he2' : evalRvsdg fm env s1 e2 = some res := evalRvsdg_mono (Nat.le_max_right f2c f2e) _ _ _ _ he2
                  refine ⟨fm + 1, ?_⟩
                  simp only [evalRvsdg]; rw [hc2']; dsimp only; simp only [hct]; exact he2'
          · intro f2 res h2
            cases f2 with
            | zero => cases h2
            | succ f2' =>
              simp only [evalRvsdg] at h2
              cases hc2 : evalRvsdg f2' env st c2 with
              | none => rw [hc2] at h2; cases h2
              | some pc =>
                rcases pc with ⟨vc, s1⟩
                rw [hc2] at h2; dsimp only at h2
                rcases (tierARewriteBidirectional_proof cc tyEnv c1 c2 env st hp.1.1 henv hchk.1.1).2 f2' (vc, s1) hc2 with ⟨f1c, hc1⟩
                by_cases hct : vc.asBool = true
                · simp only [hct, ↓reduceIte] at h2
                  rcases (tierARewriteBidirectional_proof tc tyEnv t1 t2 env s1 hp.1.2 henv hchk.1.2).2 f2' res h2 with ⟨f1t, ht1⟩
                  let fm := max f1c f1t
                  have hc1' : evalRvsdg fm env st c1 = some (vc, s1) := evalRvsdg_mono (Nat.le_max_left f1c f1t) _ _ _ _ hc1
                  have ht1' : evalRvsdg fm env s1 t1 = some res := evalRvsdg_mono (Nat.le_max_right f1c f1t) _ _ _ _ ht1
                  refine ⟨fm + 1, ?_⟩
                  simp only [evalRvsdg]; rw [hc1']; dsimp only; simp only [hct, ↓reduceIte]; exact ht1'
                · simp only [hct] at h2
                  rcases (tierARewriteBidirectional_proof ec tyEnv e1 e2 env s1 hp.2 henv hchk.2).2 f2' res h2 with ⟨f1e, he1⟩
                  let fm := max f1c f1e
                  have hc1' : evalRvsdg fm env st c1 = some (vc, s1) := evalRvsdg_mono (Nat.le_max_left f1c f1e) _ _ _ _ hc1
                  have he1' : evalRvsdg fm env s1 e1 = some res := evalRvsdg_mono (Nat.le_max_right f1c f1e) _ _ _ _ he1
                  refine ⟨fm + 1, ?_⟩
                  simp only [evalRvsdg]; rw [hc1']; dsimp only; simp only [hct]; exact he1'
        | simple _ _ | theta _ _ _ _ _ | lambda _ _ _ _ => cases hchk
      | simple _ _ | theta _ _ _ _ _ | lambda _ _ _ _ => cases hchk
  | congSimple op cs =>
    intro tyEnv a b env st hp henv hchk
    simp only [RvsdgRewriteCert.isPureTierA] at hp
    unfold checkRvsdgRewriteCert at hchk; dsimp only at hchk
    split at hchk
    · cases hchk
    · cases a with
      | simple op1 as1 =>
        cases b with
        | simple op2 as2 =>
          by_cases hop : (op1 != op || op2 != op) = true
          · simp [hop] at hchk
          · have h12 : (op1 != op) = false ∧ (op2 != op) = false := by
              cases h1 : (op1 != op) <;> cases h2 : (op2 != op) <;> simp_all
            have heq1 := rvsdgSimpleOp_bne_false_eq h12.1
            have heq2 := rvsdgSimpleOp_bne_false_eq h12.2
            subst heq1; subst heq2
            simp only [rvsdgSimpleOp_bne_self, Bool.or_self, Bool.false_eq_true, ↓reduceIte] at hchk
            cases op2 with
            | letIn varIdx =>
              dsimp only at hchk
              cases cs with | nil => cases hchk | cons cRhs tlC =>
              cases tlC with | nil => cases hchk | cons cBody tlC2 =>
              cases tlC2 with | cons _ _ => cases hchk | nil =>
              cases as1 with | nil => cases hchk | cons rhs1 tl1 =>
              cases tl1 with | nil => cases hchk | cons body1 tl12 =>
              cases tl12 with | cons _ _ => cases hchk | nil =>
              cases as2 with | nil => cases hchk | cons rhs2 tl2 =>
              cases tl2 with | nil => cases hchk | cons body2 tl22 =>
              cases tl22 with | cons _ _ => cases hchk | nil =>
              dsimp only at hchk
              simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at hp
              cases htr1 : inferRvsdgTy tyEnv rhs1 with
              | none => rw [htr1] at hchk; simp at hchk
              | some tr1 =>
                cases htr2 : inferRvsdgTy tyEnv rhs2 with
                | none => rw [htr1, htr2] at hchk; simp at hchk
                | some tr2 =>
                  rw [htr1, htr2] at hchk
                  simp only [Bool.and_eq_true] at hchk
                  have hteq : tr1 = tr2 := fullCoreTy_beq_eq hchk.1.1
                  subst hteq
                  have ihRhs := tierARewriteBidirectional_proof cRhs tyEnv rhs1 rhs2 env st hp.1 henv hchk.1.2
                  constructor
                  · intro f1 res h1
                    cases f1 with | zero => cases h1 | succ f1' =>
                    simp only [evalRvsdg] at h1
                    cases hr1 : evalRvsdg f1' env st rhs1 with
                    | none => rw [hr1] at h1; cases h1
                    | some pr =>
                      rcases pr with ⟨vr, s1⟩
                      rw [hr1] at h1; dsimp only at h1
                      have hvty := evalRvsdg_ty_sound henv htr1 hr1
                      have henv' : envWellTyped (fun i => if i == varIdx then tr1 else tyEnv i)
                          (fun i => if i == varIdx then vr else env i) := by
                        intro i; by_cases hi : (i == varIdx) = true <;> simp [hi, hvty, henv i]
                      rcases ihRhs.1 f1' (vr, s1) hr1 with ⟨f2r, hr2⟩
                      have ihB := tierARewriteBidirectional_proof cBody
                        (fun i => if i == varIdx then tr1 else tyEnv i) body1 body2
                        (fun i => if i == varIdx then vr else env i) s1 hp.2 henv' hchk.2
                      rcases ihB.1 f1' res h1 with ⟨f2b, hb2⟩
                      let fm := max f2r f2b
                      have hr2' : evalRvsdg fm env st rhs2 = some (vr, s1) := evalRvsdg_mono (Nat.le_max_left f2r f2b) _ _ _ _ hr2
                      have hb2' : evalRvsdg fm (fun i => if i == varIdx then vr else env i) s1 body2 = some res :=
                        evalRvsdg_mono (Nat.le_max_right f2r f2b) _ _ _ _ hb2
                      refine ⟨fm + 1, ?_⟩
                      simp only [evalRvsdg]; rw [hr2']; exact hb2'
                  · intro f2 res h2
                    cases f2 with | zero => cases h2 | succ f2' =>
                    simp only [evalRvsdg] at h2
                    cases hr2 : evalRvsdg f2' env st rhs2 with
                    | none => rw [hr2] at h2; cases h2
                    | some pr =>
                      rcases pr with ⟨vr, s1⟩
                      rw [hr2] at h2; dsimp only at h2
                      have hvty := evalRvsdg_ty_sound henv htr2 hr2
                      have henv' : envWellTyped (fun i => if i == varIdx then tr1 else tyEnv i)
                          (fun i => if i == varIdx then vr else env i) := by
                        intro i; by_cases hi : (i == varIdx) = true <;> simp [hi, hvty, henv i]
                      rcases ihRhs.2 f2' (vr, s1) hr2 with ⟨f1r, hr1⟩
                      have ihB := tierARewriteBidirectional_proof cBody
                        (fun i => if i == varIdx then tr1 else tyEnv i) body1 body2
                        (fun i => if i == varIdx then vr else env i) s1 hp.2 henv' hchk.2
                      rcases ihB.2 f2' res h2 with ⟨f1b, hb1⟩
                      let fm := max f1r f1b
                      have hr1' : evalRvsdg fm env st rhs1 = some (vr, s1) := evalRvsdg_mono (Nat.le_max_left f1r f1b) _ _ _ _ hr1
                      have hb1' : evalRvsdg fm (fun i => if i == varIdx then vr else env i) s1 body1 = some res :=
                        evalRvsdg_mono (Nat.le_max_right f1r f1b) _ _ _ _ hb1
                      refine ⟨fm + 1, ?_⟩
                      simp only [evalRvsdg]; rw [hr1']; exact hb1'
            | litI64 _ | litU32 _ | litF12 _ | litBool _ | litEnum _ | param _
            | prim _ | mkStruct | proj _ | simLoad _ | simStore _ | outboxEmit _ | seq =>
              have hArgs := tierARewriteBidirectional_list cs tyEnv as1 as2 env st hp henv hchk
              constructor
              · intro f1 res h1
                cases f1 with | zero => cases h1 | succ f1' =>
                simp only [evalRvsdg] at h1
                cases ha1 : evalRvsdgArgs (evalRvsdg f1') env as1 st with
                | none => rw [ha1] at h1; cases h1
                | some pa =>
                  rcases pa with ⟨vs, s1⟩
                  rw [ha1] at h1; dsimp only at h1
                  rcases hArgs.1 f1' (vs, s1) ha1 with ⟨f2a, ha2⟩
                  refine ⟨f2a + 1, ?_⟩
                  simp only [evalRvsdg]; rw [ha2]; exact h1
              · intro f2 res h2
                cases f2 with | zero => cases h2 | succ f2' =>
                simp only [evalRvsdg] at h2
                cases ha2 : evalRvsdgArgs (evalRvsdg f2') env as2 st with
                | none => rw [ha2] at h2; cases h2
                | some pa =>
                  rcases pa with ⟨vs, s1⟩
                  rw [ha2] at h2; dsimp only at h2
                  rcases hArgs.2 f2' (vs, s1) ha2 with ⟨f1a, ha1⟩
                  refine ⟨f1a + 1, ?_⟩
                  simp only [evalRvsdg]; rw [ha1]; exact h2
        | gamma _ _ _ | theta _ _ _ _ _ | lambda _ _ _ _ => cases hchk
      | gamma _ _ _ | theta _ _ _ _ _ | lambda _ _ _ _ => cases hchk

theorem tierARewriteBidirectional_list (cs : List RvsdgRewriteCert) :
    ∀ (tyEnv : Nat → FullCoreTy) (as1 as2 : List RvsdgNode) (env : Nat → CoreVal) (st : RvsdgSimState),
      cs.all RvsdgRewriteCert.isPureTierA = true →
      envWellTyped tyEnv env →
      checkRvsdgRewriteCertList tyEnv cs as1 as2 = true →
      (∀ f1 res, evalRvsdgArgs (evalRvsdg f1) env as1 st = some res →
        ∃ f2, evalRvsdgArgs (evalRvsdg f2) env as2 st = some res) ∧
      (∀ f2 res, evalRvsdgArgs (evalRvsdg f2) env as2 st = some res →
        ∃ f1, evalRvsdgArgs (evalRvsdg f1) env as1 st = some res) := by
  cases cs with
  | nil =>
    intro tyEnv as1 as2 env st _ _ hchk
    cases as1 with | cons _ _ => cases hchk | nil =>
    cases as2 with | cons _ _ => cases hchk | nil =>
    exact ⟨fun f1 res h => ⟨f1, h⟩, fun f2 res h => ⟨f2, h⟩⟩
  | cons c rest =>
    intro tyEnv as1 as2 env st hpure henv hchk
    cases as1 with | nil => cases hchk | cons a1 r1 =>
    cases as2 with | nil => cases hchk | cons a2 r2 =>
    simp only [List.all_cons, Bool.and_eq_true] at hpure
    simp only [checkRvsdgRewriteCertList, Bool.and_eq_true] at hchk
    constructor
    · intro f1 res h1
      simp only [evalRvsdgArgs] at h1
      cases ha1 : evalRvsdg f1 env st a1 with
      | none => rw [ha1] at h1; cases h1
      | some pa1 =>
        rcases pa1 with ⟨va1, s1⟩
        rw [ha1] at h1; dsimp only at h1
        cases hr1 : evalRvsdgArgs (evalRvsdg f1) env r1 s1 with
        | none => rw [hr1] at h1; cases h1
        | some pr1 =>
          rcases pr1 with ⟨vr1, s2⟩
          rw [hr1] at h1; dsimp only at h1
          simp only [Option.some.injEq] at h1; subst h1
          rcases (tierARewriteBidirectional_proof c tyEnv a1 a2 env st hpure.1 henv hchk.1).1 f1 (va1, s1) ha1 with ⟨f2a, ha2⟩
          rcases (tierARewriteBidirectional_list rest tyEnv r1 r2 env s1 hpure.2 henv hchk.2).1 f1 (vr1, s2) hr1 with ⟨f2r, hr2⟩
          let fm := max f2a f2r
          have ha2' : evalRvsdg fm env st a2 = some (va1, s1) := evalRvsdg_mono (Nat.le_max_left f2a f2r) _ _ _ _ ha2
          have hr2' : evalRvsdgArgs (evalRvsdg fm) env r2 s1 = some (vr1, s2) :=
            evalRvsdgArgs_step_mono (Nat.le_max_right f2a f2r) _ _ _ _ hr2
          refine ⟨fm, ?_⟩
          simp only [evalRvsdgArgs]; rw [ha2']; dsimp only; rw [hr2']
    · intro f2 res h2
      simp only [evalRvsdgArgs] at h2
      cases ha2 : evalRvsdg f2 env st a2 with
      | none => rw [ha2] at h2; cases h2
      | some pa2 =>
        rcases pa2 with ⟨va2, s1⟩
        rw [ha2] at h2; dsimp only at h2
        cases hr2 : evalRvsdgArgs (evalRvsdg f2) env r2 s1 with
        | none => rw [hr2] at h2; cases h2
        | some pr2 =>
          rcases pr2 with ⟨vr2, s2⟩
          rw [hr2] at h2; dsimp only at h2
          simp only [Option.some.injEq] at h2; subst h2
          rcases (tierARewriteBidirectional_proof c tyEnv a1 a2 env st hpure.1 henv hchk.1).2 f2 (va2, s1) ha2 with ⟨f1a, ha1⟩
          rcases (tierARewriteBidirectional_list rest tyEnv r1 r2 env s1 hpure.2 henv hchk.2).2 f2 (vr2, s2) hr2 with ⟨f1r, hr1⟩
          let fm := max f1a f1r
          have ha1' : evalRvsdg fm env st a1 = some (va2, s1) := evalRvsdg_mono (Nat.le_max_left f1a f1r) _ _ _ _ ha1
          have hr1' : evalRvsdgArgs (evalRvsdg fm) env r1 s1 = some (vr2, s2) :=
            evalRvsdgArgs_step_mono (Nat.le_max_right f1a f1r) _ _ _ _ hr1
          refine ⟨fm, ?_⟩
          simp only [evalRvsdgArgs]; rw [ha1']; dsimp only; rw [hr1']
end

-- ============================================================================
-- Section 5: Tier C Outward-Rounded `MicroInterval` Enclosure Proof
-- ============================================================================

private theorem microInterval_beq_eq {a b : MicroInterval} (h : (a == b) = true) : a = b := by
  cases a with
  | mk lo1 hi1 f1 =>
    cases b with
    | mk lo2 hi2 f2 =>
      change (lo1 == lo2 && (hi1 == hi2 && f1 == f2)) = true at h
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      rcases h with ⟨rfl, rfl, rfl⟩
      rfl

private theorem eval_binF32_args {f' : Nat} {env : Nat → CoreVal} {st st' : RvsdgSimState}
    {pop : FullCoreOp} {a b : RvsdgNode} {v : MicroScalar}
    (he : evalRvsdg (f' + 1) env st (.simple (.prim pop) [a, b]) = some (.vF32 v, st')) :
    ∃ (va vb : CoreVal) (s1 s2 : RvsdgSimState),
      evalRvsdg f' env st a = some (va, s1) ∧
      evalRvsdg f' env s1 b = some (vb, s2) ∧
      evalFullCoreOp pop [va, vb] = some (.vF32 v) := by
  simp only [evalRvsdg, evalRvsdgArgs] at he
  cases ha : evalRvsdg f' env st a with
  | none => rw [ha] at he; cases he
  | some pa =>
    rcases pa with ⟨va, s1⟩; rw [ha] at he; dsimp only at he
    cases hb : evalRvsdg f' env s1 b with
    | none => rw [hb] at he; cases he
    | some pb =>
      rcases pb with ⟨vb, s2⟩; rw [hb] at he; dsimp only at he
      cases hop : evalFullCoreOp pop [va, vb] with
      | none => rw [hop] at he; cases he
      | some vr =>
        rw [hop] at he; simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at he
        exact ⟨va, vb, s1, s2, rfl, hb, by rw [hop]; congr 1; exact he.1⟩

private theorem eval_unF32_args {f' : Nat} {env : Nat → CoreVal} {st st' : RvsdgSimState}
    {pop : FullCoreOp} {a : RvsdgNode} {v : MicroScalar}
    (he : evalRvsdg (f' + 1) env st (.simple (.prim pop) [a]) = some (.vF32 v, st')) :
    ∃ (va : CoreVal) (s1 : RvsdgSimState),
      evalRvsdg f' env st a = some (va, s1) ∧
      evalFullCoreOp pop [va] = some (.vF32 v) := by
  simp only [evalRvsdg, evalRvsdgArgs] at he
  cases ha : evalRvsdg f' env st a with
  | none => rw [ha] at he; cases he
  | some pa =>
    rcases pa with ⟨va, s1⟩; rw [ha] at he; dsimp only at he
    cases hop : evalFullCoreOp pop [va] with
    | none => rw [hop] at he; cases he
    | some vr =>
      rw [hop] at he; simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at he
      exact ⟨va, s1, rfl, by rw [hop]; congr 1; exact he.1⟩

theorem evalRvsdgInterval_encloses (domainBox : List MicroInterval) (env : Nat → CoreVal)
    (henv : envInBox domainBox env) :
    ∀ (f : Nat) (st : RvsdgSimState) (n : RvsdgNode) (v : MicroScalar) (st' : RvsdgSimState),
      n.isPure = true →
      evalRvsdg f env st n = some (.vF32 v, st') →
      microEncloses v (evalRvsdgInterval (fun i => domainBox.getD i { lo := 0, hi := 0, finite := true }) n) := by
  intro f
  induction f with
  | zero => intro _ _ _ _ _ h; cases h
  | succ f' ih =>
    intro st n v st' hp he
    cases n with
    | simple op args =>
      simp only [RvsdgNode.isPure, Bool.and_eq_true] at hp
      cases op with
      | litF12 imm =>
        cases args with
        | nil =>
          simp only [evalRvsdg, evalRvsdgArgs, List.isEmpty_nil, ↓reduceIte,
                     Option.some.injEq, Prod.mk.injEq, CoreVal.vF32.injEq] at he
          rcases he with ⟨rfl, _⟩
          exact microIntervalHom.constF12_sound imm
        | cons _ _ =>
          intro hfin; simp [evalRvsdgInterval, invalidBox] at hfin
      | param idx =>
        cases args with
        | nil =>
          simp only [evalRvsdg, evalRvsdgArgs, List.isEmpty_nil, ↓reduceIte] at he
          have hvEq : env idx = .vF32 v := (Prod.mk.inj (Option.some.inj he)).1
          have hbox := henv idx; rw [hvEq] at hbox; exact hbox
        | cons _ _ =>
          intro hfin; simp [evalRvsdgInterval, invalidBox] at hfin
      | prim pop =>
        cases pop with
        | addF32 | subF32 | mulF32 | minF32 | maxF32 | polarWaveF32 =>
          cases args with
          | nil => intro hfin; simp [evalRvsdgInterval, invalidBox] at hfin
          | cons a tl => cases tl with
            | nil => intro hfin; simp [evalRvsdgInterval, invalidBox] at hfin
            | cons b tl2 => cases tl2 with
              | cons _ _ => intro hfin; simp [evalRvsdgInterval, invalidBox] at hfin
              | nil =>
                simp only [rvsdgListPure, Bool.and_eq_true] at hp
                rcases eval_binF32_args he with ⟨va, vb, s1, s2, ha, hb, hop⟩
                cases va with
                | vF32 fa =>
                  cases vb with
                  | vF32 fb =>
                    simp only [evalFullCoreOp, Option.some.injEq, CoreVal.vF32.injEq] at hop
                    rw [← hop]
                    first
                      | exact microIntervalHom.add_sound (ih st a fa s1 hp.2.1 ha) (ih s1 b fb s2 hp.2.2.1 hb)
                      | exact microIntervalHom.sub_sound (ih st a fa s1 hp.2.1 ha) (ih s1 b fb s2 hp.2.2.1 hb)
                      | exact microIntervalHom.mul_sound (ih st a fa s1 hp.2.1 ha) (ih s1 b fb s2 hp.2.2.1 hb)
                      | exact microIntervalHom.min_sound (ih st a fa s1 hp.2.1 ha) (ih s1 b fb s2 hp.2.2.1 hb)
                      | exact microIntervalHom.max_sound (ih st a fa s1 hp.2.1 ha) (ih s1 b fb s2 hp.2.2.1 hb)
                      | exact microIntervalHom.polarWave_sound 0x0340#13 0x03C0#13 0x0400#13
                          (ih st a fa s1 hp.2.1 ha) (ih s1 b fb s2 hp.2.2.1 hb)
                  | vI64 _ | vU32 _ | vBool _ | vVec4 _ _ _ _ | vStruct _ | vEnum _ => simp [evalFullCoreOp] at hop
                | vI64 _ | vU32 _ | vBool _ | vVec4 _ _ _ _ | vStruct _ | vEnum _ => simp [evalFullCoreOp] at hop
        | absF32 | sqrtF32 =>
          cases args with
          | nil => intro hfin; simp [evalRvsdgInterval, invalidBox] at hfin
          | cons a tl => cases tl with
            | cons _ _ => intro hfin; simp [evalRvsdgInterval, invalidBox] at hfin
            | nil =>
              simp only [rvsdgListPure, Bool.and_eq_true] at hp
              rcases eval_unF32_args he with ⟨va, s1, ha, hop⟩
              cases va with
              | vF32 fa =>
                simp only [evalFullCoreOp, Option.some.injEq, CoreVal.vF32.injEq] at hop
                rw [← hop]
                first
                  | exact microIntervalHom.abs_sound (ih st a fa s1 hp.2.1 ha)
                  | exact microIntervalHom.sqrt_sound (ih st a fa s1 hp.2.1 ha)
              | vI64 _ | vU32 _ | vBool _ | vVec4 _ _ _ _ | vStruct _ | vEnum _ => simp [evalFullCoreOp] at hop
        | norm3F32 =>
          cases args with
          | nil => intro hfin; simp [evalRvsdgInterval, invalidBox] at hfin
          | cons x tl => cases tl with
            | nil => intro hfin; simp [evalRvsdgInterval, invalidBox] at hfin
            | cons y tl2 => cases tl2 with
              | nil => intro hfin; simp [evalRvsdgInterval, invalidBox] at hfin
              | cons z tl3 => cases tl3 with
                | cons _ _ => intro hfin; simp [evalRvsdgInterval, invalidBox] at hfin
                | nil =>
                  simp only [rvsdgListPure, Bool.and_eq_true] at hp
                  simp only [evalRvsdg, evalRvsdgArgs] at he
                  cases hx : evalRvsdg f' env st x with | none => rw [hx] at he; cases he | some px =>
                  rcases px with ⟨vx, s1⟩; rw [hx] at he; dsimp only at he
                  cases hy : evalRvsdg f' env s1 y with | none => rw [hy] at he; cases he | some py =>
                  rcases py with ⟨vy, s2⟩; rw [hy] at he; dsimp only at he
                  cases hz : evalRvsdg f' env s2 z with | none => rw [hz] at he; cases he | some pz =>
                  rcases pz with ⟨vz, s3⟩; rw [hz] at he; dsimp only at he
                  cases vx with
                  | vF32 fx =>
                    cases vy with
                    | vF32 fy =>
                      cases vz with
                      | vF32 fz =>
                        simp only [evalFullCoreOp, Option.map_some, Option.some.injEq, Prod.mk.injEq, CoreVal.vF32.injEq] at he
                        rcases he with ⟨rfl, _⟩
                        exact microIntervalHom.norm3_sound (ih st x fx s1 hp.2.1 hx) (ih s1 y fy s2 hp.2.2.1 hy) (ih s2 z fz s3 hp.2.2.2.1 hz)
                      | vI64 _ | vU32 _ | vBool _ | vVec4 _ _ _ _ | vStruct _ | vEnum _ => simp [evalFullCoreOp] at he
                    | vI64 _ | vU32 _ | vBool _ | vVec4 _ _ _ _ | vStruct _ | vEnum _ => simp [evalFullCoreOp] at he
                  | vI64 _ | vU32 _ | vBool _ | vVec4 _ _ _ _ | vStruct _ | vEnum _ => simp [evalFullCoreOp] at he
        | sminF32 =>
          cases args with
          | nil => intro hfin; simp [evalRvsdgInterval, invalidBox] at hfin
          | cons a tl => cases tl with
            | nil => intro hfin; simp [evalRvsdgInterval, invalidBox] at hfin
            | cons b tl2 => cases tl2 with
              | nil => intro hfin; simp [evalRvsdgInterval, invalidBox] at hfin
              | cons k tl3 => cases tl3 with
                | cons _ _ => intro hfin; simp [evalRvsdgInterval, invalidBox] at hfin
                | nil =>
                  simp only [rvsdgListPure, Bool.and_eq_true] at hp
                  simp only [evalRvsdg, evalRvsdgArgs] at he
                  cases ha : evalRvsdg f' env st a with | none => rw [ha] at he; cases he | some pa =>
                  rcases pa with ⟨va, s1⟩; rw [ha] at he; dsimp only at he
                  cases hb : evalRvsdg f' env s1 b with | none => rw [hb] at he; cases he | some pb =>
                  rcases pb with ⟨vb, s2⟩; rw [hb] at he; dsimp only at he
                  cases hk : evalRvsdg f' env s2 k with | none => rw [hk] at he; cases he | some pk =>
                  rcases pk with ⟨vk, s3⟩; rw [hk] at he; dsimp only at he
                  cases va with
                  | vF32 fa =>
                    cases vb with
                    | vF32 fb =>
                      cases vk with
                      | vF32 _ =>
                        simp only [evalFullCoreOp, Option.map_some, Option.some.injEq, Prod.mk.injEq, CoreVal.vF32.injEq] at he
                        rcases he with ⟨rfl, _⟩
                        exact microIntervalHom.smin_sound 0x0380#13 (ih st a fa s1 hp.2.1 ha) (ih s1 b fb s2 hp.2.2.1 hb)
                      | vI64 _ | vU32 _ | vBool _ | vVec4 _ _ _ _ | vStruct _ | vEnum _ => simp [evalFullCoreOp] at he
                    | vI64 _ | vU32 _ | vBool _ | vVec4 _ _ _ _ | vStruct _ | vEnum _ => simp [evalFullCoreOp] at he
                  | vI64 _ | vU32 _ | vBool _ | vVec4 _ _ _ _ | vStruct _ | vEnum _ => simp [evalFullCoreOp] at he
        | addI64 | subI64 | mulI64 | minI64 | maxI64
        | addU32 | subU32 | mulU32
        | eqOp | ltI64 | leI64 | andBool | orBool | notBool
        | slp4SumI64 | slp4MinI64 | slp4MaxI64 =>
          intro hfin; simp [evalRvsdgInterval, invalidBox] at hfin
      | litI64 _ | litU32 _ | litBool _ | litEnum _ | mkStruct | proj _
      | simLoad _ | simStore _ | outboxEmit _ | letIn _ | seq =>
        intro hfin; simp [evalRvsdgInterval, invalidBox] at hfin
    | gamma c t e =>
      intro hfin
      simp only [RvsdgNode.isPure, Bool.and_eq_true] at hp
      simp only [evalRvsdg] at he
      simp only [evalRvsdgInterval] at hfin ⊢
      by_cases hte :
          (evalRvsdgInterval (fun i => domainBox.getD i { lo := 0, hi := 0, finite := true }) t).valid = true ∧
          (evalRvsdgInterval (fun i => domainBox.getD i { lo := 0, hi := 0, finite := true }) e).valid = true
      · simp only [hte.1, hte.2, Bool.not_true, Bool.or_self, Bool.false_eq_true, ↓reduceIte] at hfin ⊢
        have htV := hte.1; have heV := hte.2
        simp only [MicroInterval.valid, Bool.and_eq_true, decide_eq_true_eq] at htV heV
        cases hc : evalRvsdg f' env st c with
        | none => rw [hc] at he; cases he
        | some pc =>
          rcases pc with ⟨vc, s1⟩
          rw [hc] at he; dsimp only at he
          by_cases hct : vc.asBool = true
          · simp only [hct, ↓reduceIte] at he
            have ⟨hf, hl, hu⟩ := ih s1 t v st' hp.1.2 he htV.1
            refine ⟨hf, ?_, ?_⟩ <;> simp only [microMin, microMax] <;> split <;> omega
          · simp only [hct] at he
            have ⟨hf, hl, hu⟩ := ih s1 e v st' hp.2 he heV.1
            refine ⟨hf, ?_, ?_⟩ <;> simp only [microMin, microMax] <;> split <;> omega
      · have hbad :
            (!(evalRvsdgInterval (fun i => domainBox.getD i { lo := 0, hi := 0, finite := true }) t).valid ||
             !(evalRvsdgInterval (fun i => domainBox.getD i { lo := 0, hi := 0, finite := true }) e).valid) = true := by
          cases h1 : (evalRvsdgInterval (fun i => domainBox.getD i { lo := 0, hi := 0, finite := true }) t).valid <;>
          cases h2 : (evalRvsdgInterval (fun i => domainBox.getD i { lo := 0, hi := 0, finite := true }) e).valid <;> simp_all
        simp only [hbad, ↓reduceIte] at hfin
        cases hfin
    | theta _ _ _ _ _ =>
      intro hfin; simp [evalRvsdgInterval, invalidBox] at hfin
    | lambda _ _ _ body =>
      simp only [RvsdgNode.isPure] at hp
      simp only [evalRvsdg] at he
      exact ih st body v st' hp he

theorem tierCRewriteEnclosed_proof (tyEnv : Nat → FullCoreTy) (fc : TierCFloatRewriteCert)
    (a b : RvsdgNode) (env : Nat → CoreVal) (st : RvsdgSimState) (f1 f2 : Nat)
    (va vb : MicroScalar) (st1 st2 : RvsdgSimState)
    (_henv : envWellTyped tyEnv env) (hbox : envInBox fc.domainBox env)
    (hchk : checkRvsdgRewriteCert tyEnv (.tierC fc) a b = true)
    (ha : evalRvsdg f1 env st a = some (.vF32 va, st1))
    (hb : evalRvsdg f2 env st b = some (.vF32 vb, st2)) :
    microEncloses va fc.lhsInterval ∧
    microEncloses vb fc.rhsInterval ∧
    (va.val - vb.val).natAbs ≤ fc.maxErrMicro := by
  simp only [checkRvsdgRewriteCert] at hchk
  split at hchk
  · cases hchk
  · simp only [Bool.and_eq_true] at hchk
    have hpA : a.isPure = true := hchk.1.1.1.1.1.1
    have hpB : b.isPure = true := hchk.1.1.1.1.1.2
    have hfcValid : fc.valid = true := hchk.1.1.2
    have hLhsEq : evalRvsdgInterval (fun i => fc.domainBox.getD i { lo := 0, hi := 0, finite := true }) a = fc.lhsInterval :=
      microInterval_beq_eq hchk.1.2
    have hRhsEq : evalRvsdgInterval (fun i => fc.domainBox.getD i { lo := 0, hi := 0, finite := true }) b = fc.rhsInterval :=
      microInterval_beq_eq hchk.2
    have hEncA : microEncloses va fc.lhsInterval := by
      rw [← hLhsEq]; exact evalRvsdgInterval_encloses fc.domainBox env hbox f1 st a va st1 hpA ha
    have hEncB : microEncloses vb fc.rhsInterval := by
      rw [← hRhsEq]; exact evalRvsdgInterval_encloses fc.domainBox env hbox f2 st b vb st2 hpB hb
    simp only [TierCFloatRewriteCert.valid, MicroInterval.valid, Bool.and_eq_true, decide_eq_true_eq] at hfcValid
    have ⟨_, hla, hua⟩ := hEncA hfcValid.1.1.1.1.2.1
    have ⟨_, hlb, hub⟩ := hEncB hfcValid.1.1.1.2.1
    have hDiff1 : fc.lhsInterval.hi - fc.rhsInterval.lo ≤ Int.ofNat fc.maxErrMicro := hfcValid.1.2
    have hDiff2 : fc.rhsInterval.hi - fc.lhsInterval.lo ≤ Int.ofNat fc.maxErrMicro := hfcValid.2
    refine ⟨hEncA, hEncB, ?_⟩
    simp only [Int.ofNat_eq_natCast] at hDiff1 hDiff2
    omega

/-- Direct binding to production `Wrela.Impl.Ir.EGraphOpt.optimizeRvsdg`: whenever the
    production E-Graph optimizer emits a Tier-A-only `RvsdgRewriteCert` accepted by
    `checkRvsdgRewriteCert`, its output is bidirectionally operationally equivalent to its input. -/
theorem optimizeRvsdg_sound_binding (tyEnv : Nat → FullCoreTy) (n : RvsdgNode) (rounds : Nat)
    (hTierA : (Wrela.Impl.Ir.EGraphOpt.optimizeRvsdg tyEnv n rounds).cert.isPureTierA = true)
    (hChk : checkRvsdgRewriteCert tyEnv
      (Wrela.Impl.Ir.EGraphOpt.optimizeRvsdg tyEnv n rounds).cert
      (Wrela.Impl.Ir.EGraphOpt.optimizeRvsdg tyEnv n rounds).before
      (Wrela.Impl.Ir.EGraphOpt.optimizeRvsdg tyEnv n rounds).after = true)
    (env : Nat → CoreVal) (henv : envWellTyped tyEnv env) (st : RvsdgSimState) :
    (∀ f1 res,
      evalRvsdg f1 env st (Wrela.Impl.Ir.EGraphOpt.optimizeRvsdg tyEnv n rounds).before = some res →
      ∃ f2, evalRvsdg f2 env st (Wrela.Impl.Ir.EGraphOpt.optimizeRvsdg tyEnv n rounds).after = some res) ∧
    (∀ f2 res,
      evalRvsdg f2 env st (Wrela.Impl.Ir.EGraphOpt.optimizeRvsdg tyEnv n rounds).after = some res →
      ∃ f1, evalRvsdg f1 env st (Wrela.Impl.Ir.EGraphOpt.optimizeRvsdg tyEnv n rounds).before = some res) :=
  tierARewriteBidirectional_proof
    (Wrela.Impl.Ir.EGraphOpt.optimizeRvsdg tyEnv n rounds).cert
    tyEnv
    (Wrela.Impl.Ir.EGraphOpt.optimizeRvsdg tyEnv n rounds).before
    (Wrela.Impl.Ir.EGraphOpt.optimizeRvsdg tyEnv n rounds).after
    env st hTierA henv hChk

end Wrela.Proof.Epoch3.RvsdgRewrites
