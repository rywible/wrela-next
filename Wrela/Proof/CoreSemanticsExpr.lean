/-
Stage B Pure-Kernel Proof: Operator/Expression/Statement Soundness, Stratified Induction,
Infinite Parametric Acceptance Families, and `VerifiedCoreSemantics runtimeCoreVerifierImpl`
(`Wrela.Proof.CoreSemantics`).

Pure-Kernel Tier (zero `sorry`, zero `axiom`, zero `native_decide`, zero `bv_decide`,
zero wildcards on closed enums, verified by BOTH `leanchecker-paranoid` AND `nanoda_bin`).
-/

import Wrela.Spec.CoreSemantics
import Wrela.Impl.Frontend.CoreVerify
import Wrela.Proof.CoreSemanticsDomain

namespace Wrela.Proof.CoreSemantics

open Wrela.Spec.Genesis
open Wrela.Spec.FrontendSema
open Wrela.Spec.Grammar
open Wrela.Spec.CoreSemantics
open Wrela.Impl.Solver.Lia
open Wrela.Impl.Solver.EGraphInv
open Wrela.Impl.Solver.CdclLrat
open Wrela.Impl.Frontend.CoreVerify

-- ============================================================================
-- Section 4: Operator, Arithmetic, & Expression Soundness
-- ============================================================================

private theorem mul_bounds_sound {l1 h1 l2 h2 a b : Int}
    (ha1 : l1 ≤ a) (ha2 : a ≤ h1) (hb1 : l2 ≤ b) (hb2 : b ≤ h2) :
    min (l1 * l2) (min (l1 * h2) (min (h1 * l2) (h1 * h2))) ≤ a * b ∧
    a * b ≤ max (l1 * l2) (max (l1 * h2) (max (h1 * l2) (h1 * h2))) := by
  by_cases hb : 0 ≤ b
  · have hm1 : l1 * b ≤ a * b := Int.mul_le_mul_of_nonneg_right ha1 hb
    have hm2 : a * b ≤ h1 * b := Int.mul_le_mul_of_nonneg_right ha2 hb
    have hlo : min (l1 * l2) (l1 * h2) ≤ l1 * b := by
      by_cases hl1 : 0 ≤ l1
      · have := Int.mul_le_mul_of_nonneg_left hb1 hl1; omega
      · have := Int.mul_le_mul_of_nonpos_left (by omega : l1 ≤ 0) hb2; omega
    have hhi : h1 * b ≤ max (h1 * l2) (h1 * h2) := by
      by_cases hh1 : 0 ≤ h1
      · have := Int.mul_le_mul_of_nonneg_left hb2 hh1; omega
      · have := Int.mul_le_mul_of_nonpos_left (by omega : h1 ≤ 0) hb1; omega
    omega
  · have hm1 : h1 * b ≤ a * b := Int.mul_le_mul_of_nonpos_right ha2 (by omega : b ≤ 0)
    have hm2 : a * b ≤ l1 * b := Int.mul_le_mul_of_nonpos_right ha1 (by omega : b ≤ 0)
    have hlo : min (h1 * l2) (h1 * h2) ≤ h1 * b := by
      by_cases hh1 : 0 ≤ h1
      · have := Int.mul_le_mul_of_nonneg_left hb1 hh1; omega
      · have := Int.mul_le_mul_of_nonpos_left (by omega : h1 ≤ 0) hb2; omega
    have hhi : l1 * b ≤ max (l1 * l2) (l1 * h2) := by
      by_cases hl1 : 0 ≤ l1
      · have := Int.mul_le_mul_of_nonneg_left hb2 hl1; omega
      · have := Int.mul_le_mul_of_nonpos_left (by omega : l1 ≤ 0) hb1; omega
    omega

private theorem tdiv_nonneg_bounds {a b : Int} (ha : 0 ≤ a) (hb : 0 < b) :
    0 ≤ Int.tdiv a b ∧ Int.tdiv a b ≤ a := by
  have hnn : 0 ≤ Int.tdiv a b := Int.tdiv_nonneg ha (by omega)
  have hmul : b * Int.tdiv a b + Int.tmod a b = a := Int.mul_tdiv_add_tmod a b
  have hmod : 0 ≤ Int.tmod a b := Int.tmod_nonneg b ha
  have hle : 1 * Int.tdiv a b ≤ b * Int.tdiv a b := Int.mul_le_mul_of_nonneg_right (by omega) hnn
  omega

private theorem tdiv_pos_divisor_bounds {a b : Int} (hb : 0 < b) :
    min a 0 ≤ Int.tdiv a b ∧ Int.tdiv a b ≤ max a 0 := by
  by_cases ha : 0 ≤ a
  · rcases tdiv_nonneg_bounds ha hb with ⟨h1, h2⟩; omega
  · have hneg : Int.tdiv a b = -Int.tdiv (-a) b := by
      have := Int.neg_tdiv (-a) b; rw [Int.neg_neg] at this; exact this
    rcases tdiv_nonneg_bounds (by omega : 0 ≤ -a) hb with ⟨h1, h2⟩
    omega

private theorem tdiv_neg_divisor_i64 {a b : Int} (hb : b < 0) (ha1 : i64Min < a) (ha2 : a ≤ i64Max) :
    i64Min ≤ Int.tdiv a b ∧ Int.tdiv a b ≤ i64Max := by
  have hneg : Int.tdiv a b = -Int.tdiv a (-b) := by
    have := Int.tdiv_neg a (-b); rw [Int.neg_neg] at this; exact this
  rcases tdiv_pos_divisor_bounds (a := a) (by omega : 0 < -b) with ⟨h1, h2⟩
  simp only [i64Min, i64Max] at ha1 ha2 ⊢
  omega

private theorem tmod_bounds {a b : Int} (hb : b ≠ 0) :
    min a 0 ≤ Int.tmod a b ∧ Int.tmod a b ≤ max a 0 := by
  by_cases ha : 0 ≤ a
  · have hmod : 0 ≤ Int.tmod a b := Int.tmod_nonneg b ha
    have hmul : b * Int.tdiv a b + Int.tmod a b = a := Int.mul_tdiv_add_tmod a b
    have hprod : 0 ≤ b * Int.tdiv a b := by
      by_cases hbp : 0 < b
      · exact Int.mul_nonneg (by omega) (Int.tdiv_nonneg ha (by omega))
      · have hbn : b < 0 := by omega
        have htd : Int.tdiv a b = -Int.tdiv a (-b) := by
          have := Int.tdiv_neg a (-b); rw [Int.neg_neg] at this; exact this
        have hnn : 0 ≤ Int.tdiv a (-b) := Int.tdiv_nonneg ha (by omega)
        have hnp : Int.tdiv a b ≤ 0 := by omega
        exact Int.mul_nonneg_of_nonpos_of_nonpos (by omega) hnp
    omega
  · have hneg : Int.tmod a b = -Int.tmod (-a) b := by
      have := Int.neg_tmod (-a) b; rw [Int.neg_neg] at this; exact this
    have ha' : 0 ≤ -a := by omega
    have hmod : 0 ≤ Int.tmod (-a) b := Int.tmod_nonneg b ha'
    have hmul : b * Int.tdiv (-a) b + Int.tmod (-a) b = -a := Int.mul_tdiv_add_tmod (-a) b
    have hprod : 0 ≤ b * Int.tdiv (-a) b := by
      by_cases hbp : 0 < b
      · exact Int.mul_nonneg (by omega) (Int.tdiv_nonneg ha' (by omega))
      · have hbn : b < 0 := by omega
        have htd : Int.tdiv (-a) b = -Int.tdiv (-a) (-b) := by
          have := Int.tdiv_neg (-a) (-b); rw [Int.neg_neg] at this; exact this
        have hnn : 0 ≤ Int.tdiv (-a) (-b) := Int.tdiv_nonneg ha' (by omega)
        have hnp : Int.tdiv (-a) b ≤ 0 := by omega
        exact Int.mul_nonneg_of_nonpos_of_nonpos (by omega) hnp
    omega

private theorem bitVec64_toInt_inI64Range (x : BitVec 64) : inI64Range x.toInt = true := by
  have hlo := BitVec.le_toInt x
  have hhi := @BitVec.toInt_lt 64 x
  unfold inI64Range i64Min i64Max
  rw [decide_eq_true_eq]
  omega

private theorem inI64Range_between {lo hi n : Int}
    (hlo : inI64Range lo = true) (hhi : inI64Range hi = true) (h1 : lo ≤ n) (h2 : n ≤ hi) :
    inI64Range n = true := by
  unfold inI64Range at hlo hhi ⊢
  rw [decide_eq_true_eq] at hlo hhi ⊢
  omega

theorem absEvalUnOp_sound {op : CoreUnOp} {v : CoreVal} {av resAv : AbsVal}
    (hv : valSatisfiesAbs v av) (habs : absEvalUnOp op av = some resAv) :
    ∃ res, evalUnOp op v = some res ∧ valSatisfiesAbs res resAv := by
  cases op with
  | neg =>
    cases av with
    | aBool _ => cases habs
    | aF32 =>
      cases v with
      | vInt _ => cases hv
      | vBool _ => cases hv
      | vF32 b =>
        simp only [absEvalUnOp, Option.some.injEq] at habs; subst habs
        exact ⟨.vF32 (b ^^^ 0x80000000), rfl, trivial⟩
    | aInt lo hi =>
      cases v with
      | vF32 _ => cases hv
      | vBool _ => cases hv
      | vInt n =>
        rcases hv with ⟨h1, h2, _⟩
        simp only [absEvalUnOp] at habs
        by_cases hok : (inI64Range (-hi) && inI64Range (-lo) && decide (-hi ≤ -lo)) = true
        · simp only [hok, ↓reduceIte, Option.some.injEq] at habs; subst habs
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
          have hwf := inI64Range_between hok.1.1 hok.1.2 (by omega : -hi ≤ -n) (by omega : -n ≤ -lo)
          exact ⟨.vInt (-n), by simp [evalUnOp, checkedI64, hwf], ⟨by omega, by omega, hwf⟩⟩
        · simp only [hok, Bool.false_eq_true, ↓reduceIte] at habs; cases habs
  | not =>
    cases av with
    | aInt _ _ => cases habs
    | aF32 => cases habs
    | aBool b? =>
      cases v with
      | vInt _ => cases hv
      | vF32 _ => cases hv
      | vBool b =>
        cases b? with
        | none =>
          simp only [absEvalUnOp, Option.some.injEq] at habs; subst habs
          exact ⟨.vBool (!b), rfl, trivial⟩
        | some b0 =>
          simp only [valSatisfiesAbs] at hv; subst hv
          simp only [absEvalUnOp, Option.some.injEq] at habs; subst habs
          exact ⟨.vBool (!b), rfl, rfl⟩

theorem absEvalBinOp_sound {op : CoreBinOp} {lv rv : CoreVal} {lav rav resAv : AbsVal}
    (hl : valSatisfiesAbs lv lav) (hr : valSatisfiesAbs rv rav)
    (habs : absEvalBinOp op lav rav = some resAv) :
    ∃ res, evalBinOp op lv rv = some res ∧ valSatisfiesAbs res resAv := by
  cases op with
  | add =>
    cases lav with
    | aF32 => cases rav <;> cases habs
    | aBool _ => cases rav <;> cases habs
    | aInt l1 h1 =>
      cases rav with
      | aF32 => cases habs
      | aBool _ => cases habs
      | aInt l2 h2 =>
        cases lv with | vF32 _ => cases hl | vBool _ => cases hl | vInt a =>
        cases rv with | vF32 _ => cases hr | vBool _ => cases hr | vInt b =>
        rcases hl with ⟨ha1, ha2, _⟩; rcases hr with ⟨hb1, hb2, _⟩
        simp only [absEvalBinOp] at habs
        by_cases hok : (inI64Range (l1 + l2) && inI64Range (h1 + h2) && decide (l1 + l2 ≤ h1 + h2)) = true
        · simp only [hok, ↓reduceIte, Option.some.injEq] at habs; subst habs
          simp only [Bool.and_eq_true] at hok
          have hwf := inI64Range_between (n := a + b) hok.1.1 hok.1.2 (by omega) (by omega)
          exact ⟨.vInt (a + b), by simp [evalBinOp, checkedI64, hwf], ⟨by omega, by omega, hwf⟩⟩
        · simp only [hok, Bool.false_eq_true, ↓reduceIte] at habs; cases habs
  | sub =>
    cases lav with
    | aF32 => cases rav <;> cases habs
    | aBool _ => cases rav <;> cases habs
    | aInt l1 h1 =>
      cases rav with
      | aF32 => cases habs
      | aBool _ => cases habs
      | aInt l2 h2 =>
        cases lv with | vF32 _ => cases hl | vBool _ => cases hl | vInt a =>
        cases rv with | vF32 _ => cases hr | vBool _ => cases hr | vInt b =>
        rcases hl with ⟨ha1, ha2, _⟩; rcases hr with ⟨hb1, hb2, _⟩
        simp only [absEvalBinOp] at habs
        by_cases hok : (inI64Range (l1 - h2) && inI64Range (h1 - l2) && decide (l1 - h2 ≤ h1 - l2)) = true
        · simp only [hok, ↓reduceIte, Option.some.injEq] at habs; subst habs
          simp only [Bool.and_eq_true] at hok
          have hwf := inI64Range_between (n := a - b) hok.1.1 hok.1.2 (by omega) (by omega)
          exact ⟨.vInt (a - b), by simp [evalBinOp, checkedI64, hwf], ⟨by omega, by omega, hwf⟩⟩
        · simp only [hok, Bool.false_eq_true, ↓reduceIte] at habs; cases habs
  | mul =>
    cases lav with
    | aF32 => cases rav <;> cases habs
    | aBool _ => cases rav <;> cases habs
    | aInt l1 h1 =>
      cases rav with
      | aF32 => cases habs
      | aBool _ => cases habs
      | aInt l2 h2 =>
        cases lv with | vF32 _ => cases hl | vBool _ => cases hl | vInt a =>
        cases rv with | vF32 _ => cases hr | vBool _ => cases hr | vInt b =>
        rcases hl with ⟨ha1, ha2, _⟩; rcases hr with ⟨hb1, hb2, _⟩
        simp only [absEvalBinOp] at habs
        split at habs
        · rename_i hok
          simp only [Option.some.injEq] at habs; subst habs
          simp only [Bool.and_eq_true] at hok
          rcases mul_bounds_sound ha1 ha2 hb1 hb2 with ⟨hm1, hm2⟩
          have hwf := inI64Range_between (n := a * b) hok.1.1 hok.1.2 hm1 hm2
          exact ⟨.vInt (a * b), by simp [evalBinOp, checkedI64, hwf], ⟨hm1, hm2, hwf⟩⟩
        · cases habs
  | div =>
    cases lav with
    | aF32 => cases rav <;> cases habs
    | aBool _ => cases rav <;> cases habs
    | aInt l1 h1 =>
      cases rav with
      | aF32 => cases habs
      | aBool _ => cases habs
      | aInt l2 h2 =>
        cases lv with | vF32 _ => cases hl | vBool _ => cases hl | vInt a =>
        cases rv with | vF32 _ => cases hr | vBool _ => cases hr | vInt b =>
        rcases hl with ⟨ha1, ha2, hawf⟩; rcases hr with ⟨hb1, hb2, _⟩
        simp only [absEvalBinOp] at habs
        by_cases hpos : liaCertLt 0 l2 = true
        · simp only [hpos, ↓reduceIte] at habs
          have h0l2 : 0 < l2 := liaCertLt_sound hpos
          by_cases hok : (inI64Range (min l1 0) && inI64Range (max h1 0) && decide (min l1 0 ≤ max h1 0)) = true
          · simp only [hok, ↓reduceIte, Option.some.injEq] at habs; subst habs
            simp only [Bool.and_eq_true] at hok
            rcases tdiv_pos_divisor_bounds (a := a) (by omega : 0 < b) with ⟨hd1, hd2⟩
            have hwf := inI64Range_between (n := Int.tdiv a b) hok.1.1 hok.1.2 (by omega) (by omega)
            have hne : (b == 0) = false := beq_false_of_ne (by omega)
            exact ⟨.vInt (Int.tdiv a b), by simp [evalBinOp, hne, checkedI64, hwf], ⟨by omega, by omega, hwf⟩⟩
          · simp only [hok, Bool.false_eq_true, ↓reduceIte] at habs; cases habs
        · simp only [hpos, Bool.false_eq_true, ↓reduceIte] at habs
          by_cases hneg : (liaCertLt h2 0 && decide (i64Min < l1)) = true
          · simp only [hneg, ↓reduceIte, Option.some.injEq] at habs; subst habs
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hneg
            have hh2 : h2 < 0 := liaCertLt_sound hneg.1
            unfold inI64Range at hawf; rw [decide_eq_true_eq] at hawf
            rcases tdiv_neg_divisor_i64 (a := a) (b := b) (by omega) (by omega) hawf.2 with ⟨hd1, hd2⟩
            have hwf : inI64Range (Int.tdiv a b) = true := by unfold inI64Range; rw [decide_eq_true_eq]; exact ⟨hd1, hd2⟩
            have hne : (b == 0) = false := beq_false_of_ne (by omega)
            exact ⟨.vInt (Int.tdiv a b), by simp [evalBinOp, hne, checkedI64, hwf], ⟨hd1, hd2, hwf⟩⟩
          · simp only [hneg, Bool.false_eq_true, ↓reduceIte] at habs; cases habs
  | rem =>
    cases lav with
    | aF32 => cases rav <;> cases habs
    | aBool _ => cases rav <;> cases habs
    | aInt l1 h1 =>
      cases rav with
      | aF32 => cases habs
      | aBool _ => cases habs
      | aInt l2 h2 =>
        cases lv with | vF32 _ => cases hl | vBool _ => cases hl | vInt a =>
        cases rv with | vF32 _ => cases hr | vBool _ => cases hr | vInt b =>
        rcases hl with ⟨ha1, ha2, _⟩; rcases hr with ⟨hb1, hb2, _⟩
        simp only [absEvalBinOp] at habs
        by_cases hnz : (liaCertLt 0 l2 || liaCertLt h2 0) = true
        · simp only [hnz, ↓reduceIte] at habs
          have hbne : b ≠ 0 := by
            simp only [Bool.or_eq_true] at hnz
            rcases hnz with h1' | h2'
            · have := liaCertLt_sound h1'; omega
            · have := liaCertLt_sound h2'; omega
          by_cases hok : (inI64Range (min l1 0) && inI64Range (max h1 0) && decide (min l1 0 ≤ max h1 0)) = true
          · simp only [hok, ↓reduceIte, Option.some.injEq] at habs; subst habs
            simp only [Bool.and_eq_true] at hok
            rcases tmod_bounds (a := a) hbne with ⟨hm1, hm2⟩
            have hwf := inI64Range_between (n := Int.tmod a b) hok.1.1 hok.1.2 (by omega) (by omega)
            have hne : (b == 0) = false := beq_false_of_ne hbne
            exact ⟨.vInt (Int.tmod a b), by simp [evalBinOp, hne, checkedI64, hwf], ⟨by omega, by omega, hwf⟩⟩
          · simp only [hok, Bool.false_eq_true, ↓reduceIte] at habs; cases habs
        · simp only [hnz, Bool.false_eq_true, ↓reduceIte] at habs; cases habs
  | bitAnd =>
    cases lav with
    | aF32 => cases rav <;> cases habs
    | aBool _ => cases rav <;> cases habs
    | aInt _ _ =>
      cases rav with
      | aF32 => cases habs
      | aBool _ => cases habs
      | aInt _ _ =>
        cases lv with | vF32 _ => cases hl | vBool _ => cases hl | vInt a =>
        cases rv with | vF32 _ => cases hr | vBool _ => cases hr | vInt b =>
        simp only [absEvalBinOp, Option.some.injEq] at habs; subst habs
        have hwf : inI64Range (bitAnd64 a b) = true := bitVec64_toInt_inI64Range _
        have hrng := of_decide_eq_true hwf
        exact ⟨.vInt (bitAnd64 a b), by simp [evalBinOp, checkedI64, hwf], ⟨hrng.1, hrng.2, hwf⟩⟩
  | bitOr =>
    cases lav with
    | aF32 => cases rav <;> cases habs
    | aBool _ => cases rav <;> cases habs
    | aInt _ _ =>
      cases rav with
      | aF32 => cases habs
      | aBool _ => cases habs
      | aInt _ _ =>
        cases lv with | vF32 _ => cases hl | vBool _ => cases hl | vInt a =>
        cases rv with | vF32 _ => cases hr | vBool _ => cases hr | vInt b =>
        simp only [absEvalBinOp, Option.some.injEq] at habs; subst habs
        have hwf : inI64Range (bitOr64 a b) = true := bitVec64_toInt_inI64Range _
        have hrng := of_decide_eq_true hwf
        exact ⟨.vInt (bitOr64 a b), by simp [evalBinOp, checkedI64, hwf], ⟨hrng.1, hrng.2, hwf⟩⟩
  | bitXor =>
    cases lav with
    | aF32 => cases rav <;> cases habs
    | aBool _ => cases rav <;> cases habs
    | aInt _ _ =>
      cases rav with
      | aF32 => cases habs
      | aBool _ => cases habs
      | aInt _ _ =>
        cases lv with | vF32 _ => cases hl | vBool _ => cases hl | vInt a =>
        cases rv with | vF32 _ => cases hr | vBool _ => cases hr | vInt b =>
        simp only [absEvalBinOp, Option.some.injEq] at habs; subst habs
        have hwf : inI64Range (bitXor64 a b) = true := bitVec64_toInt_inI64Range _
        have hrng := of_decide_eq_true hwf
        exact ⟨.vInt (bitXor64 a b), by simp [evalBinOp, checkedI64, hwf], ⟨hrng.1, hrng.2, hwf⟩⟩
  | eq =>
    cases lav with
    | aInt l1 h1 =>
      cases rav with
      | aF32 => cases habs
      | aBool _ => cases habs
      | aInt l2 h2 =>
        cases lv with | vF32 _ => cases hl | vBool _ => cases hl | vInt a =>
        cases rv with | vF32 _ => cases hr | vBool _ => cases hr | vInt b =>
        rcases hl with ⟨ha1, ha2, _⟩; rcases hr with ⟨hb1, hb2, _⟩
        simp only [absEvalBinOp] at habs
        by_cases heq : (l1 == h1 && l2 == h2 && l1 == l2) = true
        · simp only [heq, ↓reduceIte, Option.some.injEq] at habs; subst habs
          simp only [Bool.and_eq_true, beq_iff_eq] at heq
          have hab : a = b := by omega
          exact ⟨.vBool (a == b), rfl, by simp [hab, valSatisfiesAbs]⟩
        · simp only [heq, Bool.false_eq_true, ↓reduceIte] at habs
          by_cases hdisj : (liaCertLt h1 l2 || liaCertLt h2 l1) = true
          · simp only [hdisj, ↓reduceIte, Option.some.injEq] at habs; subst habs
            have hne : a ≠ b := by
              simp only [Bool.or_eq_true] at hdisj
              rcases hdisj with h1' | h2'
              · have := liaCertLt_sound h1'; omega
              · have := liaCertLt_sound h2'; omega
            exact ⟨.vBool (a == b), rfl, beq_false_of_ne hne⟩
          · simp only [hdisj, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at habs; subst habs
            exact ⟨.vBool (a == b), rfl, trivial⟩
    | aF32 =>
      cases rav with
      | aInt _ _ => cases habs
      | aBool _ => cases habs
      | aF32 =>
        cases lv with | vInt _ => cases hl | vBool _ => cases hl | vF32 a =>
        cases rv with | vInt _ => cases hr | vBool _ => cases hr | vF32 b =>
        simp only [absEvalBinOp, Option.some.injEq] at habs; subst habs
        exact ⟨.vBool (f32EqBits a b), rfl, trivial⟩
    | aBool b1 =>
      cases rav with
      | aInt _ _ => cases habs
      | aF32 => cases habs
      | aBool b2 =>
        cases lv with | vInt _ => cases hl | vF32 _ => cases hl | vBool a =>
        cases rv with | vInt _ => cases hr | vF32 _ => cases hr | vBool b =>
        cases b1 with
        | none =>
          cases b2 <;> (simp only [absEvalBinOp, Option.some.injEq] at habs; subst habs; exact ⟨.vBool (a == b), rfl, trivial⟩)
        | some x =>
          simp only [valSatisfiesAbs] at hl; subst hl
          cases b2 with
          | none => simp only [absEvalBinOp, Option.some.injEq] at habs; subst habs; exact ⟨.vBool (a == b), rfl, trivial⟩
          | some y =>
            simp only [valSatisfiesAbs] at hr; subst hr
            simp only [absEvalBinOp, Option.some.injEq] at habs; subst habs
            exact ⟨.vBool (a == b), rfl, rfl⟩
  | ne =>
    cases lav with
    | aInt l1 h1 =>
      cases rav with
      | aF32 => cases habs
      | aBool _ => cases habs
      | aInt l2 h2 =>
        cases lv with | vF32 _ => cases hl | vBool _ => cases hl | vInt a =>
        cases rv with | vF32 _ => cases hr | vBool _ => cases hr | vInt b =>
        rcases hl with ⟨ha1, ha2, _⟩; rcases hr with ⟨hb1, hb2, _⟩
        simp only [absEvalBinOp] at habs
        by_cases heq : (l1 == h1 && l2 == h2 && l1 == l2) = true
        · simp only [heq, ↓reduceIte, Option.some.injEq] at habs; subst habs
          simp only [Bool.and_eq_true, beq_iff_eq] at heq
          have hab : a = b := by omega
          exact ⟨.vBool (a != b), rfl, by simp [hab, valSatisfiesAbs]⟩
        · simp only [heq, Bool.false_eq_true, ↓reduceIte] at habs
          by_cases hdisj : (liaCertLt h1 l2 || liaCertLt h2 l1) = true
          · simp only [hdisj, ↓reduceIte, Option.some.injEq] at habs; subst habs
            have hne : a ≠ b := by
              simp only [Bool.or_eq_true] at hdisj
              rcases hdisj with h1' | h2'
              · have := liaCertLt_sound h1'; omega
              · have := liaCertLt_sound h2'; omega
            exact ⟨.vBool (a != b), rfl, bne_iff_ne.mpr hne⟩
          · simp only [hdisj, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at habs; subst habs
            exact ⟨.vBool (a != b), rfl, trivial⟩
    | aF32 =>
      cases rav with
      | aInt _ _ => cases habs
      | aBool _ => cases habs
      | aF32 =>
        cases lv with | vInt _ => cases hl | vBool _ => cases hl | vF32 a =>
        cases rv with | vInt _ => cases hr | vBool _ => cases hr | vF32 b =>
        simp only [absEvalBinOp, Option.some.injEq] at habs; subst habs
        exact ⟨.vBool (!(f32EqBits a b)), rfl, trivial⟩
    | aBool b1 =>
      cases rav with
      | aInt _ _ => cases habs
      | aF32 => cases habs
      | aBool b2 =>
        cases lv with | vInt _ => cases hl | vF32 _ => cases hl | vBool a =>
        cases rv with | vInt _ => cases hr | vF32 _ => cases hr | vBool b =>
        cases b1 with
        | none =>
          cases b2 <;> (simp only [absEvalBinOp, Option.some.injEq] at habs; subst habs; exact ⟨.vBool (a != b), rfl, trivial⟩)
        | some x =>
          simp only [valSatisfiesAbs] at hl; subst hl
          cases b2 with
          | none => simp only [absEvalBinOp, Option.some.injEq] at habs; subst habs; exact ⟨.vBool (a != b), rfl, trivial⟩
          | some y =>
            simp only [valSatisfiesAbs] at hr; subst hr
            simp only [absEvalBinOp, Option.some.injEq] at habs; subst habs
            exact ⟨.vBool (a != b), rfl, rfl⟩
  | lt =>
    cases lav with
    | aF32 => cases rav <;> cases habs
    | aBool _ => cases rav <;> cases habs
    | aInt l1 h1 =>
      cases rav with
      | aF32 => cases habs
      | aBool _ => cases habs
      | aInt l2 h2 =>
        cases lv with | vF32 _ => cases hl | vBool _ => cases hl | vInt a =>
        cases rv with | vF32 _ => cases hr | vBool _ => cases hr | vInt b =>
        rcases hl with ⟨ha1, ha2, _⟩; rcases hr with ⟨hb1, hb2, _⟩
        simp only [absEvalBinOp] at habs
        by_cases h1 : liaCertLt h1 l2 = true
        · simp only [h1, ↓reduceIte, Option.some.injEq] at habs; subst habs
          have := liaCertLt_sound h1
          exact ⟨.vBool (decide (a < b)), rfl, by rw [valSatisfiesAbs, decide_eq_true_eq]; omega⟩
        · simp only [h1, Bool.false_eq_true, ↓reduceIte] at habs
          by_cases h2 : liaCertLe h2 l1 = true
          · simp only [h2, ↓reduceIte, Option.some.injEq] at habs; subst habs
            have := liaCertLe_sound h2
            exact ⟨.vBool (decide (a < b)), rfl, by rw [valSatisfiesAbs, decide_eq_false_iff_not]; omega⟩
          · simp only [h2, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at habs; subst habs
            exact ⟨.vBool (decide (a < b)), rfl, trivial⟩
  | le =>
    cases lav with
    | aF32 => cases rav <;> cases habs
    | aBool _ => cases rav <;> cases habs
    | aInt l1 h1 =>
      cases rav with
      | aF32 => cases habs
      | aBool _ => cases habs
      | aInt l2 h2 =>
        cases lv with | vF32 _ => cases hl | vBool _ => cases hl | vInt a =>
        cases rv with | vF32 _ => cases hr | vBool _ => cases hr | vInt b =>
        rcases hl with ⟨ha1, ha2, _⟩; rcases hr with ⟨hb1, hb2, _⟩
        simp only [absEvalBinOp] at habs
        by_cases h1 : liaCertLe h1 l2 = true
        · simp only [h1, ↓reduceIte, Option.some.injEq] at habs; subst habs
          have := liaCertLe_sound h1
          exact ⟨.vBool (decide (a ≤ b)), rfl, by rw [valSatisfiesAbs, decide_eq_true_eq]; omega⟩
        · simp only [h1, Bool.false_eq_true, ↓reduceIte] at habs
          by_cases h2 : liaCertLt h2 l1 = true
          · simp only [h2, ↓reduceIte, Option.some.injEq] at habs; subst habs
            have := liaCertLt_sound h2
            exact ⟨.vBool (decide (a ≤ b)), rfl, by rw [valSatisfiesAbs, decide_eq_false_iff_not]; omega⟩
          · simp only [h2, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at habs; subst habs
            exact ⟨.vBool (decide (a ≤ b)), rfl, trivial⟩
  | gt =>
    cases lav with
    | aF32 => cases rav <;> cases habs
    | aBool _ => cases rav <;> cases habs
    | aInt l1 h1 =>
      cases rav with
      | aF32 => cases habs
      | aBool _ => cases habs
      | aInt l2 h2 =>
        cases lv with | vF32 _ => cases hl | vBool _ => cases hl | vInt a =>
        cases rv with | vF32 _ => cases hr | vBool _ => cases hr | vInt b =>
        rcases hl with ⟨ha1, ha2, _⟩; rcases hr with ⟨hb1, hb2, _⟩
        simp only [absEvalBinOp] at habs
        by_cases hc1 : liaCertLt h2 l1 = true
        · simp only [hc1, ↓reduceIte, Option.some.injEq] at habs; subst habs
          have := liaCertLt_sound hc1
          exact ⟨.vBool (decide (a > b)), rfl, by rw [valSatisfiesAbs, decide_eq_true_eq]; omega⟩
        · simp only [hc1, Bool.false_eq_true, ↓reduceIte] at habs
          by_cases hc2 : liaCertLe h1 l2 = true
          · simp only [hc2, ↓reduceIte, Option.some.injEq] at habs; subst habs
            have := liaCertLe_sound hc2
            exact ⟨.vBool (decide (a > b)), rfl, by rw [valSatisfiesAbs, decide_eq_false_iff_not]; omega⟩
          · simp only [hc2, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at habs; subst habs
            exact ⟨.vBool (decide (a > b)), rfl, trivial⟩
  | ge =>
    cases lav with
    | aF32 => cases rav <;> cases habs
    | aBool _ => cases rav <;> cases habs
    | aInt l1 h1 =>
      cases rav with
      | aF32 => cases habs
      | aBool _ => cases habs
      | aInt l2 h2 =>
        cases lv with | vF32 _ => cases hl | vBool _ => cases hl | vInt a =>
        cases rv with | vF32 _ => cases hr | vBool _ => cases hr | vInt b =>
        rcases hl with ⟨ha1, ha2, _⟩; rcases hr with ⟨hb1, hb2, _⟩
        simp only [absEvalBinOp] at habs
        by_cases hc1 : liaCertLe h2 l1 = true
        · simp only [hc1, ↓reduceIte, Option.some.injEq] at habs; subst habs
          have := liaCertLe_sound hc1
          exact ⟨.vBool (decide (a ≥ b)), rfl, by rw [valSatisfiesAbs, decide_eq_true_eq]; omega⟩
        · simp only [hc1, Bool.false_eq_true, ↓reduceIte] at habs
          by_cases hc2 : liaCertLt h1 l2 = true
          · simp only [hc2, ↓reduceIte, Option.some.injEq] at habs; subst habs
            have := liaCertLt_sound hc2
            exact ⟨.vBool (decide (a ≥ b)), rfl, by rw [valSatisfiesAbs, decide_eq_false_iff_not]; omega⟩
          · simp only [hc2, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at habs; subst habs
            exact ⟨.vBool (decide (a ≥ b)), rfl, trivial⟩
  | and =>
    cases lav with
    | aInt _ _ => cases rav <;> cases habs
    | aF32 => cases rav <;> cases habs
    | aBool b1 =>
      cases rav with
      | aInt _ _ => cases habs
      | aF32 => cases habs
      | aBool b2 =>
        cases lv with | vInt _ => cases hl | vF32 _ => cases hl | vBool a =>
        cases rv with | vInt _ => cases hr | vF32 _ => cases hr | vBool b =>
        cases b1 with
        | none =>
          cases b2 with
          | none => simp [absEvalBinOp] at habs; subst habs; exact ⟨.vBool (a && b), rfl, trivial⟩
          | some y => cases y <;> (simp [absEvalBinOp, valSatisfiesAbs] at hr habs; subst habs; exact ⟨.vBool (a && b), rfl, by simp_all [valSatisfiesAbs]⟩)
        | some x =>
          cases x <;> cases b2 with
          | none => simp [absEvalBinOp, valSatisfiesAbs] at hl habs; subst habs; exact ⟨.vBool (a && b), rfl, by simp_all [valSatisfiesAbs]⟩
          | some y => cases y <;> (simp [absEvalBinOp, valSatisfiesAbs] at hl hr habs; subst habs; exact ⟨.vBool (a && b), rfl, by simp_all [valSatisfiesAbs]⟩)
  | or =>
    cases lav with
    | aInt _ _ => cases rav <;> cases habs
    | aF32 => cases rav <;> cases habs
    | aBool b1 =>
      cases rav with
      | aInt _ _ => cases habs
      | aF32 => cases habs
      | aBool b2 =>
        cases lv with | vInt _ => cases hl | vF32 _ => cases hl | vBool a =>
        cases rv with | vInt _ => cases hr | vF32 _ => cases hr | vBool b =>
        cases b1 with
        | none =>
          cases b2 with
          | none => simp [absEvalBinOp] at habs; subst habs; exact ⟨.vBool (a || b), rfl, trivial⟩
          | some y => cases y <;> (simp [absEvalBinOp, valSatisfiesAbs] at hr habs; subst habs; exact ⟨.vBool (a || b), rfl, by simp_all [valSatisfiesAbs]⟩)
        | some x =>
          cases x <;> cases b2 with
          | none => simp [absEvalBinOp, valSatisfiesAbs] at hl habs; subst habs; exact ⟨.vBool (a || b), rfl, by simp_all [valSatisfiesAbs]⟩
          | some y => cases y <;> (simp [absEvalBinOp, valSatisfiesAbs] at hl hr habs; subst habs; exact ⟨.vBool (a || b), rfl, by simp_all [valSatisfiesAbs]⟩)
  | implies =>
    cases lav with
    | aInt _ _ => cases rav <;> cases habs
    | aF32 => cases rav <;> cases habs
    | aBool b1 =>
      cases rav with
      | aInt _ _ => cases habs
      | aF32 => cases habs
      | aBool b2 =>
        cases lv with | vInt _ => cases hl | vF32 _ => cases hl | vBool a =>
        cases rv with | vInt _ => cases hr | vF32 _ => cases hr | vBool b =>
        cases b1 with
        | none =>
          cases b2 with
          | none => simp [absEvalBinOp] at habs; subst habs; exact ⟨.vBool ((!a) || b), rfl, trivial⟩
          | some y => cases y <;> (simp [absEvalBinOp, valSatisfiesAbs] at hr habs; subst habs; exact ⟨.vBool ((!a) || b), rfl, by simp_all [valSatisfiesAbs]⟩)
        | some x =>
          cases x <;> cases b2 with
          | none => simp [absEvalBinOp, valSatisfiesAbs] at hl habs; subst habs; exact ⟨.vBool ((!a) || b), rfl, by simp_all [valSatisfiesAbs]⟩
          | some y => cases y <;> (simp [absEvalBinOp, valSatisfiesAbs] at hl hr habs; subst habs; exact ⟨.vBool ((!a) || b), rfl, by simp_all [valSatisfiesAbs]⟩)

-- ============================================================================
-- Section 5: Stratified Call-Graph Contract Induction (`verifyCoreProg_sound`)
-- ============================================================================

/-- Complete operational contract for a single call `(fn, args, paramEnv)` assuming `fn.requiresClause` holds. -/
def FnCallOK (prog : WrelaCore) (fn : CoreFnDecl) (paramEnv : CoreEnv) : Prop :=
  DecreasesTotalNonNeg prog paramEnv fn.decreasesClause ∧
  (∀ fuel, evalCoreStmts prog fuel paramEnv fn.body ≠ .trap) ∧
  (∀ fuel env', evalCoreStmts prog fuel paramEnv fn.body ≠ .cont env') ∧
  (∃ fuel v, evalCoreStmts prog fuel paramEnv fn.body = .ret v ∧
    typeOfVal v = fn.retTy ∧ valWellFormed v = true ∧ valSatisfiesAbs v (fnRetAbs fn) ∧
    ClauseTotalNonTrap prog (envBind paramEnv "result" v) fn.ensuresClause ∧
    ContractHolds prog (envBind paramEnv "result" v) fn.ensuresClause)

/-- Outer induction hypothesis: all functions of rank `< r` satisfy their full contract. -/
def LowerRankOK (prog : WrelaCore) (ranks : List (String × Nat)) (r : Nat) : Prop :=
  ∀ fn ∈ prog.fns, rankOf ranks fn.name < r →
    ∀ args paramEnv, bindCoreParams fn.params args = some paramEnv →
      ClauseTotalNonTrap prog paramEnv fn.requiresClause ∧
      (ContractHolds prog paramEnv fn.requiresClause → FnCallOK prog fn paramEnv)

/-- Soundness of `fnRetAbs`: any well-typed return value satisfying `fn.ensuresClause`
    satisfies `fnRetAbs fn`! -/
theorem fnRetAbs_sound {prog : WrelaCore} {fn : CoreFnDecl} {args : List CoreVal}
    {paramEnv : CoreEnv} {v : CoreVal}
    (hbp : bindCoreParams fn.params args = some paramEnv)
    (hty : typeOfVal v = fn.retTy) (hwf : valWellFormed v = true)
    (hens : ContractHolds prog (envBind paramEnv "result" v) fn.ensuresClause) :
    valSatisfiesAbs v (fnRetAbs fn) := by
  have hbase : valSatisfiesAbs v (absValOfTy fn.retTy) := valSatisfiesAbs_of_ty hty hwf
  unfold fnRetAbs
  cases he : fn.ensuresClause with
  | none => exact hbase
  | some ens =>
    rw [he] at hens
    rcases hens with ⟨fuel, htrue⟩
    have hEnv0 : envSatisfiesAbs (envBind paramEnv "result" v) (("result", absValOfTy fn.retTy) :: initialParamAenv fn) :=
      ⟨rfl, hbase, bindCoreParams_satisfies_initial hbp⟩
    have href := refineEnvBool_sound prog ens fuel (envBind paramEnv "result" v)
      (("result", absValOfTy fn.retTy) :: initialParamAenv fn) true hEnv0 htrue
    cases hr : refineEnvBool (("result", absValOfTy fn.retTy) :: initialParamAenv fn) ens true with
    | unreachable => rw [hr] at href; exact False.elim href
    | reachable aenv1 =>
      rw [hr] at href
      simp only [hr]
      cases hlk : absEnvLookup aenv1 "result" with
      | none => exact hbase
      | some av =>
        by_cases hok : (absValWellFormed av && tyOfAbsVal av == fn.retTy) = true
        · simp only [hok, ↓reduceIte]
          have hlkE : envLookup (envBind paramEnv "result" v) "result" = some v := by
            simp [envBind, envLookup]
          exact envSatisfiesAbs_lookup_val href hlkE hlk
        · simp only [hok, Bool.false_eq_true, ↓reduceIte]
          exact hbase

/-- Helper: `lookupCoreFn prog nm = some callee` implies `callee ∈ prog.fns`. -/
theorem lookupCoreFn_mem {prog : WrelaCore} {nm : String} {callee : CoreFnDecl}
    (h : lookupCoreFn prog nm = some callee) : callee ∈ prog.fns ∧ callee.name = nm := by
  unfold lookupCoreFn at h
  suffices ∀ (fs : List CoreFnDecl), lookupCoreFn.go nm fs = some callee → callee ∈ fs ∧ callee.name = nm
    from this prog.fns h
  intro fs
  induction fs with
  | nil => intro h0; cases h0
  | cons f rest ih =>
    intro h0
    unfold lookupCoreFn.go at h0
    by_cases heq : (f.name == nm) = true
    · simp only [heq, ↓reduceIte, Option.some.injEq] at h0; subst h0
      exact ⟨List.mem_cons_self .., beq_iff_eq.mp heq⟩
    · simp only [heq, Bool.false_eq_true, ↓reduceIte] at h0
      rcases ih h0 with ⟨hm, hn⟩
      exact ⟨List.mem_cons_of_mem _ hm, hn⟩

/-- Pointwise value satisfaction for argument lists. -/
def valsSatisfyAbs : List CoreVal → List AbsVal → Prop
  | [], [] => True
  | v :: vs, av :: avs => valSatisfiesAbs v av ∧ valsSatisfyAbs vs avs
  | [], _ :: _ => False
  | _ :: _, [] => False

/-- Helper: binding concrete `argVals` satisfying `argAbs` yields `calleeEnv` satisfying `calleeAenv`. -/
theorem bindParamAenv_sound {params : List CoreParam} {argVals : List CoreVal}
    {argAbs : List AbsVal} {calleeAenv : AbsEnv}
    (hvals : valsSatisfyAbs argVals argAbs)
    (hbp : bindParamAenv params argAbs = some calleeAenv) :
    ∃ calleeEnv, bindCoreParams params argVals = some calleeEnv ∧ envSatisfiesAbs calleeEnv calleeAenv := by
  induction params generalizing argVals argAbs calleeAenv with
  | nil =>
    cases argAbs with
    | cons _ _ => cases hbp
    | nil =>
      cases argVals with
      | cons _ _ => cases hvals
      | nil => simp [bindParamAenv] at hbp; subst hbp; exact ⟨[], rfl, trivial⟩
  | cons p ps ih =>
    cases argAbs with
    | nil => cases hbp
    | cons av avs =>
      cases argVals with
      | nil => cases hvals
      | cons v vs =>
        rcases hvals with ⟨hv, hrest⟩
        simp only [bindParamAenv] at hbp
        by_cases hok : (tyOfAbsVal av == p.ty && absValWellFormed av) = true
        · simp only [hok, ↓reduceIte] at hbp
          cases hbr : bindParamAenv ps avs with
          | none => rw [hbr] at hbp; cases hbp
          | some rAenv =>
            rw [hbr] at hbp; simp only [Option.some.injEq] at hbp; subst hbp
            rcases ih hrest hbr with ⟨rEnv, hrEnv, hrSat⟩
            rcases valSatisfiesAbs_ty_wf hv with ⟨hty, hwf⟩
            simp only [Bool.and_eq_true, beq_iff_eq] at hok
            have hchk : (typeOfVal v == p.ty && valWellFormed v) = true := by
              rw [hty, hok.1, hwf]; simp
            exact ⟨(p.name, v) :: rEnv, by simp [bindCoreParams, hchk, hrEnv], ⟨rfl, hv, hrSat⟩⟩
        · simp only [hok, Bool.false_eq_true, ↓reduceIte] at hbp; cases hbp

/-- Expression evaluation soundness predicate: never traps, terminates with a value satisfying `av`. -/
def ExprEvalOK (prog : WrelaCore) (env : CoreEnv) (e : CoreExpr) (av : AbsVal) : Prop :=
  (∀ fuel, evalCoreExpr prog fuel env e ≠ .trap) ∧
  (∃ fuel v, evalCoreExpr prog fuel env e = .ok v ∧ valSatisfiesAbs v av)

/-- Determinism of `evalCoreExpr` (immediate from `evalCoreAll_fuel_mono`). -/
theorem evalCoreExpr_det {prog : WrelaCore} {f1 f2 : Nat} {env : CoreEnv} {e : CoreExpr}
    {v1 v2 : CoreVal}
    (h1 : evalCoreExpr prog f1 env e = .ok v1)
    (h2 : evalCoreExpr prog f2 env e = .ok v2) : v1 = v2 := by
  have hm1 := (evalCoreAll_fuel_mono prog f1).1 env e (max f1 f2) (Nat.le_max_left ..) |>.1 v1 h1
  have hm2 := (evalCoreAll_fuel_mono prog f2).1 env e (max f1 f2) (Nat.le_max_right ..) |>.1 v2 h2
  rw [hm1] at hm2; cases hm2; rfl

/-- Helper: combine two `ExprEvalOK` facts for binary ops (`evalBinOp`). -/
theorem exprEvalOK_binOp_strict {prog : WrelaCore} {env : CoreEnv} {op : CoreBinOp}
    {l r : CoreExpr} {lav rav resAv : AbsVal}
    (hstrict : op ≠ .and ∧ op ≠ .or ∧ op ≠ .implies)
    (hL : ExprEvalOK prog env l lav) (hR : ExprEvalOK prog env r rav)
    (hbo : absEvalBinOp op lav rav = some resAv) :
    ExprEvalOK prog env (.binOp op l r) resAv := by
  rcases hL with ⟨hLnt, fL, lv, hLok, hLsat⟩
  rcases hR with ⟨hRnt, fR, rv, hRok, hRsat⟩
  rcases absEvalBinOp_sound hLsat hRsat hbo with ⟨res, hres, hresSat⟩
  refine ⟨?_, ?_⟩
  · intro fuel
    cases fuel with
    | zero => intro h; cases h
    | succ f =>
      cases op with
      | and => exact absurd rfl hstrict.1
      | or => exact absurd rfl hstrict.2.1
      | implies => exact absurd rfl hstrict.2.2
      | add | sub | mul | div | rem | bitAnd | bitOr | bitXor
      | eq | ne | lt | le | gt | ge =>
        simp only [evalCoreExpr]
        cases hl : evalCoreExpr prog f env l with
        | trap => exact absurd hl (hLnt f)
        | outOfFuel => intro h; cases h
        | ok lv' =>
          have hlv : lv' = lv := evalCoreExpr_det hl hLok; subst hlv
          cases hr : evalCoreExpr prog f env r with
          | trap => exact absurd hr (hRnt f)
          | outOfFuel => intro h; cases h
          | ok rv' =>
            have hrv : rv' = rv := evalCoreExpr_det hr hRok; subst hrv
            simp [hres]
  · refine ⟨max fL fR + 1, res, ?_, hresSat⟩
    have hmL := (evalCoreAll_fuel_mono prog fL).1 env l (max fL fR) (Nat.le_max_left ..) |>.1 lv hLok
    have hmR := (evalCoreAll_fuel_mono prog fR).1 env r (max fL fR) (Nat.le_max_right ..) |>.1 rv hRok
    cases op with
    | and => exact absurd rfl hstrict.1
    | or => exact absurd rfl hstrict.2.1
    | implies => exact absurd rfl hstrict.2.2
    | add | sub | mul | div | rem | bitAnd | bitOr | bitXor
    | eq | ne | lt | le | gt | ge =>
      simp [evalCoreExpr, hmL, hmR, hres]

/-- Helper: soundness of short-circuiting `.and` from abstract evaluation of `l` and `r`. -/
theorem exprEvalOK_and {prog : WrelaCore} {env : CoreEnv} {aenv : AbsEnv}
    {l r : CoreExpr} {lb? : Option Bool} {resAv : AbsVal}
    (hEnv : envSatisfiesAbs env aenv)
    (hL : ExprEvalOK prog env l (.aBool lb?))
    (hF : lb? = some false → resAv = .aBool (some false))
    (hNoneShape : lb? = none → resAv = .aBool (some false) ∨ resAv = .aBool none)
    (hR : ∀ aT, lb? ≠ some false →
      (lb? = some true → aT = aenv) →
      (lb? = none → refineEnvBool aenv l true = .reachable aT) →
      envSatisfiesAbs env aT →
      ∃ rb?, ExprEvalOK prog env r (.aBool rb?) ∧
        (lb? = some true → resAv = .aBool rb?) ∧
        (lb? = none → resAv = (if rb? == some false then .aBool (some false) else .aBool none))) :
    ExprEvalOK prog env (.binOp .and l r) resAv := by
  rcases hL with ⟨hLnt, fL, lv, hLok, hLsat⟩
  cases lv with
  | vInt _ => cases lb? <;> cases hLsat
  | vF32 _ => cases lb? <;> cases hLsat
  | vBool b =>
    cases b with
    | false =>
      have hresSat : valSatisfiesAbs (.vBool false) resAv := by
        cases lb? with
        | some b0 =>
          simp only [valSatisfiesAbs] at hLsat; subst hLsat
          rw [hF rfl]; rfl
        | none =>
          rcases hNoneShape rfl with h | h <;> rw [h] <;> simp [valSatisfiesAbs]
      refine ⟨?_, ⟨fL + 1, .vBool false, by simp [evalCoreExpr, hLok], hresSat⟩⟩
      intro fuel
      cases fuel with
      | zero => intro h; cases h
      | succ f =>
        simp only [evalCoreExpr]
        cases hl : evalCoreExpr prog f env l with
        | trap => exact absurd hl (hLnt f)
        | outOfFuel => intro h; cases h
        | ok lv' =>
          have hlv : lv' = .vBool false := evalCoreExpr_det hl hLok; subst hlv
          intro h; cases h
    | true =>
      have hneF : lb? ≠ some false := by
        intro hc; subst hc; cases hLsat
      have haT : ∃ aT, (lb? = some true → aT = aenv) ∧
          (lb? = none → refineEnvBool aenv l true = .reachable aT) ∧ envSatisfiesAbs env aT := by
        cases lb? with
        | some b0 =>
          simp only [valSatisfiesAbs] at hLsat; subst hLsat
          exact ⟨aenv, (fun _ => rfl), (fun h => by cases h), hEnv⟩
        | none =>
          have href := refineEnvBool_sound prog l fL env aenv true hEnv hLok
          cases hr : refineEnvBool aenv l true with
          | unreachable => rw [hr] at href; exact False.elim href
          | reachable aT => rw [hr] at href; exact ⟨aT, (fun h => by cases h), (fun _ => rfl), href⟩
      rcases haT with ⟨aT, hEqT, hRefT, hSatT⟩
      rcases hR aT hneF hEqT hRefT hSatT with ⟨rb?, ⟨hRnt, fR, rv, hRok, hRsat⟩, hResT, hResN⟩
      cases rv with
      | vInt _ => cases rb? <;> cases hRsat
      | vF32 _ => cases rb? <;> cases hRsat
      | vBool rb =>
        have hresSat : valSatisfiesAbs (.vBool rb) resAv := by
          cases lb? with
          | some b0 =>
            simp only [valSatisfiesAbs] at hLsat; subst hLsat
            rw [hResT rfl]; exact hRsat
          | none =>
            rw [hResN rfl]
            cases rb? with
            | none => simp [valSatisfiesAbs]
            | some rb0 =>
              simp only [valSatisfiesAbs] at hRsat; subst hRsat
              cases rb <;> simp [valSatisfiesAbs]
        refine ⟨?_, ⟨max fL fR + 1, .vBool rb, ?_, hresSat⟩⟩
        · intro fuel
          cases fuel with
          | zero => intro h; cases h
          | succ f =>
            simp only [evalCoreExpr]
            cases hl : evalCoreExpr prog f env l with
            | trap => exact absurd hl (hLnt f)
            | outOfFuel => intro h; cases h
            | ok lv' =>
              have hlv : lv' = .vBool true := evalCoreExpr_det hl hLok; subst hlv
              cases hr : evalCoreExpr prog f env r with
              | trap => exact absurd hr (hRnt f)
              | outOfFuel => intro h; cases h
              | ok rv' =>
                have hrv : rv' = .vBool rb := evalCoreExpr_det hr hRok; subst hrv
                intro h; cases h
        · have hmL := (evalCoreAll_fuel_mono prog fL).1 env l (max fL fR) (Nat.le_max_left ..) |>.1 (.vBool true) hLok
          have hmR := (evalCoreAll_fuel_mono prog fR).1 env r (max fL fR) (Nat.le_max_right ..) |>.1 (.vBool rb) hRok
          simp [evalCoreExpr, hmL, hmR]

/-- Helper: soundness of short-circuiting `.or` from abstract evaluation of `l` and `r`. -/
theorem exprEvalOK_or {prog : WrelaCore} {env : CoreEnv} {aenv : AbsEnv}
    {l r : CoreExpr} {lb? : Option Bool} {resAv : AbsVal}
    (hEnv : envSatisfiesAbs env aenv)
    (hL : ExprEvalOK prog env l (.aBool lb?))
    (hT : lb? = some true → resAv = .aBool (some true))
    (hNoneShape : lb? = none → resAv = .aBool (some true) ∨ resAv = .aBool none)
    (hR : ∀ aF, lb? ≠ some true →
      (lb? = some false → aF = aenv) →
      (lb? = none → refineEnvBool aenv l false = .reachable aF) →
      envSatisfiesAbs env aF →
      ∃ rb?, ExprEvalOK prog env r (.aBool rb?) ∧
        (lb? = some false → resAv = .aBool rb?) ∧
        (lb? = none → resAv = (if rb? == some true then .aBool (some true) else .aBool none))) :
    ExprEvalOK prog env (.binOp .or l r) resAv := by
  rcases hL with ⟨hLnt, fL, lv, hLok, hLsat⟩
  cases lv with
  | vInt _ => cases lb? <;> cases hLsat
  | vF32 _ => cases lb? <;> cases hLsat
  | vBool b =>
    cases b with
    | true =>
      have hresSat : valSatisfiesAbs (.vBool true) resAv := by
        cases lb? with
        | some b0 => simp only [valSatisfiesAbs] at hLsat; subst hLsat; rw [hT rfl]; rfl
        | none => rcases hNoneShape rfl with h | h <;> rw [h] <;> simp [valSatisfiesAbs]
      refine ⟨?_, ⟨fL + 1, .vBool true, by simp [evalCoreExpr, hLok], hresSat⟩⟩
      intro fuel
      cases fuel with
      | zero => intro h; cases h
      | succ f =>
        simp only [evalCoreExpr]
        cases hl : evalCoreExpr prog f env l with
        | trap => exact absurd hl (hLnt f)
        | outOfFuel => intro h; cases h
        | ok lv' =>
          have hlv : lv' = .vBool true := evalCoreExpr_det hl hLok; subst hlv
          intro h; cases h
    | false =>
      have hneT : lb? ≠ some true := by intro hc; subst hc; cases hLsat
      have haF : ∃ aF, (lb? = some false → aF = aenv) ∧
          (lb? = none → refineEnvBool aenv l false = .reachable aF) ∧ envSatisfiesAbs env aF := by
        cases lb? with
        | some b0 => simp only [valSatisfiesAbs] at hLsat; subst hLsat; exact ⟨aenv, (fun _ => rfl), (fun h => by cases h), hEnv⟩
        | none =>
          have href := refineEnvBool_sound prog l fL env aenv false hEnv hLok
          cases hr : refineEnvBool aenv l false with
          | unreachable => rw [hr] at href; exact False.elim href
          | reachable aF => rw [hr] at href; exact ⟨aF, (fun h => by cases h), (fun _ => rfl), href⟩
      rcases haF with ⟨aF, hEqF, hRefF, hSatF⟩
      rcases hR aF hneT hEqF hRefF hSatF with ⟨rb?, ⟨hRnt, fR, rv, hRok, hRsat⟩, hResF, hResN⟩
      cases rv with
      | vInt _ => cases rb? <;> cases hRsat
      | vF32 _ => cases rb? <;> cases hRsat
      | vBool rb =>
        have hresSat : valSatisfiesAbs (.vBool rb) resAv := by
          cases lb? with
          | some b0 => simp only [valSatisfiesAbs] at hLsat; subst hLsat; rw [hResF rfl]; exact hRsat
          | none =>
            rw [hResN rfl]
            cases rb? with
            | none => simp [valSatisfiesAbs]
            | some rb0 =>
              simp only [valSatisfiesAbs] at hRsat; subst hRsat
              cases rb <;> simp [valSatisfiesAbs]
        refine ⟨?_, ⟨max fL fR + 1, .vBool rb, ?_, hresSat⟩⟩
        · intro fuel
          cases fuel with
          | zero => intro h; cases h
          | succ f =>
            simp only [evalCoreExpr]
            cases hl : evalCoreExpr prog f env l with
            | trap => exact absurd hl (hLnt f)
            | outOfFuel => intro h; cases h
            | ok lv' =>
              have hlv : lv' = .vBool false := evalCoreExpr_det hl hLok; subst hlv
              cases hr : evalCoreExpr prog f env r with
              | trap => exact absurd hr (hRnt f)
              | outOfFuel => intro h; cases h
              | ok rv' =>
                have hrv : rv' = .vBool rb := evalCoreExpr_det hr hRok; subst hrv
                intro h; cases h
        · have hmL := (evalCoreAll_fuel_mono prog fL).1 env l (max fL fR) (Nat.le_max_left ..) |>.1 (.vBool false) hLok
          have hmR := (evalCoreAll_fuel_mono prog fR).1 env r (max fL fR) (Nat.le_max_right ..) |>.1 (.vBool rb) hRok
          simp [evalCoreExpr, hmL, hmR]

/-- Helper: soundness of short-circuiting `.implies` from abstract evaluation of `l` and `r`. -/
theorem exprEvalOK_implies {prog : WrelaCore} {env : CoreEnv} {aenv : AbsEnv}
    {l r : CoreExpr} {lb? : Option Bool} {resAv : AbsVal}
    (hEnv : envSatisfiesAbs env aenv)
    (hL : ExprEvalOK prog env l (.aBool lb?))
    (hF : lb? = some false → resAv = .aBool (some true))
    (hNoneShape : lb? = none → resAv = .aBool (some true) ∨ resAv = .aBool none)
    (hR : ∀ aT, lb? ≠ some false →
      (lb? = some true → aT = aenv) →
      (lb? = none → refineEnvBool aenv l true = .reachable aT) →
      envSatisfiesAbs env aT →
      ∃ rb?, ExprEvalOK prog env r (.aBool rb?) ∧
        (lb? = some true → resAv = .aBool rb?) ∧
        (lb? = none → resAv = (if rb? == some true then .aBool (some true) else .aBool none))) :
    ExprEvalOK prog env (.binOp .implies l r) resAv := by
  rcases hL with ⟨hLnt, fL, lv, hLok, hLsat⟩
  cases lv with
  | vInt _ => cases lb? <;> cases hLsat
  | vF32 _ => cases lb? <;> cases hLsat
  | vBool b =>
    cases b with
    | false =>
      have hresSat : valSatisfiesAbs (.vBool true) resAv := by
        cases lb? with
        | some b0 => simp only [valSatisfiesAbs] at hLsat; subst hLsat; rw [hF rfl]; rfl
        | none => rcases hNoneShape rfl with h | h <;> rw [h] <;> simp [valSatisfiesAbs]
      refine ⟨?_, ⟨fL + 1, .vBool true, by simp [evalCoreExpr, hLok], hresSat⟩⟩
      intro fuel
      cases fuel with
      | zero => intro h; cases h
      | succ f =>
        simp only [evalCoreExpr]
        cases hl : evalCoreExpr prog f env l with
        | trap => exact absurd hl (hLnt f)
        | outOfFuel => intro h; cases h
        | ok lv' =>
          have hlv : lv' = .vBool false := evalCoreExpr_det hl hLok; subst hlv
          intro h; cases h
    | true =>
      have hneF : lb? ≠ some false := by intro hc; subst hc; cases hLsat
      have haT : ∃ aT, (lb? = some true → aT = aenv) ∧
          (lb? = none → refineEnvBool aenv l true = .reachable aT) ∧ envSatisfiesAbs env aT := by
        cases lb? with
        | some b0 => simp only [valSatisfiesAbs] at hLsat; subst hLsat; exact ⟨aenv, (fun _ => rfl), (fun h => by cases h), hEnv⟩
        | none =>
          have href := refineEnvBool_sound prog l fL env aenv true hEnv hLok
          cases hr : refineEnvBool aenv l true with
          | unreachable => rw [hr] at href; exact False.elim href
          | reachable aT => rw [hr] at href; exact ⟨aT, (fun h => by cases h), (fun _ => rfl), href⟩
      rcases haT with ⟨aT, hEqT, hRefT, hSatT⟩
      rcases hR aT hneF hEqT hRefT hSatT with ⟨rb?, ⟨hRnt, fR, rv, hRok, hRsat⟩, hResT, hResN⟩
      cases rv with
      | vInt _ => cases rb? <;> cases hRsat
      | vF32 _ => cases rb? <;> cases hRsat
      | vBool rb =>
        have hresSat : valSatisfiesAbs (.vBool rb) resAv := by
          cases lb? with
          | some b0 => simp only [valSatisfiesAbs] at hLsat; subst hLsat; rw [hResT rfl]; exact hRsat
          | none =>
            rw [hResN rfl]
            cases rb? with
            | none => simp [valSatisfiesAbs]
            | some rb0 =>
              simp only [valSatisfiesAbs] at hRsat; subst hRsat
              cases rb <;> simp [valSatisfiesAbs]
        refine ⟨?_, ⟨max fL fR + 1, .vBool rb, ?_, hresSat⟩⟩
        · intro fuel
          cases fuel with
          | zero => intro h; cases h
          | succ f =>
            simp only [evalCoreExpr]
            cases hl : evalCoreExpr prog f env l with
            | trap => exact absurd hl (hLnt f)
            | outOfFuel => intro h; cases h
            | ok lv' =>
              have hlv : lv' = .vBool true := evalCoreExpr_det hl hLok; subst hlv
              cases hr : evalCoreExpr prog f env r with
              | trap => exact absurd hr (hRnt f)
              | outOfFuel => intro h; cases h
              | ok rv' =>
                have hrv : rv' = .vBool rb := evalCoreExpr_det hr hRok; subst hrv
                intro h; cases h
        · have hmL := (evalCoreAll_fuel_mono prog fL).1 env l (max fL fR) (Nat.le_max_left ..) |>.1 (.vBool true) hLok
          have hmR := (evalCoreAll_fuel_mono prog fR).1 env r (max fL fR) (Nat.le_max_right ..) |>.1 (.vBool rb) hRok
          simp [evalCoreExpr, hmL, hmR]

/-- Helper: soundness of `.call calleeName args` given evaluated args, satisfied `requires`, and `FnCallOK`. -/
theorem exprEvalOK_call {prog : WrelaCore} {env : CoreEnv} {calleeName : String}
    {args : List CoreExpr} {callee : CoreFnDecl} {argVals : List CoreVal} {calleeEnv : CoreEnv}
    (hlk : lookupCoreFn prog calleeName = some callee)
    (hArgsNT : ∀ fuel, evalCoreArgs prog fuel env args ≠ .trap)
    (hArgsOk : ∃ fA, evalCoreArgs prog fA env args = .ok argVals)
    (hbp : bindCoreParams callee.params argVals = some calleeEnv)
    (hReqNT : ∀ fuel, evalCoreReqOpt prog fuel calleeEnv callee.requiresClause ≠ .trap)
    (hReqOk : ∃ fR, evalCoreReqOpt prog fR calleeEnv callee.requiresClause = .ok ())
    (hCall : FnCallOK prog callee calleeEnv) :
    ExprEvalOK prog env (.call calleeName args) (fnRetAbs callee) := by
  rcases hArgsOk with ⟨fA, hAok⟩
  rcases hReqOk with ⟨fR, hRok⟩
  rcases hCall with ⟨_, hBnt, hBnc, fB, rv, hBok, hRty, hRwf, hRabs, _, _⟩
  have hArgsDet : ∀ f vs', evalCoreArgs prog f env args = .ok vs' → vs' = argVals := by
    intro f vs' h
    have m1 := (evalCoreAll_fuel_mono prog f).2.2.1 env args (max f fA) (Nat.le_max_left ..) |>.1 vs' h
    have m2 := (evalCoreAll_fuel_mono prog fA).2.2.1 env args (max f fA) (Nat.le_max_right ..) |>.1 argVals hAok
    rw [m1] at m2; cases m2; rfl
  have hBdet : ∀ f v', evalCoreStmts prog f calleeEnv callee.body = .ret v' → v' = rv := by
    intro f v' h
    have m1 := (evalCoreAll_fuel_mono prog f).2.2.2.2 calleeEnv callee.body (max f fB) (Nat.le_max_left ..) |>.2.1 v' h
    have m2 := (evalCoreAll_fuel_mono prog fB).2.2.2.2 calleeEnv callee.body (max f fB) (Nat.le_max_right ..) |>.2.1 rv hBok
    rw [m1] at m2; cases m2; rfl
  have htyOk : (typeOfVal rv == callee.retTy && valWellFormed rv) = true := by
    rw [hRty, hRwf]; simp
  refine ⟨?_, ?_⟩
  · intro fuel
    cases fuel with
    | zero => intro h; cases h
    | succ f =>
      simp only [evalCoreExpr]
      cases ha : evalCoreArgs prog f env args with
      | trap => exact absurd ha (hArgsNT f)
      | outOfFuel => intro h; cases h
      | ok vs' =>
        have hvs := hArgsDet f vs' ha; subst hvs
        simp only [hlk, hbp]
        cases hr : evalCoreReqOpt prog f calleeEnv callee.requiresClause with
        | trap => exact absurd hr (hReqNT f)
        | outOfFuel => intro h; cases h
        | ok u =>
          cases u
          cases hb : evalCoreStmts prog f calleeEnv callee.body with
          | trap => exact absurd hb (hBnt f)
          | cont e' => exact absurd hb (hBnc f e')
          | outOfFuel => intro h; cases h
          | ret v' =>
            have hv' := hBdet f v' hb; subst hv'
            simp [htyOk]
  · let F := max fA (max fR fB)
    have hmA := (evalCoreAll_fuel_mono prog fA).2.2.1 env args F (Nat.le_max_left ..) |>.1 argVals hAok
    have hmR := (evalCoreAll_fuel_mono prog fR).2.1 calleeEnv callee.requiresClause F
      (Nat.le_trans (Nat.le_max_left ..) (Nat.le_max_right ..)) |>.1 () hRok
    have hmB := (evalCoreAll_fuel_mono prog fB).2.2.2.2 calleeEnv callee.body F
      (Nat.le_trans (Nat.le_max_right ..) (Nat.le_max_right ..)) |>.2.1 rv hBok
    exact ⟨F + 1, rv, by simp [evalCoreExpr, hmA, hlk, hbp, hmR, hmB, htyOk], hRabs⟩

/-- Helper: `evalCoreReqOpt` soundness from `ExprEvalOK` of optional clause (`some true`). -/
theorem evalCoreReqOpt_ok_of_true {prog : WrelaCore} {env : CoreEnv} {req? : Option CoreExpr}
    (h : match req? with | none => True | some e => ExprEvalOK prog env e (.aBool (some true))) :
    (∀ fuel, evalCoreReqOpt prog fuel env req? ≠ .trap) ∧
    (∃ fuel, evalCoreReqOpt prog fuel env req? = .ok ()) ∧
    ContractHolds prog env req? := by
  cases req? with
  | none =>
    refine ⟨fun fuel => by cases fuel <;> simp [evalCoreReqOpt], ⟨1, rfl⟩, trivial⟩
  | some e =>
    rcases h with ⟨hnt, fE, vE, hok, hsat⟩
    cases vE with
    | vInt _ => cases hsat
    | vF32 _ => cases hsat
    | vBool b =>
      simp only [valSatisfiesAbs] at hsat; subst hsat
      refine ⟨?_, ⟨fE + 1, by simp [evalCoreReqOpt, hok]⟩, ⟨fE, hok⟩⟩
      intro fuel
      cases fuel with
      | zero => intro hc; cases hc
      | succ f =>
        simp only [evalCoreReqOpt]
        cases he : evalCoreExpr prog f env e with
        | trap => exact absurd he (hnt f)
        | outOfFuel => intro hc; cases hc
        | ok v' =>
          have hv' := evalCoreExpr_det he hok; subst hv'
          intro hc; cases hc

/-- Soundness of `absEvalClauseExpr`: under `LowerRankOK prog ranks ctx.callerRank`,
    any `absEvalClauseExpr ctx aenv fuel e = some av` implies `ExprEvalOK prog env e av`! -/
theorem absEvalClauseExpr_sound (prog : WrelaCore) (ranks : List (String × Nat)) :
    ∀ (dfuel : Nat) (ctx : VerifyCtx) (aenv : AbsEnv) (env : CoreEnv) (e : CoreExpr) (av : AbsVal),
      ctx.prog = prog →
      ctx.ranks = ranks →
      LowerRankOK prog ranks ctx.callerRank →
      envSatisfiesAbs env aenv →
      absEvalClauseExpr ctx aenv dfuel e = some av →
      ExprEvalOK prog env e av
  | 0, _, _, _, _, _, _, _, _, _, h => by unfold absEvalClauseExpr at h; cases h
  | dfuel + 1, ctx, aenv, env, e, av, hprog, hranks, hlow, hEnv, habs => by
    subst hprog; subst hranks
    cases e with
    | litInt n =>
      simp only [absEvalClauseExpr] at habs
      by_cases hr : inI64Range n = true
      · simp only [hr, ↓reduceIte, Option.some.injEq] at habs; subst habs
        exact ⟨fun f => by cases f <;> simp [evalCoreExpr, checkedI64, hr],
               ⟨1, .vInt n, by simp [evalCoreExpr, checkedI64, hr], ⟨Int.le_refl _, Int.le_refl _, hr⟩⟩⟩
      · simp only [hr, Bool.false_eq_true, ↓reduceIte] at habs; cases habs
    | litBool b =>
      simp only [absEvalClauseExpr, Option.some.injEq] at habs; subst habs
      exact ⟨fun f => by cases f <;> simp [evalCoreExpr], ⟨1, .vBool b, rfl, rfl⟩⟩
    | var nm =>
      simp only [absEvalClauseExpr] at habs
      rcases envSatisfiesAbs_lookup hEnv habs with ⟨v, hlk, hsat⟩
      exact ⟨fun f => by cases f <;> simp [evalCoreExpr, hlk], ⟨1, v, by simp [evalCoreExpr, hlk], hsat⟩⟩
    | unOp op arg =>
      simp only [absEvalClauseExpr] at habs
      cases ha : absEvalClauseExpr ctx aenv dfuel arg with
      | none => rw [ha] at habs; cases habs
      | some aav =>
        rw [ha] at habs
        rcases absEvalClauseExpr_sound ctx.prog ctx.ranks dfuel ctx aenv env arg aav rfl rfl hlow hEnv ha with ⟨hAnt, fA, vA, hAok, hAsat⟩
        rcases absEvalUnOp_sound hAsat habs with ⟨res, hres, hresSat⟩
        refine ⟨?_, ⟨fA + 1, res, by simp [evalCoreExpr, hAok, hres], hresSat⟩⟩
        intro fuel
        cases fuel with
        | zero => intro hc; cases hc
        | succ f =>
          simp only [evalCoreExpr]
          cases he : evalCoreExpr ctx.prog f env arg with
          | trap => exact absurd he (hAnt f)
          | outOfFuel => intro hc; cases hc
          | ok v' =>
            have hv' := evalCoreExpr_det he hAok; subst hv'
            simp [hres]
    | binOp op l r =>
      cases op with
      | and =>
        simp only [absEvalClauseExpr] at habs
        cases hl : absEvalClauseExpr ctx aenv dfuel l with
        | none => rw [hl] at habs; cases habs
        | some lav =>
          rw [hl] at habs
          cases lav with
          | aInt _ _ => cases habs
          | aF32 => cases habs
          | aBool lb? =>
            have hL := absEvalClauseExpr_sound ctx.prog ctx.ranks dfuel ctx aenv env l (.aBool lb?) rfl rfl hlow hEnv hl
            apply exprEvalOK_and hEnv hL
            · intro hF; subst hF; simp only [Option.some.injEq] at habs; exact habs.symm
            · intro hN; subst hN
              simp only at habs
              cases hr1 : refineEnvBool aenv l true with
              | unreachable => simp only [hr1, Option.some.injEq] at habs; exact Or.inl habs.symm
              | reachable aT =>
                simp only [hr1] at habs
                cases hr2 : absEvalClauseExpr ctx aT dfuel r with
                | none => rw [hr2] at habs; cases habs
                | some rav =>
                  rw [hr2] at habs
                  cases rav with
                  | aInt _ _ => cases habs
                  | aF32 => cases habs
                  | aBool rb? =>
                    cases rb? with
                    | none => simp only [Option.some.injEq] at habs; exact Or.inr habs.symm
                    | some rb0 =>
                      cases rb0 with
                      | false => simp only [Option.some.injEq] at habs; exact Or.inl habs.symm
                      | true => simp only [Option.some.injEq] at habs; exact Or.inr habs.symm
            · intro aT hneF hEqT hRefT hSatT
              cases lb? with
              | some b0 =>
                cases b0 with
                | false => exact absurd rfl hneF
                | true =>
                  have haTeq := hEqT rfl; subst haTeq
                  simp only at habs
                  cases hr2 : absEvalClauseExpr ctx aT dfuel r with
                  | none => rw [hr2] at habs; cases habs
                  | some rav =>
                    rw [hr2] at habs
                    cases rav with
                    | aInt _ _ => cases habs
                    | aF32 => cases habs
                    | aBool rb? =>
                      simp only [Option.some.injEq] at habs; subst habs
                      exact ⟨rb?, absEvalClauseExpr_sound ctx.prog ctx.ranks dfuel ctx aT env r (.aBool rb?) rfl rfl hlow hEnv hr2,
                             (fun _ => rfl), (fun h => by cases h)⟩
              | none =>
                have hr1 := hRefT rfl; simp only [hr1] at habs
                cases hr2 : absEvalClauseExpr ctx aT dfuel r with
                | none => rw [hr2] at habs; cases habs
                | some rav =>
                  rw [hr2] at habs
                  cases rav with
                  | aInt _ _ => cases habs
                  | aF32 => cases habs
                  | aBool rb? =>
                    have hR := absEvalClauseExpr_sound ctx.prog ctx.ranks dfuel ctx aT env r (.aBool rb?) rfl rfl hlow hSatT hr2
                    refine ⟨rb?, hR, (fun h => by cases h), (fun _ => ?_)⟩
                    cases rb? with
                    | none => simp only [Option.some.injEq] at habs; exact habs.symm
                    | some rb0 => cases rb0 <;> (simp only [Option.some.injEq] at habs; exact habs.symm)
      | or =>
        simp only [absEvalClauseExpr] at habs
        cases hl : absEvalClauseExpr ctx aenv dfuel l with
        | none => rw [hl] at habs; cases habs
        | some lav =>
          rw [hl] at habs
          cases lav with
          | aInt _ _ => cases habs
          | aF32 => cases habs
          | aBool lb? =>
            have hL := absEvalClauseExpr_sound ctx.prog ctx.ranks dfuel ctx aenv env l (.aBool lb?) rfl rfl hlow hEnv hl
            apply exprEvalOK_or hEnv hL
            · intro hT; subst hT; simp only [Option.some.injEq] at habs; exact habs.symm
            · intro hN; subst hN
              simp only at habs
              cases hr1 : refineEnvBool aenv l false with
              | unreachable => simp only [hr1, Option.some.injEq] at habs; exact Or.inl habs.symm
              | reachable aF =>
                simp only [hr1] at habs
                cases hr2 : absEvalClauseExpr ctx aF dfuel r with
                | none => rw [hr2] at habs; cases habs
                | some rav =>
                  rw [hr2] at habs
                  cases rav with
                  | aInt _ _ => cases habs
                  | aF32 => cases habs
                  | aBool rb? =>
                    cases rb? with
                    | none => simp only [Option.some.injEq] at habs; exact Or.inr habs.symm
                    | some rb0 =>
                      cases rb0 with
                      | true => simp only [Option.some.injEq] at habs; exact Or.inl habs.symm
                      | false => simp only [Option.some.injEq] at habs; exact Or.inr habs.symm
            · intro aF hneT hEqF hRefF hSatF
              cases lb? with
              | some b0 =>
                cases b0 with
                | true => exact absurd rfl hneT
                | false =>
                  have haFeq := hEqF rfl; subst haFeq
                  simp only at habs
                  cases hr2 : absEvalClauseExpr ctx aF dfuel r with
                  | none => rw [hr2] at habs; cases habs
                  | some rav =>
                    rw [hr2] at habs
                    cases rav with
                    | aInt _ _ => cases habs
                    | aF32 => cases habs
                    | aBool rb? =>
                      simp only [Option.some.injEq] at habs; subst habs
                      exact ⟨rb?, absEvalClauseExpr_sound ctx.prog ctx.ranks dfuel ctx aF env r (.aBool rb?) rfl rfl hlow hEnv hr2,
                             (fun _ => rfl), (fun h => by cases h)⟩
              | none =>
                have hr1 := hRefF rfl; simp only [hr1] at habs
                cases hr2 : absEvalClauseExpr ctx aF dfuel r with
                | none => rw [hr2] at habs; cases habs
                | some rav =>
                  rw [hr2] at habs
                  cases rav with
                  | aInt _ _ => cases habs
                  | aF32 => cases habs
                  | aBool rb? =>
                    have hR := absEvalClauseExpr_sound ctx.prog ctx.ranks dfuel ctx aF env r (.aBool rb?) rfl rfl hlow hSatF hr2
                    refine ⟨rb?, hR, (fun h => by cases h), (fun _ => ?_)⟩
                    cases rb? with
                    | none => simp only [Option.some.injEq] at habs; exact habs.symm
                    | some rb0 => cases rb0 <;> (simp only [Option.some.injEq] at habs; exact habs.symm)
      | implies =>
        simp only [absEvalClauseExpr] at habs
        cases hl : absEvalClauseExpr ctx aenv dfuel l with
        | none => rw [hl] at habs; cases habs
        | some lav =>
          rw [hl] at habs
          cases lav with
          | aInt _ _ => cases habs
          | aF32 => cases habs
          | aBool lb? =>
            have hL := absEvalClauseExpr_sound ctx.prog ctx.ranks dfuel ctx aenv env l (.aBool lb?) rfl rfl hlow hEnv hl
            apply exprEvalOK_implies hEnv hL
            · intro hF; subst hF; simp only [Option.some.injEq] at habs; exact habs.symm
            · intro hN; subst hN
              simp only at habs
              cases hr1 : refineEnvBool aenv l true with
              | unreachable => simp only [hr1, Option.some.injEq] at habs; exact Or.inl habs.symm
              | reachable aT =>
                simp only [hr1] at habs
                cases hr2 : absEvalClauseExpr ctx aT dfuel r with
                | none => rw [hr2] at habs; cases habs
                | some rav =>
                  rw [hr2] at habs
                  cases rav with
                  | aInt _ _ => cases habs
                  | aF32 => cases habs
                  | aBool rb? =>
                    cases rb? with
                    | none => simp only [Option.some.injEq] at habs; exact Or.inr habs.symm
                    | some rb0 =>
                      cases rb0 with
                      | true => simp only [Option.some.injEq] at habs; exact Or.inl habs.symm
                      | false => simp only [Option.some.injEq] at habs; exact Or.inr habs.symm
            · intro aT hneF hEqT hRefT hSatT
              cases lb? with
              | some b0 =>
                cases b0 with
                | false => exact absurd rfl hneF
                | true =>
                  have haTeq := hEqT rfl; subst haTeq
                  simp only at habs
                  cases hr2 : absEvalClauseExpr ctx aT dfuel r with
                  | none => rw [hr2] at habs; cases habs
                  | some rav =>
                    rw [hr2] at habs
                    cases rav with
                    | aInt _ _ => cases habs
                    | aF32 => cases habs
                    | aBool rb? =>
                      simp only [Option.some.injEq] at habs; subst habs
                      exact ⟨rb?, absEvalClauseExpr_sound ctx.prog ctx.ranks dfuel ctx aT env r (.aBool rb?) rfl rfl hlow hEnv hr2,
                             (fun _ => rfl), (fun h => by cases h)⟩
              | none =>
                have hr1 := hRefT rfl; simp only [hr1] at habs
                cases hr2 : absEvalClauseExpr ctx aT dfuel r with
                | none => rw [hr2] at habs; cases habs
                | some rav =>
                  rw [hr2] at habs
                  cases rav with
                  | aInt _ _ => cases habs
                  | aF32 => cases habs
                  | aBool rb? =>
                    have hR := absEvalClauseExpr_sound ctx.prog ctx.ranks dfuel ctx aT env r (.aBool rb?) rfl rfl hlow hSatT hr2
                    refine ⟨rb?, hR, (fun h => by cases h), (fun _ => ?_)⟩
                    cases rb? with
                    | none => simp only [Option.some.injEq] at habs; exact habs.symm
                    | some rb0 => cases rb0 <;> (simp only [Option.some.injEq] at habs; exact habs.symm)
      | add | sub | mul | div | rem | bitAnd | bitOr | bitXor
      | eq | ne | lt | le | gt | ge =>
        simp only [absEvalClauseExpr] at habs
        cases hl : absEvalClauseExpr ctx aenv dfuel l with
        | none => cases hr : absEvalClauseExpr ctx aenv dfuel r <;> simp [hl, hr] at habs
        | some lav =>
          cases hr : absEvalClauseExpr ctx aenv dfuel r with
          | none => simp [hl, hr] at habs
          | some rav =>
            simp only [hl, hr] at habs
            exact exprEvalOK_binOp_strict ⟨(by intro hc; cases hc), (by intro hc; cases hc), (by intro hc; cases hc)⟩
              (absEvalClauseExpr_sound ctx.prog ctx.ranks dfuel ctx aenv env l lav rfl rfl hlow hEnv hl)
              (absEvalClauseExpr_sound ctx.prog ctx.ranks dfuel ctx aenv env r rav rfl rfl hlow hEnv hr)
              habs
    | call calleeName args =>
      simp only [absEvalClauseExpr] at habs
      have hArgsEval : ∀ (as : List CoreExpr) (avs : List AbsVal),
          absEvalClauseExpr.evalArgs ctx aenv dfuel as = some avs →
          (∀ fuel, evalCoreArgs ctx.prog fuel env as ≠ .trap) ∧
          (∃ fA vs, evalCoreArgs ctx.prog fA env as = .ok vs ∧ valsSatisfyAbs vs avs) := by
        intro as
        induction as with
        | nil =>
          intro avs h0; simp [absEvalClauseExpr.evalArgs] at h0; subst h0
          exact ⟨fun f => by cases f <;> simp [evalCoreArgs], ⟨1, [], rfl, trivial⟩⟩
        | cons a rest ih =>
          intro avs h0
          unfold absEvalClauseExpr.evalArgs at h0
          cases ha : absEvalClauseExpr ctx aenv dfuel a with
          | none => cases hrest : absEvalClauseExpr.evalArgs ctx aenv dfuel rest <;> simp [ha, hrest] at h0
          | some av0 =>
            cases hrest : absEvalClauseExpr.evalArgs ctx aenv dfuel rest with
            | none => simp [ha, hrest] at h0
            | some avs0 =>
              simp only [ha, hrest, Option.some.injEq] at h0; subst h0
              rcases absEvalClauseExpr_sound ctx.prog ctx.ranks dfuel ctx aenv env a av0 rfl rfl hlow hEnv ha with ⟨hAnt, f1, v1, h1ok, h1sat⟩
              rcases ih avs0 hrest with ⟨hRnt, f2, vs2, h2ok, h2sat⟩
              refine ⟨?_, ⟨max f1 f2 + 1, v1 :: vs2, ?_, ⟨h1sat, h2sat⟩⟩⟩
              · intro fuel
                cases fuel with
                | zero => intro hc; cases hc
                | succ f =>
                  simp only [evalCoreArgs]
                  cases he1 : evalCoreExpr ctx.prog f env a with
                  | trap => exact absurd he1 (hAnt f)
                  | outOfFuel => intro hc; cases hc
                  | ok v1' =>
                    cases he2 : evalCoreArgs ctx.prog f env rest with
                    | trap => exact absurd he2 (hRnt f)
                    | outOfFuel => intro hc; cases hc
                    | ok vs2' => intro hc; cases hc
              · have m1 := (evalCoreAll_fuel_mono ctx.prog f1).1 env a (max f1 f2) (Nat.le_max_left ..) |>.1 v1 h1ok
                have m2 := (evalCoreAll_fuel_mono ctx.prog f2).2.2.1 env rest (max f1 f2) (Nat.le_max_right ..) |>.1 vs2 h2ok
                simp [evalCoreArgs, m1, m2]
      cases hea : absEvalClauseExpr.evalArgs ctx aenv dfuel args with
      | none => cases hlk : lookupCoreFn ctx.prog calleeName <;> simp [hea, hlk] at habs
      | some argAbs =>
        cases hlk : lookupCoreFn ctx.prog calleeName with
        | none => simp [hea, hlk] at habs
        | some callee =>
          simp only [hea, hlk] at habs
          by_cases hlt : decide (rankOf ctx.ranks calleeName < ctx.callerRank) = true
          · simp only [hlt, ↓reduceIte] at habs
            have hlt' : rankOf ctx.ranks calleeName < ctx.callerRank := of_decide_eq_true hlt
            cases hbpA : bindParamAenv callee.params argAbs with
            | none => rw [hbpA] at habs; cases habs
            | some calleeAenv =>
              rw [hbpA] at habs
              rcases hArgsEval args argAbs hea with ⟨hArgsNT, fA, argVals, hArgsOk, hArgsSat⟩
              rcases bindParamAenv_sound hArgsSat hbpA with ⟨calleeEnv, hbpC, hCalleeSat⟩
              rcases lookupCoreFn_mem hlk with ⟨hMem, hNm⟩
              have hRankLt : rankOf ctx.ranks callee.name < ctx.callerRank := by rw [hNm]; exact hlt'
              have hLowSub : LowerRankOK ctx.prog ctx.ranks (rankOf ctx.ranks calleeName) :=
                fun f hf hr => hlow f hf (Nat.lt_trans hr hlt')
              dsimp only at habs
              cases hrc : callee.requiresClause with
              | none =>
                simp only [hrc, ↓reduceIte, Option.some.injEq] at habs; subst habs
                have hReqTrue : match callee.requiresClause with | none => True | some req => ExprEvalOK ctx.prog calleeEnv req (.aBool (some true)) := by
                  rw [hrc]; trivial
                rcases evalCoreReqOpt_ok_of_true hReqTrue with ⟨hReqNT, hReqOk, hReqHolds⟩
                have hCallOK := (hlow callee hMem hRankLt argVals calleeEnv hbpC).2 hReqHolds
                exact exprEvalOK_call hlk hArgsNT ⟨fA, hArgsOk⟩ hbpC hReqNT hReqOk hCallOK
              | some req =>
                simp only [hrc] at habs
                by_cases hrok : (absEvalClauseExpr { ctx with callerRank := rankOf ctx.ranks calleeName, callerDec? := none, callerDecVar := none, inClause := true } calleeAenv dfuel req == some (.aBool (some true))) = true
                · simp only [hrok, ↓reduceIte, Option.some.injEq] at habs; subst habs
                  have hrok' : absEvalClauseExpr { ctx with callerRank := rankOf ctx.ranks calleeName, callerDec? := none, callerDecVar := none, inClause := true } calleeAenv dfuel req = some (.aBool (some true)) := by
                    cases hq : absEvalClauseExpr { ctx with callerRank := rankOf ctx.ranks calleeName, callerDec? := none, callerDecVar := none, inClause := true } calleeAenv dfuel req with
                    | none => rw [hq] at hrok; cases hrok
                    | some vq =>
                      rw [hq] at hrok
                      cases vq with
                      | aInt _ _ => cases hrok
                      | aF32 => cases hrok
                      | aBool bq =>
                        cases bq with
                        | none => cases hrok
                        | some bb => cases bb with | false => cases hrok | true => rfl
                  have hReqTrue : match callee.requiresClause with | none => True | some req => ExprEvalOK ctx.prog calleeEnv req (.aBool (some true)) := by
                    rw [hrc]
                    exact absEvalClauseExpr_sound ctx.prog ctx.ranks dfuel { ctx with callerRank := rankOf ctx.ranks calleeName, callerDec? := none, callerDecVar := none, inClause := true } calleeAenv calleeEnv req (.aBool (some true)) rfl rfl hLowSub hCalleeSat hrok'
                  rcases evalCoreReqOpt_ok_of_true hReqTrue with ⟨hReqNT, hReqOk, hReqHolds⟩
                  have hCallOK := (hlow callee hMem hRankLt argVals calleeEnv hbpC).2 hReqHolds
                  exact exprEvalOK_call hlk hArgsNT ⟨fA, hArgsOk⟩ hbpC hReqNT hReqOk hCallOK
                · simp only [hrok, Bool.false_eq_true, ↓reduceIte] at habs; cases habs
          · simp only [hlt, Bool.false_eq_true, ↓reduceIte] at habs; cases habs

end Wrela.Proof.CoreSemantics

