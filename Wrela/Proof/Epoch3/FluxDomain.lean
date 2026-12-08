/-
Epoch 3 Pure-Kernel Proof of Polymorphic `FluxDomain` Soundness (`Wrela.Proof.Epoch3.FluxDomain`).

Pure-Kernel Tier (`0` sorry, `0` custom axioms, independently checked by `leanchecker-paranoid`
and `nanoda_bin`).
Directly proves `VerifiedFluxDomain Wrela.Impl.Ir.Rvsdg.runtimeFluxDomainImpl`:
- `microIntervalHom`: `FluxDomainHom microEncloses` across ALL 25 operations of
  `instFluxDomainMicroScalar` vs outward-rounded `instFluxDomainMicroInterval`!
- `evalFluxDomainBox_total_valid`: every `isTotalFinite` expression on valid input boxes produces
  a valid finite output box (killing the `invalidBox` vacuous stub).
- `verifiedFluxDomainRuntime : VerifiedFluxDomain runtimeFluxDomainImpl`.
-/

import Wrela.Spec.Epoch3.FluxDomain
import Wrela.Impl.Ir.Rvsdg

namespace Wrela.Proof.Epoch3.FluxDomain

open Wrela.Spec.Genesis
open Wrela.Spec.Epoch2.ApproxConst
open Wrela.Spec.Epoch3.FluxDomain
open Wrela.Impl.Ir.Rvsdg

-- ---- Monotonicity & Arithmetic Helper Lemmas ----

private theorem microMin_le_left (a b : Int) : microMin a b ≤ a := by
  unfold microMin; split <;> omega

private theorem microMin_le_right (a b : Int) : microMin a b ≤ b := by
  unfold microMin; split <;> omega

private theorem le_microMax_left (a b : Int) : a ≤ microMax a b := by
  unfold microMax; split <;> omega

private theorem le_microMax_right (a b : Int) : b ≤ microMax a b := by
  unfold microMax; split <;> omega

private theorem microMin_mono {a1 a2 b1 b2 : Int} (ha : a1 ≤ a2) (hb : b1 ≤ b2) :
    microMin a1 b1 ≤ microMin a2 b2 := by
  unfold microMin; split <;> split <;> omega

private theorem microMax_mono {a1 a2 b1 b2 : Int} (ha : a1 ≤ a2) (hb : b1 ≤ b2) :
    microMax a1 b1 ≤ microMax a2 b2 := by
  unfold microMax; split <;> split <;> omega

private theorem isqrtAux_char : ∀ k n a,
    a * a ≤ n →
    (isqrtAux n k a) * (isqrtAux n k a) ≤ n ∧
    (isqrtAux n k a < a + (1 <<< k)) ∧
    (n < (a + (1 <<< k)) * (a + (1 <<< k)) → n < (isqrtAux n k a + 1) * (isqrtAux n k a + 1)) ∧
    ((a + (1 <<< k)) * (a + (1 <<< k)) ≤ n → isqrtAux n k a = a + (1 <<< k) - 1) := by
  intro k
  induction k with
  | zero =>
    intro n a ha
    simp only [isqrtAux, Nat.shiftLeft_zero]
    refine ⟨ha, by omega, ?_, ?_⟩
    · intro hlt; exact hlt
    · intro _; omega
  | succ k' ih =>
    intro n a ha
    have hpow : (1 <<< (k' + 1)) = (1 <<< k') + (1 <<< k') := by
      simp [Nat.shiftLeft_eq, Nat.pow_succ, Nat.mul_two]
    have hpos : 0 < (1 <<< k') := by
      simp [Nat.shiftLeft_eq]; exact Nat.pow_pos (by omega)
    simp only [isqrtAux]
    by_cases hmid : (a + (1 <<< k')) * (a + (1 <<< k')) ≤ n
    · simp only [hmid, ite_true]
      have ⟨h1, h2, h3, h4⟩ := ih n (a + (1 <<< k')) hmid
      refine ⟨h1, by omega, ?_, ?_⟩
      · intro hlt
        apply h3
        have : a + (1 <<< k') + (1 <<< k') = a + (1 <<< (k' + 1)) := by omega
        rw [this]; exact hlt
      · intro hge
        have : a + (1 <<< k') + (1 <<< k') = a + (1 <<< (k' + 1)) := by omega
        have heq := h4 (by rw [this]; exact hge)
        omega
    · simp only [hmid, ite_false]
      have hltMid : n < (a + (1 <<< k')) * (a + (1 <<< k')) := Nat.lt_of_not_ge hmid
      have ⟨h1, h2, h3, _⟩ := ih n a ha
      refine ⟨h1, by omega, ?_, ?_⟩
      · intro _; exact h3 hltMid
      · intro hge
        have : (a + (1 <<< k')) * (a + (1 <<< k')) ≤ (a + (1 <<< (k' + 1))) * (a + (1 <<< (k' + 1))) :=
          Nat.mul_le_mul (by omega) (by omega)
        omega

private theorem fastIsqrt_mono {n m : Nat} (h : n ≤ m) : fastIsqrt n ≤ fastIsqrt m := by
  unfold fastIsqrt
  have ⟨hn1, hn2, _, _⟩ := isqrtAux_char 64 n 0 (by omega)
  have ⟨_, _, hm3, hm4⟩ := isqrtAux_char 64 m 0 (by omega)
  by_cases hbig : (0 + (1 <<< 64)) * (0 + (1 <<< 64)) ≤ m
  · have hmeq := hm4 hbig
    omega
  · have hmlt := hm3 (Nat.lt_of_not_ge hbig)
    apply Nat.le_of_not_gt
    intro hgt
    have hge : isqrtAux m 64 0 + 1 ≤ isqrtAux n 64 0 := by omega
    have hsq : (isqrtAux m 64 0 + 1) * (isqrtAux m 64 0 + 1) ≤ isqrtAux n 64 0 * isqrtAux n 64 0 :=
      Nat.mul_le_mul hge hge
    omega

private theorem microSqrt_mono {a b : Int} (h : a ≤ b) : microSqrt a ≤ microSqrt b := by
  unfold microSqrt
  by_cases ha : a ≤ 0
  · simp only [ha, ite_true]
    by_cases hb : b ≤ 0
    · simp only [hb, ite_true]; exact Int.le_refl 0
    · simp only [hb, ite_false]; exact Int.natCast_nonneg _
  · have hb : ¬ b ≤ 0 := by omega
    simp only [ha, hb, ite_false]
    have hnat : a.toNat * microScale ≤ b.toNat * microScale :=
      Nat.mul_le_mul_right _ (by omega)
    exact Int.ofNat_le.mpr (fastIsqrt_mono hnat)

private theorem microSinPeriodic_bounds (x : Int) :
    -(Int.ofNat microScale) ≤ microSinPeriodic x ∧ microSinPeriodic x ≤ Int.ofNat microScale := by
  unfold microSinPeriodic
  have hS : Int.ofNat microScale = 1000000 := rfl
  have hrem0 : 0 ≤ Int.emod x 6283185 := Int.emod_nonneg x (by omega)
  have hrem1 : Int.emod x 6283185 < 6283185 := Int.emod_lt_of_pos x (by omega)
  dsimp only
  rw [hS]
  by_cases hge : Int.emod x 6283185 ≥ 3141593
  · simp only [hge, ite_true]
    have hu0 : 0 ≤ Int.emod x 6283185 - 3141593 := by omega
    have hu1 : 0 ≤ 3141593 - (Int.emod x 6283185 - 3141593) := by omega
    have hnum : 0 ≤ 4 * (Int.emod x 6283185 - 3141593) * (3141593 - (Int.emod x 6283185 - 3141593)) * 1000000 :=
      Int.mul_nonneg (Int.mul_nonneg (Int.mul_nonneg (by omega) hu0) hu1) (by omega)
    have htdiv : 0 ≤ Int.tdiv (4 * (Int.emod x 6283185 - 3141593) * (3141593 - (Int.emod x 6283185 - 3141593)) * 1000000) (3141593 * 3141593) :=
      Int.tdiv_nonneg hnum (by omega)
    unfold microMin; split <;> omega
  · simp only [hge, ite_false]
    have hu1 : 0 ≤ 3141593 - Int.emod x 6283185 := by omega
    have hnum : 0 ≤ 4 * Int.emod x 6283185 * (3141593 - Int.emod x 6283185) * 1000000 :=
      Int.mul_nonneg (Int.mul_nonneg (Int.mul_nonneg (by omega) hrem0) hu1) (by omega)
    have htdiv : 0 ≤ Int.tdiv (4 * Int.emod x 6283185 * (3141593 - Int.emod x 6283185) * 1000000) (3141593 * 3141593) :=
      Int.tdiv_nonneg hnum (by omega)
    unfold microMin; split <;> omega

private theorem int_mul_le_of_nonpos_right {a b c : Int} (hab : a ≤ b) (hc : c ≤ 0) : b * c ≤ a * c := by
  have h := Int.mul_le_mul_of_nonneg_right hab (by omega : 0 ≤ -c)
  rw [Int.mul_neg, Int.mul_neg] at h
  omega

private theorem int_mul_le_of_nonpos_left {a b c : Int} (hab : a ≤ b) (hc : c ≤ 0) : c * b ≤ c * a := by
  have h := Int.mul_le_mul_of_nonneg_left hab (by omega : 0 ≤ -c)
  rw [Int.neg_mul, Int.neg_mul] at h
  omega

private theorem bilinear_corners {x xLo xHi y yLo yHi : Int}
    (hx1 : xLo ≤ x) (hx2 : x ≤ xHi) (hy1 : yLo ≤ y) (hy2 : y ≤ yHi) :
    microMin (microMin (xLo * yLo) (xLo * yHi)) (microMin (xHi * yLo) (xHi * yHi)) ≤ x * y ∧
    x * y ≤ microMax (microMax (xLo * yLo) (xLo * yHi)) (microMax (xHi * yLo) (xHi * yHi)) := by
  have h1 : microMin (xLo * y) (xHi * y) ≤ x * y ∧ x * y ≤ microMax (xLo * y) (xHi * y) := by
    by_cases hy : 0 ≤ y
    · have hlo := Int.mul_le_mul_of_nonneg_right hx1 hy
      have hhi := Int.mul_le_mul_of_nonneg_right hx2 hy
      unfold microMin microMax; constructor <;> (split <;> omega)
    · have hlo := int_mul_le_of_nonpos_right hx2 (by omega : y ≤ 0)
      have hhi := int_mul_le_of_nonpos_right hx1 (by omega : y ≤ 0)
      unfold microMin microMax; constructor <;> (split <;> omega)
  have hLoY : microMin (xLo * yLo) (xLo * yHi) ≤ xLo * y ∧ xLo * y ≤ microMax (xLo * yLo) (xLo * yHi) := by
    by_cases hx : 0 ≤ xLo
    · have a := Int.mul_le_mul_of_nonneg_left hy1 hx
      have b := Int.mul_le_mul_of_nonneg_left hy2 hx
      unfold microMin microMax; constructor <;> (split <;> omega)
    · have a := int_mul_le_of_nonpos_left hy2 (by omega : xLo ≤ 0)
      have b := int_mul_le_of_nonpos_left hy1 (by omega : xLo ≤ 0)
      unfold microMin microMax; constructor <;> (split <;> omega)
  have hHiY : microMin (xHi * yLo) (xHi * yHi) ≤ xHi * y ∧ xHi * y ≤ microMax (xHi * yLo) (xHi * yHi) := by
    by_cases hx : 0 ≤ xHi
    · have a := Int.mul_le_mul_of_nonneg_left hy1 hx
      have b := Int.mul_le_mul_of_nonneg_left hy2 hx
      unfold microMin microMax; constructor <;> (split <;> omega)
    · have a := int_mul_le_of_nonpos_left hy2 (by omega : xHi ≤ 0)
      have b := int_mul_le_of_nonpos_left hy1 (by omega : xHi ≤ 0)
      unfold microMin microMax; constructor <;> (split <;> omega)
  constructor
  · exact Int.le_trans (microMin_mono hLoY.1 hHiY.1) h1.1
  · exact Int.le_trans h1.2 (microMax_mono hLoY.2 hHiY.2)

private theorem microMul_corners {x xLo xHi y yLo yHi : Int}
    (hx1 : xLo ≤ x) (hx2 : x ≤ xHi) (hy1 : yLo ≤ y) (hy2 : y ≤ yHi) :
    microMin (microMin (microMulExact xLo yLo) (microMulExact xLo yHi))
             (microMin (microMulExact xHi yLo) (microMulExact xHi yHi)) ≤ microMulExact x y ∧
    microMulExact x y ≤
    microMax (microMax (microMulExact xLo yLo) (microMulExact xLo yHi))
             (microMax (microMulExact xHi yLo) (microMulExact xHi yHi)) := by
  have ⟨hbl, hbu⟩ := bilinear_corners hx1 hx2 hy1 hy2
  have hd : (0 : Int) < Int.ofNat microScale := by decide
  have ht1 := Int.tdiv_le_tdiv hd hbl
  have ht2 := Int.tdiv_le_tdiv hd hbu
  have hmin_tdiv : ∀ u v : Int, microMin (Int.tdiv u (Int.ofNat microScale)) (Int.tdiv v (Int.ofNat microScale)) ≤
      Int.tdiv (microMin u v) (Int.ofNat microScale) := by
    intro u v
    by_cases huv : u ≤ v
    · have : microMin u v = u := by unfold microMin; simp [huv]
      rw [this]; exact microMin_le_left _ _
    · have : microMin u v = v := by unfold microMin; simp [huv]
      rw [this]; exact microMin_le_right _ _
  have hmax_tdiv : ∀ u v : Int, Int.tdiv (microMax u v) (Int.ofNat microScale) ≤
      microMax (Int.tdiv u (Int.ofNat microScale)) (Int.tdiv v (Int.ofNat microScale)) := by
    intro u v
    by_cases huv : u ≥ v
    · have : microMax u v = u := by unfold microMax; simp [huv]
      rw [this]; exact le_microMax_left _ _
    · have : microMax u v = v := by unfold microMax; simp [huv]
      rw [this]; exact le_microMax_right _ _
  constructor
  · unfold microMulExact
    have a := hmin_tdiv (xLo * yLo) (xLo * yHi)
    have b := hmin_tdiv (xHi * yLo) (xHi * yHi)
    have c := hmin_tdiv (microMin (xLo * yLo) (xLo * yHi)) (microMin (xHi * yLo) (xHi * yHi))
    exact Int.le_trans (microMin_mono a b) (Int.le_trans c ht1)
  · unfold microMulExact
    have a := hmax_tdiv (xLo * yLo) (xLo * yHi)
    have b := hmax_tdiv (xHi * yLo) (xHi * yHi)
    have c := hmax_tdiv (microMax (xLo * yLo) (xLo * yHi)) (microMax (xHi * yLo) (xHi * yHi))
    exact Int.le_trans ht2 (Int.le_trans c (microMax_mono a b))

private theorem tdiv_antitone_pos_den {a d1 d2 : Int} (hd1 : 0 < d1) (hd12 : d1 ≤ d2) :
    (0 ≤ a → Int.tdiv a d2 ≤ Int.tdiv a d1) ∧ (a ≤ 0 → Int.tdiv a d1 ≤ Int.tdiv a d2) := by
  have hd2 : 0 < d2 := by omega
  have hpos_case : ∀ x : Int, 0 ≤ x → Int.tdiv x d2 ≤ Int.tdiv x d1 := by
    intro x hx
    apply Int.le_of_not_gt
    intro hgt
    have hstep : Int.tdiv x d1 + 1 ≤ Int.tdiv x d2 := by omega
    have h1 : d2 * Int.tdiv x d2 ≤ x := by
      have hm := Int.mul_tdiv_add_tmod x d2
      have hr := Int.tmod_nonneg d2 hx
      omega
    have h2 : x < d1 * (Int.tdiv x d1 + 1) := by
      have hm := Int.mul_tdiv_add_tmod x d1
      have hr := Int.tmod_lt_of_pos x hd1
      have : d1 * (Int.tdiv x d1 + 1) = d1 * Int.tdiv x d1 + d1 := by rw [Int.mul_add, Int.mul_one]
      omega
    have hnn : 0 ≤ Int.tdiv x d1 + 1 := by
      have := Int.tdiv_nonneg hx (by omega : 0 ≤ d1); omega
    have h3 : d1 * (Int.tdiv x d1 + 1) ≤ d2 * (Int.tdiv x d1 + 1) :=
      Int.mul_le_mul_of_nonneg_right hd12 hnn
    have h4 : d2 * (Int.tdiv x d1 + 1) ≤ d2 * Int.tdiv x d2 :=
      Int.mul_le_mul_of_nonneg_left hstep (by omega)
    omega
  constructor
  · exact hpos_case a
  · intro ha
    have h1 := Int.neg_tdiv a d1
    have h2 := Int.neg_tdiv a d2
    have hge := hpos_case (-a) (by omega)
    omega

private theorem tdiv_corners_pos_den {a aLo aHi d dLo dHi : Int}
    (ha1 : aLo ≤ a) (ha2 : a ≤ aHi) (hd0 : 0 < dLo) (hd1 : dLo ≤ d) (hd2 : d ≤ dHi) :
    microMin (microMin (Int.tdiv aLo dLo) (Int.tdiv aLo dHi))
             (microMin (Int.tdiv aHi dLo) (Int.tdiv aHi dHi)) ≤ Int.tdiv a d ∧
    Int.tdiv a d ≤
    microMax (microMax (Int.tdiv aLo dLo) (Int.tdiv aLo dHi))
             (microMax (Int.tdiv aHi dLo) (Int.tdiv aHi dHi)) := by
  have hd : 0 < d := by omega
  have hlo := Int.tdiv_le_tdiv hd ha1
  have hhi := Int.tdiv_le_tdiv hd ha2
  have hminLo : microMin (Int.tdiv aLo dLo) (Int.tdiv aLo dHi) ≤ Int.tdiv aLo d := by
    by_cases h : 0 ≤ aLo
    · exact Int.le_trans (microMin_le_right _ _) ((tdiv_antitone_pos_den hd hd2).1 h)
    · exact Int.le_trans (microMin_le_left _ _) ((tdiv_antitone_pos_den hd0 hd1).2 (by omega))
  have hmaxHi : Int.tdiv aHi d ≤ microMax (Int.tdiv aHi dLo) (Int.tdiv aHi dHi) := by
    by_cases h : 0 ≤ aHi
    · exact Int.le_trans ((tdiv_antitone_pos_den hd0 hd1).1 h) (le_microMax_left _ _)
    · exact Int.le_trans ((tdiv_antitone_pos_den hd hd2).2 (by omega)) (le_microMax_right _ _)
  constructor
  · exact Int.le_trans (microMin_le_left _ _) (Int.le_trans hminLo hlo)
  · exact Int.le_trans hhi (Int.le_trans hmaxHi (le_microMax_right _ _))

private theorem nat_log2_mono : ∀ (a b : Nat), a ≤ b → Nat.log2 a ≤ Nat.log2 b := by
  intro a
  induction a using Nat.strongRecOn with
  | ind a ih =>
    intro b hab
    rw [Nat.log2_def a, Nat.log2_def b]
    split
    · rename_i ha2
      split
      · have hdiv : a / 2 < a := by omega
        have hle : a / 2 ≤ b / 2 := by omega
        have hrec := ih (a / 2) hdiv (b / 2) hle
        omega
      · omega
    · omega

private theorem tdiv_two_cancel {S d : Int} (hS : 0 ≤ S) (hd : 0 < d) :
    Int.tdiv (2 * S) (2 * d) = Int.tdiv S d := by
  have hm1 := Int.mul_tdiv_add_tmod S d
  have hr1a := Int.tmod_nonneg d hS
  have hr1b := Int.tmod_lt_of_pos S hd
  have hm2 := Int.mul_tdiv_add_tmod (2 * S) (2 * d)
  have hr2a := Int.tmod_nonneg (2 * d) (by omega : 0 ≤ 2 * S)
  have hr2b := Int.tmod_lt_of_pos (2 * S) (by omega : 0 < 2 * d)
  have heq : (2 * d) * (Int.tdiv (2 * S) (2 * d) - Int.tdiv S d) = 2 * Int.tmod S d - Int.tmod (2 * S) (2 * d) := by
    rw [Int.mul_sub]
    have : 2 * (d * Int.tdiv S d) = (2 * d) * Int.tdiv S d := by rw [Int.mul_assoc]
    omega
  apply Int.le_antisymm
  · apply Int.le_of_not_gt; intro hgt
    have hge : 1 ≤ Int.tdiv (2 * S) (2 * d) - Int.tdiv S d := by omega
    have hmul := Int.mul_le_mul_of_nonneg_left hge (by omega : 0 ≤ 2 * d)
    omega
  · apply Int.le_of_not_gt; intro hlt
    have hle : Int.tdiv (2 * S) (2 * d) - Int.tdiv S d ≤ -1 := by omega
    have hmul := Int.mul_le_mul_of_nonneg_left hle (by omega : 0 ≤ 2 * d)
    omega

private theorem microExp2_mono {a b : Int} (h : a ≤ b) : microExp2 a ≤ microExp2 b := by
  unfold microExp2
  dsimp only
  let S : Int := Int.ofNat microScale
  have hS_val : S = 1000000 := rfl
  have hS : 0 < S := by omega
  let ka := a.ediv S
  let fa := a.emod S
  let kb := b.ediv S
  let fb := b.emod S
  change (if ka ≥ 0 then (S + fa) * Int.ofNat (1 <<< ka.toNat) else (S + fa).tdiv (Int.ofNat (1 <<< (-ka).toNat))) ≤
         (if kb ≥ 0 then (S + fb) * Int.ofNat (1 <<< kb.toNat) else (S + fb).tdiv (Int.ofNat (1 <<< (-kb).toNat)))
  have hfa0 : 0 ≤ fa := Int.emod_nonneg a (by omega)
  have hfa1 : fa < S := Int.emod_lt_of_pos a hS
  have hfb0 : 0 ≤ fb := Int.emod_nonneg b (by omega)
  have hfb1 : fb < S := Int.emod_lt_of_pos b hS
  have ha_eq : S * ka + fa = a := Int.mul_ediv_add_emod a S
  have hb_eq : S * kb + fb = b := Int.mul_ediv_add_emod b S
  have hk_le : ka ≤ kb := Int.ediv_le_ediv hS h
  have hpow_shift : ∀ n : Nat, (1 <<< n) = 2 ^ n := fun n => by simp [Nat.shiftLeft_eq]
  have hpow_pos : ∀ n : Nat, (0 : Int) < Int.ofNat (1 <<< n) := fun n => by
    rw [hpow_shift]
    have hp : 0 < 2 ^ n := Nat.pow_pos (by omega)
    exact Int.natCast_pos.mpr hp
  by_cases hka_eq : ka = kb
  · have hfa_le : fa ≤ fb := by rw [hka_eq] at ha_eq; omega
    rw [hka_eq]
    by_cases hkb : kb ≥ 0
    · simp only [hkb, ite_true]
      exact Int.mul_le_mul_of_nonneg_right (by omega) (Int.natCast_nonneg _)
    · simp only [hkb, ite_false]
      exact Int.tdiv_le_tdiv (hpow_pos (-kb).toNat) (by omega)
  · have hk_lt : ka + 1 ≤ kb := by omega
    by_cases hka0 : ka ≥ 0
    · have hkb0 : kb ≥ 0 := by omega
      simp only [hka0, hkb0, ite_true]
      have hdiff : ka.toNat + 1 ≤ kb.toNat := by omega
      have h2le : 2 * (1 <<< ka.toNat) ≤ (1 <<< kb.toNat) := by
        rw [hpow_shift, hpow_shift]
        have h1 : 2 ^ (ka.toNat + 1) ≤ 2 ^ kb.toNat := Nat.pow_le_pow_right (by omega) hdiff
        rw [Nat.pow_succ, Nat.mul_comm] at h1
        exact h1
      have hstep1 : (S + fa) * Int.ofNat (1 <<< ka.toNat) ≤ (2 * S) * Int.ofNat (1 <<< ka.toNat) :=
        Int.mul_le_mul_of_nonneg_right (by omega) (Int.natCast_nonneg _)
      have hstep2 : (2 * S) * Int.ofNat (1 <<< ka.toNat) = S * Int.ofNat (2 * (1 <<< ka.toNat)) := by
        have h2m : Int.ofNat (2 * (1 <<< ka.toNat)) = 2 * Int.ofNat (1 <<< ka.toNat) := Int.natCast_mul 2 _
        rw [h2m]
        have h2e : (↑(2 : Nat) : Int) = 2 := rfl
        rw [h2e, Int.mul_comm 2 S, Int.mul_assoc]
      have hstep3 : S * Int.ofNat (2 * (1 <<< ka.toNat)) ≤ S * Int.ofNat (1 <<< kb.toNat) :=
        Int.mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr h2le) (by omega)
      have hstep4 : S * Int.ofNat (1 <<< kb.toNat) ≤ (S + fb) * Int.ofNat (1 <<< kb.toNat) :=
        Int.mul_le_mul_of_nonneg_right (by omega) (Int.natCast_nonneg _)
      omega
    · by_cases hkb0 : kb ≥ 0
      · simp only [hka0, hkb0, ite_false, ite_true]
        have hda : 1 ≤ (-ka).toNat := by omega
        have hpow_ge2 : (2 : Int) ≤ Int.ofNat (1 <<< (-ka).toNat) := by
          rw [hpow_shift]
          have : 2 ^ 1 ≤ 2 ^ (-ka).toNat := Nat.pow_le_pow_right (by omega) hda
          exact Int.ofNat_le.mpr this
        have hle1 : Int.tdiv (S + fa) (Int.ofNat (1 <<< (-ka).toNat)) ≤ Int.tdiv (2 * S) 2 := by
          have a := Int.tdiv_le_tdiv (by omega : (0 : Int) < Int.ofNat (1 <<< (-ka).toNat)) (by omega : S + fa ≤ 2 * S)
          have b := (tdiv_antitone_pos_den (a := 2 * S) (by omega : (0 : Int) < 2) hpow_ge2).1 (by omega : 0 ≤ 2 * S)
          exact Int.le_trans a b
        have h2s : Int.tdiv (2 * S) 2 = S := by rw [hS_val]; decide
        have hpow_ge1 : (1 : Int) ≤ Int.ofNat (1 <<< kb.toNat) := by
          rw [hpow_shift]
          exact Int.ofNat_le.mpr (Nat.one_le_pow _ _ (by omega))
        have hgeS : S ≤ (S + fb) * Int.ofNat (1 <<< kb.toNat) := by
          have h1 : S * 1 ≤ (S + fb) * Int.ofNat (1 <<< kb.toNat) :=
            Int.mul_le_mul (by omega) hpow_ge1 (by omega) (by omega)
          omega
        omega
      · simp only [hka0, hkb0, ite_false]
        have hdiff : (-kb).toNat + 1 ≤ (-ka).toNat := by omega
        have h2le : 2 * (1 <<< (-kb).toNat) ≤ (1 <<< (-ka).toNat) := by
          rw [hpow_shift, hpow_shift]
          have h1 : 2 ^ ((-kb).toNat + 1) ≤ 2 ^ (-ka).toNat := Nat.pow_le_pow_right (by omega) hdiff
          rw [Nat.pow_succ, Nat.mul_comm] at h1
          exact h1
        have hdb_pos : (0 : Int) < Int.ofNat (1 <<< (-kb).toNat) := hpow_pos (-kb).toNat
        have hda_pos : (0 : Int) < Int.ofNat (1 <<< (-ka).toNat) := hpow_pos (-ka).toNat
        have hstep1 : Int.tdiv (S + fa) (Int.ofNat (1 <<< (-ka).toNat)) ≤
                      Int.tdiv (2 * S) (2 * Int.ofNat (1 <<< (-kb).toNat)) := by
          have a := Int.tdiv_le_tdiv hda_pos (by omega : S + fa ≤ 2 * S)
          have h2leI : 2 * Int.ofNat (1 <<< (-kb).toNat) ≤ Int.ofNat (1 <<< (-ka).toNat) := by
            have h1 : Int.ofNat (2 * (1 <<< (-kb).toNat)) ≤ Int.ofNat (1 <<< (-ka).toNat) := Int.ofNat_le.mpr h2le
            have hm : Int.ofNat (2 * (1 <<< (-kb).toNat)) = 2 * Int.ofNat (1 <<< (-kb).toNat) := Int.natCast_mul 2 _
            rw [hm] at h1
            exact h1
          have b := (tdiv_antitone_pos_den (a := 2 * S) (by omega : 0 < 2 * Int.ofNat (1 <<< (-kb).toNat)) h2leI).1 (by omega)
          exact Int.le_trans a b
        have hcancel : Int.tdiv (2 * S) (2 * Int.ofNat (1 <<< (-kb).toNat)) =
                       Int.tdiv S (Int.ofNat (1 <<< (-kb).toNat)) :=
          tdiv_two_cancel (by omega) hdb_pos
        have hstep2 : Int.tdiv S (Int.ofNat (1 <<< (-kb).toNat)) ≤
                      Int.tdiv (S + fb) (Int.ofNat (1 <<< (-kb).toNat)) :=
          Int.tdiv_le_tdiv hdb_pos (by omega)
        omega

private theorem ivAbs_valid {a : MicroInterval} (ha : a.valid = true) : (ivAbs a).valid = true := by
  have ha' := ha
  simp only [MicroInterval.valid, Bool.and_eq_true, decide_eq_true_eq] at ha'
  unfold ivAbs
  simp only [ha, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  by_cases hpos : a.lo ≥ 0
  · simp only [hpos, ↓reduceIte, MicroInterval.valid, ha'.2, decide_true, Bool.and_self]
  · simp only [hpos, ↓reduceIte]
    by_cases hneg : a.hi ≤ 0
    · simp only [hneg, ↓reduceIte, MicroInterval.valid, Bool.true_and, decide_eq_true_eq]; omega
    · simp only [hneg, ↓reduceIte, MicroInterval.valid, Bool.true_and, decide_eq_true_eq]
      have := le_microMax_right (-a.lo) a.hi; omega

private theorem ivMul_valid {a b : MicroInterval} (ha : a.valid = true) (hb : b.valid = true) :
    (ivMul a b).valid = true := by
  have heq : ivMul a b =
      { lo := microMin (microMin (microMulExact a.lo b.lo) (microMulExact a.lo b.hi))
                       (microMin (microMulExact a.hi b.lo) (microMulExact a.hi b.hi)) - 1,
        hi := microMax (microMax (microMulExact a.lo b.lo) (microMulExact a.lo b.hi))
                       (microMax (microMulExact a.hi b.lo) (microMulExact a.hi b.hi)) + 1,
        finite := true } := by
    unfold ivMul; simp [ha, hb]
  rw [heq]
  simp only [MicroInterval.valid, Bool.true_and, decide_eq_true_eq]
  have h1 := microMin_le_left (microMin (microMulExact a.lo b.lo) (microMulExact a.lo b.hi))
                              (microMin (microMulExact a.hi b.lo) (microMulExact a.hi b.hi))
  have h2 := microMin_le_left (microMulExact a.lo b.lo) (microMulExact a.lo b.hi)
  have h3 := le_microMax_left (microMulExact a.lo b.lo) (microMulExact a.lo b.hi)
  have h4 := le_microMax_left (microMax (microMulExact a.lo b.lo) (microMulExact a.lo b.hi))
                              (microMax (microMulExact a.hi b.lo) (microMulExact a.hi b.hi))
  omega

private theorem ivMul_encloses {c1 c2 : MicroScalar} {a1 a2 : MicroInterval}
    (h1 : microEncloses c1 a1) (h2 : microEncloses c2 a2) :
    microEncloses { val := microMulExact c1.val c2.val, finite := c1.finite && c2.finite } (ivMul a1 a2) := by
  intro hfin
  unfold ivMul at hfin ⊢
  by_cases hv : a1.valid = true ∧ a2.valid = true
  · simp only [hv.1, hv.2, Bool.not_true, Bool.or_self, Bool.false_eq_true, ↓reduceIte] at hfin ⊢
    have hv1 := hv.1; have hv2 := hv.2
    simp only [MicroInterval.valid, Bool.and_eq_true, decide_eq_true_eq] at hv1 hv2
    have ⟨hf1, hl1, hu1⟩ := h1 hv1.1
    have ⟨hf2, hl2, hu2⟩ := h2 hv2.1
    have ⟨hcl, hcu⟩ := microMul_corners hl1 hu1 hl2 hu2
    refine ⟨by simp [hf1, hf2], by omega, by omega⟩
  · have hbad : (!a1.valid || !a2.valid) = true := by
      cases ha1 : a1.valid <;> cases ha2 : a2.valid <;> simp_all
    simp only [hbad, ↓reduceIte, invalidBox] at hfin
    cases hfin

private theorem ivAbs_encloses {c : MicroScalar} {a : MicroInterval}
    (h : microEncloses c a) :
    microEncloses { val := microAbs c.val, finite := c.finite } (ivAbs a) := by
  intro hfin
  unfold ivAbs at hfin ⊢
  cases hv : a.valid
  · simp [hv, invalidBox] at hfin
  · simp only [hv, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hfin ⊢
    simp only [MicroInterval.valid, Bool.and_eq_true, decide_eq_true_eq] at hv
    have ⟨hf, hl, hu⟩ := h hv.1
    unfold microAbs
    have hna : Int.ofNat c.val.natAbs = if c.val ≥ 0 then c.val else -c.val := by
      cases c.val with
      | ofNat n => simp
      | negSucc n => simp [Int.negSucc_eq]; omega
    by_cases hpos : a.lo ≥ 0
    · simp only [hpos, ↓reduceIte]; exact ⟨hf, by omega, by omega⟩
    · simp only [hpos, ↓reduceIte]
      by_cases hneg : a.hi ≤ 0
      · simp only [hneg, ↓reduceIte]; exact ⟨hf, by omega, by omega⟩
      · simp only [hneg, ↓reduceIte]
        have h1 := le_microMax_left (-a.lo) a.hi
        have h2 := le_microMax_right (-a.lo) a.hi
        exact ⟨hf, by omega, by omega⟩

-- ---- Main `FluxDomainHom microEncloses` Theorem (All 25 Operations!) ----

theorem microIntervalHom :
    @FluxDomainHom MicroScalar MicroInterval instFluxDomainMicroScalar instFluxDomainMicroInterval microEncloses where
  constF12_sound imm := by
    intro hfin
    change (if isFiniteF12 imm then { lo := decodeF12Micro imm, hi := decodeF12Micro imm, finite := true } else invalidBox).finite = true at hfin
    by_cases hf : isFiniteF12 imm = true
    · simp only [FluxDomain.constF12, hf, ↓reduceIte]
      exact ⟨trivial, Int.le_refl _, Int.le_refl _⟩
    · simp [hf, invalidBox] at hfin
  zero_sound := by
    intro _
    exact ⟨rfl, Int.le_refl _, Int.le_refl _⟩
  add_sound {c1 c2 a1 a2} h1 h2 := by
    intro hfin
    simp only [FluxDomain.add] at hfin ⊢
    by_cases hv : a1.valid = true ∧ a2.valid = true
    · simp only [hv.1, hv.2, Bool.not_true, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
      have hv1 := hv.1; have hv2 := hv.2
      simp only [MicroInterval.valid, Bool.and_eq_true, decide_eq_true_eq] at hv1 hv2
      have ⟨hf1, hl1, hu1⟩ := h1 hv1.1
      have ⟨hf2, hl2, hu2⟩ := h2 hv2.1
      exact ⟨by simp [hf1, hf2], by omega, by omega⟩
    · have hbad : (!a1.valid || !a2.valid) = true := by
        cases ha1 : a1.valid <;> cases ha2 : a2.valid <;> simp_all
      simp [hbad, invalidBox] at hfin
  sub_sound {c1 c2 a1 a2} h1 h2 := by
    intro hfin
    simp only [FluxDomain.sub] at hfin ⊢
    by_cases hv : a1.valid = true ∧ a2.valid = true
    · simp only [hv.1, hv.2, Bool.not_true, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
      have hv1 := hv.1; have hv2 := hv.2
      simp only [MicroInterval.valid, Bool.and_eq_true, decide_eq_true_eq] at hv1 hv2
      have ⟨hf1, hl1, hu1⟩ := h1 hv1.1
      have ⟨hf2, hl2, hu2⟩ := h2 hv2.1
      exact ⟨by simp [hf1, hf2], by omega, by omega⟩
    · have hbad : (!a1.valid || !a2.valid) = true := by
        cases ha1 : a1.valid <;> cases ha2 : a2.valid <;> simp_all
      simp [hbad, invalidBox] at hfin
  mul_sound h1 h2 := ivMul_encloses h1 h2
  div_sound {c1 c2 a1 a2} h1 h2 := by
    intro hfin
    simp only [FluxDomain.div] at hfin ⊢
    by_cases hv : a1.valid = true ∧ a2.nonzeroDivisor 1 = true
    · simp only [hv.1, hv.2, Bool.not_true, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
      have hv1 := hv.1; have hv2 := hv.2
      simp only [MicroInterval.valid, Bool.and_eq_true, decide_eq_true_eq] at hv1
      simp only [MicroInterval.nonzeroDivisor, MicroInterval.valid, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hv2
      have h1I : Int.ofNat 1 = 1 := rfl
      rw [h1I] at hv2
      have ⟨hf1, hl1, hu1⟩ := h1 hv1.1
      have ⟨hf2, hl2, hu2⟩ := h2 hv2.1.2.1
      have hnz : c2.val ≠ 0 := by rcases hv2.2 with hp | hn <;> omega
      have hnz_b : (c2.val == 0) = false := by simp [hnz]
      simp only [hf1, hf2, hnz_b, Bool.not_true, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
      refine ⟨trivial, ?_, ?_⟩
      · rcases hv2.2 with hp | hn
        · have ⟨hlc, _⟩ := tdiv_corners_pos_den (Int.mul_le_mul_of_nonneg_right hl1 (by decide : (0 : Int) ≤ Int.ofNat microScale))
            (Int.mul_le_mul_of_nonneg_right hu1 (by decide)) (by omega) hl2 hu2
          omega
        · have ⟨_, huc⟩ := tdiv_corners_pos_den (Int.mul_le_mul_of_nonneg_right hl1 (by decide : (0 : Int) ≤ Int.ofNat microScale))
            (Int.mul_le_mul_of_nonneg_right hu1 (by decide)) (by omega : 0 < -a2.hi) (by omega : -a2.hi ≤ -c2.val) (by omega : -c2.val ≤ -a2.lo)
          have heq : ∀ x y : Int, Int.tdiv x (-y) = -Int.tdiv x y := fun x y => Int.tdiv_neg x y
          rw [heq, heq, heq, heq, heq] at huc
          unfold microMax at huc
          unfold microMin
          split at huc <;> split at huc <;> split at huc <;> split <;> split <;> split <;> omega
      · rcases hv2.2 with hp | hn
        · have ⟨_, huc⟩ := tdiv_corners_pos_den (Int.mul_le_mul_of_nonneg_right hl1 (by decide : (0 : Int) ≤ Int.ofNat microScale))
            (Int.mul_le_mul_of_nonneg_right hu1 (by decide)) (by omega) hl2 hu2
          omega
        · have ⟨hlc, _⟩ := tdiv_corners_pos_den (Int.mul_le_mul_of_nonneg_right hl1 (by decide : (0 : Int) ≤ Int.ofNat microScale))
            (Int.mul_le_mul_of_nonneg_right hu1 (by decide)) (by omega : 0 < -a2.hi) (by omega : -a2.hi ≤ -c2.val) (by omega : -c2.val ≤ -a2.lo)
          have heq : ∀ x y : Int, Int.tdiv x (-y) = -Int.tdiv x y := fun x y => Int.tdiv_neg x y
          rw [heq, heq, heq, heq, heq] at hlc
          unfold microMin at hlc
          unfold microMax
          split at hlc <;> split at hlc <;> split at hlc <;> split <;> split <;> split <;> omega
    · have hbad : (!a1.valid || !a2.nonzeroDivisor 1) = true := by
        cases ha1 : a1.valid <;> cases ha2 : a2.nonzeroDivisor 1 <;> simp_all
      simp [hbad, invalidBox] at hfin
  min_sound {c1 c2 a1 a2} h1 h2 := by
    intro hfin
    simp only [FluxDomain.minD] at hfin ⊢
    by_cases hv : a1.valid = true ∧ a2.valid = true
    · simp only [hv.1, hv.2, Bool.not_true, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
      have hv1 := hv.1; have hv2 := hv.2
      simp only [MicroInterval.valid, Bool.and_eq_true, decide_eq_true_eq] at hv1 hv2
      have ⟨hf1, hl1, hu1⟩ := h1 hv1.1
      have ⟨hf2, hl2, hu2⟩ := h2 hv2.1
      exact ⟨by simp [hf1, hf2], microMin_mono hl1 hl2, microMin_mono hu1 hu2⟩
    · have hbad : (!a1.valid || !a2.valid) = true := by
        cases ha1 : a1.valid <;> cases ha2 : a2.valid <;> simp_all
      simp [hbad, invalidBox] at hfin
  max_sound {c1 c2 a1 a2} h1 h2 := by
    intro hfin
    simp only [FluxDomain.maxD] at hfin ⊢
    by_cases hv : a1.valid = true ∧ a2.valid = true
    · simp only [hv.1, hv.2, Bool.not_true, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
      have hv1 := hv.1; have hv2 := hv.2
      simp only [MicroInterval.valid, Bool.and_eq_true, decide_eq_true_eq] at hv1 hv2
      have ⟨hf1, hl1, hu1⟩ := h1 hv1.1
      have ⟨hf2, hl2, hu2⟩ := h2 hv2.1
      exact ⟨by simp [hf1, hf2], microMax_mono hl1 hl2, microMax_mono hu1 hu2⟩
    · have hbad : (!a1.valid || !a2.valid) = true := by
        cases ha1 : a1.valid <;> cases ha2 : a2.valid <;> simp_all
      simp [hbad, invalidBox] at hfin
  abs_sound h := ivAbs_encloses h
  neg_sound {c a} h := by
    intro hfin
    simp only [FluxDomain.negD] at hfin ⊢
    cases hv : a.valid
    · simp [hv, invalidBox] at hfin
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      simp only [MicroInterval.valid, Bool.and_eq_true, decide_eq_true_eq] at hv
      have ⟨hf, hl, hu⟩ := h hv.1
      exact ⟨hf, by omega, by omega⟩
  sqrt_sound {c a} h := by
    intro hfin
    simp only [FluxDomain.sqrtD] at hfin ⊢
    by_cases hv : a.valid = true ∧ 0 ≤ a.lo
    · have hlt : ¬ a.lo < 0 := by omega
      simp only [hv.1, hlt, Bool.not_true, decide_false, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
      have hv1 := hv.1
      simp only [MicroInterval.valid, Bool.and_eq_true, decide_eq_true_eq] at hv1
      have ⟨hf, hl, hu⟩ := h hv1.1
      have hcn : ¬ c.val < 0 := by omega
      simp only [hf, hcn, Bool.not_true, decide_false, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
      exact ⟨trivial, microSqrt_mono hl, by have := microSqrt_mono hu; omega⟩
    · have hbad : (!a.valid || decide (a.lo < 0)) = true := by
        cases ha : a.valid <;> simp_all <;> omega
      simp [hbad, invalidBox] at hfin
  rsqrt_sound {c a} h := by
    intro hfin
    simp only [FluxDomain.rsqrtD] at hfin ⊢
    by_cases hv : a.valid = true ∧ 0 < a.lo
    · have hle0 : ¬ a.lo ≤ 0 := by omega
      simp only [hv.1, hle0, Bool.not_true, decide_false, Bool.or_self, Bool.false_eq_true, ↓reduceIte] at hfin ⊢
      by_cases hs : (microSqrt a.lo == 0 || microSqrt a.hi == 0) = true
      · simp [hs, invalidBox] at hfin
      · simp only [hs]
        have hv1 := hv.1
        simp only [MicroInterval.valid, Bool.and_eq_true, decide_eq_true_eq] at hv1
        have ⟨hf, hl, hu⟩ := h hv1.1
        have hsLoPos : 0 < microSqrt a.lo := by
          have hnn : 0 ≤ microSqrt a.lo := by
            unfold microSqrt; simp only [hle0, ↓reduceIte]; exact Int.natCast_nonneg _
          have hne : microSqrt a.lo ≠ 0 := by
            intro heq; simp [heq] at hs
          omega
        have hsc1 : microSqrt a.lo ≤ microSqrt c.val := microSqrt_mono hl
        have hsc2 : microSqrt c.val ≤ microSqrt a.hi := microSqrt_mono hu
        have hscPos : 0 < microSqrt c.val := by omega
        have hcn : ¬ c.val ≤ 0 := by omega
        have hsnz : (microSqrt c.val == 0) = false := by simp; omega
        simp only [hf, hcn, hsnz, Bool.not_true, decide_false, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
        have h1 : Int.tdiv (Int.ofNat microScale * Int.ofNat microScale) (microSqrt a.hi + 1) ≤
                  Int.tdiv (Int.ofNat microScale * Int.ofNat microScale) (microSqrt c.val) :=
          (tdiv_antitone_pos_den hscPos (by omega)).1 (by decide)
        have h2 : Int.tdiv (Int.ofNat microScale * Int.ofNat microScale) (microSqrt c.val) ≤
                  Int.tdiv (Int.ofNat microScale * Int.ofNat microScale) (microSqrt a.lo) :=
          (tdiv_antitone_pos_den hsLoPos hsc1).1 (by decide)
        have hml := microMin_le_left
          (Int.tdiv (Int.ofNat microScale * Int.ofNat microScale) (microSqrt a.hi + 1))
          (Int.tdiv (Int.ofNat microScale * Int.ofNat microScale) (microSqrt a.lo) + 1)
        have hmr := le_microMax_right
          (Int.tdiv (Int.ofNat microScale * Int.ofNat microScale) (microSqrt a.hi + 1))
          (Int.tdiv (Int.ofNat microScale * Int.ofNat microScale) (microSqrt a.lo) + 1)
        exact ⟨trivial, by omega, by omega⟩
    · have hbad : (!a.valid || decide (a.lo ≤ 0)) = true := by
        cases ha : a.valid <;> simp_all <;> omega
      simp [hbad, invalidBox] at hfin
  norm3_sound {cx cy cz ax ay az} hx hy hz := by
    intro hfin
    simp only [FluxDomain.norm3D] at hfin ⊢
    by_cases hv : ax.valid = true ∧ ay.valid = true ∧ az.valid = true
    · simp only [hv.1, hv.2.1, hv.2.2, Bool.not_true, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
      have haxV := ivAbs_valid hv.1
      have hayV := ivAbs_valid hv.2.1
      have hazV := ivAbs_valid hv.2.2
      simp only [MicroInterval.valid, Bool.and_eq_true, decide_eq_true_eq] at haxV hayV hazV
      have ⟨hfx, hlx, hux⟩ := ivAbs_encloses hx haxV.1
      have ⟨hfy, hly, huy⟩ := ivAbs_encloses hy hayV.1
      have ⟨hfz, hlz, huz⟩ := ivAbs_encloses hz hazV.1
      dsimp only at hfx hfy hfz hlx hux hly huy hlz huz
      simp only [hfx, hfy, hfz, Bool.not_true, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
      unfold microAbs at hlx hux hly huy hlz huz
      simp only [Int.ofNat_eq_natCast] at hlx hux hly huy hlz huz
      have hsqLo : (ivAbs ax).lo.toNat * (ivAbs ax).lo.toNat + (ivAbs ay).lo.toNat * (ivAbs ay).lo.toNat +
          (ivAbs az).lo.toNat * (ivAbs az).lo.toNat ≤
          cx.val.natAbs * cx.val.natAbs + cy.val.natAbs * cy.val.natAbs + cz.val.natAbs * cz.val.natAbs := by
        have x1 : (ivAbs ax).lo.toNat ≤ cx.val.natAbs := by omega
        have y1 : (ivAbs ay).lo.toNat ≤ cy.val.natAbs := by omega
        have z1 : (ivAbs az).lo.toNat ≤ cz.val.natAbs := by omega
        exact Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul x1 x1) (Nat.mul_le_mul y1 y1)) (Nat.mul_le_mul z1 z1)
      have hsqHi : cx.val.natAbs * cx.val.natAbs + cy.val.natAbs * cy.val.natAbs + cz.val.natAbs * cz.val.natAbs ≤
          (ivAbs ax).hi.toNat * (ivAbs ax).hi.toNat + (ivAbs ay).hi.toNat * (ivAbs ay).hi.toNat +
          (ivAbs az).hi.toNat * (ivAbs az).hi.toNat := by
        have x2 : cx.val.natAbs ≤ (ivAbs ax).hi.toNat := by omega
        have y2 : cy.val.natAbs ≤ (ivAbs ay).hi.toNat := by omega
        have z2 : cz.val.natAbs ≤ (ivAbs az).hi.toNat := by omega
        exact Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul x2 x2) (Nat.mul_le_mul y2 y2)) (Nat.mul_le_mul z2 z2)
      exact ⟨trivial, Int.ofNat_le.mpr (fastIsqrt_mono hsqLo),
             by have := Int.ofNat_le.mpr (fastIsqrt_mono hsqHi); simp only [Int.ofNat_eq_natCast] at *; omega⟩
    · have hbad : (!ax.valid || !ay.valid || !az.valid) = true := by
        cases h1 : ax.valid <;> cases h2 : ay.valid <;> cases h3 : az.valid <;> simp_all
      simp [hbad, invalidBox] at hfin
  smin_sound {c1 c2 a1 a2} k h1 h2 := by
    intro hfin
    simp only [FluxDomain.sminD] at hfin ⊢
    by_cases hv : a1.valid = true ∧ a2.valid = true
    · simp only [hv.1, hv.2, Bool.not_true, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
      have hv1 := hv.1; have hv2 := hv.2
      simp only [MicroInterval.valid, Bool.and_eq_true, decide_eq_true_eq] at hv1 hv2
      have ⟨hf1, hl1, hu1⟩ := h1 hv1.1
      have ⟨hf2, hl2, hu2⟩ := h2 hv2.1
      let kv := microMax (microAbs (decodeF12Micro k)) 20000
      have hkv : 20000 ≤ kv := le_microMax_right _ _
      let diff := microAbs (c1.val - c2.val)
      have hdiff0 : 0 ≤ diff := Int.natCast_nonneg _
      let h := if kv > diff then Int.tdiv ((kv - diff) * Int.ofNat microScale) kv else 0
      have hh0 : 0 ≤ h := by
        show 0 ≤ (if kv > diff then Int.tdiv ((kv - diff) * Int.ofNat microScale) kv else 0)
        split
        · exact Int.tdiv_nonneg (Int.mul_nonneg (by omega) (by decide)) (by omega)
        · omega
      have hh1 : h ≤ Int.ofNat microScale := by
        show (if kv > diff then Int.tdiv ((kv - diff) * Int.ofNat microScale) kv else 0) ≤ Int.ofNat microScale
        split
        · have hle : (kv - diff) * Int.ofNat microScale ≤ kv * Int.ofNat microScale :=
            Int.mul_le_mul_of_nonneg_right (by omega) (by decide)
          have ht := Int.tdiv_le_tdiv (by omega : 0 < kv) hle
          have hc : Int.tdiv (kv * Int.ofNat microScale) kv = Int.ofNat microScale :=
            Int.mul_tdiv_cancel_left (Int.ofNat microScale) (by omega)
          omega
        · decide
      have hhh0 : 0 ≤ microMulExact h h := Int.tdiv_nonneg (Int.mul_nonneg hh0 hh0) (by decide)
      have hhh1 : microMulExact h h ≤ Int.ofNat microScale := by
        have hle : h * h ≤ Int.ofNat microScale * Int.ofNat microScale :=
          Int.mul_le_mul hh1 hh1 hh0 (by decide)
        have ht := Int.tdiv_le_tdiv (by decide : (0 : Int) < Int.ofNat microScale) hle
        have hc : Int.tdiv (Int.ofNat microScale * Int.ofNat microScale) (Int.ofNat microScale) = Int.ofNat microScale :=
          Int.mul_tdiv_cancel_left (Int.ofNat microScale) (by decide)
        exact Int.le_trans ht (by rw [hc]; exact Int.le_refl _)
      have hhk0 : 0 ≤ microMulExact (microMulExact h h) kv :=
        Int.tdiv_nonneg (Int.mul_nonneg hhh0 (by omega)) (by decide)
      have hhk1 : microMulExact (microMulExact h h) kv ≤ kv := by
        have hle : microMulExact h h * kv ≤ Int.ofNat microScale * kv :=
          Int.mul_le_mul_of_nonneg_right hhh1 (by omega)
        have ht := Int.tdiv_le_tdiv (by decide : (0 : Int) < Int.ofNat microScale) hle
        have hc : Int.tdiv (Int.ofNat microScale * kv) (Int.ofNat microScale) = kv :=
          Int.mul_tdiv_cancel_left kv (by decide)
        exact Int.le_trans ht (by rw [hc]; exact Int.le_refl _)
      have hbl0 : 0 ≤ Int.tdiv (microMulExact (microMulExact h h) kv) 4 :=
        Int.tdiv_nonneg hhk0 (by omega)
      have hbl1 : Int.tdiv (microMulExact (microMulExact h h) kv) 4 ≤ Int.tdiv kv 4 :=
        Int.tdiv_le_tdiv (by omega : (0 : Int) < 4) hhk1
      have hminLo := microMin_mono hl1 hl2
      have hminHi := microMin_mono hu1 hu2
      refine ⟨by simp [hf1, hf2], ?_, ?_⟩
      · show microMin a1.lo a2.lo - (kv.tdiv 4 + 1) ≤ microMin c1.val c2.val - (microMulExact (microMulExact h h) kv).tdiv 4
        omega
      · show microMin c1.val c2.val - (microMulExact (microMulExact h h) kv).tdiv 4 ≤ microMin a1.hi a2.hi
        omega
    · have hbad : (!a1.valid || !a2.valid) = true := by
        cases ha1 : a1.valid <;> cases ha2 : a2.valid <;> simp_all
      simp [hbad, invalidBox] at hfin
  smax_sound {c1 c2 a1 a2} k h1 h2 := by
    intro hfin
    simp only [FluxDomain.smaxD] at hfin ⊢
    by_cases hv : a1.valid = true ∧ a2.valid = true
    · simp only [hv.1, hv.2, Bool.not_true, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
      have hv1 := hv.1; have hv2 := hv.2
      simp only [MicroInterval.valid, Bool.and_eq_true, decide_eq_true_eq] at hv1 hv2
      have ⟨hf1, hl1, hu1⟩ := h1 hv1.1
      have ⟨hf2, hl2, hu2⟩ := h2 hv2.1
      let kv := microMax (microAbs (decodeF12Micro k)) 20000
      have hkv : 20000 ≤ kv := le_microMax_right _ _
      let diff := microAbs (c1.val - c2.val)
      have hdiff0 : 0 ≤ diff := Int.natCast_nonneg _
      let h := if kv > diff then Int.tdiv ((kv - diff) * Int.ofNat microScale) kv else 0
      have hh0 : 0 ≤ h := by
        show 0 ≤ (if kv > diff then Int.tdiv ((kv - diff) * Int.ofNat microScale) kv else 0)
        split
        · exact Int.tdiv_nonneg (Int.mul_nonneg (by omega) (by decide)) (by omega)
        · omega
      have hh1 : h ≤ Int.ofNat microScale := by
        show (if kv > diff then Int.tdiv ((kv - diff) * Int.ofNat microScale) kv else 0) ≤ Int.ofNat microScale
        split
        · have hle : (kv - diff) * Int.ofNat microScale ≤ kv * Int.ofNat microScale :=
            Int.mul_le_mul_of_nonneg_right (by omega) (by decide)
          have ht := Int.tdiv_le_tdiv (by omega : 0 < kv) hle
          have hc : Int.tdiv (kv * Int.ofNat microScale) kv = Int.ofNat microScale :=
            Int.mul_tdiv_cancel_left (Int.ofNat microScale) (by omega)
          omega
        · decide
      have hhh0 : 0 ≤ microMulExact h h := Int.tdiv_nonneg (Int.mul_nonneg hh0 hh0) (by decide)
      have hhh1 : microMulExact h h ≤ Int.ofNat microScale := by
        have hle : h * h ≤ Int.ofNat microScale * Int.ofNat microScale :=
          Int.mul_le_mul hh1 hh1 hh0 (by decide)
        have ht := Int.tdiv_le_tdiv (by decide : (0 : Int) < Int.ofNat microScale) hle
        have hc : Int.tdiv (Int.ofNat microScale * Int.ofNat microScale) (Int.ofNat microScale) = Int.ofNat microScale :=
          Int.mul_tdiv_cancel_left (Int.ofNat microScale) (by decide)
        exact Int.le_trans ht (by rw [hc]; exact Int.le_refl _)
      have hhk0 : 0 ≤ microMulExact (microMulExact h h) kv :=
        Int.tdiv_nonneg (Int.mul_nonneg hhh0 (by omega)) (by decide)
      have hhk1 : microMulExact (microMulExact h h) kv ≤ kv := by
        have hle : microMulExact h h * kv ≤ Int.ofNat microScale * kv :=
          Int.mul_le_mul_of_nonneg_right hhh1 (by omega)
        have ht := Int.tdiv_le_tdiv (by decide : (0 : Int) < Int.ofNat microScale) hle
        have hc : Int.tdiv (Int.ofNat microScale * kv) (Int.ofNat microScale) = kv :=
          Int.mul_tdiv_cancel_left kv (by decide)
        exact Int.le_trans ht (by rw [hc]; exact Int.le_refl _)
      have hbl0 : 0 ≤ Int.tdiv (microMulExact (microMulExact h h) kv) 4 :=
        Int.tdiv_nonneg hhk0 (by omega)
      have hbl1 : Int.tdiv (microMulExact (microMulExact h h) kv) 4 ≤ Int.tdiv kv 4 :=
        Int.tdiv_le_tdiv (by omega : (0 : Int) < 4) hhk1
      have hmaxLo := microMax_mono hl1 hl2
      have hmaxHi := microMax_mono hu1 hu2
      refine ⟨by simp [hf1, hf2], ?_, ?_⟩
      · show microMax a1.lo a2.lo ≤ microMax c1.val c2.val + (microMulExact (microMulExact h h) kv).tdiv 4
        omega
      · show microMax c1.val c2.val + (microMulExact (microMulExact h h) kv).tdiv 4 ≤ microMax a1.hi a2.hi + (kv.tdiv 4 + 1)
        omega
    · have hbad : (!a1.valid || !a2.valid) = true := by
        cases ha1 : a1.valid <;> cases ha2 : a2.valid <;> simp_all
      simp [hbad, invalidBox] at hfin
  polarWave_sound {cx cz ax az} rIn rOut freq hx hz := by
    intro hfin
    simp only [FluxDomain.polarWaveD] at hfin ⊢
    by_cases hv : ax.valid = true ∧ az.valid = true
    · simp only [hv.1, hv.2, Bool.not_true, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
      have hv1 := hv.1; have hv2 := hv.2
      simp only [MicroInterval.valid, Bool.and_eq_true, decide_eq_true_eq] at hv1 hv2
      have ⟨hfx, _, _⟩ := hx hv1.1
      have ⟨hfz, _, _⟩ := hz hv2.1
      simp only [hfx, hfz, Bool.not_true, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
      let r := Int.ofNat (fastIsqrt (cx.val.natAbs * cx.val.natAbs + cz.val.natAbs * cz.val.natAbs))
      let lo := microMax 0 (decodeF12Micro rIn)
      let hi := microMax (lo + 1000) (decodeF12Micro rOut)
      have hhi : lo + 1000 ≤ hi := le_microMax_left _ _
      let damp := if r ≤ lo then 0 else if r ≥ hi then Int.ofNat microScale else Int.tdiv ((r - lo) * Int.ofNat microScale) (hi - lo)
      have hd0 : 0 ≤ damp := by
        show 0 ≤ (if r ≤ lo then 0 else if r ≥ hi then Int.ofNat microScale else Int.tdiv ((r - lo) * Int.ofNat microScale) (hi - lo))
        split
        · omega
        · split
          · decide
          · exact Int.tdiv_nonneg (Int.mul_nonneg (by omega) (by decide)) (by omega)
      have hd1 : damp ≤ Int.ofNat microScale := by
        show (if r ≤ lo then 0 else if r ≥ hi then Int.ofNat microScale else Int.tdiv ((r - lo) * Int.ofNat microScale) (hi - lo)) ≤ Int.ofNat microScale
        split
        · decide
        · split
          · exact Int.le_refl _
          · have hle : (r - lo) * Int.ofNat microScale ≤ (hi - lo) * Int.ofNat microScale :=
              Int.mul_le_mul_of_nonneg_right (by omega) (by decide)
            have ht := Int.tdiv_le_tdiv (by omega : 0 < hi - lo) hle
            have hc : Int.tdiv ((hi - lo) * Int.ofNat microScale) (hi - lo) = Int.ofNat microScale :=
              Int.mul_tdiv_cancel_left (Int.ofNat microScale) (by omega)
            omega
      let f := microMax (Int.ofNat microScale) (microAbs (decodeF12Micro freq))
      let wave := microSinPeriodic (microMulExact r f)
      have ⟨hwl, hwu⟩ := microSinPeriodic_bounds (microMulExact r f)
      have hdw_lo : -(Int.ofNat microScale) ≤ microMulExact damp wave := by
        have hle : -(Int.ofNat microScale * Int.ofNat microScale) ≤ damp * wave := by
          have a : -(Int.ofNat microScale) * damp ≤ wave * damp := Int.mul_le_mul_of_nonneg_right hwl hd0
          have b : -(Int.ofNat microScale * Int.ofNat microScale) ≤ -(Int.ofNat microScale) * damp := by
            have := Int.mul_le_mul_of_nonneg_left hd1 (by decide : (0 : Int) ≤ Int.ofNat microScale)
            have hneg : -(Int.ofNat microScale) * damp = -(Int.ofNat microScale * damp) := Int.neg_mul _ _
            omega
          rw [Int.mul_comm wave damp] at a; omega
        have ht := Int.tdiv_le_tdiv (by decide : (0 : Int) < Int.ofNat microScale) hle
        have hc : Int.tdiv (-(Int.ofNat microScale * Int.ofNat microScale)) (Int.ofNat microScale) = -(Int.ofNat microScale) := by decide
        exact Int.le_trans (by rw [hc]; exact Int.le_refl _) ht
      have hdw_hi : microMulExact damp wave ≤ Int.ofNat microScale := by
        have hle : damp * wave ≤ Int.ofNat microScale * Int.ofNat microScale := by
          have a : damp * wave ≤ damp * Int.ofNat microScale := Int.mul_le_mul_of_nonneg_left hwu hd0
          have b : damp * Int.ofNat microScale ≤ Int.ofNat microScale * Int.ofNat microScale :=
            Int.mul_le_mul_of_nonneg_right hd1 (by decide)
          omega
        have ht := Int.tdiv_le_tdiv (by decide : (0 : Int) < Int.ofNat microScale) hle
        have hc : Int.tdiv (Int.ofNat microScale * Int.ofNat microScale) (Int.ofNat microScale) = Int.ofNat microScale := by decide
        exact Int.le_trans ht (by rw [hc]; exact Int.le_refl _)
      have hq1 := Int.tdiv_le_tdiv (by omega : (0 : Int) < 4) hdw_lo
      have hq2 := Int.tdiv_le_tdiv (by omega : (0 : Int) < 4) hdw_hi
      have hql : Int.tdiv (-(Int.ofNat microScale)) 4 = -250000 := by decide
      have hqu : Int.tdiv (Int.ofNat microScale) 4 = 250000 := by decide
      have hS4 : Int.ofNat microScale / 4 = 250000 := by decide
      refine ⟨trivial, ?_, ?_⟩
      · show -(Int.ofNat microScale / 4) - 1 ≤ (microMulExact damp wave).tdiv 4; omega
      · show (microMulExact damp wave).tdiv 4 ≤ Int.ofNat microScale / 4 + 1; omega
    · have hbad : (!ax.valid || !az.valid) = true := by
        cases h1 : ax.valid <;> cases h2 : az.valid <;> simp_all
      simp [hbad, invalidBox] at hfin
  floor_sound {c a} h := by
    intro hfin
    simp only [FluxDomain.floorD] at hfin ⊢
    cases hv : a.valid
    · simp [hv, invalidBox] at hfin
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      simp only [MicroInterval.valid, Bool.and_eq_true, decide_eq_true_eq] at hv
      have ⟨hf, hl, hu⟩ := h hv.1
      have h1 := Int.ediv_le_ediv (by decide : (0 : Int) < Int.ofNat microScale) hl
      have h2 := Int.ediv_le_ediv (by decide : (0 : Int) < Int.ofNat microScale) hu
      exact ⟨hf, Int.mul_le_mul_of_nonneg_right h1 (by decide), Int.mul_le_mul_of_nonneg_right h2 (by decide)⟩
  fract_sound {c a} h := by
    intro hfin
    simp only [FluxDomain.fractD] at hfin ⊢
    cases hv : a.valid
    · simp [hv, invalidBox] at hfin
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      simp only [MicroInterval.valid, Bool.and_eq_true, decide_eq_true_eq] at hv
      have ⟨hf, _, _⟩ := h hv.1
      have h0 := Int.emod_nonneg c.val (b := Int.ofNat microScale) (by decide)
      have h1 := Int.emod_lt_of_pos c.val (b := Int.ofNat microScale) (by decide)
      exact ⟨hf, h0, Int.le_of_lt h1⟩
  select_sound {cc ct ce ac at_ ae} hc ht he := by
    intro hfin
    simp only [FluxDomain.selectD] at hfin ⊢
    cases hcv : ac.valid
    · simp [hcv, invalidBox] at hfin
    · simp only [hcv, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hfin ⊢
      simp only [MicroInterval.valid, Bool.and_eq_true, decide_eq_true_eq] at hcv
      have ⟨hfc, hlc, huc⟩ := hc hcv.1
      simp only [hfc, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      by_cases hpos : ac.lo ≥ 0
      · simp only [hpos, ↓reduceIte] at hfin ⊢
        have hcpos : cc.val ≥ 0 := by omega
        simp only [hcpos, ↓reduceIte]
        exact ht hfin
      · simp only [hpos, ↓reduceIte] at hfin ⊢
        by_cases hneg : ac.hi < 0
        · simp only [hneg, ↓reduceIte] at hfin ⊢
          have hcn : ¬ cc.val ≥ 0 := by omega
          simp only [hcn, ↓reduceIte]
          exact he hfin
        · simp only [hneg, ↓reduceIte] at hfin ⊢
          by_cases hte : at_.valid = true ∧ ae.valid = true
          · simp only [hte.1, hte.2, Bool.not_true, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
            have htV := hte.1; have heV := hte.2
            simp only [MicroInterval.valid, Bool.and_eq_true, decide_eq_true_eq] at htV heV
            have ⟨hft, hlt, hut⟩ := ht htV.1
            have ⟨hfe, hle, hue⟩ := he heV.1
            by_cases hcc : cc.val ≥ 0
            · simp only [hcc, ↓reduceIte]
              exact ⟨hft, Int.le_trans (microMin_le_left _ _) hlt, Int.le_trans hut (le_microMax_left _ _)⟩
            · simp only [hcc, ↓reduceIte]
              exact ⟨hfe, Int.le_trans (microMin_le_right _ _) hle, Int.le_trans hue (le_microMax_right _ _)⟩
          · have hbad : (!at_.valid || !ae.valid) = true := by
              cases h1 : at_.valid <;> cases h2 : ae.valid <;> simp_all
            simp [hbad, invalidBox] at hfin
  sin_sound {c a} h := by
    intro hfin
    simp only [FluxDomain.sinD] at hfin ⊢
    cases hv : a.valid
    · simp [hv, invalidBox] at hfin
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      simp only [MicroInterval.valid, Bool.and_eq_true, decide_eq_true_eq] at hv
      have ⟨hf, _, _⟩ := h hv.1
      simp only [hf, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      have ⟨hl, hu⟩ := microSinPeriodic_bounds c.val
      exact ⟨trivial, hl, hu⟩
  cos_sound {c a} h := by
    intro hfin
    simp only [FluxDomain.cosD] at hfin ⊢
    cases hv : a.valid
    · simp [hv, invalidBox] at hfin
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      simp only [MicroInterval.valid, Bool.and_eq_true, decide_eq_true_eq] at hv
      have ⟨hf, _, _⟩ := h hv.1
      simp only [hf, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      have ⟨hl, hu⟩ := microSinPeriodic_bounds (c.val + 1570796)
      exact ⟨trivial, hl, hu⟩
  exp2_sound {c a} h := by
    intro hfin
    simp only [FluxDomain.exp2D] at hfin ⊢
    by_cases hv : a.valid = true ∧ a.hi ≤ 20000000 ∧ -20000000 ≤ a.lo
    · have h1 : ¬ a.hi > 20000000 := by omega
      have h2 : ¬ a.lo < -20000000 := by omega
      simp only [hv.1, h1, h2, Bool.not_true, decide_false, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
      have hv1 := hv.1
      simp only [MicroInterval.valid, Bool.and_eq_true, decide_eq_true_eq] at hv1
      have ⟨hf, hl, hu⟩ := h hv1.1
      have hc1 : ¬ c.val > 20000000 := by omega
      have hc2 : ¬ c.val < -20000000 := by omega
      simp only [hf, hc1, hc2, Bool.not_true, decide_false, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
      exact ⟨trivial, microExp2_mono hl, by have := microExp2_mono hu; omega⟩
    · have hbad : (!a.valid || decide (a.hi > 20000000) || decide (a.lo < -20000000)) = true := by
        cases ha : a.valid <;> simp_all <;> omega
      simp [hbad, invalidBox] at hfin
  log2_sound {c a} h := by
    intro hfin
    simp only [FluxDomain.log2D] at hfin ⊢
    by_cases hv : a.valid = true ∧ 0 < a.lo
    · have hle : ¬ a.lo ≤ 0 := by omega
      simp only [hv.1, hle, Bool.not_true, decide_false, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
      have hv1 := hv.1
      simp only [MicroInterval.valid, Bool.and_eq_true, decide_eq_true_eq] at hv1
      have ⟨hf, hl, hu⟩ := h hv1.1
      have hcle : ¬ c.val ≤ 0 := by omega
      simp only [hf, hcle, Bool.not_true, decide_false, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
      unfold microLog2
      simp only [hle, hcle, show ¬ a.hi ≤ 0 by omega, ↓reduceIte]
      have hlg1 : Nat.log2 a.lo.toNat ≤ Nat.log2 c.val.toNat := nat_log2_mono _ _ (by omega)
      have hlg2 : Nat.log2 c.val.toNat ≤ Nat.log2 a.hi.toNat := nat_log2_mono _ _ (by omega)
      have hlg1I : Int.ofNat (Nat.log2 a.lo.toNat) ≤ Int.ofNat (Nat.log2 c.val.toNat) := Int.ofNat_le.mpr hlg1
      have hlg2I : Int.ofNat (Nat.log2 c.val.toNat) ≤ Int.ofNat (Nat.log2 a.hi.toNat) := Int.ofNat_le.mpr hlg2
      have hm1 : (Int.ofNat (Nat.log2 a.lo.toNat) - 20) * Int.ofNat microScale ≤
                 (Int.ofNat (Nat.log2 c.val.toNat) - 20) * Int.ofNat microScale :=
        Int.mul_le_mul_of_nonneg_right (by omega) (by decide)
      have hm2 : (Int.ofNat (Nat.log2 c.val.toNat) - 20) * Int.ofNat microScale ≤
                 (Int.ofNat (Nat.log2 a.hi.toNat) - 20) * Int.ofNat microScale :=
        Int.mul_le_mul_of_nonneg_right (by omega) (by decide)
      have hS_pos : (0 : Int) ≤ Int.ofNat microScale := by decide
      exact ⟨trivial, by omega, by omega⟩
    · have hbad : (!a.valid || decide (a.lo ≤ 0)) = true := by
        cases ha : a.valid <;> simp_all <;> omega
      simp [hbad, invalidBox] at hfin
  fma_sound {c1 c2 c3 a1 a2 a3} h1 h2 h3 := by
    intro hfin
    simp only [FluxDomain.fmaD] at hfin ⊢
    by_cases hv : (ivMul a1 a2).valid = true ∧ a3.valid = true
    · simp only [hv.1, hv.2, Bool.not_true, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
      have hmv := hv.1; have hv3 := hv.2
      simp only [MicroInterval.valid, Bool.and_eq_true, decide_eq_true_eq] at hmv hv3
      have ⟨hfm, hlm, hum⟩ := ivMul_encloses h1 h2 hmv.1
      dsimp only at hfm hlm hum
      have ⟨hf3, hl3, hu3⟩ := h3 hv3.1
      exact ⟨by simp only [Bool.and_eq_true] at hfm; simp [hfm.1, hfm.2, hf3], by omega, by omega⟩
    · have hbad : (!(ivMul a1 a2).valid || !a3.valid) = true := by
        cases hm : (ivMul a1 a2).valid <;> cases ha3 : a3.valid <;> simp_all
      simp [hbad, invalidBox] at hfin
  swiz_sound _ h := h

-- ---- Finiteness Preservation on Total Expressions (`totalBoxFinite`) ----

theorem evalFluxDomainBox_total_valid (envA : Nat → MicroInterval) (henv : ∀ i, (envA i).valid = true) :
    ∀ e : FluxDomainExpr, e.isTotalFinite = true →
      (@evalFluxDomainExpr MicroInterval instFluxDomainMicroInterval envA e).valid = true
  | .var i, _ => henv i
  | .zero, _ => by simp [evalFluxDomainExpr, FluxDomain.zero, MicroInterval.valid]
  | .constF12 imm, h => by
    simp only [FluxDomainExpr.isTotalFinite] at h
    simp [evalFluxDomainExpr, FluxDomain.constF12, h, MicroInterval.valid]
  | .add a b, h => by
    simp only [FluxDomainExpr.isTotalFinite, Bool.and_eq_true] at h
    have ha := evalFluxDomainBox_total_valid envA henv a h.1
    have hb := evalFluxDomainBox_total_valid envA henv b h.2
    simp only [evalFluxDomainExpr, FluxDomain.add, ha, hb, Bool.not_true, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
    simp only [MicroInterval.valid, Bool.and_eq_true, decide_eq_true_eq] at ha hb ⊢
    exact ⟨trivial, by omega⟩
  | .sub a b, h => by
    simp only [FluxDomainExpr.isTotalFinite, Bool.and_eq_true] at h
    have ha := evalFluxDomainBox_total_valid envA henv a h.1
    have hb := evalFluxDomainBox_total_valid envA henv b h.2
    simp only [evalFluxDomainExpr, FluxDomain.sub, ha, hb, Bool.not_true, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
    simp only [MicroInterval.valid, Bool.and_eq_true, decide_eq_true_eq] at ha hb ⊢
    exact ⟨trivial, by omega⟩
  | .mul a b, h => by
    simp only [FluxDomainExpr.isTotalFinite, Bool.and_eq_true] at h
    exact ivMul_valid (evalFluxDomainBox_total_valid envA henv a h.1)
                      (evalFluxDomainBox_total_valid envA henv b h.2)
  | .minE a b, h => by
    simp only [FluxDomainExpr.isTotalFinite, Bool.and_eq_true] at h
    have ha := evalFluxDomainBox_total_valid envA henv a h.1
    have hb := evalFluxDomainBox_total_valid envA henv b h.2
    simp only [evalFluxDomainExpr, FluxDomain.minD, ha, hb, Bool.not_true, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
    simp only [MicroInterval.valid, Bool.and_eq_true, decide_eq_true_eq] at ha hb ⊢
    exact ⟨trivial, microMin_mono ha.2 hb.2⟩
  | .maxE a b, h => by
    simp only [FluxDomainExpr.isTotalFinite, Bool.and_eq_true] at h
    have ha := evalFluxDomainBox_total_valid envA henv a h.1
    have hb := evalFluxDomainBox_total_valid envA henv b h.2
    simp only [evalFluxDomainExpr, FluxDomain.maxD, ha, hb, Bool.not_true, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
    simp only [MicroInterval.valid, Bool.and_eq_true, decide_eq_true_eq] at ha hb ⊢
    exact ⟨trivial, microMax_mono ha.2 hb.2⟩
  | .absE a, h => ivAbs_valid (evalFluxDomainBox_total_valid envA henv a h)
  | .negE a, h => by
    have ha := evalFluxDomainBox_total_valid envA henv a h
    simp only [evalFluxDomainExpr, FluxDomain.negD, ha, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    simp only [MicroInterval.valid, Bool.and_eq_true, decide_eq_true_eq] at ha ⊢
    exact ⟨trivial, by omega⟩
  | .norm3E x y z, h => by
    simp only [FluxDomainExpr.isTotalFinite, Bool.and_eq_true] at h
    have hx := evalFluxDomainBox_total_valid envA henv x h.1.1
    have hy := evalFluxDomainBox_total_valid envA henv y h.1.2
    have hz := evalFluxDomainBox_total_valid envA henv z h.2
    have hax := ivAbs_valid hx; have hay := ivAbs_valid hy; have haz := ivAbs_valid hz
    simp only [evalFluxDomainExpr, FluxDomain.norm3D, hx, hy, hz, Bool.not_true, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
    simp only [MicroInterval.valid, Bool.and_eq_true, decide_eq_true_eq] at hax hay haz ⊢
    refine ⟨trivial, ?_⟩
    have x1 : (ivAbs (evalFluxDomainExpr envA x)).lo.toNat ≤ (ivAbs (evalFluxDomainExpr envA x)).hi.toNat := by omega
    have y1 : (ivAbs (evalFluxDomainExpr envA y)).lo.toNat ≤ (ivAbs (evalFluxDomainExpr envA y)).hi.toNat := by omega
    have z1 : (ivAbs (evalFluxDomainExpr envA z)).lo.toNat ≤ (ivAbs (evalFluxDomainExpr envA z)).hi.toNat := by omega
    have hsq := Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul x1 x1) (Nat.mul_le_mul y1 y1)) (Nat.mul_le_mul z1 z1)
    have hle := Int.ofNat_le.mpr (fastIsqrt_mono hsq)
    simp only [Int.ofNat_eq_natCast] at hle ⊢
    omega
  | .sminE a b k, h => by
    simp only [FluxDomainExpr.isTotalFinite, Bool.and_eq_true] at h
    have ha := evalFluxDomainBox_total_valid envA henv a h.1
    have hb := evalFluxDomainBox_total_valid envA henv b h.2
    simp only [evalFluxDomainExpr, FluxDomain.sminD, ha, hb, Bool.not_true, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
    simp only [MicroInterval.valid, Bool.and_eq_true, decide_eq_true_eq] at ha hb ⊢
    have hkv : 20000 ≤ microMax (microAbs (decodeF12Micro k)) 20000 := le_microMax_right _ _
    have hbl : 0 ≤ Int.tdiv (microMax (microAbs (decodeF12Micro k)) 20000) 4 := Int.tdiv_nonneg (by omega) (by omega)
    have hm := microMin_mono ha.2 hb.2
    exact ⟨trivial, by omega⟩
  | .smaxE a b k, h => by
    simp only [FluxDomainExpr.isTotalFinite, Bool.and_eq_true] at h
    have ha := evalFluxDomainBox_total_valid envA henv a h.1
    have hb := evalFluxDomainBox_total_valid envA henv b h.2
    simp only [evalFluxDomainExpr, FluxDomain.smaxD, ha, hb, Bool.not_true, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
    simp only [MicroInterval.valid, Bool.and_eq_true, decide_eq_true_eq] at ha hb ⊢
    have hkv : 20000 ≤ microMax (microAbs (decodeF12Micro k)) 20000 := le_microMax_right _ _
    have hbl : 0 ≤ Int.tdiv (microMax (microAbs (decodeF12Micro k)) 20000) 4 := Int.tdiv_nonneg (by omega) (by omega)
    have hm := microMax_mono ha.2 hb.2
    exact ⟨trivial, by omega⟩
  | .polarWave px pz _ _ _, h => by
    simp only [FluxDomainExpr.isTotalFinite, Bool.and_eq_true] at h
    have hx := evalFluxDomainBox_total_valid envA henv px h.1
    have hz := evalFluxDomainBox_total_valid envA henv pz h.2
    simp only [evalFluxDomainExpr, FluxDomain.polarWaveD, hx, hz, Bool.not_true, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
    decide
  | .floorE a, h => by
    have ha := evalFluxDomainBox_total_valid envA henv a h
    simp only [evalFluxDomainExpr, FluxDomain.floorD, ha, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    simp only [MicroInterval.valid, Bool.and_eq_true, decide_eq_true_eq] at ha ⊢
    exact ⟨trivial, Int.mul_le_mul_of_nonneg_right (Int.ediv_le_ediv (by decide) ha.2) (by decide)⟩
  | .fractE a, h => by
    have ha := evalFluxDomainBox_total_valid envA henv a h
    simp only [evalFluxDomainExpr, FluxDomain.fractD, ha, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    decide
  | .selectE c t e, h => by
    simp only [FluxDomainExpr.isTotalFinite, Bool.and_eq_true] at h
    have hc := evalFluxDomainBox_total_valid envA henv c h.1.1
    have ht := evalFluxDomainBox_total_valid envA henv t h.1.2
    have he := evalFluxDomainBox_total_valid envA henv e h.2
    simp only [evalFluxDomainExpr, FluxDomain.selectD, hc, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    split
    · exact ht
    · split
      · exact he
      · simp only [ht, he, Bool.not_true, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
        simp only [MicroInterval.valid, Bool.and_eq_true, decide_eq_true_eq] at ht he ⊢
        exact ⟨trivial, Int.le_trans (microMin_le_left _ _) (Int.le_trans ht.2 (le_microMax_left _ _))⟩
  | .sinE a, h => by
    have ha := evalFluxDomainBox_total_valid envA henv a h
    simp only [evalFluxDomainExpr, FluxDomain.sinD, ha, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    decide
  | .cosE a, h => by
    have ha := evalFluxDomainBox_total_valid envA henv a h
    simp only [evalFluxDomainExpr, FluxDomain.cosD, ha, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    decide
  | .fmaE a b c, h => by
    simp only [FluxDomainExpr.isTotalFinite, Bool.and_eq_true] at h
    have hab := ivMul_valid (evalFluxDomainBox_total_valid envA henv a h.1.1)
                            (evalFluxDomainBox_total_valid envA henv b h.1.2)
    have hc := evalFluxDomainBox_total_valid envA henv c h.2
    simp only [evalFluxDomainExpr, FluxDomain.fmaD, hab, hc, Bool.not_true, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
    simp only [MicroInterval.valid, Bool.and_eq_true, decide_eq_true_eq] at hab hc ⊢
    exact ⟨trivial, by omega⟩
  | .swizE a _, h => evalFluxDomainBox_total_valid envA henv a h
  | .div _ _, h | .sqrtE _, h | .rsqrtE _, h | .exp2E _, h | .log2E _, h => by
    simp [FluxDomainExpr.isTotalFinite] at h

-- ---- Production Contract Theorem (`VerifiedFluxDomain runtimeFluxDomainImpl`) ----

theorem verifiedFluxDomainRuntime : VerifiedFluxDomain runtimeFluxDomainImpl where
  evalMicroMatches := fun _ _ => rfl
  evalBoxMatches   := fun _ _ => rfl
  totalBoxFinite   := fun envA e henv htot => evalFluxDomainBox_total_valid envA henv e htot
  pointExactAdd    := fun v1 v2 => by
    simp [runtimeFluxDomainImpl, evalFluxDomainBoxRuntime, evalFluxDomainExpr,
          FluxDomain.add, MicroInterval.valid]
  boxEncloses      := fun _ _ e henv => evalFluxDomainExpr_sound microIntervalHom henv e
  obsDet           := fun _ _ _ => ⟨fun _ => rfl, rfl⟩

end Wrela.Proof.Epoch3.FluxDomain
