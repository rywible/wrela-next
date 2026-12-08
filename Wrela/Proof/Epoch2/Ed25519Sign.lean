/-
Pure-Kernel Universal RFC 8032 Ed25519 Sign-Then-Verify Soundness (`Wrela.Proof.Epoch2.Ed25519Sign`).

Pure-Kernel Tier (`0` Mathlib, `0` `bv_decide`, `0` sorry, `0` custom axioms).
Builds on `Wrela.Proof.Epoch2.Ed25519Group` to prove:
1. `myEdRecoverX_correct`: Exact `𝔽_{2^255 - 19}` square-root recovery (`p ≡ 5 mod 8`, Fermat's Little
   Theorem + `√(-1)` branch + odd-`p` parity disambiguation) for EVERY point `P : AffPt` on Edwards25519.
2. `myEdDecodePoint_encode`: Round-trip `edDecodePoint (encodePointList pt) = some (affNorm P)` for
   EVERY extended projective point `pt` representing `P : AffPt`.
3. `ed25519_sign_verify_universal`: For EVERY arbitrary message `msg : List UInt8`, signing with
   the real 252-bit clamped build key `buildEd25519PrivScalar` (`A = a * B ≠ B`, order `L`) and
   per-message deterministic RFC 8032 SHA-512 nonce `r = SHA-512(prefix || msg) mod L` produces a
   canonical 64-byte signature accepted by `Wrela.Spec.Epoch2.CryptoWreel.specEd25519Verify`!
-/

import Wrela.Spec.Epoch2.CryptoWreel
import Wrela.Impl.Crypto.Ed25519
import Wrela.Proof.Epoch2.Ed25519Group

namespace Wrela.Proof.Epoch2.Ed25519Sign

set_option maxRecDepth 8192
set_option exponentiation.threshold 512

open Wrela.Spec.Epoch2.CryptoWreel
open Wrela.Impl.Crypto.Ed25519 (ExtPoint basePoint pointAdd pointMul isSmallOrder encodePointList
  natToLE32List buildEd25519PrivScalar buildEd25519Prefix buildEd25519Pub signWithBuildKeyNonce
  signWithBuildKey encLE32List verifyList)
open Wrela.Proof.Epoch2.Ed25519Group

theorem buildEd25519Pub_valid :
    buildEd25519Pub.length = 32 ∧ buildEd25519Pub ≠ zero32 ∧ buildEd25519Pub ≠ edIdentityPub := by
  decide

private theorem buildEd25519Pub_eq_derived :
    buildEd25519Pub = encodePointList (pointMul buildEd25519PrivScalar basePoint) := by
  decide

private def toEdExt (pt : ExtPoint) : EdExtPoint :=
  { x := pt.x, y := pt.y, z := pt.z, t := pt.t }

private theorem toEdExt_pointMul (k : Nat) (pt : ExtPoint) :
    toEdExt (pointMul k pt) = myEdPointMul k (toEdExt pt) := by
  have hadd : ∀ a b, toEdExt (pointAdd a b) = myEdPointAdd (toEdExt a) (toEdExt b) := fun _ _ => rfl
  have hgo : ∀ f s a b, toEdExt (pointMul.go f s a b) = myEdPointMulGo f s (toEdExt a) (toEdExt b) := by
    intro f; induction f with
    | zero => intro _ _ _; rfl
    | succ f ih =>
      intro s a b; simp only [pointMul.go, myEdPointMulGo]
      by_cases hs : (s == 0) = true
      · simp [hs]
      · simp only [hs, Bool.false_eq_true, ↓reduceIte]
        rw [ih, hadd]
        by_cases ho : (s % 2 == 1) = true
        · simp [ho, hadd]
        · simp [ho]
  exact hgo 260 k pt Wrela.Impl.Crypto.Ed25519.pointZero

private theorem powMod260_correct {a e : Nat} (he : e < 2 ^ 256) :
    powModGo 260 ed25519P (a % ed25519P) e 1 = a ^ e % ed25519P := by
  have hlt : e < 2 ^ 260 := lt_pow_f_of_lt_256 (by decide) he
  rw [powModGo_correct ed25519P 260 (a % ed25519P) e 1 (by decide) hlt, Nat.one_mul]
  have h1 : ∀ k, (a % ed25519P) ^ k % ed25519P = a ^ k % ed25519P := by
    intro k; induction k with
    | zero => simp
    | succ k' ihk => rw [Nat.pow_succ, Nat.pow_succ, Nat.mul_mod, ihk, Nat.mod_mod, ← Nat.mul_mod]
  exact h1 e

private theorem bridge_powMod_go (goF : Nat → Nat → Nat → Nat → Nat)
    (h0 : ∀ b e acc, goF 0 b e acc = acc)
    (hS : ∀ f b e acc, goF (f + 1) b e acc =
      if e == 0 then acc
      else goF f ((b * b) % ed25519P) (e / 2) (if e % 2 == 1 then (acc * b) % ed25519P else acc)) :
    ∀ f b e acc, goF f b e acc = powModGo f ed25519P b e acc := by
  intro f; induction f with
  | zero => exact h0
  | succ f ih =>
    intro b e acc; rw [hS, powModGo]; split
    · rfl
    · exact ih _ _ _

private def fpPow (a : Fp) : Nat → Fp
  | 0 => 1
  | k + 1 => fpPow a k * a

private theorem fpPow_add (a : Fp) (m n : Nat) : fpPow a (m + n) = fpPow a m * fpPow a n := by
  induction n with
  | zero => simp only [Nat.add_zero, fpPow]; grind -lia
  | succ n ih => rw [Nat.add_succ, fpPow, ih, fpPow]; grind -lia

private theorem fpPow_sq (a : Fp) (k : Nat) : fpPow (a * a) k = fpPow a (2 * k) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [fpPow, ih, show 2 * (k + 1) = (2 * k + 1) + 1 by omega, fpPow, fpPow]; grind -lia

private theorem fpOfNat_pow (a : Fp) : ∀ k, fpOfNat (a.val ^ k) = fpPow a k := by
  intro k; induction k with
  | zero => rfl
  | succ k ih =>
    rw [Nat.pow_succ, fpOfNat_mul, ih, fpPow]
    have hval : fpOfNat a.val = a := Fin.ext (Nat.mod_eq_of_lt a.isLt)
    rw [hval]

private theorem fpOfNat_val_eq (a : Fp) : fpOfNat a.val = a :=
  Fin.ext (Nat.mod_eq_of_lt a.isLt)

private theorem edPowMod260_fp (a : Fp) {e : Nat} (he : e < 2 ^ 256) :
    fpOfNat (powModGo 260 ed25519P (a.val % ed25519P) e 1) = fpPow a e := by
  rw [powMod260_correct he, fpOfNat_mod, fpOfNat_pow]

private theorem fp_inv_eq_pow260 (a : Fp) :
    fpOfNat (powModGo 260 ed25519P (a.val % ed25519P) (ed25519P - 2) 1) = fpInv a := by
  rw [powMod260_correct (by decide), fpInv, powMod_correct (by decide) (by decide)]

private def myEdRecoverX (y : Nat) (sign : Bool) : Option Nat :=
  if y ≥ ed25519P then none
  else
    let y2 := (y * y) % ed25519P
    let x2 := (myEdSubP y2 1 * powModGo 260 ed25519P (((myEdD * y2) % ed25519P + 1) % ed25519P % ed25519P) (ed25519P - 2) 1) % ed25519P
    if x2 == 0 then
      if sign then none else some 0
    else
      let x0 := powModGo 260 ed25519P (x2 % ed25519P) ((ed25519P + 3) / 8) 1
      let x1 := if (x0 * x0) % ed25519P != x2 then (x0 * myEdSqrtM1) % ed25519P else x0
      if (x1 * x1) % ed25519P != x2 then none
      else
        let x := if (x1 % 2 == 1) != sign then myEdSubP 0 x1 else x1
        some x

private def myEdDecodePoint (bs : List UInt8) : Option EdExtPoint :=
  if bs.length != 32 then none
  else
    let last := bs.getD 31 0
    let sign := (last &&& 0x80) != 0
    let bs' := bs.take 31 ++ [last &&& 0x7F]
    let y := natFromLEList bs'
    match myEdRecoverX y sign with
    | none => none
    | some x => some { x := x, y := y, z := 1, t := (x * y) % ed25519P }

private theorem myEdRecoverX_correct (P : AffPt) :
    myEdRecoverX P.y.val (P.x.val % 2 == 1) = some P.x.val := by
  have hy_lt : P.y.val < ed25519P := P.y.isLt
  have hden_ne : fpD * (P.y * P.y) + 1 ≠ 0 := by
    intro h0
    by_cases hy0 : P.y = 0
    · rw [hy0] at h0
      have h00 : fpD * ((0 : Fp) * 0) + 1 = 1 := by decide
      rw [h00] at h0
      have h10 : (1 : Fp).val ≠ (0 : Fp).val := by decide
      exact h10 (congrArg Fin.val h0)
    · have hyi := fp_mul_inv hy0
      exact fp_non_square_negD (fpInv P.y) (by grind -lia)
  let x2 := (myEdSubP ((P.y.val * P.y.val) % ed25519P) 1 *
    powModGo 260 ed25519P (((myEdD * ((P.y.val * P.y.val) % ed25519P)) % ed25519P + 1) % ed25519P % ed25519P) (ed25519P - 2) 1) % ed25519P
  have hx2_eq : fpOfNat x2 = P.x * P.x := by
    dsimp only [x2]
    have hpy : fpOfNat P.y.val = P.y := fpOfNat_val_eq P.y
    have hden_val : fpOfNat (((myEdD * ((P.y.val * P.y.val) % ed25519P)) % ed25519P + 1) % ed25519P) =
        fpD * (P.y * P.y) + 1 := by
      simp only [fpOfNat_mod, fpOfNat_add, fpOfNat_mul, hpy]; rfl
    have hden_nat : (((myEdD * ((P.y.val * P.y.val) % ed25519P)) % ed25519P + 1) % ed25519P) =
        (fpD * (P.y * P.y) + 1).val := by
      rw [← hden_val]; exact (Nat.mod_eq_of_lt (Nat.mod_lt _ (by decide))).symm
    rw [fpOfNat_mod, fpOfNat_mul, myEdSubP, fpOfNat_subP, fpOfNat_mod, fpOfNat_mul, hpy, hden_nat, fp_inv_eq_pow260]
    have hinv := fp_mul_inv hden_ne
    have hon := P.onCurve
    have h1 : fpOfNat 1 = (1 : Fp) := rfl
    rw [h1]; grind -lia
  have hx2_lt : x2 < ed25519P := Nat.mod_lt _ (by decide)
  unfold myEdRecoverX
  simp only [Nat.not_le.mpr hy_lt, ↓reduceIte]
  change (if x2 == 0 then if (P.x.val % 2 == 1) then none else some 0
    else
      let x0 := powModGo 260 ed25519P (x2 % ed25519P) ((ed25519P + 3) / 8) 1
      let x1 := if (x0 * x0) % ed25519P != x2 then (x0 * myEdSqrtM1) % ed25519P else x0
      if (x1 * x1) % ed25519P != x2 then none
      else
        let x := if (x1 % 2 == 1) != (P.x.val % 2 == 1) then myEdSubP 0 x1 else x1
        some x) = some P.x.val
  by_cases hx0 : P.x = 0
  · have hxval : P.x.val = 0 := congrArg Fin.val hx0
    have hx2_0 : x2 = 0 := by
      have h0 : fpOfNat x2 = (0 : Fp) := by rw [hx2_eq, hx0]; decide
      have := congrArg Fin.val h0
      simpa [fpOfNat, Nat.mod_eq_of_lt hx2_lt] using this
    simp [hxval, hx2_0]
  · have hx2_ne0 : x2 ≠ 0 := by
      intro h0
      have : P.x * P.x = 0 := by rw [← hx2_eq, h0]; rfl
      rcases fp_mul_eq_zero this with h | h <;> exact hx0 h
    have hx2_beq : (x2 == 0) = false := beq_false_of_ne hx2_ne0
    simp only [hx2_beq, Bool.false_eq_true, ↓reduceIte]
    let x0 := powModGo 260 ed25519P (x2 % ed25519P) ((ed25519P + 3) / 8) 1
    have hx0_fp : fpOfNat x0 = fpPow (P.x * P.x) ((ed25519P + 3) / 8) := by
      have hnat : x2 = (P.x * P.x).val := by
        have := congrArg Fin.val hx2_eq
        simpa [fpOfNat, Nat.mod_eq_of_lt hx2_lt] using this
      dsimp only [x0]; rw [hnat]; exact edPowMod260_fp (P.x * P.x) (by decide)
    have hfermat : fpPow P.x (ed25519P - 1) = (1 : Fp) := by
      have hmod : P.x.val % ed25519P ≠ 0 := by
        rw [Nat.mod_eq_of_lt P.x.isLt]; intro h0; exact hx0 (Fin.ext h0)
      have hf := fermat_little ed25519P_prime hmod
      have h1v : (1 : Fp).val = 1 := by decide
      rw [← fpOfNat_pow]; apply Fin.ext; rw [h1v]; exact hf
    have hu_sq : fpPow P.x ((ed25519P - 1) / 2) * fpPow P.x ((ed25519P - 1) / 2) = (1 : Fp) := by
      have hsum : (ed25519P - 1) / 2 + (ed25519P - 1) / 2 = ed25519P - 1 := by decide
      exact (fpPow_add P.x _ _).symm.trans ((congrArg (fpPow P.x) hsum).trans hfermat)
    have hx0_sq : fpOfNat x0 * fpOfNat x0 = (P.x * P.x) * fpPow P.x ((ed25519P - 1) / 2) := by
      have h1 : (ed25519P + 3) / 8 + (ed25519P + 3) / 8 = (ed25519P + 3) / 4 := by decide
      have h2 : 2 * ((ed25519P + 3) / 4) = 2 + (ed25519P - 1) / 2 := by decide
      have hsq2 : fpPow P.x 2 = P.x * P.x := by simp only [fpPow]; grind -lia
      calc fpOfNat x0 * fpOfNat x0
        _ = fpPow (P.x * P.x) ((ed25519P + 3) / 8) * fpPow (P.x * P.x) ((ed25519P + 3) / 8) := by rw [hx0_fp]
        _ = fpPow (P.x * P.x) ((ed25519P + 3) / 8 + (ed25519P + 3) / 8) := (fpPow_add _ _ _).symm
        _ = fpPow (P.x * P.x) ((ed25519P + 3) / 4) := congrArg (fpPow (P.x * P.x)) h1
        _ = fpPow P.x (2 * ((ed25519P + 3) / 4)) := fpPow_sq P.x _
        _ = fpPow P.x (2 + (ed25519P - 1) / 2) := congrArg (fpPow P.x) h2
        _ = fpPow P.x 2 * fpPow P.x ((ed25519P - 1) / 2) := fpPow_add P.x _ _
        _ = (P.x * P.x) * fpPow P.x ((ed25519P - 1) / 2) := by rw [hsq2]
    have hu_cases : fpPow P.x ((ed25519P - 1) / 2) = 1 ∨ fpPow P.x ((ed25519P - 1) / 2) = -1 := by
      have hfac : (fpPow P.x ((ed25519P - 1) / 2) - 1) * (fpPow P.x ((ed25519P - 1) / 2) + 1) = 0 := by grind -lia
      rcases fp_mul_eq_zero hfac with h1 | h2
      · left; grind -lia
      · right; grind -lia
    let x1 := if (x0 * x0) % ed25519P != x2 then (x0 * myEdSqrtM1) % ed25519P else x0
    have hx1_sq_fp : fpOfNat x1 * fpOfNat x1 = P.x * P.x := by
      by_cases hneq : ((x0 * x0) % ed25519P != x2) = true
      · simp only [x1, hneq, ↓reduceIte, fpOfNat_mod, fpOfNat_mul]
        have hsqM1 : fpOfNat myEdSqrtM1 * fpOfNat myEdSqrtM1 = (-1 : Fp) := by decide
        rcases hu_cases with hu1 | hum1
        · exfalso
          have hfp_eq : fpOfNat ((x0 * x0) % ed25519P) = fpOfNat x2 := by
            rw [fpOfNat_mod, fpOfNat_mul, hx0_sq, hu1, hx2_eq]; grind -lia
          have hnat_eq : (x0 * x0) % ed25519P = x2 := by
            have := congrArg Fin.val hfp_eq
            simpa [fpOfNat, Nat.mod_eq_of_lt (Nat.mod_lt _ (by decide : 0 < ed25519P)), Nat.mod_eq_of_lt hx2_lt] using this
          simp [hnat_eq] at hneq
        · rw [show (fpOfNat x0 * fpOfNat myEdSqrtM1) * (fpOfNat x0 * fpOfNat myEdSqrtM1) =
              (fpOfNat x0 * fpOfNat x0) * (fpOfNat myEdSqrtM1 * fpOfNat myEdSqrtM1) by grind -lia,
              hx0_sq, hum1, hsqM1]; grind -lia
      · have hneqF : ((x0 * x0) % ed25519P != x2) = false := by
          cases h : ((x0 * x0) % ed25519P != x2) with
          | false => rfl
          | true => exact False.elim (hneq h)
        simp only [x1, hneqF, Bool.false_eq_true, ↓reduceIte]
        have hnat_eq : (x0 * x0) % ed25519P = x2 := by
          cases h : ((x0 * x0) % ed25519P == x2) with
          | true => exact beq_iff_eq.mp h
          | false => simp [bne, h] at hneqF
        rw [← fpOfNat_mul, ← fpOfNat_mod, hnat_eq, hx2_eq]
    have hx1_sq_nat : (x1 * x1) % ed25519P = x2 := by
      have hfp : fpOfNat ((x1 * x1) % ed25519P) = fpOfNat x2 := by
        rw [fpOfNat_mod, fpOfNat_mul, hx1_sq_fp, hx2_eq]
      have := congrArg Fin.val hfp
      simpa [fpOfNat, Nat.mod_eq_of_lt (Nat.mod_lt _ (by decide : 0 < ed25519P)), Nat.mod_eq_of_lt hx2_lt] using this
    have hx1_lt : x1 < ed25519P := by
      dsimp only [x1]; split
      · exact Nat.mod_lt _ (by decide)
      · dsimp only [x0]; rw [powMod260_correct (by decide)]; exact Nat.mod_lt _ (by decide)
    have hx1_cases : x1 = P.x.val ∨ x1 = ed25519P - P.x.val := by
      have hfac : (fpOfNat x1 - P.x) * (fpOfNat x1 + P.x) = 0 := by grind -lia
      have hpos : 0 < P.x.val := by
        cases h : P.x.val with
        | zero => exact False.elim (hx0 (Fin.ext h))
        | succ _ => omega
      rcases fp_mul_eq_zero hfac with h1 | h2
      · left
        have heq : fpOfNat x1 = P.x := by grind -lia
        have := congrArg Fin.val heq
        simpa [fpOfNat, Nat.mod_eq_of_lt hx1_lt] using this
      · right
        have heq : fpOfNat x1 = -P.x := by grind -lia
        have hneg : (-P.x).val = ed25519P - P.x.val := by
          change (ed25519P - P.x.val) % ed25519P = ed25519P - P.x.val
          exact Nat.mod_eq_of_lt (by omega)
        have := congrArg Fin.val heq
        rw [hneg] at this
        simpa [fpOfNat, Nat.mod_eq_of_lt hx1_lt] using this
    change (if (x1 * x1) % ed25519P != x2 then none
            else some (if (x1 % 2 == 1) != (P.x.val % 2 == 1) then myEdSubP 0 x1 else x1)) = some P.x.val
    simp only [hx1_sq_nat, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
    rcases hx1_cases with hpos_eq | hneg_eq
    · simp [hpos_eq]
    · have hp_odd : ed25519P % 2 = 1 := by decide
      have hpx_lt : P.x.val < ed25519P := P.x.isLt
      have hpos : 0 < P.x.val := by
        cases h : P.x.val with
        | zero => exact False.elim (hx0 (Fin.ext h))
        | succ _ => omega
      have hpar : ((ed25519P - P.x.val) % 2 == 1) != (P.x.val % 2 == 1) := by
        have hsum : (ed25519P - P.x.val) + P.x.val = ed25519P := by omega
        by_cases hev : P.x.val % 2 = 0
        · have h1 : (ed25519P - P.x.val) % 2 = 1 := by omega
          simp [hev, h1]
        · have h1 : P.x.val % 2 = 1 := by omega
          have h2 : (ed25519P - P.x.val) % 2 = 0 := by omega
          simp [h1, h2]
      rw [hneg_eq, hpar]
      simp only [↓reduceIte, myEdSubP]
      have hmod : (ed25519P - P.x.val) % ed25519P = ed25519P - P.x.val := Nat.mod_eq_of_lt (by omega)
      rw [hmod]
      have hsub : (0 + ed25519P - (ed25519P - P.x.val)) % ed25519P = P.x.val := by
        have : 0 + ed25519P - (ed25519P - P.x.val) = P.x.val := by omega
        rw [this, Nat.mod_eq_of_lt hpx_lt]
      rw [hsub]

private theorem u8_low7_props :
    ∀ x : UInt8, x.toNat < 128 →
      (x &&& 0x80) = 0 ∧ (x &&& 0x7F) = x ∧
      (((x ||| 0x80) &&& 0x80) != 0) = true ∧ ((x ||| 0x80) &&& 0x7F) = x := by
  decide

private theorem myEdDecodePoint_encode {pt : ExtPoint} {P : AffPt} (hrep : RepOf (toEdExt pt) P) :
    myEdDecodePoint (encodePointList pt) =
      some { x := P.x.val, y := P.y.val, z := 1, t := (P.x.val * P.y.val) % ed25519P } := by
  have hinv_eq : Wrela.Impl.Crypto.Ed25519.invP pt.z =
      powModGo 260 ed25519P (pt.z % ed25519P) (ed25519P - 2) 1 :=
    bridge_powMod_go _ (fun _ _ _ => rfl) (fun _ _ _ _ => rfl) 260 _ _ 1
  rcases hrep with ⟨hz_ne, hx_rep, hy_rep, _⟩
  dsimp only [toEdExt] at hz_ne hx_rep hy_rep
  have hzi : fpOfNat (Wrela.Impl.Crypto.Ed25519.invP pt.z) = fpInv (fpOfNat pt.z) := by
    rw [hinv_eq]
    have hval : (fpOfNat pt.z).val = pt.z % ed25519P := rfl
    have hmod : (fpOfNat pt.z).val % ed25519P = pt.z % ed25519P := by rw [hval, Nat.mod_mod]
    rw [← hmod, fp_inv_eq_pow260]
  have hx_eq : Wrela.Impl.Crypto.Ed25519.mulP pt.x (Wrela.Impl.Crypto.Ed25519.invP pt.z) = P.x.val := by
    have hfp : fpOfNat (Wrela.Impl.Crypto.Ed25519.mulP pt.x (Wrela.Impl.Crypto.Ed25519.invP pt.z)) = P.x := by
      change fpOfNat ((pt.x * Wrela.Impl.Crypto.Ed25519.invP pt.z) % ed25519P) = P.x
      rw [fpOfNat_mod, fpOfNat_mul, hzi, hx_rep]
      have hi := fp_mul_inv hz_ne; grind -lia
    have hlt : Wrela.Impl.Crypto.Ed25519.mulP pt.x (Wrela.Impl.Crypto.Ed25519.invP pt.z) < ed25519P :=
      Nat.mod_lt _ (by decide)
    have := congrArg Fin.val hfp
    simpa [fpOfNat, Nat.mod_eq_of_lt hlt] using this
  have hy_eq : Wrela.Impl.Crypto.Ed25519.mulP pt.y (Wrela.Impl.Crypto.Ed25519.invP pt.z) = P.y.val := by
    have hfp : fpOfNat (Wrela.Impl.Crypto.Ed25519.mulP pt.y (Wrela.Impl.Crypto.Ed25519.invP pt.z)) = P.y := by
      change fpOfNat ((pt.y * Wrela.Impl.Crypto.Ed25519.invP pt.z) % ed25519P) = P.y
      rw [fpOfNat_mod, fpOfNat_mul, hzi, hy_rep]
      have hi := fp_mul_inv hz_ne; grind -lia
    have hlt : Wrela.Impl.Crypto.Ed25519.mulP pt.y (Wrela.Impl.Crypto.Ed25519.invP pt.z) < ed25519P :=
      Nat.mod_lt _ (by decide)
    have := congrArg Fin.val hfp
    simpa [fpOfNat, Nat.mod_eq_of_lt hlt] using this
  have hle_eq : ∀ n, natToLE32List n = encLE 32 n := by
    intro n
    have hgo : ∀ k v, natToLE32List.go k v = encLE k v := by
      intro k; induction k with
      | zero => intro _; rfl
      | succ k ih => intro v; simp [natToLE32List.go, encLE, ih]
    exact hgo 32 n
  have henc_len : ∀ k v, (encLE k v).length = k := by
    intro k; induction k with
    | zero => intro _; rfl
    | succ k ih => intro v; simp [encLE, ih]
  have henc_last : ∀ k v, (encLE (k + 1) v).getD k 0 = UInt8.ofNat ((v / 2 ^ (8 * k)) % 256) := by
    intro k; induction k with
    | zero => intro v; simp [encLE, Nat.div_one]
    | succ k ih =>
      intro v
      change (encLE (k + 1) (v / 256)).getD k 0 = _
      rw [ih (v / 256)]
      have hdiv : v / 2 ^ (8 * (k + 1)) = (v / 256) / 2 ^ (8 * k) := by
        rw [show 8 * (k + 1) = 8 + 8 * k by omega, Nat.pow_add, Nat.div_div_eq_div_mul]
      rw [hdiv]
  have htop_lt : P.y.val / 2 ^ (8 * 31) < 128 := by
    have hpy : P.y.val < 2 ^ 255 := Nat.lt_trans P.y.isLt (by decide)
    have hpow : 2 ^ 255 = 128 * 2 ^ (8 * 31) := by decide
    have hpos : 0 < 2 ^ (8 * 31) := by decide
    exact (Nat.div_lt_iff_lt_mul hpos).mpr (by omega)
  have hlast_lt : ((encLE 32 P.y.val).getD 31 0).toNat < 128 := by
    rw [henc_last 31 P.y.val, Nat.mod_eq_of_lt (by omega), UInt8.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
    exact htop_lt
  have ⟨hlast_hi0, hlast_lo, hsign_or, hmask_or⟩ := u8_low7_props ((encLE 32 P.y.val).getD 31 0) hlast_lt
  have henc_split : (encLE 32 P.y.val).take 31 ++ [(encLE 32 P.y.val).getD 31 0] = encLE 32 P.y.val := by
    have hgen : ∀ (l : List UInt8), l.length = 32 → l.take 31 ++ [l.getD 31 0] = l := by
      intro l hl
      have hdrop : l.drop 31 = [l.getD 31 0] := by
        have hlen1 : (l.drop 31).length = 1 := by simp [hl]
        cases hd : l.drop 31 with
        | nil => simp [hd] at hlen1
        | cons x xs =>
          cases xs with
          | cons _ _ => simp [hd] at hlen1
          | nil =>
            have hx : l.getD 31 0 = x := by
              rw [List.getD_eq_getElem?_getD, ← List.head?_drop, hd]; rfl
            rw [hx]
      rw [← hdrop, List.take_append_drop]
    exact hgen _ (henc_len 32 P.y.val)
  have hy_dec : natFromLEList (encLE 32 P.y.val) = P.y.val := by
    rw [natFromLEList_encLE 32 P.y.val, Nat.mod_eq_of_lt (Nat.lt_trans P.y.isLt (by decide))]
  have henc_eq : encodePointList pt =
      if P.x.val % 2 == 1 then (encLE 32 P.y.val).take 31 ++ [(encLE 32 P.y.val).getD 31 0 ||| 0x80]
      else encLE 32 P.y.val := by
    unfold encodePointList; dsimp only; rw [hx_eq, hy_eq, hle_eq]
  rw [henc_eq]
  unfold myEdDecodePoint
  split
  · rename_i hodd
    have hlen : ((encLE 32 P.y.val).take 31 ++ [(encLE 32 P.y.val).getD 31 0 ||| 0x80]).length = 32 := by
      simp [henc_len]
    have hget : ((encLE 32 P.y.val).take 31 ++ [(encLE 32 P.y.val).getD 31 0 ||| 0x80]).getD 31 0 =
        (encLE 32 P.y.val).getD 31 0 ||| 0x80 := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by simp [henc_len])]
      simp [henc_len]
    have htake : ((encLE 32 P.y.val).take 31 ++ [(encLE 32 P.y.val).getD 31 0 ||| 0x80]).take 31 =
        (encLE 32 P.y.val).take 31 := by
      rw [List.take_append_of_le_length (by simp [henc_len]), List.take_take, Nat.min_self]
    rw [hlen, hget, htake]
    simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, hsign_or, hmask_or, henc_split, hy_dec]
    have hrec := myEdRecoverX_correct P
    rw [hodd] at hrec; rw [hrec]
  · rename_i heven
    have hevenF : (P.x.val % 2 == 1) = false := by
      cases h : P.x.val % 2 == 1 with
      | false => rfl
      | true => exact False.elim (heven h)
    rw [henc_len]
    simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, hlast_hi0, hlast_lo, henc_split, hy_dec]
    have hrec := myEdRecoverX_correct P
    rw [hevenF] at hrec; rw [hrec]

private theorem edIsSmallOrder_of_repOf {pt1 pt2 : EdExtPoint} {P : AffPt}
    (h1 : RepOf pt1 P) (h2 : RepOf pt2 P) :
    edIsSmallOrder pt1 = edIsSmallOrder pt2 := by
  have h8 : ∀ pt, RepOf pt P →
      RepOf (myEdPointAdd (myEdPointAdd (myEdPointAdd pt pt) (myEdPointAdd pt pt))
                          (myEdPointAdd (myEdPointAdd pt pt) (myEdPointAdd pt pt)))
            (affAdd (affAdd (affAdd P P) (affAdd P P)) (affAdd (affAdd P P) (affAdd P P))) :=
    fun pt h => myEdPointAdd_rep (myEdPointAdd_rep (myEdPointAdd_rep h h) (myEdPointAdd_rep h h))
                                 (myEdPointAdd_rep (myEdPointAdd_rep h h) (myEdPointAdd_rep h h))
  have hr1 := h8 pt1 h1; have hr2 := h8 pt2 h2
  have hcond : ∀ (q : EdExtPoint) (Q : AffPt), RepOf q Q →
      (q.x % ed25519P == 0 && q.y % ed25519P == q.z % ed25519P) = decide (Q.x = 0 ∧ Q.y = 1) := by
    intro q Q hq
    rcases hq with ⟨hz, hx, hy, _⟩
    by_cases hQ : Q.x = 0 ∧ Q.y = 1
    · rcases hQ with ⟨hQx, hQy⟩
      have hx0 : q.x % ed25519P = 0 := by
        have : fpOfNat q.x = 0 := by rw [hx, hQx]; grind -lia
        exact congrArg Fin.val this
      have hyz : q.y % ed25519P = q.z % ed25519P := by
        have : fpOfNat q.y = fpOfNat q.z := by rw [hy, hQy]; grind -lia
        exact congrArg Fin.val this
      simp [hx0, hyz, hQx, hQy]
    · simp only [decide_eq_false hQ]
      cases hc : (q.x % ed25519P == 0 && q.y % ed25519P == q.z % ed25519P) with
      | false => rfl
      | true =>
        have hpair := Bool.and_eq_true _ _ |>.mp hc
        have hx0 : fpOfNat q.x = 0 := Fin.ext (beq_iff_eq.mp hpair.1)
        have hyz : fpOfNat q.y = fpOfNat q.z := Fin.ext (beq_iff_eq.mp hpair.2)
        have hi := fp_mul_inv hz
        exact False.elim (hQ ⟨by grind -lia, by grind -lia⟩)
  change (let p2 := myEdPointAdd pt1 pt1; let p4 := myEdPointAdd p2 p2; let p8 := myEdPointAdd p4 p4;
          p8.x % ed25519P == 0 && p8.y % ed25519P == p8.z % ed25519P) =
         (let p2 := myEdPointAdd pt2 pt2; let p4 := myEdPointAdd p2 p2; let p8 := myEdPointAdd p4 p4;
          p8.x % ed25519P == 0 && p8.y % ed25519P == p8.z % ed25519P)
  exact (hcond _ _ hr1).trans (hcond _ _ hr2).symm

private theorem bridge_mul_go (goF : Nat → Nat → EdExtPoint → EdExtPoint → EdExtPoint)
    (hstep : ∀ f k a b,
      goF (f + 1) k a b =
        if k == 0 then b
        else goF f (k / 2) (myEdPointAdd a a) (if k % 2 == 1 then myEdPointAdd b a else b))
    (hzero : ∀ k a b, goF 0 k a b = b) :
    ∀ f k a b, goF f k a b = myEdPointMulGo f k a b := by
  intro f; induction f with
  | zero => intro k a b; exact hzero k a b
  | succ f ih =>
    intro k a b; rw [hstep, myEdPointMulGo]; split
    · rfl
    · exact ih _ _ _

private theorem affNorm_rep (P : AffPt) :
    RepOf { x := P.x.val, y := P.y.val, z := 1, t := (P.x.val * P.y.val) % ed25519P } P := by
  have hfp1_ne : fpOfNat 1 ≠ 0 := by decide
  have hfp1_eq : fpOfNat 1 = (1 : Fp) := rfl
  refine ⟨hfp1_ne, ?_, ?_, ?_⟩
  · dsimp only; rw [fpOfNat_val_eq, hfp1_eq]; grind -lia
  · dsimp only; rw [fpOfNat_val_eq, hfp1_eq]; grind -lia
  · dsimp only; rw [fpOfNat_mod, fpOfNat_mul, fpOfNat_val_eq, fpOfNat_val_eq, hfp1_eq]; grind -lia

private theorem buildPub_not_small :
    edIsSmallOrder (toEdExt (pointMul buildEd25519PrivScalar basePoint)) = false := by
  decide

private def mySpecEd25519Verify (pubKey msg sig : List UInt8) : Bool :=
  if pubKey.length != 32 || sig.length != 64 then false
  else
    let rEnc := sig.take 32
    let s := natFromLEList (sig.drop 32)
    if s ≥ ed25519L then false
    else
      match myEdDecodePoint pubKey, myEdDecodePoint rEnc with
      | some aPt, some rPt =>
        if edIsSmallOrder aPt || edIsSmallOrder rPt then false
        else
          let k := natFromLEList (specSha512 (rEnc ++ pubKey ++ msg)) % ed25519L
          let lhs := myEdPointMul s myEdBase
          let rhs := myEdPointAdd rPt (myEdPointMul k aPt)
          (lhs.x * rhs.z) % ed25519P == (rhs.x * lhs.z) % ed25519P &&
          (lhs.y * rhs.z) % ed25519P == (rhs.y * lhs.z) % ed25519P
      | _, _ => false

private theorem specEd25519Verify_eq_my (pubKey msg sig : List UInt8) :
    specEd25519Verify pubKey msg sig = mySpecEd25519Verify pubKey msg sig := by
  unfold specEd25519Verify mySpecEd25519Verify
  by_cases hlen : (pubKey.length != 32 || sig.length != 64) = true
  · simp [hlen]
  · simp only [hlen, Bool.false_eq_true, ↓reduceIte]
    by_cases hs : natFromLEList (sig.drop 32) ≥ ed25519L
    · simp [hs]
    · simp only [hs, ↓reduceIte]
      have hEq : ∀ (fDec : List UInt8 → Option EdExtPoint)
          (fMul : Nat → EdExtPoint → EdExtPoint) (fAdd : EdExtPoint → EdExtPoint → EdExtPoint) (fBase : EdExtPoint),
          (∀ bs, fDec bs = myEdDecodePoint bs) → fBase = myEdBase →
          (∀ a b, fAdd a b = myEdPointAdd a b) → (∀ n pt, fMul n pt = myEdPointMul n pt) →
          (match fDec pubKey, fDec (sig.take 32) with
           | some aPt, some rPt =>
             if edIsSmallOrder aPt || edIsSmallOrder rPt then false
             else
               let k := natFromLEList (specSha512 (sig.take 32 ++ pubKey ++ msg)) % ed25519L
               let lhs := fMul (natFromLEList (sig.drop 32)) fBase
               let rhs := fAdd rPt (fMul k aPt)
               ((lhs.x * rhs.z) % ed25519P == (rhs.x * lhs.z) % ed25519P &&
                (lhs.y * rhs.z) % ed25519P == (rhs.y * lhs.z) % ed25519P)
           | _, _ => false) =
          (match myEdDecodePoint pubKey, myEdDecodePoint (sig.take 32) with
           | some aPt, some rPt =>
             if edIsSmallOrder aPt || edIsSmallOrder rPt then false
             else
               let k := natFromLEList (specSha512 (sig.take 32 ++ pubKey ++ msg)) % ed25519L
               let lhs := myEdPointMul (natFromLEList (sig.drop 32)) myEdBase
               let rhs := myEdPointAdd rPt (myEdPointMul k aPt)
               ((lhs.x * rhs.z) % ed25519P == (rhs.x * lhs.z) % ed25519P &&
                (lhs.y * rhs.z) % ed25519P == (rhs.y * lhs.z) % ed25519P)
           | _, _ => false) := by
        intro fDec fMul fAdd fBase hD hB hA hM; simp only [hD, hB, hA, hM]
      have hStep1 : ∀ (fRec : Nat → Bool → Option Nat) (bs : List UInt8),
          (∀ y sign, fRec y sign = myEdRecoverX y sign) →
          (if bs.length != 32 then none
           else
             let last := bs.getD 31 0
             let sign := (last &&& 0x80) != 0
             let bs' := bs.take 31 ++ [last &&& 0x7F]
             let y := natFromLEList bs'
             match fRec y sign with
             | none => none
             | some x => some { x := x, y := y, z := 1, t := (x * y) % ed25519P }) =
          myEdDecodePoint bs := by
        intro fRec bs hR; unfold myEdDecodePoint; simp only [hR]
      have hStep2 : ∀ (fInv : Nat → Nat) (fPow : Nat → Nat → Nat → Nat) (y : Nat) (sign : Bool),
          (∀ a, fInv a = powModGo 260 ed25519P (a % ed25519P) (ed25519P - 2) 1) →
          (∀ a e, fPow a e ed25519P = powModGo 260 ed25519P (a % ed25519P) e 1) →
          (if y ≥ ed25519P then none
           else
             let y2 := (y * y) % ed25519P
             let x2 := (myEdSubP y2 1 * fInv (((myEdD * y2) % ed25519P + 1) % ed25519P)) % ed25519P
             if x2 == 0 then if sign then none else some 0
             else
               let x0 := fPow x2 ((ed25519P + 3) / 8) ed25519P
               let x1 := if (x0 * x0) % ed25519P != x2 then (x0 * myEdSqrtM1) % ed25519P else x0
               if (x1 * x1) % ed25519P != x2 then none
               else some (if (x1 % 2 == 1) != sign then myEdSubP 0 x1 else x1)) =
          myEdRecoverX y sign := by
        intro fInv fPow y sign hI hP; unfold myEdRecoverX; simp only [hI, hP]
      apply hEq _ _ _ _
      · intro bs
        apply hStep1 _ bs
        intro y sign
        apply hStep2 _ _ y sign
        · intro a; exact bridge_powMod_go _ (fun _ _ _ => rfl) (fun _ _ _ _ => rfl) 260 (a % ed25519P) (ed25519P - 2) 1
        · intro a e; exact bridge_powMod_go _ (fun _ _ _ => rfl) (fun _ _ _ _ => rfl) 260 (a % ed25519P) e 1
      · rfl
      · intro _ _; rfl
      · intro n pt; exact bridge_mul_go _ (fun _ _ _ _ => rfl) (fun _ _ _ => rfl) 260 n pt myEdZero

private theorem isSmallOrder_eq (pt : ExtPoint) :
    isSmallOrder pt = edIsSmallOrder (toEdExt pt) := rfl

private theorem ed25519_sign_core
    (msg : List UInt8) (r : Nat) (rPtExt : ExtPoint) (A R : AffPt)
    (hA_eq : A = affMul buildEd25519PrivScalar affBase)
    (hR_eq : R = affMul r affBase)
    (ha_rep_raw : RepOf (toEdExt (pointMul buildEd25519PrivScalar basePoint)) A)
    (hr_rep_raw : RepOf (toEdExt rPtExt) R)
    (hr_not_sm_raw : edIsSmallOrder (toEdExt rPtExt) = false) :
    mySpecEd25519Verify buildEd25519Pub msg (signWithBuildKeyNonce r rPtExt msg) = true := by
  unfold signWithBuildKeyNonce
  dsimp only
  let rEnc := encodePointList rPtExt
  let k := natFromLEList (specSha512 (rEnc ++ buildEd25519Pub ++ msg)) % ed25519L
  let s := (r + k * buildEd25519PrivScalar) % ed25519L
  have hpubLen : buildEd25519Pub.length = 32 := by decide
  let aNorm : EdExtPoint := { x := A.x.val, y := A.y.val, z := 1, t := (A.x.val * A.y.val) % ed25519P }
  let rNorm : EdExtPoint := { x := R.x.val, y := R.y.val, z := 1, t := (R.x.val * R.y.val) % ed25519P }
  have haNorm_rep : RepOf aNorm A := affNorm_rep A
  have hrNorm_rep : RepOf rNorm R := affNorm_rep R
  have hdecA : myEdDecodePoint buildEd25519Pub = some aNorm := by
    rw [buildEd25519Pub_eq_derived]; exact myEdDecodePoint_encode ha_rep_raw
  have hdecR : myEdDecodePoint rEnc = some rNorm := myEdDecodePoint_encode hr_rep_raw
  have ha_not_sm : edIsSmallOrder aNorm = false := by
    rw [edIsSmallOrder_of_repOf haNorm_rep ha_rep_raw]; exact buildPub_not_small
  have hr_not_sm : edIsSmallOrder rNorm = false := by
    rw [edIsSmallOrder_of_repOf hrNorm_rep hr_rep_raw]; exact hr_not_sm_raw
  have hrEnc_len : rEnc.length = 32 := by
    have h0 := hdecR; unfold myEdDecodePoint at h0
    by_cases hl : rEnc.length = 32
    · exact hl
    · have : (rEnc.length != 32) = true := by simp [hl]
      simp [this] at h0
  have hs_len : (encLE32List s).length = 32 := by simp [encLE32List]
  have hsigLen : (rEnc ++ encLE32List s).length = 64 := by rw [List.length_append, hrEnc_len, hs_len]
  have htake : (rEnc ++ encLE32List s).take 32 = rEnc := by
    rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
  have hdrop : (rEnc ++ encLE32List s).drop 32 = encLE32List s := by
    rw [List.drop_append_of_le_length (by omega), List.drop_eq_nil_of_le (by omega), List.nil_append]
  have hk_lt : k < ed25519L := Nat.mod_lt _ (by decide)
  have hs_lt : s < ed25519L := Nat.mod_lt _ (by decide)
  have hs_lt256 : s < 2 ^ 256 := Nat.lt_trans hs_lt (by decide)
  have hk_lt256 : k < 2 ^ 256 := Nat.lt_trans hk_lt (by decide)
  have hs_dec : natFromLEList (encLE32List s) = s := natFromLEList_encLE32 s hs_lt256
  have halg :
      let lhs := myEdPointMul s myEdBase
      let rhs := myEdPointAdd rNorm (myEdPointMul k aNorm)
      ((lhs.x * rhs.z) % ed25519P == (rhs.x * lhs.z) % ed25519P &&
       (lhs.y * rhs.z) % ed25519P == (rhs.y * lhs.z) % ed25519P) = true := by
    have hlhs : RepOf (myEdPointMul s myEdBase) (affMul s affBase) :=
      myEdPointMul_rep hs_lt256 repOf_base
    have hrhs : RepOf (myEdPointAdd rNorm (myEdPointMul k aNorm)) (affAdd R (affMul k A)) :=
      myEdPointAdd_rep hrNorm_rep (myEdPointMul_rep hk_lt256 haNorm_rep)
    have hpt_eq : affMul s affBase = affAdd R (affMul k A) := by
      have h1 : affAdd R (affMul k A) = affMul (r + k * buildEd25519PrivScalar) affBase := by
        rw [hR_eq, hA_eq, ← affMul_mul, Nat.mul_comm k buildEd25519PrivScalar, ← affMul_add]
      rw [h1]
      have hdiv : r + k * buildEd25519PrivScalar =
          ed25519L * ((r + k * buildEd25519PrivScalar) / ed25519L) + s :=
        (Nat.div_add_mod (r + k * buildEd25519PrivScalar) ed25519L).symm
      have hmulZ : ∀ m, affMul m affZero = affZero := by
        intro m; induction m with
        | zero => rfl
        | succ m ihm => simp [affMul, ihm, affAdd_zero_right]
      have hmod_eq : affMul (r + k * buildEd25519PrivScalar) affBase = affMul s affBase := by
        conv => lhs; rw [hdiv]
        rw [affMul_add, affMul_mul, affMul_L_base, hmulZ, affAdd_zero_left]
      exact hmod_eq.symm
    rw [hpt_eq] at hlhs
    have ⟨heqx, heqy⟩ := repOf_proj_eq hlhs hrhs
    simp [heqx, heqy]
  unfold mySpecEd25519Verify
  rw [hpubLen, hsigLen, htake, hdrop, hs_dec]
  simp only [bne_self_eq_false, Bool.or_self, Bool.false_eq_true, ↓reduceIte, Nat.not_le.mpr hs_lt,
             hdecA, hdecR, ha_not_sm, hr_not_sm]
  exact halg

private theorem buildPub_rep_raw :
    RepOf (toEdExt (pointMul buildEd25519PrivScalar basePoint)) (affMul buildEd25519PrivScalar affBase) := by
  have hbase : toEdExt basePoint = myEdBase := rfl
  rw [toEdExt_pointMul, hbase]
  exact myEdPointMul_rep (by decide) repOf_base

/-- Universal Pure-Kernel RFC 8032 Ed25519 sign-then-verify soundness:
    for EVERY message `msg : List UInt8`, signing with the real 252-bit clamped build key
    `buildEd25519PrivScalar` (`A = a * B ≠ B`) and per-message deterministic SHA-512 nonce `r`
    yields `specEd25519Verify buildEd25519Pub msg (signWithBuildKey msg) = true`! -/
theorem ed25519_sign_verify_universal (msg : List UInt8) :
    specEd25519Verify buildEd25519Pub msg (signWithBuildKey msg) = true := by
  rw [specEd25519Verify_eq_my]
  unfold signWithBuildKey
  have hbase : toEdExt basePoint = myEdBase := rfl
  dsimp only
  split
  · have h1 : affMul 1 affBase = affBase := by simp [affMul, affAdd_zero_left]
    have hr1 : RepOf (toEdExt basePoint) (affMul 1 affBase) := by rw [h1, hbase]; exact repOf_base
    have hns1 : edIsSmallOrder (toEdExt basePoint) = false := by decide
    exact ed25519_sign_core msg 1 basePoint
      (affMul buildEd25519PrivScalar affBase) (affMul 1 affBase)
      rfl rfl buildPub_rep_raw hr1 hns1
  · rename_i hsm
    have hsmF : isSmallOrder (pointMul (Wrela.Impl.Crypto.Ed25519.natFromLEList (specSha512 (buildEd25519Prefix ++ msg)) % ed25519L) basePoint) = false := by
      cases h : isSmallOrder (pointMul (Wrela.Impl.Crypto.Ed25519.natFromLEList (specSha512 (buildEd25519Prefix ++ msg)) % ed25519L) basePoint) with
      | false => rfl
      | true => exact False.elim (hsm h)
    have hr0_lt : Wrela.Impl.Crypto.Ed25519.natFromLEList (specSha512 (buildEd25519Prefix ++ msg)) % ed25519L < 2 ^ 256 :=
      Nat.lt_trans (Nat.mod_lt _ (by decide)) (by decide)
    have hr0_rep : RepOf (toEdExt (pointMul (Wrela.Impl.Crypto.Ed25519.natFromLEList (specSha512 (buildEd25519Prefix ++ msg)) % ed25519L) basePoint))
        (affMul (Wrela.Impl.Crypto.Ed25519.natFromLEList (specSha512 (buildEd25519Prefix ++ msg)) % ed25519L) affBase) := by
      rw [toEdExt_pointMul, hbase]; exact myEdPointMul_rep hr0_lt repOf_base
    have hns0 : edIsSmallOrder (toEdExt (pointMul (Wrela.Impl.Crypto.Ed25519.natFromLEList (specSha512 (buildEd25519Prefix ++ msg)) % ed25519L) basePoint)) = false := by
      rw [← isSmallOrder_eq]; exact hsmF
    exact ed25519_sign_core msg _ _
      (affMul buildEd25519PrivScalar affBase) _
      rfl rfl buildPub_rep_raw hr0_rep hns0

theorem ed25519_verifyList_universal (msg : List UInt8) :
    verifyList buildEd25519Pub msg (signWithBuildKey msg) = true :=
  ed25519_sign_verify_universal msg

end Wrela.Proof.Epoch2.Ed25519Sign
