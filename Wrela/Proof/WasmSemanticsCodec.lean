/-
Stage D Core WebAssembly 2.0 Structural Codec Roundtrip & Validation Proofs
(`Wrela.Proof.WasmSemanticsCodec`).

Pure-Kernel Tier (zero `bv_decide`, zero `Lean.*`, zero `Mathlib.*`, zero `sorry`, zero wildcards).
Proves general structural roundtrip `decodeWasmModule (encodeWasmModule m) = some m` for every
encodable `WasmModule`, then instantiates `deckDecodesClean`, `modal16DecodesClean`, and
`evalWasmBytesCall` reductions for `EmitWasm.deckWasmAst` and `EmitWasm.modal16WasmAst` in < 1s.
-/

import Wrela.Spec.WasmSemantics
import Wrela.Impl.Deck.EmitWasm

namespace Wrela.Proof.WasmSemanticsCodec

open Wrela.Spec.DeckWasm
open Wrela.Spec.WasmSemantics
open Wrela.Impl.Deck.EmitPhaseVm
open Wrela.Impl.Deck.EmitWasm

-- ============================================================================
-- Section 1: Structural `decUleb128` / `decSleb128` / `decBv32LE` Roundtrips
-- ============================================================================

private theorem testBit_add_mul_two_pow_lt (a b shift i : Nat) (hi : i < shift) :
    (a + b * 2 ^ shift).testBit i = a.testBit i := by
  have hMod : (a + b * 2 ^ shift) % 2 ^ shift = a % 2 ^ shift := by
    rw [Nat.add_mul_mod_self_right]
  have h1 : ((a + b * 2 ^ shift) % 2 ^ shift).testBit i = (a + b * 2 ^ shift).testBit i := by
    rw [Nat.testBit_mod_two_pow]; simp [hi]
  have h2 : (a % 2 ^ shift).testBit i = a.testBit i := by
    rw [Nat.testBit_mod_two_pow]; simp [hi]
  rw [← h1, hMod, h2]

private theorem testBit_add_mul_two_pow_ge (a b shift i : Nat) (ha : a < 2 ^ shift) (hi : shift ≤ i) :
    (a + b * 2 ^ shift).testBit i = b.testBit (i - shift) := by
  have hdiv : (a + b * 2 ^ shift) / 2 ^ shift = b := by
    rw [Nat.add_mul_div_right _ _ (Nat.two_pow_pos shift), Nat.div_eq_of_lt ha, Nat.zero_add]
  have h1 : ((a + b * 2 ^ shift) / 2 ^ shift).testBit (i - shift) =
      (a + b * 2 ^ shift).testBit (shift + (i - shift)) := by
    rw [Nat.testBit_div_two_pow]
    congr 1
    omega
  have hAdd : shift + (i - shift) = i := by omega
  rw [hdiv, hAdd] at h1
  exact h1.symm

private theorem or_shl_eq_add (a b shift : Nat) (ha : a < 2 ^ shift) :
    a ||| (b <<< shift) = a + b * 2 ^ shift := by
  have hSh : b <<< shift = b * 2 ^ shift := Nat.shiftLeft_eq b shift
  rw [hSh]
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_or]
  by_cases hi : i < shift
  · have h1 : (b * 2 ^ shift).testBit i = false := by
      have := testBit_add_mul_two_pow_lt 0 b shift i hi
      simpa using this
    have h2 : (a + b * 2 ^ shift).testBit i = a.testBit i :=
      testBit_add_mul_two_pow_lt a b shift i hi
    rw [h1, h2, Bool.or_false]
  · have hge : shift ≤ i := by omega
    have h1 : a.testBit i = false :=
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le ha (Nat.pow_le_pow_right (by omega) hge))
    have h2 : (a + b * 2 ^ shift).testBit i = b.testBit (i - shift) :=
      testBit_add_mul_two_pow_ge a b shift i ha hge
    have h3 : (b * 2 ^ shift).testBit i = b.testBit (i - shift) := by
      have := testBit_add_mul_two_pow_ge 0 b shift i (Nat.two_pow_pos shift) hge
      simpa using this
    rw [h1, h2, h3, Bool.false_or]

private theorem u8_low_and_7f (x : Nat) (hx : x < 128) :
    (UInt8.ofNat x &&& 0x7F).toNat = x ∧ (UInt8.ofNat x &&& 0x80) = 0 := by
  have h1 : (UInt8.ofNat x).toNat = x := by
    simp only [UInt8.toNat_ofNat', Nat.mod_eq_of_lt (by omega : x < 256)]
  have h2 : (UInt8.ofNat x &&& 0x7F).toNat = x &&& 127 := by
    rw [UInt8.toNat_and, h1]; rfl
  have h3 : x &&& 127 = x := by
    have : x &&& (2 ^ 7 - 1) = x % 2 ^ 7 := Nat.and_two_pow_sub_one_eq_mod x 7
    simpa [Nat.mod_eq_of_lt hx] using this
  have h4 : (UInt8.ofNat x &&& 0x80).toNat = x &&& 128 := by
    rw [UInt8.toNat_and, h1]; rfl
  have h5 : x &&& 128 = 0 := by
    apply Nat.eq_of_testBit_eq; intro i
    rw [Nat.testBit_and, Nat.zero_testBit]
    by_cases hi : i = 7
    · subst hi
      have : x.testBit 7 = false := Nat.testBit_lt_two_pow (by omega : x < 2 ^ 7)
      simp [this]
    · have : (128 : Nat).testBit i = false := by
        have h128 : (128 : Nat) = 2 ^ 7 := rfl
        rw [h128, Nat.testBit_two_pow]
        simp [Ne.symm hi]
      simp [this]
  refine ⟨by rw [h2, h3], ?_⟩
  exact UInt8.toNat_inj.mp (by rw [h4, h5]; rfl)

private theorem u8_high_or_80 (x : Nat) (hx : x < 128) :
    ((UInt8.ofNat x ||| 0x80) &&& 0x7F).toNat = x ∧ ((UInt8.ofNat x ||| 0x80) &&& 0x80) ≠ 0 := by
  have h1 : (UInt8.ofNat x).toNat = x := by
    simp only [UInt8.toNat_ofNat', Nat.mod_eq_of_lt (by omega : x < 256)]
  have hOr : (UInt8.ofNat x ||| 0x80).toNat = x + 128 := by
    rw [UInt8.toNat_or, h1]
    have := or_shl_eq_add x 1 7 hx
    simpa using this
  have hAnd7f : ((UInt8.ofNat x ||| 0x80) &&& 0x7F).toNat = x := by
    rw [UInt8.toNat_and, hOr]
    have hMod : (x + 128) &&& (2 ^ 7 - 1) = (x + 128) % 2 ^ 7 := Nat.and_two_pow_sub_one_eq_mod (x + 128) 7
    have hEq : (x + 128) % 128 = x := by omega
    simpa [hEq] using hMod
  have hAnd80 : ((UInt8.ofNat x ||| 0x80) &&& 0x80).toNat = 128 := by
    rw [UInt8.toNat_and, hOr]
    apply Nat.eq_of_testBit_eq; intro i
    rw [Nat.testBit_and]
    by_cases hi : i = 7
    · subst hi
      have ht1 : (x + 128).testBit 7 = true := by
        have := testBit_add_mul_two_pow_ge x 1 7 7 hx (by omega)
        simpa using this
      simp [ht1]
    · have h128 : (128 : Nat).testBit i = false := by
        have : (128 : Nat) = 2 ^ 7 := rfl
        rw [this, Nat.testBit_two_pow]; simp [Ne.symm hi]
      simp [h128]
  refine ⟨hAnd7f, ?_⟩
  intro hZero
  have := congrArg UInt8.toNat hZero
  rw [hAnd80] at this
  exact absurd this (by decide)

private theorem uleb_step_acc (v : Nat) :
    (v &&& 0x7F) < 128 ∧ v = (v &&& 0x7F) + (v >>> 7) * 128 := by
  have h1 : v &&& 0x7F = v % 128 := Nat.and_two_pow_sub_one_eq_mod v 7
  have h2 : v >>> 7 = v / 128 := Nat.shiftRight_eq_div_pow v 7
  rw [h1, h2]
  exact ⟨Nat.mod_lt v (by omega), by omega⟩

private theorem encUleb128_go_append (fuel v : Nat) (acc : List UInt8) :
    encUleb128.go fuel v acc = acc.reverse ++ encUleb128.go fuel v [] := by
  induction fuel generalizing v acc with
  | zero => simp [encUleb128.go]
  | succ f ih =>
    unfold encUleb128.go
    dsimp only
    split
    · simp [List.reverse_cons]
    · rw [ih (v >>> 7) ((UInt8.ofNat (v &&& 0x7F) ||| 0x80) :: acc)]
      rw [ih (v >>> 7) [UInt8.ofNat (v &&& 0x7F) ||| 0x80]]
      simp [List.reverse_cons, List.append_assoc]

private theorem decUleb128Aux_encUleb128_go :
    ∀ (f rem : Nat) (shift acc v : Nat) (rest : List UInt8),
      1 ≤ f →
      f ≤ rem →
      shift + 7 * f = 35 →
      acc < 2 ^ shift →
      v < 2 ^ (32 - shift) →
      decUleb128Aux f shift acc (encUleb128.go rem v [] ++ rest) =
        some (acc + v * 2 ^ shift, rest)
  | 0, _, _, _, _, _, hf, _, _, _, _ => by omega
  | f + 1, 0, _, _, _, _, _, hLe, _, _, _ => by omega
  | f + 1, rem + 1, shift, acc, v, rest, _, hLe, hEq, hAcc, hV => by
    have ⟨hLoLt, hSplit⟩ := uleb_step_acc v
    have hLoEq : v &&& 0x7F = v % 128 := Nat.and_two_pow_sub_one_eq_mod v 7
    have hHiEq : v >>> 7 = v / 128 := Nat.shiftRight_eq_div_pow v 7
    unfold encUleb128.go
    dsimp only
    by_cases hvz : (v >>> 7) == 0
    · simp only [hvz, ↓reduceIte, List.reverse_cons, List.reverse_nil, List.nil_append,
        List.cons_append]
      have hv0 : v / 128 = 0 := by
        rw [← hHiEq]; exact beq_iff_eq.mp hvz
      have hvLt : v < 128 := by omega
      have hMod : v &&& 0x7F = v := by rw [hLoEq, Nat.mod_eq_of_lt hvLt]
      have ⟨hLow, hBit7⟩ := u8_low_and_7f (v &&& 0x7F) hLoLt
      unfold decUleb128Aux
      simp only [hLow, hBit7, beq_self_eq_true, ↓reduceIte]
      have hShiftNotGe32 : ¬ (shift ≥ 32) := by omega
      have hNotOv : ¬ (shift == 28 && decide ((v &&& 0x7F) ≥ 16)) := by
        intro hBad
        simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hBad
        rcases hBad with ⟨rfl, hGe16⟩
        rw [hMod] at hGe16
        have : 2 ^ (32 - 28) = 16 := rfl
        omega
      have hCond : ((shift == 28 && decide ((v &&& 0x7F) ≥ 16)) || decide (shift ≥ 32)) = false := by
        cases h1 : (shift == 28 && decide ((v &&& 0x7F) ≥ 16))
        · simp [hShiftNotGe32]
        · exact absurd h1 hNotOv
      simp only [hCond, Bool.false_eq_true, ↓reduceIte]
      rw [or_shl_eq_add acc (v &&& 0x7F) shift hAcc, hMod]
    · simp only [hvz, Bool.false_eq_true, ↓reduceIte]
      rw [encUleb128_go_append rem (v >>> 7) [UInt8.ofNat (v &&& 0x7F) ||| 0x80]]
      simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append]
      have ⟨hLow, hBit7⟩ := u8_high_or_80 (v &&& 0x7F) hLoLt
      have hBit7Beq : ((UInt8.ofNat (v &&& 0x7F) ||| 0x80) &&& 0x80 == 0) = false :=
        beq_false_of_ne hBit7
      unfold decUleb128Aux
      simp only [hLow, hBit7Beq, Bool.false_eq_true, ↓reduceIte]
      have hvGe128 : v ≥ 128 := by
        have hne : v / 128 ≠ 0 := by
          intro h0; rw [← hHiEq] at h0; exact hvz (beq_iff_eq.mpr h0)
        omega
      have hShiftLt28 : shift < 28 := by
        by_cases hGe : shift ≥ 28
        · have hSub : 32 - shift ≤ 4 := by omega
          have hPow : 2 ^ (32 - shift) ≤ 2 ^ 4 := Nat.pow_le_pow_right (by omega) hSub
          omega
        · omega
      have hShiftNotGe28 : ¬ (shift ≥ 28) := by omega
      simp only [hShiftNotGe28, ↓reduceIte]
      rw [or_shl_eq_add acc (v &&& 0x7F) shift hAcc]
      have hAcc' : acc + (v &&& 0x7F) * 2 ^ shift < 2 ^ (shift + 7) := by
        rw [Nat.pow_add]
        have : 2 ^ 7 = 128 := rfl
        rw [this]
        have hMul : (v &&& 0x7F) * 2 ^ shift ≤ 127 * 2 ^ shift := Nat.mul_le_mul_right _ (by omega)
        omega
      have hV' : v >>> 7 < 2 ^ (32 - (shift + 7)) := by
        rw [hHiEq]
        have hPow : 2 ^ (32 - shift) = 128 * 2 ^ (32 - (shift + 7)) := by
          have : 32 - shift = 7 + (32 - (shift + 7)) := by omega
          rw [this, Nat.pow_add]
        rw [hPow] at hV
        omega
      have ih := decUleb128Aux_encUleb128_go f rem (shift + 7) (acc + (v &&& 0x7F) * 2 ^ shift)
        (v >>> 7) rest (by omega) (by omega) (by omega) hAcc' hV'
      rw [ih]
      congr 2
      have hPow : 2 ^ (shift + 7) = 128 * 2 ^ shift := by
        rw [Nat.pow_add, Nat.mul_comm]
      rw [hPow]
      have hEqV : v * 2 ^ shift = (v &&& 0x7F) * 2 ^ shift + (v >>> 7) * (128 * 2 ^ shift) := by
        calc v * 2 ^ shift
            = ((v &&& 0x7F) + (v >>> 7) * 128) * 2 ^ shift := by rw [← hSplit]
          _ = (v &&& 0x7F) * 2 ^ shift + (v >>> 7) * 128 * 2 ^ shift := Nat.add_mul _ _ _
          _ = (v &&& 0x7F) * 2 ^ shift + (v >>> 7) * (128 * 2 ^ shift) := by rw [Nat.mul_assoc]
      omega

theorem decUleb128_encUleb128 (n : Nat) (hn : n < 2 ^ 32) (rest : List UInt8) :
    decUleb128 (encUleb128 n ++ rest) = some (n, rest) := by
  unfold decUleb128 encUleb128
  have h := decUleb128Aux_encUleb128_go 5 10 0 0 n rest (by omega) (by omega) rfl (by omega) hn
  simpa using h

private theorem encSleb128_go_append (fuel : Nat) (v : Int) (acc : List UInt8) :
    encSleb128.go fuel v acc = acc.reverse ++ encSleb128.go fuel v [] := by
  induction fuel generalizing v acc with
  | zero => simp [encSleb128.go]
  | succ f ih =>
    unfold encSleb128.go
    dsimp only
    let low : Int := v % 128
    let bNat : Nat := (if low < 0 then low + 128 else low).toNat
    let b : UInt8 := UInt8.ofNat bNat
    let v' : Int := (v - (bNat : Int)) / 128
    by_cases hDone : (v' == 0 && !((b &&& 0x40) != 0)) || (v' == -1 && ((b &&& 0x40) != 0))
    · change (if (v' == 0 && !((b &&& 0x40) != 0)) || (v' == -1 && ((b &&& 0x40) != 0)) then (b :: acc).reverse else _) =
        acc.reverse ++ (if (v' == 0 && !((b &&& 0x40) != 0)) || (v' == -1 && ((b &&& 0x40) != 0)) then [b].reverse else _)
      simp only [hDone, ↓reduceIte, List.reverse_cons, List.reverse_nil, List.nil_append]
    · change (if (v' == 0 && !((b &&& 0x40) != 0)) || (v' == -1 && ((b &&& 0x40) != 0)) then _ else encSleb128.go f v' ((b ||| 0x80) :: acc)) =
        acc.reverse ++ (if (v' == 0 && !((b &&& 0x40) != 0)) || (v' == -1 && ((b &&& 0x40) != 0)) then _ else encSleb128.go f v' [b ||| 0x80])
      simp only [hDone, Bool.false_eq_true, ↓reduceIte]
      rw [ih v' ((b ||| 0x80) :: acc), ih v' [b ||| 0x80]]
      simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.append_assoc]

private theorem sleb_signbit_iff (bNat : Nat) (hb : bNat < 128) :
    ((UInt8.ofNat bNat &&& 0x40) != 0) = decide (64 ≤ bNat) := by
  have h1 : (UInt8.ofNat bNat).toNat = bNat := by
    simp only [UInt8.toNat_ofNat', Nat.mod_eq_of_lt (by omega : bNat < 256)]
  have hAnd : (UInt8.ofNat bNat &&& 0x40).toNat = bNat &&& 64 := by
    rw [UInt8.toNat_and, h1]; rfl
  have h64 : bNat &&& 64 = if 64 ≤ bNat then 64 else 0 := by
    apply Nat.eq_of_testBit_eq; intro i
    rw [Nat.testBit_and]
    by_cases hi : i = 6
    · subst hi
      have htb64 : (64 : Nat).testBit 6 = true := by decide
      rw [htb64, Bool.and_true]
      by_cases hle : 64 ≤ bNat
      · simp only [hle, ↓reduceIte, htb64]
        have hdiv : bNat / 64 = 1 := by omega
        rw [Nat.testBit, Nat.shiftRight_eq_div_pow, show (2 : Nat) ^ 6 = 64 by rfl, hdiv]
        rfl
      · simp only [hle, ↓reduceIte, Nat.zero_testBit]
        exact Nat.testBit_lt_two_pow (by omega : bNat < 2 ^ 6)
    · have htb : (64 : Nat).testBit i = false := by
        have : (64 : Nat) = 2 ^ 6 := rfl
        rw [this, Nat.testBit_two_pow]; simp [Ne.symm hi]
      rw [htb, Bool.and_false]
      split
      · exact htb.symm
      · simp
  by_cases hle : 64 ≤ bNat
  · simp only [hle, decide_true]
    have hne : (UInt8.ofNat bNat &&& 0x40) ≠ 0 := by
      intro hz; have := congrArg UInt8.toNat hz
      rw [hAnd, h64] at this; simp only [hle, ↓reduceIte] at this
      exact absurd this (by decide)
    simp [bne_iff_ne, hne]
  · simp only [hle, decide_false]
    have heq : (UInt8.ofNat bNat &&& 0x40) = 0 := by
      exact UInt8.toNat_inj.mp (by rw [hAnd, h64]; simp only [hle, ↓reduceIte]; rfl)
    simp [heq]

private theorem sleb_step_props (v : Int) :
    let low : Int := v % 128
    let bNat : Nat := (if low < 0 then low + 128 else low).toNat
    let v' : Int := (v - (bNat : Int)) / 128
    bNat < 128 ∧ v = (bNat : Int) + v' * 128 := by
  dsimp only
  have hMod := Int.emod_nonneg v (by omega : (128 : Int) ≠ 0)
  have hLt := Int.emod_lt_of_pos v (by omega : (0 : Int) < 128)
  have hNotNeg : ¬ (v % 128 < 0) := by omega
  simp only [hNotNeg, ↓reduceIte]
  have hToNat : ((v % 128).toNat : Int) = v % 128 := Int.toNat_of_nonneg hMod
  refine ⟨by omega, ?_⟩
  omega

private theorem int_ofNat_mul (a b : Nat) :
    Int.ofNat (a * b) = Int.ofNat a * Int.ofNat b := rfl

private theorem decSleb128Aux_encSleb128_go_pos (maxBits : Nat) (hMaxPos : 1 ≤ maxBits) :
    ∀ (f rem : Nat) (shift : Nat) (acc v : Int) (rest : List UInt8),
      1 ≤ f →
      f ≤ rem →
      shift + 7 * f ≥ maxBits →
      -(Int.ofNat (2 ^ (maxBits - 1))) ≤ acc + v * Int.ofNat (2 ^ shift) →
      acc + v * Int.ofNat (2 ^ shift) ≤ Int.ofNat (2 ^ (maxBits - 1)) - 1 →
      -(Int.ofNat (2 ^ (7 * f - 1))) ≤ v →
      v ≤ Int.ofNat (2 ^ (7 * f - 1)) - 1 →
      decSleb128Aux maxBits f shift acc (encSleb128.go rem v [] ++ rest) =
        some (acc + v * Int.ofNat (2 ^ shift), rest)
  | 0, _, _, _, _, _, hf, _, _, _, _, _, _ => by omega
  | f + 1, 0, _, _, _, _, _, hLe, _, _, _, _, _ => by omega
  | f + 1, rem + 1, shift, acc, v, rest, _, hLe, hGe, hLo, hHi, hVlo, hVhi => by
    have ⟨hbLt, hvSplit⟩ := sleb_step_props v
    let low : Int := v % 128
    let bNat : Nat := (if low < 0 then low + 128 else low).toNat
    let b : UInt8 := UInt8.ofNat bNat
    let v' : Int := (v - (bNat : Int)) / 128
    have hSign := sleb_signbit_iff bNat hbLt
    unfold encSleb128.go
    dsimp only
    change decSleb128Aux maxBits (f + 1) shift acc
      ((if (v' == 0 && !((b &&& 0x40) != 0)) || (v' == -1 && ((b &&& 0x40) != 0)) then
          [b].reverse
        else encSleb128.go rem v' [b ||| 0x80]) ++ rest) = _
    by_cases hDone : (v' == 0 && !((b &&& 0x40) != 0)) || (v' == -1 && ((b &&& 0x40) != 0))
    · simp only [hDone, ↓reduceIte, List.reverse_cons, List.reverse_nil, List.nil_append,
        List.cons_append]
      have ⟨hLow, hBit7⟩ := u8_low_and_7f bNat hbLt
      have hLow' : (b &&& 0x7F).toNat = bNat := hLow
      have hBit7' : (b &&& 0x80) = 0 := hBit7
      unfold decSleb128Aux
      simp only [hLow', hBit7', beq_self_eq_true, ↓reduceIte]
      have hSignedEq :
          (if ((b &&& 0x40) != 0) then
            acc + Int.ofNat bNat * Int.ofNat (2 ^ shift) - Int.ofNat (2 ^ (shift + 7))
          else
            acc + Int.ofNat bNat * Int.ofNat (2 ^ shift)) =
          acc + v * Int.ofNat (2 ^ shift) := by
        have hPow : Int.ofNat (2 ^ (shift + 7)) = 128 * Int.ofNat (2 ^ shift) := by
          rw [Nat.pow_add, int_ofNat_mul, Int.mul_comm]; rfl
        have hSplitI : v = Int.ofNat bNat + v' * 128 := hvSplit
        rw [hSign] at hDone ⊢
        by_cases h64 : 64 ≤ bNat
        · have hv'Eq : v' = -1 := by
            simp only [h64, decide_true, Bool.not_true, Bool.and_false, Bool.false_or, Bool.and_true,
              beq_iff_eq] at hDone
            exact hDone
          simp only [h64, decide_true, ↓reduceIte]
          rw [hv'Eq] at hSplitI
          rw [hPow, hSplitI]
          have hDist : (Int.ofNat bNat + (-1 : Int) * 128) * Int.ofNat (2 ^ shift) =
              Int.ofNat bNat * Int.ofNat (2 ^ shift) - 128 * Int.ofNat (2 ^ shift) := by
            rw [Int.add_mul, Int.mul_assoc]; simp [Int.sub_eq_add_neg]
          rw [hDist]
          omega
        · have hv'Eq : v' = 0 := by
            simp only [h64, decide_false, Bool.not_false, Bool.and_true, Bool.and_false, Bool.or_false,
              beq_iff_eq] at hDone
            exact hDone
          simp only [h64, decide_false, Bool.false_eq_true, ↓reduceIte]
          rw [hv'Eq] at hSplitI
          simp only [Int.zero_mul, Int.add_zero] at hSplitI
          rw [hSplitI]
      rw [hSignedEq]
      have hRange : decide (-(Int.ofNat (2 ^ (maxBits - 1))) ≤ acc + v * Int.ofNat (2 ^ shift) ∧
          acc + v * Int.ofNat (2 ^ shift) ≤ Int.ofNat (2 ^ (maxBits - 1)) - 1) = true :=
        decide_eq_true ⟨hLo, hHi⟩
      simp only [hRange, ↓reduceIte]
    · simp only [hDone, Bool.false_eq_true, ↓reduceIte]
      rw [encSleb128_go_append rem v' [b ||| 0x80]]
      simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append]
      have ⟨hLow, hBit7⟩ := u8_high_or_80 bNat hbLt
      have hLow' : ((b ||| 0x80) &&& 0x7F).toNat = bNat := hLow
      have hBit7Beq : ((b ||| 0x80) &&& 0x80 == 0) = false := beq_false_of_ne hBit7
      unfold decSleb128Aux
      simp only [hLow', hBit7Beq, Bool.false_eq_true, ↓reduceIte]
      have hSplitI : v = Int.ofNat bNat + v' * 128 := hvSplit
      have hfPos : 1 ≤ f := by
        cases f with
        | zero =>
          have hRange : -64 ≤ v ∧ v ≤ 63 := by
            have h64v : Int.ofNat (2 ^ (7 * 1 - 1)) = 64 := rfl
            rw [h64v] at hVlo hVhi
            omega
          have hCases : (v' = 0 ∧ ¬ (64 ≤ bNat)) ∨ (v' = -1 ∧ 64 ≤ bNat) := by omega
          rw [hSign] at hDone
          rcases hCases with ⟨hv0, hlt⟩ | ⟨hvm1, hge⟩
          · simp [hv0, hlt] at hDone
          · simp [hvm1, hge] at hDone
        | succ _ => omega
      have hPow : Int.ofNat (2 ^ (shift + 7)) = 128 * Int.ofNat (2 ^ shift) := by
        rw [Nat.pow_add, int_ofNat_mul, Int.mul_comm]; rfl
      have hAccNext :
          (acc + Int.ofNat bNat * Int.ofNat (2 ^ shift)) + v' * Int.ofNat (2 ^ (shift + 7)) =
          acc + v * Int.ofNat (2 ^ shift) := by
        have hM : v' * (128 * Int.ofNat (2 ^ shift)) = (v' * 128) * Int.ofNat (2 ^ shift) := by
          rw [Int.mul_assoc]
        have hD : (Int.ofNat bNat + v' * 128) * Int.ofNat (2 ^ shift) =
            Int.ofNat bNat * Int.ofNat (2 ^ shift) + (v' * 128) * Int.ofNat (2 ^ shift) :=
          Int.add_mul _ _ _
        rw [hPow, hM, hSplitI, hD]
        omega
      have hV'Bounds : -(Int.ofNat (2 ^ (7 * f - 1))) ≤ v' ∧ v' ≤ Int.ofNat (2 ^ (7 * f - 1)) - 1 := by
        have hPow7 : 2 ^ (7 * (f + 1) - 1) = 128 * 2 ^ (7 * f - 1) := by
          have : 7 * (f + 1) - 1 = 7 + (7 * f - 1) := by omega
          rw [this, Nat.pow_add]
        have hPow7I : Int.ofNat (2 ^ (7 * (f + 1) - 1)) = 128 * Int.ofNat (2 ^ (7 * f - 1)) := by
          rw [hPow7, int_ofNat_mul]; rfl
        rw [hPow7I] at hVlo hVhi
        omega
      have ih := decSleb128Aux_encSleb128_go_pos maxBits hMaxPos f rem (shift + 7)
        (acc + Int.ofNat bNat * Int.ofNat (2 ^ shift)) v' rest
        hfPos (by omega) (by omega)
        (by rw [hAccNext]; exact hLo) (by rw [hAccNext]; exact hHi)
        hV'Bounds.1 hV'Bounds.2
      rw [hAccNext] at ih
      exact ih

theorem decSleb32_encSleb128 (v : Int) (hLo : -2147483648 ≤ v) (hHi : v ≤ 2147483647)
    (rest : List UInt8) :
    decSleb32 (encSleb128 v ++ rest) = some (v, rest) := by
  unfold decSleb32 encSleb128
  have h := decSleb128Aux_encSleb128_go_pos 32 (by omega) 5 10 0 0 v rest
    (by omega) (by omega) (by omega) (by simpa using hLo) (by simpa using hHi)
    (by change -17179869184 ≤ v; omega) (by change v ≤ 17179869183; omega)
  simpa using h

theorem decSleb64_encSleb128 (v : Int) (hLo : -9223372036854775808 ≤ v)
    (hHi : v ≤ 9223372036854775807) (rest : List UInt8) :
    decSleb64 (encSleb128 v ++ rest) = some (v, rest) := by
  unfold decSleb64 encSleb128
  have h := decSleb128Aux_encSleb128_go_pos 64 (by omega) 10 10 0 0 v rest
    (by omega) (by omega) (by omega) (by simpa using hLo) (by simpa using hHi)
    (by change -590295810358705651712 ≤ v; omega) (by change v ≤ 590295810358705651711; omega)
  simpa using h

private theorem byte_extract_toNat (v : BitVec 32) (k : Nat) :
    ((v >>> k) &&& 0xFF#32).toNat.toUInt8.toNat = (v.toNat / 2 ^ k) % 256 := by
  have h1 : ((v >>> k) &&& 0xFF#32).toNat = (v.toNat / 2 ^ k) % 256 := by
    rw [BitVec.toNat_and, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    have hff : (0xFF#32).toNat = 2 ^ 8 - 1 := rfl
    rw [hff, Nat.and_two_pow_sub_one_eq_mod]
  rw [h1, Nat.toUInt8, UInt8.toNat_ofNat']
  exact Nat.mod_eq_of_lt (Nat.mod_lt _ (by omega))

private theorem bv32_bytes_reconstruct (x : Nat) (hx : x < 2 ^ 32) :
    ((x % 256) % 2 ^ 32) ||| (((((x / 2 ^ 8) % 256) % 2 ^ 32) <<< 8) % 2 ^ 32) |||
    (((((x / 2 ^ 16) % 256) % 2 ^ 32) <<< 16) % 2 ^ 32) |||
    (((((x / 2 ^ 24) % 256) % 2 ^ 32) <<< 24) % 2 ^ 32) = x := by
  have hb0 : x % 256 < 256 := Nat.mod_lt _ (by omega)
  have hb1 : (x / 2 ^ 8) % 256 < 256 := Nat.mod_lt _ (by omega)
  have hb2 : (x / 2 ^ 16) % 256 < 256 := Nat.mod_lt _ (by omega)
  have hb3 : (x / 2 ^ 24) % 256 < 256 := Nat.mod_lt _ (by omega)
  have m0 : (x % 256) % 2 ^ 32 = x % 256 := Nat.mod_eq_of_lt (by omega)
  have m1 : ((x / 2 ^ 8) % 256) % 2 ^ 32 = (x / 2 ^ 8) % 256 := Nat.mod_eq_of_lt (by omega)
  have m2 : ((x / 2 ^ 16) % 256) % 2 ^ 32 = (x / 2 ^ 16) % 256 := Nat.mod_eq_of_lt (by omega)
  have m3 : ((x / 2 ^ 24) % 256) % 2 ^ 32 = (x / 2 ^ 24) % 256 := Nat.mod_eq_of_lt (by omega)
  rw [m0, m1, m2, m3]
  have hm1 : (((x / 2 ^ 8) % 256) <<< 8) % 2 ^ 32 = ((x / 2 ^ 8) % 256) <<< 8 := by
    rw [Nat.shiftLeft_eq]; exact Nat.mod_eq_of_lt (by omega)
  have hm2 : (((x / 2 ^ 16) % 256) <<< 16) % 2 ^ 32 = ((x / 2 ^ 16) % 256) <<< 16 := by
    rw [Nat.shiftLeft_eq]; exact Nat.mod_eq_of_lt (by omega)
  have hm3 : (((x / 2 ^ 24) % 256) <<< 24) % 2 ^ 32 = ((x / 2 ^ 24) % 256) <<< 24 := by
    rw [Nat.shiftLeft_eq]; exact Nat.mod_eq_of_lt (by omega)
  rw [hm1, hm2, hm3]
  rw [or_shl_eq_add (x % 256) ((x / 2 ^ 8) % 256) 8 hb0]
  rw [or_shl_eq_add (x % 256 + (x / 2 ^ 8) % 256 * 2 ^ 8) ((x / 2 ^ 16) % 256) 16 (by omega)]
  rw [or_shl_eq_add (x % 256 + (x / 2 ^ 8) % 256 * 2 ^ 8 + (x / 2 ^ 16) % 256 * 2 ^ 16)
    ((x / 2 ^ 24) % 256) 24 (by omega)]
  omega

theorem decBv32LE_encBv32LE (v : BitVec 32) (rest : List UInt8) :
    decBv32LE (encBv32LE v ++ rest) = some (v, rest) := by
  unfold encBv32LE decBv32LE
  simp only [List.cons_append, List.nil_append]
  congr 2
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_or, BitVec.toNat_or, BitVec.toNat_or,
      BitVec.toNat_shiftLeft, BitVec.toNat_shiftLeft, BitVec.toNat_shiftLeft]
  have hb0e : (v &&& 0xFF#32).toNat.toUInt8.toNat = v.toNat % 256 := by
    have := byte_extract_toNat v 0
    simpa using this
  have hb1e := byte_extract_toNat v 8
  have hb2e := byte_extract_toNat v 16
  have hb3e := byte_extract_toNat v 24
  simp only [BitVec.toNat_ofNat, hb0e, hb1e, hb2e, hb3e]
  exact bv32_bytes_reconstruct v.toNat v.isLt

-- ============================================================================
-- Section 2: Structural `decWasmStr`, `decVec`, `decSectionWithId`, `decWasmExprAux`
-- ============================================================================

theorem decWasmStr_encWasmStr (s : String) (hLen : s.toList.length < 2 ^ 32)
    (hAscii : s.toList.all (fun c => decide (c.toNat < 128)) = true)
    (rest : List UInt8) :
    decWasmStr (encWasmStr s ++ rest) = some (s, rest) := by
  unfold decWasmStr encWasmStr
  rw [List.append_assoc]
  have hMapLen : (s.toList.map fun c => UInt8.ofNat (c.toNat &&& 0x7F)).length = s.toList.length := by
    simp
  rw [decUleb128_encUleb128 _ (by rw [hMapLen]; exact hLen)]
  dsimp only
  have hGe : ¬ ((s.toList.map (fun c => UInt8.ofNat (c.toNat &&& 0x7F)) ++ rest).length <
      (s.toList.map fun c => UInt8.ofNat (c.toNat &&& 0x7F)).length) := by
    rw [List.length_append]; omega
  simp only [hGe, ↓reduceIte, List.take_left, List.drop_left]
  have hAll : (s.toList.map fun c => UInt8.ofNat (c.toNat &&& 0x7F)).all
      (fun b => decide (b.toNat < 128)) = true := by
    rw [List.all_map, List.all_eq_true]
    intro c hc
    have hLt : c.toNat < 128 := decide_eq_true_eq.mp (List.all_eq_true.mp hAscii c hc)
    have hAnd : c.toNat &&& 0x7F = c.toNat := by
      have := Nat.and_two_pow_sub_one_eq_mod c.toNat 7
      simpa [Nat.mod_eq_of_lt hLt] using this
    simp only [Function.comp_apply, hAnd, UInt8.toNat_ofNat',
      Nat.mod_eq_of_lt (by omega : c.toNat < 256), decide_eq_true_eq]
    exact hLt
  simp only [hAll, ↓reduceIte]
  have hChars : (s.toList.map (fun c => UInt8.ofNat (c.toNat &&& 0x7F))).map
      (fun b => Char.ofNat b.toNat) = s.toList := by
    rw [List.map_map]
    refine Eq.trans ?_ (List.map_id s.toList)
    apply List.map_congr_left
    intro c hc
    have hLt : c.toNat < 128 := decide_eq_true_eq.mp (List.all_eq_true.mp hAscii c hc)
    have hAnd : c.toNat &&& 0x7F = c.toNat := by
      have := Nat.and_two_pow_sub_one_eq_mod c.toNat 7
      simpa [Nat.mod_eq_of_lt hLt] using this
    simp only [Function.comp_apply, id_eq, hAnd, UInt8.toNat_ofNat',
      Nat.mod_eq_of_lt (by omega : c.toNat < 256), Char.ofNat_toNat]
  rw [hChars, String.ofList_toList]

theorem decExactList_enc {α : Type} (enc : α → List UInt8) (dec : List UInt8 → Option (α × List UInt8))
    (xs : List α) (hItems : ∀ x, x ∈ xs → ∀ r, dec (enc x ++ r) = some (x, r))
    (rest : List UInt8) :
    decExactList dec xs.length ((xs.map enc).flatten ++ rest) = some (xs, rest) := by
  induction xs with
  | nil => rfl
  | cons x tl ih =>
    simp only [List.length_cons, List.map_cons, List.flatten_cons, List.append_assoc]
    unfold decExactList
    rw [hItems x List.mem_cons_self]
    dsimp only
    rw [ih (fun y hy => hItems y (List.mem_cons_of_mem x hy))]

theorem decVec_encWasmVec {α : Type} (enc : α → List UInt8) (dec : List UInt8 → Option (α × List UInt8))
    (xs : List α) (hLen : xs.length < 2 ^ 32)
    (hItems : ∀ x, x ∈ xs → ∀ r, dec (enc x ++ r) = some (x, r))
    (rest : List UInt8) :
    decVec dec (encWasmVec (xs.map enc) ++ rest) = some (xs, rest) := by
  unfold decVec encWasmVec
  rw [List.append_assoc, List.length_map]
  rw [decUleb128_encUleb128 xs.length hLen]
  exact decExactList_enc enc dec xs hItems rest

theorem decSectionWithId_encWasmSection (sid : UInt8) (payload rest : List UInt8)
    (hLen : payload.length < 2 ^ 32) :
    decSectionWithId sid (encWasmSection sid payload ++ rest) = some (payload, rest) := by
  unfold decSectionWithId encWasmSection
  simp only [List.cons_append, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
  rw [List.append_assoc, decUleb128_encUleb128 payload.length hLen]
  dsimp only
  have hGe : ¬ ((payload ++ rest).length < payload.length) := by rw [List.length_append]; omega
  simp only [hGe, ↓reduceIte, List.take_left, List.drop_left]

-- Predicate characterizing AST instructions whose encoding roundtrips through `decWasmExprAux`.
mutual
def wasmInstEncodable : WasmInst → Bool
  | .nop | .drop | .select | .ret
  | .f32Const _
  | .i32Eqz | .i32Eq | .i32Ne | .i32LtS | .i32LtU | .i32GtS | .i32LeU | .i32GeU
  | .i64Eqz | .i64Eq | .i64LtS
  | .f32Eq | .f32Lt | .f32Gt
  | .i32Add | .i32Sub | .i32Mul | .i32DivS | .i32DivU | .i32RemS | .i32RemU
  | .i32And | .i32Or | .i32Xor | .i32Shl | .i32ShrS | .i32ShrU
  | .i64Add | .i64Sub | .i64Mul | .i64DivS | .i64DivU | .i64RemS | .i64RemU
  | .i64And | .i64Or | .i64Xor | .i64Shl | .i64ShrS | .i64ShrU
  | .f32Abs | .f32Neg | .f32Sqrt | .f32Add | .f32Sub | .f32Mul | .f32Div
  | .i32WrapI64 | .i64ExtendI32S | .i64ExtendI32U
  | .i32ReinterpretF32 | .f32ReinterpretI32 => true
  | .block _ body => wasmInstsEncodable body
  | .loop _ body => wasmInstsEncodable body
  | .ifElse bt tb eb =>
    (if eb.isEmpty then bt == .empty else true) && wasmInstsEncodable tb && wasmInstsEncodable eb
  | .br d | .brIf d | .call d | .localGet d | .localSet d | .localTee d =>
    decide (d < 2 ^ 32)
  | .i32Load al off | .i32Store al off | .f32Store al off =>
    decide (al ≤ 2 ∧ off < 2 ^ 32)
  | .i64Load al off | .i64Store al off =>
    decide (al ≤ 3 ∧ off < 2 ^ 32)
  | .i32Const v => decide (-2147483648 ≤ v ∧ v ≤ 2147483647)
  | .i64Const v => decide (-9223372036854775808 ≤ v ∧ v ≤ 9223372036854775807)

def wasmInstsEncodable : List WasmInst → Bool
  | [] => true
  | i :: rest => wasmInstEncodable i && wasmInstsEncodable rest
end

private theorem decBlockType_encBlockType (bt : WasmBlockType) :
    decBlockType (encBlockType bt) = some bt := by
  cases bt with
  | empty => rfl
  | val t => cases t <;> rfl

private theorem decValType_encValType (t : WasmValType) :
    decValType (encValType t) = some t := by
  cases t <;> rfl

private theorem decExportKind_encExportKind (k : WasmExportKind) :
    decExportKind (encExportKind k) = some k := by
  cases k <;> rfl

private theorem encWasmInst_pos (i : WasmInst) : 1 ≤ (encWasmInst i).length := by
  cases i with
  | ifElse bt tb eb =>
    unfold encWasmInst; split <;> simp
  | _ => simp [encWasmInst]

private theorem decWasmExprAux_mono :
    ∀ (f1 f2 : Nat) (bs : List UInt8) (acc : List WasmInst) (res : List WasmInst × Bool × List UInt8),
      decWasmExprAux f1 bs acc = some res → f1 ≤ f2 →
      decWasmExprAux f2 bs acc = some res
  | 0, _, _, _, _, h, _ => by simp [decWasmExprAux] at h
  | _ + 1, 0, _, _, _, _, hLe => by omega
  | f1 + 1, f2 + 1, [], _, _, h, _ => by simp [decWasmExprAux] at h
  | f1 + 1, f2 + 1, b :: rest, acc, res, h, hLe => by
    unfold decWasmExprAux at h ⊢
    by_cases hB : b == 0x0B
    · simpa [hB] using h
    · simp only [hB, Bool.false_eq_true, ↓reduceIte] at h ⊢
      by_cases h5 : b == 0x05
      · simpa [h5] using h
      · simp only [h5, Bool.false_eq_true, ↓reduceIte] at h ⊢
        by_cases h2 : b == 0x02
        · simp only [h2, ↓reduceIte] at h ⊢
          cases rest with
          | nil => exact h
          | cons btB r1 =>
            cases hBt : decBlockType btB with
            | none => simp [hBt] at h
            | some bt =>
              simp only [hBt] at h ⊢
              cases hSub : decWasmExprAux f1 r1 [] with
              | none => simp [hSub] at h
              | some sub =>
                rcases sub with ⟨body, isE, r2⟩
                cases isE with
                | true => simp [hSub] at h
                | false =>
                  simp only [hSub] at h
                  rw [decWasmExprAux_mono f1 f2 r1 [] (body, false, r2) hSub (by omega)]
                  exact decWasmExprAux_mono f1 f2 r2 (.block bt body :: acc) res h (by omega)
        · simp only [h2, Bool.false_eq_true, ↓reduceIte] at h ⊢
          by_cases h3 : b == 0x03
          · simp only [h3, ↓reduceIte] at h ⊢
            cases rest with
            | nil => exact h
            | cons btB r1 =>
              cases hBt : decBlockType btB with
              | none => simp [hBt] at h
              | some bt =>
                simp only [hBt] at h ⊢
                cases hSub : decWasmExprAux f1 r1 [] with
                | none => simp [hSub] at h
                | some sub =>
                  rcases sub with ⟨body, isE, r2⟩
                  cases isE with
                  | true => simp [hSub] at h
                  | false =>
                    simp only [hSub] at h
                    rw [decWasmExprAux_mono f1 f2 r1 [] (body, false, r2) hSub (by omega)]
                    exact decWasmExprAux_mono f1 f2 r2 (.loop bt body :: acc) res h (by omega)
          · simp only [h3, Bool.false_eq_true, ↓reduceIte] at h ⊢
            by_cases h4 : b == 0x04
            · simp only [h4, ↓reduceIte] at h ⊢
              cases rest with
              | nil => exact h
              | cons btB r1 =>
                cases hBt : decBlockType btB with
                | none => simp [hBt] at h
                | some bt =>
                  simp only [hBt] at h ⊢
                  cases hSub : decWasmExprAux f1 r1 [] with
                  | none => simp [hSub] at h
                  | some sub =>
                    rcases sub with ⟨tb, isE, r2⟩
                    cases isE with
                    | false =>
                      simp only [hSub] at h
                      rw [decWasmExprAux_mono f1 f2 r1 [] (tb, false, r2) hSub (by omega)]
                      cases bt with
                      | empty => exact decWasmExprAux_mono f1 f2 r2 (.ifElse .empty tb [] :: acc) res h (by omega)
                      | val _ => exact h
                    | true =>
                      simp only [hSub] at h
                      rw [decWasmExprAux_mono f1 f2 r1 [] (tb, true, r2) hSub (by omega)]
                      dsimp only
                      cases hEb : decWasmExprAux f1 r2 [] with
                      | none => simp [hEb] at h
                      | some sub2 =>
                        rcases sub2 with ⟨eb, isE2, r3⟩
                        cases isE2 with
                        | true => simp [hEb] at h
                        | false =>
                          simp only [hEb] at h
                          rw [decWasmExprAux_mono f1 f2 r2 [] (eb, false, r3) hEb (by omega)]
                          exact decWasmExprAux_mono f1 f2 r3 (.ifElse bt tb eb :: acc) res h (by omega)
            · simp only [h4, Bool.false_eq_true, ↓reduceIte] at h ⊢
              have hMonoOpt : ∀ (s : Option (WasmInst × List UInt8)),
                  (match s with
                   | none => none
                   | some (inst, r1) => decWasmExprAux f1 r1 (inst :: acc)) = some res →
                  (match s with
                   | none => none
                   | some (inst, r1) => decWasmExprAux f2 r1 (inst :: acc)) = some res := by
                intro s hs
                cases s with
                | none => cases hs
                | some pair =>
                  rcases pair with ⟨inst, r1⟩
                  exact decWasmExprAux_mono f1 f2 r1 (inst :: acc) res hs (by omega)
              exact hMonoOpt _ h

mutual
private theorem decWasmExprAux_encWasmInst (inst : WasmInst) (hOk : wasmInstEncodable inst = true) :
    ∀ (f : Nat) (acc : List WasmInst) (tail : List UInt8) (res : List WasmInst × Bool × List UInt8),
      decWasmExprAux f tail (inst :: acc) = some res →
      decWasmExprAux (f + (encWasmInst inst).length) (encWasmInst inst ++ tail) acc = some res := by
  cases inst with
  | block bt body =>
    intro f acc tail res hTail
    have hBodyOk : wasmInstsEncodable body = true := hOk
    have hLen : (encWasmInst (.block bt body)).length = (encWasmInsts body).length + 3 := by
      simp [encWasmInst]
    rw [hLen]
    have hFuel : f + ((encWasmInsts body).length + 3) = (f + (encWasmInsts body).length + 2) + 1 := by omega
    rw [hFuel]
    unfold encWasmInst
    simp only [List.cons_append, List.append_assoc, List.nil_append]
    unfold decWasmExprAux
    simp only [decBlockType_encBlockType bt,
      show ((0x02 : UInt8) == 0x0B) = false by rfl,
      show ((0x02 : UInt8) == 0x05) = false by rfl,
      show ((0x02 : UInt8) == 0x02) = true by rfl,
      Bool.false_eq_true, ↓reduceIte]
    have hInner := decWasmExprAux_encWasmInsts_end body hBodyOk (f + 1) [] tail (by omega)
    have hInner' := decWasmExprAux_mono (f + 1 + (encWasmInsts body).length)
      (f + (encWasmInsts body).length + 2) _ _ _ hInner (by omega)
    rw [hInner']
    simp only [List.reverse_nil, List.nil_append]
    exact decWasmExprAux_mono f (f + (encWasmInsts body).length + 2) tail _ res hTail (by omega)
  | loop bt body =>
    intro f acc tail res hTail
    have hBodyOk : wasmInstsEncodable body = true := hOk
    have hLen : (encWasmInst (.loop bt body)).length = (encWasmInsts body).length + 3 := by
      simp [encWasmInst]
    rw [hLen]
    have hFuel : f + ((encWasmInsts body).length + 3) = (f + (encWasmInsts body).length + 2) + 1 := by omega
    rw [hFuel]
    unfold encWasmInst
    simp only [List.cons_append, List.append_assoc, List.nil_append]
    unfold decWasmExprAux
    simp only [decBlockType_encBlockType bt,
      show ((0x03 : UInt8) == 0x0B) = false by rfl,
      show ((0x03 : UInt8) == 0x05) = false by rfl,
      show ((0x03 : UInt8) == 0x02) = false by rfl,
      show ((0x03 : UInt8) == 0x03) = true by rfl,
      Bool.false_eq_true, ↓reduceIte]
    have hInner := decWasmExprAux_encWasmInsts_end body hBodyOk (f + 1) [] tail (by omega)
    have hInner' := decWasmExprAux_mono (f + 1 + (encWasmInsts body).length)
      (f + (encWasmInsts body).length + 2) _ _ _ hInner (by omega)
    rw [hInner']
    simp only [List.reverse_nil, List.nil_append]
    exact decWasmExprAux_mono f (f + (encWasmInsts body).length + 2) tail _ res hTail (by omega)
  | ifElse bt tb eb =>
    intro f acc tail res hTail
    unfold wasmInstEncodable at hOk
    simp only [Bool.and_eq_true] at hOk
    rcases hOk with ⟨⟨hBtEmpty, hTbOk⟩, hEbOk⟩
    cases eb with
    | nil =>
      simp only [List.isEmpty_nil, ↓reduceIte] at hBtEmpty
      have hBt : bt = .empty := by
        cases bt with
        | empty => rfl
        | val t => cases t <;> exact absurd hBtEmpty (by decide)
      subst hBt
      have hLen : (encWasmInst (.ifElse .empty tb [])).length = (encWasmInsts tb).length + 3 := by
        simp [encWasmInst]
      rw [hLen]
      have hFuel : f + ((encWasmInsts tb).length + 3) = (f + (encWasmInsts tb).length + 2) + 1 := by omega
      rw [hFuel]
      unfold encWasmInst
      simp only [List.isEmpty_nil, ↓reduceIte, List.cons_append, List.append_assoc, List.nil_append]
      unfold decWasmExprAux
      simp only [decBlockType_encBlockType .empty,
        show ((0x04 : UInt8) == 0x0B) = false by rfl,
        show ((0x04 : UInt8) == 0x05) = false by rfl,
        show ((0x04 : UInt8) == 0x02) = false by rfl,
        show ((0x04 : UInt8) == 0x03) = false by rfl,
        show ((0x04 : UInt8) == 0x04) = true by rfl,
        Bool.false_eq_true, ↓reduceIte]
      have hInner := decWasmExprAux_encWasmInsts_end tb hTbOk (f + 1) [] tail (by omega)
      have hInner' := decWasmExprAux_mono (f + 1 + (encWasmInsts tb).length)
        (f + (encWasmInsts tb).length + 2) _ _ _ hInner (by omega)
      rw [hInner']
      simp only [List.reverse_nil, List.nil_append]
      exact decWasmExprAux_mono f (f + (encWasmInsts tb).length + 2) tail _ res hTail (by omega)
    | cons e0 es =>
      have hLen : (encWasmInst (.ifElse bt tb (e0 :: es))).length =
          (encWasmInsts tb).length + (encWasmInsts (e0 :: es)).length + 4 := by
        simp [encWasmInst]; omega
      rw [hLen]
      have hFuel : f + ((encWasmInsts tb).length + (encWasmInsts (e0 :: es)).length + 4) =
          (f + (encWasmInsts tb).length + (encWasmInsts (e0 :: es)).length + 3) + 1 := by omega
      rw [hFuel]
      unfold encWasmInst
      simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, List.cons_append,
        List.append_assoc, List.nil_append]
      unfold decWasmExprAux
      simp only [decBlockType_encBlockType bt,
        show ((0x04 : UInt8) == 0x0B) = false by rfl,
        show ((0x04 : UInt8) == 0x05) = false by rfl,
        show ((0x04 : UInt8) == 0x02) = false by rfl,
        show ((0x04 : UInt8) == 0x03) = false by rfl,
        show ((0x04 : UInt8) == 0x04) = true by rfl,
        Bool.false_eq_true, ↓reduceIte]
      have hTb := decWasmExprAux_encWasmInsts_else tb hTbOk (f + 1) []
        (encWasmInsts (e0 :: es) ++ 0x0B :: tail) (by omega)
      have hTb' := decWasmExprAux_mono (f + 1 + (encWasmInsts tb).length)
        (f + (encWasmInsts tb).length + (encWasmInsts (e0 :: es)).length + 3) _ _ _ hTb (by omega)
      rw [hTb']
      simp only [List.reverse_nil, List.nil_append]
      have hEb := decWasmExprAux_encWasmInsts_end (e0 :: es) hEbOk (f + 1) [] tail (by omega)
      have hEb' := decWasmExprAux_mono (f + 1 + (encWasmInsts (e0 :: es)).length)
        (f + (encWasmInsts tb).length + (encWasmInsts (e0 :: es)).length + 3) _ _ _ hEb (by omega)
      rw [hEb']
      simp only [List.reverse_nil, List.nil_append]
      exact decWasmExprAux_mono f
        (f + (encWasmInsts tb).length + (encWasmInsts (e0 :: es)).length + 3) tail _ res hTail (by omega)
  | br d =>
    intro f acc tail res hTail
    have hd : d < 2 ^ 32 := decide_eq_true_eq.mp hOk
    have hPos : 1 ≤ (encWasmInst (.br d)).length := encWasmInst_pos _
    obtain ⟨k, hk⟩ : ∃ k, f + (encWasmInst (.br d)).length = (f + k) + 1 := ⟨(encWasmInst (.br d)).length - 1, by omega⟩
    rw [hk]; unfold encWasmInst decWasmExprAux
    simp only [List.cons_append, decUleb128_encUleb128 d hd, Option.map_some]
    exact decWasmExprAux_mono f (f + k) tail _ res hTail (by omega)
  | brIf d =>
    intro f acc tail res hTail
    have hd : d < 2 ^ 32 := decide_eq_true_eq.mp hOk
    have hPos : 1 ≤ (encWasmInst (.brIf d)).length := encWasmInst_pos _
    obtain ⟨k, hk⟩ : ∃ k, f + (encWasmInst (.brIf d)).length = (f + k) + 1 := ⟨(encWasmInst (.brIf d)).length - 1, by omega⟩
    rw [hk]; unfold encWasmInst decWasmExprAux
    simp only [List.cons_append, decUleb128_encUleb128 d hd, Option.map_some]
    exact decWasmExprAux_mono f (f + k) tail _ res hTail (by omega)
  | call d =>
    intro f acc tail res hTail
    have hd : d < 2 ^ 32 := decide_eq_true_eq.mp hOk
    have hPos : 1 ≤ (encWasmInst (.call d)).length := encWasmInst_pos _
    obtain ⟨k, hk⟩ : ∃ k, f + (encWasmInst (.call d)).length = (f + k) + 1 := ⟨(encWasmInst (.call d)).length - 1, by omega⟩
    rw [hk]; unfold encWasmInst decWasmExprAux
    simp only [List.cons_append, decUleb128_encUleb128 d hd, Option.map_some]
    exact decWasmExprAux_mono f (f + k) tail _ res hTail (by omega)
  | localGet d =>
    intro f acc tail res hTail
    have hd : d < 2 ^ 32 := decide_eq_true_eq.mp hOk
    have hPos : 1 ≤ (encWasmInst (.localGet d)).length := encWasmInst_pos _
    obtain ⟨k, hk⟩ : ∃ k, f + (encWasmInst (.localGet d)).length = (f + k) + 1 := ⟨(encWasmInst (.localGet d)).length - 1, by omega⟩
    rw [hk]; unfold encWasmInst decWasmExprAux
    simp only [List.cons_append, decUleb128_encUleb128 d hd, Option.map_some]
    exact decWasmExprAux_mono f (f + k) tail _ res hTail (by omega)
  | localSet d =>
    intro f acc tail res hTail
    have hd : d < 2 ^ 32 := decide_eq_true_eq.mp hOk
    have hPos : 1 ≤ (encWasmInst (.localSet d)).length := encWasmInst_pos _
    obtain ⟨k, hk⟩ : ∃ k, f + (encWasmInst (.localSet d)).length = (f + k) + 1 := ⟨(encWasmInst (.localSet d)).length - 1, by omega⟩
    rw [hk]; unfold encWasmInst decWasmExprAux
    simp only [List.cons_append, decUleb128_encUleb128 d hd, Option.map_some]
    exact decWasmExprAux_mono f (f + k) tail _ res hTail (by omega)
  | localTee d =>
    intro f acc tail res hTail
    have hd : d < 2 ^ 32 := decide_eq_true_eq.mp hOk
    have hPos : 1 ≤ (encWasmInst (.localTee d)).length := encWasmInst_pos _
    obtain ⟨k, hk⟩ : ∃ k, f + (encWasmInst (.localTee d)).length = (f + k) + 1 := ⟨(encWasmInst (.localTee d)).length - 1, by omega⟩
    rw [hk]; unfold encWasmInst decWasmExprAux
    simp only [List.cons_append, decUleb128_encUleb128 d hd, Option.map_some]
    exact decWasmExprAux_mono f (f + k) tail _ res hTail (by omega)
  | i32Load al off =>
    intro f acc tail res hTail
    have ⟨hAl, hOff⟩ : al ≤ 2 ∧ off < 2 ^ 32 := decide_eq_true_eq.mp hOk
    have hPos : 1 ≤ (encWasmInst (.i32Load al off)).length := encWasmInst_pos _
    obtain ⟨k, hk⟩ : ∃ k, f + (encWasmInst (.i32Load al off)).length = (f + k) + 1 := ⟨(encWasmInst (.i32Load al off)).length - 1, by omega⟩
    rw [hk]; unfold encWasmInst decWasmExprAux
    simp only [List.cons_append, List.append_assoc, decUleb128_encUleb128 al (by omega), decUleb128_encUleb128 off hOff, hAl, ↓reduceIte, Option.map_some]
    exact decWasmExprAux_mono f (f + k) tail _ res hTail (by omega)
  | i32Store al off =>
    intro f acc tail res hTail
    have ⟨hAl, hOff⟩ : al ≤ 2 ∧ off < 2 ^ 32 := decide_eq_true_eq.mp hOk
    have hPos : 1 ≤ (encWasmInst (.i32Store al off)).length := encWasmInst_pos _
    obtain ⟨k, hk⟩ : ∃ k, f + (encWasmInst (.i32Store al off)).length = (f + k) + 1 := ⟨(encWasmInst (.i32Store al off)).length - 1, by omega⟩
    rw [hk]; unfold encWasmInst decWasmExprAux
    simp only [List.cons_append, List.append_assoc, decUleb128_encUleb128 al (by omega), decUleb128_encUleb128 off hOff, hAl, ↓reduceIte, Option.map_some]
    exact decWasmExprAux_mono f (f + k) tail _ res hTail (by omega)
  | f32Store al off =>
    intro f acc tail res hTail
    have ⟨hAl, hOff⟩ : al ≤ 2 ∧ off < 2 ^ 32 := decide_eq_true_eq.mp hOk
    have hPos : 1 ≤ (encWasmInst (.f32Store al off)).length := encWasmInst_pos _
    obtain ⟨k, hk⟩ : ∃ k, f + (encWasmInst (.f32Store al off)).length = (f + k) + 1 := ⟨(encWasmInst (.f32Store al off)).length - 1, by omega⟩
    rw [hk]; unfold encWasmInst decWasmExprAux
    simp only [List.cons_append, List.append_assoc, decUleb128_encUleb128 al (by omega), decUleb128_encUleb128 off hOff, hAl, ↓reduceIte, Option.map_some]
    exact decWasmExprAux_mono f (f + k) tail _ res hTail (by omega)
  | i64Load al off =>
    intro f acc tail res hTail
    have ⟨hAl, hOff⟩ : al ≤ 3 ∧ off < 2 ^ 32 := decide_eq_true_eq.mp hOk
    have hPos : 1 ≤ (encWasmInst (.i64Load al off)).length := encWasmInst_pos _
    obtain ⟨k, hk⟩ : ∃ k, f + (encWasmInst (.i64Load al off)).length = (f + k) + 1 := ⟨(encWasmInst (.i64Load al off)).length - 1, by omega⟩
    rw [hk]; unfold encWasmInst decWasmExprAux
    simp only [List.cons_append, List.append_assoc, decUleb128_encUleb128 al (by omega), decUleb128_encUleb128 off hOff, hAl, ↓reduceIte, Option.map_some]
    exact decWasmExprAux_mono f (f + k) tail _ res hTail (by omega)
  | i64Store al off =>
    intro f acc tail res hTail
    have ⟨hAl, hOff⟩ : al ≤ 3 ∧ off < 2 ^ 32 := decide_eq_true_eq.mp hOk
    have hPos : 1 ≤ (encWasmInst (.i64Store al off)).length := encWasmInst_pos _
    obtain ⟨k, hk⟩ : ∃ k, f + (encWasmInst (.i64Store al off)).length = (f + k) + 1 := ⟨(encWasmInst (.i64Store al off)).length - 1, by omega⟩
    rw [hk]; unfold encWasmInst decWasmExprAux
    simp only [List.cons_append, List.append_assoc, decUleb128_encUleb128 al (by omega), decUleb128_encUleb128 off hOff, hAl, ↓reduceIte, Option.map_some]
    exact decWasmExprAux_mono f (f + k) tail _ res hTail (by omega)
  | i32Const v =>
    intro f acc tail res hTail
    have ⟨hLo, hHi⟩ : -2147483648 ≤ v ∧ v ≤ 2147483647 := decide_eq_true_eq.mp hOk
    have hPos : 1 ≤ (encWasmInst (.i32Const v)).length := encWasmInst_pos _
    obtain ⟨k, hk⟩ : ∃ k, f + (encWasmInst (.i32Const v)).length = (f + k) + 1 :=
      ⟨(encWasmInst (.i32Const v)).length - 1, by omega⟩
    rw [hk]
    unfold encWasmInst decWasmExprAux
    simp only [List.cons_append, decSleb32_encSleb128 v hLo hHi, Option.map_some]
    exact decWasmExprAux_mono f (f + k) tail _ res hTail (by omega)
  | i64Const v =>
    intro f acc tail res hTail
    have ⟨hLo, hHi⟩ : -9223372036854775808 ≤ v ∧ v ≤ 9223372036854775807 := decide_eq_true_eq.mp hOk
    have hPos : 1 ≤ (encWasmInst (.i64Const v)).length := encWasmInst_pos _
    obtain ⟨k, hk⟩ : ∃ k, f + (encWasmInst (.i64Const v)).length = (f + k) + 1 :=
      ⟨(encWasmInst (.i64Const v)).length - 1, by omega⟩
    rw [hk]
    unfold encWasmInst decWasmExprAux
    simp only [List.cons_append, decSleb64_encSleb128 v hLo hHi, Option.map_some]
    exact decWasmExprAux_mono f (f + k) tail _ res hTail (by omega)
  | f32Const bits =>
    intro f acc tail res hTail
    have hLen : (encWasmInst (.f32Const bits)).length = 5 := rfl
    rw [hLen]
    have hk : f + 5 = (f + 4) + 1 := by omega
    rw [hk]
    unfold encWasmInst decWasmExprAux
    simp only [List.cons_append, decBv32LE_encBv32LE bits, Option.map_some]
    exact decWasmExprAux_mono f (f + 4) tail _ res hTail (by omega)
  | nop | drop | select | ret
  | i32Eqz | i32Eq | i32Ne | i32LtS | i32LtU | i32GtS | i32LeU | i32GeU
  | i64Eqz | i64Eq | i64LtS
  | f32Eq | f32Lt | f32Gt
  | i32Add | i32Sub | i32Mul | i32DivS | i32DivU | i32RemS | i32RemU
  | i32And | i32Or | i32Xor | i32Shl | i32ShrS | i32ShrU
  | i64Add | i64Sub | i64Mul | i64DivS | i64DivU | i64RemS | i64RemU
  | i64And | i64Or | i64Xor | i64Shl | i64ShrS | i64ShrU
  | f32Abs | f32Neg | f32Sqrt | f32Add | f32Sub | f32Mul | f32Div
  | i32WrapI64 | i64ExtendI32S | i64ExtendI32U
  | i32ReinterpretF32 | f32ReinterpretI32 =>
    intro f acc tail res hTail
    exact hTail

private theorem decWasmExprAux_encWasmInsts_end (insts : List WasmInst)
    (hOk : wasmInstsEncodable insts = true) :
    ∀ (f : Nat) (acc : List WasmInst) (rest : List UInt8),
      1 ≤ f →
      decWasmExprAux (f + (encWasmInsts insts).length) (encWasmInsts insts ++ 0x0B :: rest) acc =
        some (acc.reverse ++ insts, false, rest) := by
  cases insts with
  | nil =>
    intro f acc rest hf
    cases f with
    | zero => omega
    | succ k => simp [encWasmInsts, decWasmExprAux]
  | cons i tl =>
    intro f acc rest hf
    unfold wasmInstsEncodable at hOk
    simp only [Bool.and_eq_true] at hOk
    unfold encWasmInsts
    rw [List.length_append, List.append_assoc]
    have hTl := decWasmExprAux_encWasmInsts_end tl hOk.2 f (i :: acc) rest hf
    simp only [List.reverse_cons, List.append_assoc, List.singleton_append] at hTl
    have hEq : f + ((encWasmInst i).length + (encWasmInsts tl).length) =
        (f + (encWasmInsts tl).length) + (encWasmInst i).length := by omega
    rw [hEq]
    exact decWasmExprAux_encWasmInst i hOk.1 (f + (encWasmInsts tl).length) acc _ _ hTl

private theorem decWasmExprAux_encWasmInsts_else (insts : List WasmInst)
    (hOk : wasmInstsEncodable insts = true) :
    ∀ (f : Nat) (acc : List WasmInst) (rest : List UInt8),
      1 ≤ f →
      decWasmExprAux (f + (encWasmInsts insts).length) (encWasmInsts insts ++ 0x05 :: rest) acc =
        some (acc.reverse ++ insts, true, rest) := by
  cases insts with
  | nil =>
    intro f acc rest hf
    cases f with
    | zero => omega
    | succ k => simp [encWasmInsts, decWasmExprAux]
  | cons i tl =>
    intro f acc rest hf
    unfold wasmInstsEncodable at hOk
    simp only [Bool.and_eq_true] at hOk
    unfold encWasmInsts
    rw [List.length_append, List.append_assoc]
    have hTl := decWasmExprAux_encWasmInsts_else tl hOk.2 f (i :: acc) rest hf
    simp only [List.reverse_cons, List.append_assoc, List.singleton_append] at hTl
    have hEq : f + ((encWasmInst i).length + (encWasmInsts tl).length) =
        (f + (encWasmInsts tl).length) + (encWasmInst i).length := by omega
    rw [hEq]
    exact decWasmExprAux_encWasmInst i hOk.1 (f + (encWasmInsts tl).length) acc _ _ hTl
end

private theorem compressLocals_flatten :
    ∀ (locs : List WasmValType),
      ((compressLocals locs).map fun (cnt, ty) => List.replicate cnt ty).flatten = locs
  | [] => rfl
  | t :: rest => by
    unfold compressLocals
    have ih := compressLocals_flatten rest
    cases hC : compressLocals rest with
    | nil =>
      rw [hC] at ih
      simp only [List.map_nil, List.flatten_nil] at ih
      subst ih; rfl
    | cons hd tl =>
      rcases hd with ⟨n, t'⟩
      rw [hC] at ih
      dsimp only
      by_cases hEq : t == t'
      · simp only [hEq, ↓reduceIte, List.map_cons, List.flatten_cons]
        have ht : t = t' := by
          cases t <;> cases t' <;> first | rfl | exact absurd hEq (by decide)
        subst ht
        simp only [List.map_cons, List.flatten_cons] at ih
        rw [List.replicate_succ, List.cons_append, ih]
      · simp only [hEq, Bool.false_eq_true, ↓reduceIte, List.map_cons, List.flatten_cons,
          List.replicate_one, List.singleton_append]
        simp only [List.map_cons, List.flatten_cons] at ih
        rw [ih]

private theorem compressLocals_len_le (locs : List WasmValType) :
    (compressLocals locs).length ≤ locs.length := by
  induction locs with
  | nil => simp [compressLocals]
  | cons t rest ih =>
    unfold compressLocals
    cases hC : compressLocals rest with
    | nil => simp
    | cons hd tl =>
      rcases hd with ⟨n, t'⟩
      rw [hC] at ih
      dsimp only
      split <;> simp at ih ⊢ <;> omega

private theorem compressLocals_cnt_le (locs : List WasmValType) :
    ∀ p, p ∈ compressLocals locs → p.1 ≤ locs.length := by
  induction locs with
  | nil => intro p hp; simp [compressLocals] at hp
  | cons t rest ih =>
    intro p hp
    unfold compressLocals at hp
    cases hC : compressLocals rest with
    | nil =>
      rw [hC] at hp
      simp only [List.mem_singleton] at hp
      subst hp; simp
    | cons hd tl =>
      rcases hd with ⟨n, t'⟩
      rw [hC] at hp
      dsimp only at hp
      by_cases hEq : t == t'
      · simp only [hEq, ↓reduceIte, List.mem_cons] at hp
        rcases hp with rfl | hMem
        · have h1 := ih (n, t') (by rw [hC]; exact List.mem_cons_self)
          simp only [List.length_cons]; omega
        · have h1 := ih p (by rw [hC]; exact List.mem_cons_of_mem _ hMem)
          simp only [List.length_cons]; omega
      · simp only [hEq, Bool.false_eq_true, ↓reduceIte, List.mem_cons] at hp
        rcases hp with rfl | hMem
        · simp
        · have h1 := ih p (by rw [hC]; exact List.mem_cons.mpr hMem)
          simp only [List.length_cons]; omega

-- ============================================================================
-- Section 3: Complete Structural `decodeWasmModule_encodeWasmModule`
-- ============================================================================

/-- Decidable well-formedness predicate guaranteeing `decodeWasmModule (encodeWasmModule m) = some m`. -/
def wasmModuleEncodable (m : WasmModule) : Bool :=
  decide (1 ≤ m.memMinPages ∧ m.memMinPages = m.memMaxPages ∧ m.memMinPages ≤ 65536) &&
  (if m.hasTable then decide (0 < m.tableMin ∧ m.tableMin = m.tableMax ∧ m.tableMin < 2 ^ 32)
   else decide (m.tableMin = 0 ∧ m.tableMax = 0)) &&
  wasmExportsValid m.exports m.funcs.length m.hasTable &&
  decide (m.types.length < 256 ∧ m.funcs.length < 256 ∧ m.exports.length < 256) &&
  m.types.all (fun ft => decide (ft.params.length < 256 ∧ ft.results.length < 256)) &&
  m.exports.all (fun e => decide (e.name.toList.length < 256 ∧ e.idx < 256) &&
    e.name.toList.all (fun c => decide (c.toNat < 128))) &&
  m.funcs.all (fun fn =>
    decide (fn.typeIdx < m.types.length ∧ fn.locals.length ≤ 256) &&
    wasmInstsEncodable fn.body)

private theorem decValTypeItem_enc (t : WasmValType) (r : List UInt8) :
    decValTypeItem ([encValType t] ++ r) = some (t, r) := by
  simp [decValTypeItem, decValType_encValType]

private theorem map_encValType_eq (ts : List WasmValType) :
    (ts.map fun t => [encValType t]).flatten = ts.map encValType := by
  induction ts with
  | nil => rfl
  | cons t rest ih => simp [ih]

private theorem encUleb128_len_le (n : Nat) : (encUleb128 n).length ≤ 10 := by
  have hGo : ∀ f v acc, (encUleb128.go f v acc).length ≤ f + acc.length := by
    intro f
    induction f with
    | zero => intro v acc; simp [encUleb128.go]
    | succ f ih =>
      intro v acc; unfold encUleb128.go; dsimp only
      split
      · simp only [List.length_reverse, List.length_cons]; omega
      · have := ih (v >>> 7) ((UInt8.ofNat (v &&& 0x7F) ||| 0x80) :: acc)
        simp only [List.length_cons] at this; omega
  unfold encUleb128
  simpa using hGo 10 n []

private theorem encCodeBody_len_bound (fn : WasmFunc) (hLen : (encWasmInsts fn.body).length < 2 ^ 20)
    (hLoc : fn.locals.length ≤ 256) :
    let locGroups := compressLocals fn.locals
    let locVec := encWasmVec (locGroups.map fun (cnt, ty) => encUleb128 cnt ++ [encValType ty])
    (locVec ++ encWasmInsts fn.body ++ [0x0B]).length < 2 ^ 32 := by
  dsimp only
  have hCgLen := compressLocals_len_le fn.locals
  have hFlatLe : ∀ (xs : List (Nat × WasmValType)),
      ((xs.map fun x => encUleb128 x.1 ++ [encValType x.2]).flatten).length ≤ xs.length * 11 := by
    intro xs
    induction xs with
    | nil => simp
    | cons p tl ih =>
      rcases p with ⟨cnt, ty⟩
      simp only [List.map_cons, List.flatten_cons, List.length_append, List.length_cons, List.length_nil]
      have := encUleb128_len_le cnt
      omega
  simp only [encWasmVec, List.length_append, List.length_cons, List.length_nil, List.length_map]
  have h1 := encUleb128_len_le (compressLocals fn.locals).length
  have h2 := hFlatLe (compressLocals fn.locals)
  omega

private theorem encWasmVec_single (item : List UInt8) :
    encWasmVec [item] = 0x01 :: item := by
  simp [encWasmVec, encUleb128, encUleb128.go]

theorem decodeWasmModule_encodeWasmModule (m : WasmModule)
    (hEnc : wasmModuleEncodable m = true)
    (hCodeLen : (encWasmVec (m.funcs.map fun f =>
      let locGroups := compressLocals f.locals
      let locVec := encWasmVec (locGroups.map fun (cnt, ty) => encUleb128 cnt ++ [encValType ty])
      let full := locVec ++ encWasmInsts f.body ++ [0x0B]
      encUleb128 full.length ++ full)).length < 2 ^ 32)
    (hEachBody : ∀ f, f ∈ m.funcs → (encWasmInsts f.body).length < 2 ^ 20) :
    decodeWasmModule (encodeWasmModule m) = some m := by
  unfold wasmModuleEncodable at hEnc
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hEnc
  rcases hEnc with ⟨⟨⟨⟨⟨⟨⟨hMemMin, hMemEq, hMemMax⟩, hTbl⟩, hExpValid⟩, hLens⟩, hTypesOk⟩, hExpsOk⟩, hFuncsOk⟩
  unfold encodeWasmModule decodeWasmModule
  simp only [List.cons_append, List.nil_append]
  -- Section 1: Type section
  let typeItems := m.types.map fun ft =>
    0x60 :: (encUleb128 ft.params.length ++ ft.params.map encValType ++
             encUleb128 ft.results.length ++ ft.results.map encValType)
  have hTypeSecLen : (encWasmVec typeItems).length < 2 ^ 32 := by
    have hFlat : ∀ (ts : List WasmFuncType),
        (ts.all fun ft => decide (ft.params.length < 256 ∧ ft.results.length < 256)) = true →
        ((ts.map fun ft =>
          0x60 :: (encUleb128 ft.params.length ++ ft.params.map encValType ++
                   encUleb128 ft.results.length ++ ft.results.map encValType)).flatten).length ≤
        ts.length * 600 := by
      intro ts hTs
      induction ts with
      | nil => simp
      | cons ft rest ih =>
        simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hTs
        simp only [List.map_cons, List.flatten_cons, List.length_append, List.length_cons, List.length_map]
        have h1 := encUleb128_len_le ft.params.length
        have h2 := encUleb128_len_le ft.results.length
        have h3 := ih hTs.2
        omega
    simp only [encWasmVec, typeItems, List.length_append, List.length_map]
    have h1 := encUleb128_len_le m.types.length
    have h2 := hFlat m.types hTypesOk
    omega
  simp only [List.append_assoc]
  have hTypeSecEq :
      encWasmSection 1 (encWasmVec (m.types.map fun ft =>
        0x60 :: (encUleb128 ft.params.length ++ (ft.params.map encValType ++
                 (encUleb128 ft.results.length ++ ft.results.map encValType))))) =
      encWasmSection 1 (encWasmVec typeItems) := by
    congr 2
    apply List.map_congr_left
    intro ft _
    simp only [List.append_assoc]
  rw [hTypeSecEq, decSectionWithId_encWasmSection 1 _ _ hTypeSecLen]
  dsimp only
  have hDecTypes : decVec decFuncTypeItem (encWasmVec typeItems) = some (m.types, []) := by
    have h := decVec_encWasmVec
      (fun ft : WasmFuncType =>
        0x60 :: (encUleb128 ft.params.length ++ ft.params.map encValType ++
                 encUleb128 ft.results.length ++ ft.results.map encValType))
      decFuncTypeItem m.types (by omega) ?_ []
    · simpa [typeItems] using h
    · intro ft hft r
      have hFtOk := decide_eq_true_eq.mp (List.all_eq_true.mp hTypesOk ft hft)
      unfold decFuncTypeItem
      simp only [List.cons_append, List.append_assoc]
      have hPs := decVec_encWasmVec (fun t => [encValType t]) decValTypeItem ft.params (by omega)
        (fun t _ r' => decValTypeItem_enc t r')
        (encUleb128 ft.results.length ++ ft.results.map encValType ++ r)
      simp only [encWasmVec, List.length_map, map_encValType_eq, List.append_assoc] at hPs
      rw [hPs]; dsimp only
      have hRs := decVec_encWasmVec (fun t => [encValType t]) decValTypeItem ft.results (by omega)
        (fun t _ r' => decValTypeItem_enc t r') r
      simp only [encWasmVec, List.length_map, map_encValType_eq, List.append_assoc] at hRs
      rw [hRs]
  rw [hDecTypes]; dsimp only
  -- Section 3: Func section
  let funcTypeItems := m.funcs.map fun f => encUleb128 f.typeIdx
  have hFuncSecLen : (encWasmVec funcTypeItems).length < 2 ^ 32 := by
    have hFlat : ∀ (fs : List WasmFunc),
        ((fs.map fun f => encUleb128 f.typeIdx).flatten).length ≤ fs.length * 10 := by
      intro fs; induction fs with
      | nil => simp
      | cons f tl ih =>
        simp only [List.map_cons, List.flatten_cons, List.length_append, List.length_cons]
        have := encUleb128_len_le f.typeIdx; omega
    simp only [encWasmVec, funcTypeItems, List.length_append, List.length_map]
    have h1 := encUleb128_len_le m.funcs.length
    have h2 := hFlat m.funcs
    omega
  rw [decSectionWithId_encWasmSection 3 _ _ hFuncSecLen]
  dsimp only
  have hDecFuncs : decVec decUleb128 (encWasmVec funcTypeItems) =
      some (m.funcs.map WasmFunc.typeIdx, []) := by
    have hMap : funcTypeItems = (m.funcs.map WasmFunc.typeIdx).map encUleb128 := by
      simp [funcTypeItems, List.map_map, Function.comp_def]
    rw [hMap]
    have h := decVec_encWasmVec encUleb128 decUleb128 (m.funcs.map WasmFunc.typeIdx)
      (by simp; omega) ?_ []
    · simpa using h
    · intro ti hti r
      rcases List.mem_map.mp hti with ⟨fn, hfn, rfl⟩
      have hOk := List.all_eq_true.mp hFuncsOk fn hfn
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hOk
      exact decUleb128_encUleb128 fn.typeIdx (by omega) r
  rw [hDecFuncs]; dsimp only
  -- Pre-prove Section 5/7/10 decoding lemmas so both `hasTable = false/true` branches share them directly!
  have hMemSecLen : (encWasmVec [0x01 :: (encUleb128 m.memMinPages ++ encUleb128 m.memMaxPages)]).length < 2 ^ 32 := by
    rw [encWasmVec_single]
    simp only [List.length_append, List.length_cons]
    have h1 := encUleb128_len_le m.memMinPages
    have h2 := encUleb128_len_le m.memMaxPages
    omega
  have hMemMaxDec : decUleb128 (encUleb128 m.memMaxPages) = some (m.memMaxPages, []) := by
    simpa using decUleb128_encUleb128 m.memMaxPages (by omega) []
  have hMemBad : (m.memMinPages == 0 || m.memMinPages != m.memMaxPages || decide (m.memMinPages > 65536)) = false := by
    have h1 : (m.memMinPages == 0) = false := beq_false_of_ne (by omega)
    have h2 : (m.memMinPages != m.memMaxPages) = false := by simp [hMemEq]
    have h3 : decide (m.memMinPages > 65536) = false := decide_eq_false (by omega)
    rw [h1, h2, h3]; rfl
  let expItems := m.exports.map fun e => encWasmStr e.name ++ ([encExportKind e.kind] ++ encUleb128 e.idx)
  have hExpSecLen : (encWasmVec expItems).length < 2 ^ 32 := by
    have hFlat : ∀ (es : List WasmExport),
        (es.all fun e => decide (e.name.toList.length < 256 ∧ e.idx < 256) &&
          e.name.toList.all (fun c => decide (c.toNat < 128))) = true →
        ((es.map fun e => encWasmStr e.name ++ ([encExportKind e.kind] ++ encUleb128 e.idx)).flatten).length ≤
        es.length * 300 := by
      intro es hEs
      induction es with
      | nil => simp
      | cons e tl ih =>
        simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hEs
        rcases hEs.1.1 with ⟨hNLen, _⟩
        simp only [List.map_cons, List.flatten_cons, List.length_append, List.length_cons,
          List.length_nil]
        have hStr : (encWasmStr e.name).length = (encUleb128 e.name.toList.length).length + e.name.toList.length := by
          simp [encWasmStr]
        have h1 := encUleb128_len_le e.name.toList.length
        have h2 := encUleb128_len_le e.idx
        have h3 := ih hEs.2
        omega
    simp only [encWasmVec, expItems, List.length_append, List.length_map]
    have h1 := encUleb128_len_le m.exports.length
    have h2 := hFlat m.exports hExpsOk
    omega
  have hDecExps : decVec decExportItem (encWasmVec expItems) = some (m.exports, []) := by
    have h := decVec_encWasmVec
      (fun e : WasmExport => encWasmStr e.name ++ ([encExportKind e.kind] ++ encUleb128 e.idx))
      decExportItem m.exports (by omega) ?_ []
    · simpa [expItems] using h
    · intro e he r
      have hEOk := List.all_eq_true.mp hExpsOk e he
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hEOk
      unfold decExportItem
      simp only [List.append_assoc]
      rw [decWasmStr_encWasmStr e.name (by omega) hEOk.2]
      dsimp only
      simp only [List.cons_append, List.nil_append, decExportKind_encExportKind, decUleb128_encUleb128 e.idx (by omega)]
  let codeItems := m.funcs.map fun f =>
    let locGroups := compressLocals f.locals
    let locVec := encWasmVec (locGroups.map fun (cnt, ty) => encUleb128 cnt ++ [encValType ty])
    let full := locVec ++ (encWasmInsts f.body ++ [0x0B])
    encUleb128 full.length ++ full
  have hCodeItemsEq :
      encWasmVec codeItems =
      encWasmVec (m.funcs.map fun f =>
        let locGroups := compressLocals f.locals
        let locVec := encWasmVec (locGroups.map fun (cnt, ty) => encUleb128 cnt ++ [encValType ty])
        let full := locVec ++ encWasmInsts f.body ++ [0x0B]
        encUleb128 full.length ++ full) := by
    congr 1
    apply List.map_congr_left
    intro f _
    simp only [List.append_assoc]
  have hCodeLen' : (encWasmVec codeItems).length < 2 ^ 32 := by
    rw [hCodeItemsEq]; exact hCodeLen
  have hDecCodeSec : decSectionWithId 10 (encWasmSection 10 (encWasmVec codeItems)) =
      some (encWasmVec codeItems, []) := by
    simpa using decSectionWithId_encWasmSection 10 (encWasmVec codeItems) [] hCodeLen'
  have hDecBodies : decVec decCodeBodyItem (encWasmVec codeItems) =
      some (m.funcs.map (fun f => (f.locals, f.body)), []) := by
    have h := decVec_encWasmVec
      (fun p : List WasmValType × List WasmInst =>
        let locGroups := compressLocals p.1
        let locVec := encWasmVec (locGroups.map fun (cnt, ty) => encUleb128 cnt ++ [encValType ty])
        let full := locVec ++ (encWasmInsts p.2 ++ [0x0B])
        encUleb128 full.length ++ full)
      decCodeBodyItem (m.funcs.map fun f => (f.locals, f.body)) (by simp; omega) ?_ []
    · simp only [List.map_map, Function.comp_def] at h
      simpa [codeItems] using h
    · intro p hp r
      rcases List.mem_map.mp hp with ⟨fn, hfn, rfl⟩
      have hFnOk := List.all_eq_true.mp hFuncsOk fn hfn
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hFnOk
      have hBLen := hEachBody fn hfn
      have hFullLt : (encWasmVec ((compressLocals fn.locals).map fun (cnt, ty) => encUleb128 cnt ++ [encValType ty]) ++
          (encWasmInsts fn.body ++ [0x0B])).length < 2 ^ 32 := by
        have := encCodeBody_len_bound fn hBLen hFnOk.1.2
        simpa only [List.append_assoc] using this
      unfold decCodeBodyItem
      dsimp only
      rw [List.append_assoc, decUleb128_encUleb128 _ hFullLt]
      dsimp only
      have hGe : ¬ (((encWasmVec ((compressLocals fn.locals).map fun (cnt, ty) => encUleb128 cnt ++ [encValType ty]) ++
          (encWasmInsts fn.body ++ [0x0B])) ++ r).length <
          (encWasmVec ((compressLocals fn.locals).map fun (cnt, ty) => encUleb128 cnt ++ [encValType ty]) ++
          (encWasmInsts fn.body ++ [0x0B])).length) := by
        rw [List.length_append]; omega
      simp only [hGe, ↓reduceIte, List.take_left, List.drop_left]
      have hCgLen : (compressLocals fn.locals).length < 2 ^ 32 := by
        have := compressLocals_len_le fn.locals; omega
      have hDecLocs :
          decVec decLocalGroup
            (encWasmVec ((compressLocals fn.locals).map fun (cnt, ty) => encUleb128 cnt ++ [encValType ty]) ++
              (encWasmInsts fn.body ++ [0x0B])) =
          some ((compressLocals fn.locals).map (fun (cnt, ty) => List.replicate cnt ty),
            encWasmInsts fn.body ++ [0x0B]) := by
        unfold decVec encWasmVec
        rw [List.append_assoc, List.length_map, decUleb128_encUleb128 _ hCgLen]
        dsimp only
        have hEx : ∀ (gs : List (Nat × WasmValType)),
            (∀ p, p ∈ gs → p.1 ≤ 256) →
            ∀ tail,
              decExactList decLocalGroup gs.length
                ((gs.map fun (cnt, ty) => encUleb128 cnt ++ [encValType ty]).flatten ++ tail) =
              some (gs.map (fun (cnt, ty) => List.replicate cnt ty), tail) := by
          intro gs hGs
          induction gs with
          | nil => intro tail; rfl
          | cons p tl ih =>
            intro tail
            rcases p with ⟨cnt, ty⟩
            have hCnt : cnt ≤ 256 := hGs (cnt, ty) List.mem_cons_self
            simp only [List.length_cons, List.map_cons, List.flatten_cons, List.append_assoc]
            have hOneLoc : decLocalGroup (encUleb128 cnt ++ ([encValType ty] ++ ((tl.map fun x => encUleb128 x.1 ++ [encValType x.2]).flatten ++ tail))) =
                some (List.replicate cnt ty, (tl.map fun x => encUleb128 x.1 ++ [encValType x.2]).flatten ++ tail) := by
              unfold decLocalGroup
              rw [decUleb128_encUleb128 cnt (by omega)]
              dsimp only
              have hNotGt : ¬ (cnt > 256) := by omega
              simp only [hNotGt, ↓reduceIte, List.cons_append, List.nil_append, decValType_encValType, Option.map_some]
            unfold decExactList
            rw [hOneLoc]
            dsimp only
            rw [ih (fun q hq => hGs q (List.mem_cons_of_mem _ hq)) tail]
        exact hEx (compressLocals fn.locals)
          (fun p hp => Nat.le_trans (compressLocals_cnt_le fn.locals p hp) hFnOk.1.2) _
      rw [hDecLocs]; dsimp only
      have hDecBody := decWasmExprAux_encWasmInsts_end fn.body hFnOk.2 1 [] [] (by omega)
      have hDecBody' := decWasmExprAux_mono (1 + (encWasmInsts fn.body).length)
        ((encWasmInsts fn.body ++ [0x0B]).length + 1) _ _ _ hDecBody (by simp; omega)
      simp only [List.reverse_nil, List.nil_append] at hDecBody'
      rw [hDecBody', compressLocals_flatten]
  have hNeqLen : ((m.funcs.map WasmFunc.typeIdx).length != (m.funcs.map fun f => (f.locals, f.body)).length) = false := by
    simp
  have hTyAll : (m.funcs.map WasmFunc.typeIdx).all (fun ti => decide (ti < m.types.length)) = true := by
    rw [List.all_map, List.all_eq_true]
    intro fn hfn
    have hOk := List.all_eq_true.mp hFuncsOk fn hfn
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hOk
    exact decide_eq_true hOk.1.1
  have hExpValid' : wasmExportsValid m.exports (m.funcs.map WasmFunc.typeIdx).length m.hasTable = true := by
    simpa [List.length_map] using hExpValid
  have hZip :
      ((m.funcs.map WasmFunc.typeIdx).zip (m.funcs.map fun f => (f.locals, f.body))).map
        (fun x => { typeIdx := x.1, locals := x.2.1, body := x.2.2 : WasmFunc }) = m.funcs := by
    induction m.funcs with
    | nil => rfl
    | cons f tl ih =>
      simp only [List.map_cons, List.zip_cons_cons, ih]
  have hExtTrue : ∀ (m' : WasmModule), m'.hasTable = true →
      ({ types := m'.types, funcs := m'.funcs, hasTable := true, tableMin := m'.tableMin,
         tableMax := m'.tableMax, memMinPages := m'.memMinPages, memMaxPages := m'.memMaxPages,
         exports := m'.exports } : WasmModule) = m' := by
    intro m' hm; cases m'; simp only at hm ⊢; subst hm; rfl
  have hExtFalse : ∀ (m' : WasmModule), m'.hasTable = false →
      m'.tableMin = 0 → m'.tableMax = 0 →
      ({ types := m'.types, funcs := m'.funcs, hasTable := false, tableMin := 0,
         tableMax := 0, memMinPages := m'.memMinPages, memMaxPages := m'.memMaxPages,
         exports := m'.exports } : WasmModule) = m' := by
    intro m' hm h0 h1; cases m'; simp only at hm h0 h1 ⊢; subst hm; subst h0; subst h1; rfl
  have hFoldExp :
      (m.exports.map fun e => encWasmStr e.name ++ ([encExportKind e.kind] ++ encUleb128 e.idx)) = expItems := rfl
  have hFoldCode :
      (m.funcs.map fun f =>
        encUleb128 (encWasmVec ((compressLocals f.locals).map fun (x : Nat × WasmValType) => encUleb128 x.1 ++ [encValType x.2]) ++
          (encWasmInsts f.body ++ [0x0B])).length ++
        (encWasmVec ((compressLocals f.locals).map fun (x : Nat × WasmValType) => encUleb128 x.1 ++ [encValType x.2]) ++
          (encWasmInsts f.body ++ [0x0B]))) = codeItems := rfl
  rw [hFoldExp, hFoldCode]
  cases hHas : m.hasTable with
  | false =>
    simp only [hHas, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at hTbl hExpValid' ⊢
    simp only [List.nil_append]
    have h5Cons : ∃ tail, encWasmSection 5 (encWasmVec [0x01 :: (encUleb128 m.memMinPages ++ encUleb128 m.memMaxPages)]) ++
        (encWasmSection 7 (encWasmVec expItems) ++ encWasmSection 10 (encWasmVec codeItems)) = 0x05 :: tail :=
      ⟨_, rfl⟩
    rcases h5Cons with ⟨w, hC5⟩
    rw [hC5]
    conv => lhs; arg 2; change some (false, 0, 0, 0x05 :: w)
    dsimp only
    rw [← hC5, decSectionWithId_encWasmSection 5 _ _ hMemSecLen, encWasmVec_single]
    simp only [decUleb128_encUleb128 m.memMinPages (by omega), hMemMaxDec, hMemBad, Bool.false_eq_true, ↓reduceIte]
    rw [decSectionWithId_encWasmSection 7 _ _ hExpSecLen]
    dsimp only; rw [hDecExps]; dsimp only; rw [hDecCodeSec]; dsimp only; rw [hDecBodies]; dsimp only
    simp only [hNeqLen, hTyAll, hExpValid', Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    rw [hZip]
    exact congrArg some (hExtFalse m hHas hTbl.1 hTbl.2)
  | true =>
    simp only [hHas, ↓reduceIte, decide_eq_true_eq] at hTbl hExpValid' ⊢
    rcases hTbl with ⟨hTpos, hTeq, hTlt⟩
    have hTlen : (encWasmVec [0x70 :: 0x01 :: (encUleb128 m.tableMin ++ encUleb128 m.tableMax)]).length < 2 ^ 32 := by
      rw [encWasmVec_single]
      simp only [List.length_append, List.length_cons]
      have h1 := encUleb128_len_le m.tableMin
      have h2 := encUleb128_len_le m.tableMax
      omega
    have h4Cons : ∃ tail, encWasmSection 4 (encWasmVec [0x70 :: 0x01 :: (encUleb128 m.tableMin ++ encUleb128 m.tableMax)]) ++
        (encWasmSection 5 (encWasmVec [0x01 :: (encUleb128 m.memMinPages ++ encUleb128 m.memMaxPages)]) ++
         (encWasmSection 7 (encWasmVec expItems) ++ encWasmSection 10 (encWasmVec codeItems))) = 0x04 :: tail :=
      ⟨_, rfl⟩
    rcases h4Cons with ⟨_, hC4⟩
    rw [hC4]; simp only; rw [← hC4, decSectionWithId_encWasmSection 4 _ _ hTlen, encWasmVec_single]
    have hTMaxDec : decUleb128 (encUleb128 m.tableMax) = some (m.tableMax, []) := by
      simpa using decUleb128_encUleb128 m.tableMax (by omega) []
    have hTposB : decide (m.tableMin > 0) = true := decide_eq_true hTpos
    have hTBeq : (m.tableMin == m.tableMax) = true := beq_iff_eq.mpr hTeq
    simp only [decUleb128_encUleb128 m.tableMin hTlt, hTMaxDec]
    simp only [hTposB, hTBeq, Bool.and_true, ↓reduceIte]
    rw [decSectionWithId_encWasmSection 5 _ _ hMemSecLen, encWasmVec_single]
    simp only [decUleb128_encUleb128 m.memMinPages (by omega), hMemMaxDec, hMemBad, Bool.false_eq_true, ↓reduceIte]
    rw [decSectionWithId_encWasmSection 7 _ _ hExpSecLen]
    dsimp only; rw [hDecExps]; dsimp only; rw [hDecCodeSec]; dsimp only; rw [hDecBodies]; dsimp only
    simp only [hNeqLen, hTyAll, hExpValid', Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    rw [hZip]
    exact congrArg some (hExtTrue m hHas)

-- ============================================================================
-- Section 4: Instant Concrete Instantiation for `deckWasmAst` & `modal16WasmAst`
-- ============================================================================

private theorem deckWasmAst_encodable : wasmModuleEncodable deckWasmAst = true := by
  set_option maxRecDepth 32768 in decide

private theorem modal16WasmAst_encodable : wasmModuleEncodable modal16WasmAst = true := by
  set_option maxRecDepth 8192 in decide

theorem deckWasm_length_le : emitDeckWasmBytes.length ≤ maxDeckWasmRawBytes := by
  unfold emitDeckWasmBytes encodeWasmModule
  simp only [List.length_append, List.length_cons, List.length_nil,
    encWasmSection, encWasmVec, List.length_flatten, List.map_map]
  set_option maxRecDepth 65536 in decide

theorem modal16Wasm_length_le : emitModal16WasmBytes.length ≤ maxModal16WasmBytes := by
  unfold emitModal16WasmBytes encodeWasmModule
  simp only [List.length_append, List.length_cons, List.length_nil,
    encWasmSection, encWasmVec, List.length_flatten, List.map_map]
  set_option maxRecDepth 16384 in decide

theorem decodeWasmModule_deck :
    decodeWasmModule emitDeckWasmBytes = some deckWasmAst := by
  unfold emitDeckWasmBytes
  refine decodeWasmModule_encodeWasmModule deckWasmAst deckWasmAst_encodable ?_ ?_
  · simp only [encWasmVec, List.length_append, List.length_flatten, List.map_map]
    set_option maxRecDepth 65536 in decide
  · intro f hf
    simp only [deckWasmAst, phaseVmFuncs, List.cons_append, List.nil_append, List.mem_cons,
      List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      (set_option maxRecDepth 32768 in decide)

theorem decodeWasmModule_modal16 :
    decodeWasmModule emitModal16WasmBytes = some modal16WasmAst := by
  unfold emitModal16WasmBytes
  refine decodeWasmModule_encodeWasmModule modal16WasmAst modal16WasmAst_encodable ?_ ?_
  · simp only [encWasmVec, List.length_append, List.length_flatten, List.map_map]
    set_option maxRecDepth 16384 in decide
  · intro f hf
    simp only [modal16WasmAst, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl <;> (set_option maxRecDepth 8192 in decide)

theorem validateWasmModule_deck : validateWasmModule deckWasmAst = true := by
  set_option maxRecDepth 32768 in decide

theorem validateWasmModule_modal16 : validateWasmModule modal16WasmAst = true := by
  set_option maxRecDepth 8192 in decide

theorem evalWasmBytesCall_deck (fnName : String) (args : List WasmVal) (mem : WasmMem)
    (fuel : Nat) (f32Op : F32ArithOracle := defaultF32Oracle) :
    evalWasmBytesCall emitDeckWasmBytes fnName args mem fuel f32Op =
      evalWasmCall deckWasmAst fnName args mem fuel f32Op := by
  unfold evalWasmBytesCall
  rw [decodeWasmModule_deck]

theorem evalWasmBytesCall_modal16 (fnName : String) (args : List WasmVal) (mem : WasmMem)
    (fuel : Nat) (f32Op : F32ArithOracle := defaultF32Oracle) :
    evalWasmBytesCall emitModal16WasmBytes fnName args mem fuel f32Op =
      evalWasmCall modal16WasmAst fnName args mem fuel f32Op := by
  unfold evalWasmBytesCall
  rw [decodeWasmModule_modal16]

end Wrela.Proof.WasmSemanticsCodec
