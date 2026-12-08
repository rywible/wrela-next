/-
Epoch 2 Pure-Kernel Proof for CPU AOT Core WASM 2.0 Lowering Refinement
(`Wrela.Proof.Epoch2.LowerCpuAot`).

Proves directly against production `Wrela.Impl.Frontend.LowerV2`:
1. Exact round-trip decoding of `encUleb32Fixed`, `encSleb32Fixed`, `encI32Locals`,
   `encAotSimInsts`, and `encodeAotTickWasm` through `WasmSemantics.decodeWasmModuleV2`.
2. Universal sandbox containment `aotWasmSandboxValid (compileTickSimToAotWasm m) = true`.
3. General stateful CPU operational refinement (`cpuWasmGeneralRefines`) over ARBITRARY
   initial `SIM` state `initSim : Nat → BitVec 32` AND host `undo_ring`/`snap`
   non-interference (`cpuWasmPreservesHost`).
4. Parametric `ruleOnlySensitive` across arbitrary `"game.world.*"` module names.
-/

import Wrela.Spec.Genesis
import Wrela.Spec.Epoch2.SimRollback
import Wrela.Spec.Epoch2.WasmSemantics
import Wrela.Spec.Epoch2.Certifier
import Wrela.Spec.Epoch2.FrontendSema
import Wrela.Spec.Epoch2.LowerRefinement
import Wrela.Impl.Frontend.LowerV2

namespace Wrela.Proof.Epoch2.LowerCpuAot

open Wrela.Spec.Genesis
open Wrela.Spec.Epoch2.SimRollback
open Wrela.Spec.Epoch2.WasmSemantics
open Wrela.Spec.Epoch2.Certifier
open Wrela.Spec.Epoch2.FrontendSema
open Wrela.Spec.Epoch2.LowerRefinement
open Wrela.Impl.Frontend.LowerV2

-- ============================================================================
-- Section 1: Exact LEB128 & Instruction Binary Round-Trip Lemmas
-- ============================================================================

private theorem nat_and_7F_or_80_eq (n : Nat) :
    (n &&& 0x7F) ||| 0x80 = n % 128 + 128 := by
  have h1 : (n &&& 0x7F) = n % 128 := by
    have := Nat.and_two_pow_sub_one_eq_mod n 7
    simpa using this
  rw [h1]
  have hlt : n % 128 < 128 := Nat.mod_lt n (by decide)
  have hbv : (BitVec.ofNat 8 (n % 128) ||| 0x80#8) = BitVec.ofNat 8 (n % 128 + 128) := by
    have hlt8 : BitVec.ofNat 8 (n % 128) < 128#8 := by
      simp [BitVec.lt_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : n % 128 < 256), hlt]
    have h2 : ∀ x : BitVec 8, x < 128#8 → (x ||| 0x80#8) = x + 128#8 := by
      intro x hx
      have hfin : ∀ (q : Fin 8) (r : Fin 16),
          ((BitVec.ofNat 8 (q.val * 16 + r.val) ||| 0x80#8) == BitVec.ofNat 8 (q.val * 16 + r.val) + 128#8) = true := by decide
      have hxlt : x.toNat < 128 := BitVec.lt_def.mp hx
      have hqr : (x.toNat / 16) * 16 + x.toNat % 16 = x.toNat := by omega
      have h1 := beq_iff_eq.mp (hfin ⟨x.toNat / 16, by omega⟩ ⟨x.toNat % 16, by omega⟩)
      rw [hqr] at h1; simpa using h1
    rw [h2 _ hlt8]
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : n % 128 < 256),
          Nat.mod_eq_of_lt (by omega : n % 128 + 128 < 256)]
  have hnat := congrArg BitVec.toNat hbv
  simp only [BitVec.toNat_or, BitVec.toNat_ofNat, show (0x80#8).toNat = 128 from rfl,
    Nat.mod_eq_of_lt (by omega : n % 128 < 256),
    Nat.mod_eq_of_lt (by omega : n % 128 + 128 < 256)] at hnat
  exact hnat

private theorem u8_ofNat_and_7F (n : Nat) :
    ((UInt8.ofNat ((n &&& 0x7F) ||| 0x80)) &&& 0x7F).toNat = n % 128 := by
  rw [nat_and_7F_or_80_eq]
  have hlt : n % 128 < 128 := Nat.mod_lt n (by decide)
  have hbv : (BitVec.ofNat 8 (n % 128 + 128) &&& 0x7F#8) = BitVec.ofNat 8 (n % 128) := by
    have h2 : ∀ x : BitVec 8, x < 128#8 → ((x + 128#8) &&& 0x7F#8) = x := by
      intro x hx
      have hfin : ∀ (q : Fin 8) (r : Fin 16),
          (((BitVec.ofNat 8 (q.val * 16 + r.val) + 128#8) &&& 0x7F#8) == BitVec.ofNat 8 (q.val * 16 + r.val)) = true := by decide
      have hxlt : x.toNat < 128 := BitVec.lt_def.mp hx
      have hqr : (x.toNat / 16) * 16 + x.toNat % 16 = x.toNat := by omega
      have h1 := beq_iff_eq.mp (hfin ⟨x.toNat / 16, by omega⟩ ⟨x.toNat % 16, by omega⟩)
      rw [hqr] at h1; simpa using h1
    have hlt8 : BitVec.ofNat 8 (n % 128) < 128#8 := by
      simp [BitVec.lt_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : n % 128 < 256), hlt]
    have hAdd : BitVec.ofNat 8 (n % 128) + 128#8 = BitVec.ofNat 8 (n % 128 + 128) := by
      apply BitVec.eq_of_toNat_eq
      simp [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : n % 128 < 256),
            Nat.mod_eq_of_lt (by omega : n % 128 + 128 < 256)]
    rw [← hAdd]; exact h2 _ hlt8
  have hnat := congrArg BitVec.toNat hbv
  simp only [BitVec.toNat_and, BitVec.toNat_ofNat, show (0x7F#8).toNat = 127 from rfl,
    Nat.mod_eq_of_lt (by omega : n % 128 < 256),
    Nat.mod_eq_of_lt (by omega : n % 128 + 128 < 256)] at hnat
  simpa [UInt8.toNat_and, UInt8.toNat_ofNat, Nat.mod_eq_of_lt (by omega : n % 128 + 128 < 256)] using hnat

private theorem u8_ofNat_hi_bit_set (n : Nat) :
    ((UInt8.ofNat ((n &&& 0x7F) ||| 0x80)) &&& 0x80 == 0) = false := by
  rw [nat_and_7F_or_80_eq]
  have hlt : n % 128 < 128 := Nat.mod_lt n (by decide)
  have hbv : (BitVec.ofNat 8 (n % 128 + 128) &&& 0x80#8) = 0x80#8 := by
    have h2 : ∀ x : BitVec 8, x < 128#8 → ((x + 128#8) &&& 0x80#8) = 0x80#8 := by
      intro x hx
      have hfin : ∀ (q : Fin 8) (r : Fin 16),
          (((BitVec.ofNat 8 (q.val * 16 + r.val) + 128#8) &&& 0x80#8) == 0x80#8) = true := by decide
      have hxlt : x.toNat < 128 := BitVec.lt_def.mp hx
      have hqr : (x.toNat / 16) * 16 + x.toNat % 16 = x.toNat := by omega
      have h1 := beq_iff_eq.mp (hfin ⟨x.toNat / 16, by omega⟩ ⟨x.toNat % 16, by omega⟩)
      rw [hqr] at h1; simpa using h1
    have hlt8 : BitVec.ofNat 8 (n % 128) < 128#8 := by
      simp [BitVec.lt_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : n % 128 < 256), hlt]
    have hAdd : BitVec.ofNat 8 (n % 128) + 128#8 = BitVec.ofNat 8 (n % 128 + 128) := by
      apply BitVec.eq_of_toNat_eq
      simp [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : n % 128 < 256),
            Nat.mod_eq_of_lt (by omega : n % 128 + 128 < 256)]
    rw [← hAdd]; exact h2 _ hlt8
  rw [beq_eq_false_iff_ne]
  intro hEq
  have hBvEq : (UInt8.ofNat (n % 128 + 128) &&& 0x80).toBitVec = (0 : UInt8).toBitVec :=
    congrArg UInt8.toBitVec hEq
  have hEq0 : (BitVec.ofNat 8 (n % 128 + 128) &&& 0x80#8) = 0#8 := hBvEq
  rw [hbv] at hEq0
  exact absurd hEq0 (by decide)

private theorem u8_lt128_hi_zero (k : Nat) (hk : k < 128) :
    ((UInt8.ofNat k) &&& 0x80 == 0) = true := by
  have hbv : (BitVec.ofNat 8 k &&& 0x80#8) = 0#8 := by
    have h2 : ∀ x : BitVec 8, x < 128#8 → (x &&& 0x80#8) = 0#8 := by
      intro x hx
      have hfin : ∀ (q : Fin 8) (r : Fin 16),
          ((BitVec.ofNat 8 (q.val * 16 + r.val) &&& 0x80#8) == 0#8) = true := by decide
      have hxlt : x.toNat < 128 := BitVec.lt_def.mp hx
      have hqr : (x.toNat / 16) * 16 + x.toNat % 16 = x.toNat := by omega
      have h1 := beq_iff_eq.mp (hfin ⟨x.toNat / 16, by omega⟩ ⟨x.toNat % 16, by omega⟩)
      rw [hqr] at h1; simpa using h1
    have hlt8 : BitVec.ofNat 8 k < 128#8 := by
      simp [BitVec.lt_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : k < 256), hk]
    exact h2 _ hlt8
  rw [beq_iff_eq]
  apply UInt8.eq_of_toBitVec_eq
  exact hbv

private theorem u8_lt128_and_7F (k : Nat) (hk : k < 128) :
    ((UInt8.ofNat k) &&& 0x7F).toNat = k := by
  have hbv : (BitVec.ofNat 8 k &&& 0x7F#8) = BitVec.ofNat 8 k := by
    have h2 : ∀ x : BitVec 8, x < 128#8 → (x &&& 0x7F#8) = x := by
      intro x hx
      have hfin : ∀ (q : Fin 8) (r : Fin 16),
          ((BitVec.ofNat 8 (q.val * 16 + r.val) &&& 0x7F#8) == BitVec.ofNat 8 (q.val * 16 + r.val)) = true := by decide
      have hxlt : x.toNat < 128 := BitVec.lt_def.mp hx
      have hqr : (x.toNat / 16) * 16 + x.toNat % 16 = x.toNat := by omega
      have h1 := beq_iff_eq.mp (hfin ⟨x.toNat / 16, by omega⟩ ⟨x.toNat % 16, by omega⟩)
      rw [hqr] at h1; simpa using h1
    have hlt8 : BitVec.ofNat 8 k < 128#8 := by
      simp [BitVec.lt_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : k < 256), hk]
    exact h2 _ hlt8
  have hnat := congrArg BitVec.toNat hbv
  simp only [BitVec.toNat_and, BitVec.toNat_ofNat, show (0x7F#8).toNat = 127 from rfl,
    Nat.mod_eq_of_lt (by omega : k < 256)] at hnat
  simpa [UInt8.toNat_and, UInt8.toNat_ofNat, Nat.mod_eq_of_lt (by omega : k < 256)] using hnat

/-- Exact 5-byte `u32` ULEB128 round-trip for ALL `n < 2^32`. -/
theorem decUleb128_encUleb32Fixed (n : Nat) (hn : n < 2 ^ 32) (rest : List UInt8) :
    decUleb128 (encUleb32Fixed n ++ rest) = some (n, rest) := by
  have h0 := u8_ofNat_hi_bit_set n
  have h1 := u8_ofNat_hi_bit_set (n >>> 7)
  have h2 := u8_ofNat_hi_bit_set (n >>> 14)
  have h3 := u8_ofNat_hi_bit_set (n >>> 21)
  have htopLt : ((n >>> 28) &&& 0x0F) < 16 := by
    have := Nat.and_two_pow_sub_one_eq_mod (n >>> 28) 4
    simp only [show 2 ^ 4 - 1 = 15 by decide] at this
    change ((n >>> 28) &&& 15) < 16; rw [this]; exact Nat.mod_lt _ (by decide)
  have h4Zero := u8_lt128_hi_zero ((n >>> 28) &&& 0x0F) (by omega)
  have h4Low := u8_lt128_and_7F ((n >>> 28) &&& 0x0F) (by omega)
  unfold decUleb128 encUleb32Fixed
  simp only [List.cons_append, List.nil_append, decUleb128Aux, h0, h1, h2, h3, h4Zero,
    Bool.false_eq_true, ↓reduceIte, u8_ofNat_and_7F, h4Low,
    show ¬ (0 ≥ 28) by decide, show ¬ (0 + 7 ≥ 28) by decide,
    show ¬ (0 + 7 + 7 ≥ 28) by decide, show ¬ (0 + 7 + 7 + 7 ≥ 28) by decide,
    show (0 + 7 : Nat) = 7 from rfl, show (7 + 7 : Nat) = 14 from rfl,
    show (14 + 7 : Nat) = 21 from rfl, show (21 + 7 : Nat) = 28 from rfl,
    show ¬ (28 ≥ 32) by decide, beq_self_eq_true, Bool.true_and, Bool.or_false,
    show ¬ (((n >>> 28) &&& 0x0F) ≥ 16) by omega, decide_false]
  congr 2
  have hbv : ∀ v : BitVec 32,
      ((((0#32 ||| ((v &&& 0x7F#32) <<< 0)) ||| (((v >>> 7) &&& 0x7F#32) <<< 7)) |||
        (((v >>> 14) &&& 0x7F#32) <<< 14)) ||| (((v >>> 21) &&& 0x7F#32) <<< 21)) |||
        (((v >>> 28) &&& 0x0F#32) <<< 28) = v := by
    intro v
    apply BitVec.eq_of_getElem_eq
    intro i hi
    have hcases :
        i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨
        i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨
        i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 ∨ i = 20 ∨ i = 21 ∨ i = 22 ∨ i = 23 ∨
        i = 24 ∨ i = 25 ∨ i = 26 ∨ i = 27 ∨ i = 28 ∨ i = 29 ∨ i = 30 ∨ i = 31 := by omega
    rcases hcases with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [BitVec.getElem_or, BitVec.getElem_and, BitVec.getElem_shiftLeft,
          BitVec.getElem_ushiftRight]
  have hnat := congrArg BitVec.toNat (hbv (BitVec.ofNat 32 n))
  have hm : ∀ k, (k &&& 127) = k % 128 := fun k => by
    have := Nat.and_two_pow_sub_one_eq_mod k 7; simpa using this
  have hlt0 : (n % 128) <<< 0 < 2 ^ 32 := by have := Nat.mod_lt n (by decide : 0 < 128); omega
  have hlt1 : ((n >>> 7) % 128) <<< 7 < 2 ^ 32 := by
    have := Nat.mod_lt (n >>> 7) (by decide : 0 < 128); rw [Nat.shiftLeft_eq]; omega
  have hlt2 : ((n >>> 14) % 128) <<< 14 < 2 ^ 32 := by
    have := Nat.mod_lt (n >>> 14) (by decide : 0 < 128); rw [Nat.shiftLeft_eq]; omega
  have hlt3 : ((n >>> 21) % 128) <<< 21 < 2 ^ 32 := by
    have := Nat.mod_lt (n >>> 21) (by decide : 0 < 128); rw [Nat.shiftLeft_eq]; omega
  have hlt4 : ((n >>> 28) &&& 15) <<< 28 < 2 ^ 32 := by rw [Nat.shiftLeft_eq]; omega
  simp only [BitVec.toNat_or, BitVec.toNat_shiftLeft, BitVec.toNat_and, BitVec.toNat_ushiftRight,
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn, show (0#32).toNat = 0 from rfl,
    show (0x7F#32).toNat = 127 from rfl, show (0x0F#32).toNat = 15 from rfl, hm] at hnat
  rw [Nat.mod_eq_of_lt hlt0, Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2,
      Nat.mod_eq_of_lt hlt3, Nat.mod_eq_of_lt hlt4] at hnat
  exact hnat

private theorem nat_top4_or_70 (t : Nat) (hge : t ≥ 8) (hlt : t < 16) :
    (t ||| 0x70) = t + 112 := by
  have hbv : ∀ x : BitVec 8, 8#8 ≤ x → x < 16#8 → (x ||| 0x70#8) = x + 112#8 := by
    intro x hx1 hx2
    have hfin : ∀ n : Fin 16, 8 ≤ n.val →
        ((BitVec.ofNat 8 n.val ||| 0x70#8) == BitVec.ofNat 8 n.val + 112#8) = true := by decide
    simpa using beq_iff_eq.mp (hfin ⟨x.toNat, BitVec.lt_def.mp hx2⟩ (BitVec.le_def.mp hx1))
  have hx1 : 8#8 ≤ BitVec.ofNat 8 t := by
    simp [BitVec.le_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : t < 256), hge]
  have hx2 : BitVec.ofNat 8 t < 16#8 := by
    simp [BitVec.lt_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : t < 256), hlt]
  have hnat := congrArg BitVec.toNat (hbv (BitVec.ofNat 8 t) hx1 hx2)
  simp only [BitVec.toNat_or, BitVec.toNat_add, BitVec.toNat_ofNat,
    show (112#8).toNat = 112 from rfl, Nat.mod_eq_of_lt (by omega : t < 256),
    Nat.mod_eq_of_lt (by omega : t + 112 < 256)] at hnat
  exact hnat

/-- Exact 5-byte `s32` SLEB128 round-trip for ALL `v : BitVec 32`. -/
theorem decSleb32_encSleb32Fixed (v : BitVec 32) (rest : List UInt8) :
    ∃ iv, decSlebBitsAux 32 5 0 0 (encSleb32Fixed v ++ rest) = some (iv, rest) ∧
      BitVec.ofInt 32 iv = v := by
  have h0 := u8_ofNat_hi_bit_set v.toNat
  have h1 := u8_ofNat_hi_bit_set (v.toNat >>> 7)
  have h2 := u8_ofNat_hi_bit_set (v.toNat >>> 14)
  have h3 := u8_ofNat_hi_bit_set (v.toNat >>> 21)
  let top4 := (v.toNat >>> 28) &&& 0x0F
  have htop4Lt : top4 < 16 := by
    have := Nat.and_two_pow_sub_one_eq_mod (v.toNat >>> 28) 4
    simp only [show 2 ^ 4 - 1 = 15 by decide] at this
    change ((v.toNat >>> 28) &&& 15) < 16; rw [this]; exact Nat.mod_lt _ (by decide)
  let b4Nat := if top4 ≥ 8 then top4 ||| 0x70 else top4
  have hb4Val : b4Nat = if top4 ≥ 8 then top4 + 112 else top4 := by
    dsimp [b4Nat]
    split
    · rename_i hge; exact nat_top4_or_70 top4 hge htop4Lt
    · rfl
  have hb4Lt128 : b4Nat < 128 := by
    by_cases ht : top4 ≥ 8 <;> simp only [ht, ↓reduceIte] at hb4Val <;> omega
  have h4Zero := u8_lt128_hi_zero b4Nat hb4Lt128
  have h4Low := u8_lt128_and_7F b4Nat hb4Lt128
  have hSignCond : (b4Nat < 8 ∨ b4Nat ≥ 120) := by
    by_cases ht : top4 ≥ 8 <;> simp only [ht, ↓reduceIte] at hb4Val <;> omega
  have hDecomp :
      v.toNat % 128 +
      (v.toNat >>> 7) % 128 * 128 +
      (v.toNat >>> 14) % 128 * 16384 +
      (v.toNat >>> 21) % 128 * 2097152 +
      top4 * 268435456 = v.toNat := by
    have hlt := v.isLt
    have htop4 : top4 = v.toNat / 268435456 := by
      dsimp [top4]
      have hsh : v.toNat >>> 28 = v.toNat / 2 ^ 28 := Nat.shiftRight_eq_div_pow v.toNat 28
      rw [hsh]
      have hMod := Nat.and_two_pow_sub_one_eq_mod (v.toNat / 2 ^ 28) 4
      simp only [show 2 ^ 4 - 1 = 15 by decide] at hMod
      change (v.toNat / 2 ^ 28) &&& 15 = v.toNat / 268435456
      rw [hMod]; omega
    have hsh7 : v.toNat >>> 7 = v.toNat / 128 := Nat.shiftRight_eq_div_pow v.toNat 7
    have hsh14 : v.toNat >>> 14 = v.toNat / 16384 := Nat.shiftRight_eq_div_pow v.toNat 14
    have hsh21 : v.toNat >>> 21 = v.toNat / 2097152 := Nat.shiftRight_eq_div_pow v.toNat 21
    rw [hsh7, hsh14, hsh21, htop4]
    omega
  unfold encSleb32Fixed
  dsimp only
  change ∃ iv, decSlebBitsAux 32 5 0 0
      (UInt8.ofNat (v.toNat &&& 0x7F ||| 0x80) ::
       UInt8.ofNat (v.toNat >>> 7 &&& 0x7F ||| 0x80) ::
       UInt8.ofNat (v.toNat >>> 14 &&& 0x7F ||| 0x80) ::
       UInt8.ofNat (v.toNat >>> 21 &&& 0x7F ||| 0x80) ::
       UInt8.ofNat b4Nat :: rest) = some (iv, rest) ∧ BitVec.ofInt 32 iv = v
  simp only [decSlebBitsAux, h0, h1, h2, h3, h4Zero,
    Bool.false_eq_true, ↓reduceIte, u8_ofNat_and_7F, h4Low]
  have hCondBool : (decide (b4Nat < 8) || decide (b4Nat ≥ 120)) = true := by
    rcases hSignCond with h | h <;> simp [h]
  simp only [show (0 : Nat) + 7 = 7 from rfl, show (7 : Nat) + 7 = 14 from rfl,
    show (14 : Nat) + 7 = 21 from rfl, show (21 : Nat) + 7 = 28 from rfl,
    show (28 : Nat) + 7 = 35 from rfl,
    show ¬ (7 ≥ 32) by decide, show ¬ (14 ≥ 32) by decide, show ¬ (21 ≥ 32) by decide,
    show ¬ (28 ≥ 32) by decide, show (35 ≥ 32) by decide,
    show (32 - 28 : Nat) = 4 from rfl, show (4 - 1 : Nat) = 3 from rfl,
    show (1 <<< 3 : Nat) = 8 from rfl, show (128 - 8 : Nat) = 120 from rfl,
    ↓reduceIte, hCondBool]
  refine ⟨_, rfl, ?_⟩
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ofInt]
  have hlt := v.isLt
  by_cases ht : top4 ≥ 8
  · have hb4 : b4Nat = top4 + 112 := by simp only [ht, ↓reduceIte] at hb4Val; exact hb4Val
    have hge64 : b4Nat ≥ 64 := by omega
    simp only [hge64, ↓reduceIte, Int.ofNat_eq_natCast]
    have hIntEq :
        (0 + ↑(v.toNat % 128) * ↑(1 <<< 0) + ↑((v.toNat >>> 7) % 128) * ↑(1 <<< 7) +
          ↑((v.toNat >>> 14) % 128) * ↑(1 <<< 14) + ↑((v.toNat >>> 21) % 128) * ↑(1 <<< 21) +
          ↑b4Nat * ↑(1 <<< 28) - ↑(1 <<< 35) : Int) = (v.toNat : Int) - (2 ^ 32 : Int) := by omega
    rw [hIntEq]; omega
  · have hb4 : b4Nat = top4 := by simp only [ht, ↓reduceIte] at hb4Val; exact hb4Val
    have hlt64 : ¬ (b4Nat ≥ 64) := by omega
    simp only [hlt64, ↓reduceIte, Int.ofNat_eq_natCast]
    have hIntEq :
        (0 + ↑(v.toNat % 128) * ↑(1 <<< 0) + ↑((v.toNat >>> 7) % 128) * ↑(1 <<< 7) +
          ↑((v.toNat >>> 14) % 128) * ↑(1 <<< 14) + ↑((v.toNat >>> 21) % 128) * ↑(1 <<< 21) +
          ↑b4Nat * ↑(1 <<< 28) : Int) = (v.toNat : Int) := by omega
    rw [hIntEq]; omega

theorem decBytesExactAux_append (bs rest acc : List UInt8) :
    decBytesExactAux bs.length (bs ++ rest) acc = some (acc.reverse ++ bs, rest) := by
  induction bs generalizing acc with
  | nil => simp [decBytesExactAux]
  | cons b tl ih =>
    simp only [List.length_cons, List.cons_append, decBytesExactAux]
    rw [ih (b :: acc)]
    simp

theorem encAotSimInsts_length_ge (insts : List AotSimInst) :
    insts.length ≤ (encAotSimInsts insts).length := by
  induction insts with
  | nil => simp [encAotSimInsts]
  | cons i rest ih =>
    simp only [List.length_cons, encAotSimInsts, List.length_append]
    cases i <;> simp [encAotSimInst, encSleb32Fixed, encUleb32Fixed] <;> omega

theorem decInstsAux_encAotSimInsts
    (insts : List AotSimInst)
    (hLoc : ∀ i ∈ insts, match i with
      | .localGet k | .localSet k => k < 2 ^ 32
      | _ => True) :
    ∀ (f : Nat) (acc : List WasmInst),
      insts.length + 1 ≤ f →
      decInstsAux f (encAotSimInsts insts ++ [0x0B]) acc =
        some (acc.reverse ++ insts.map AotSimInst.toWasmInst, 0x0B, []) := by
  induction insts with
  | nil =>
    intro f acc hf
    cases f with
    | zero => omega
    | succ f' => simp [encAotSimInsts, decInstsAux]
  | cons i rest ih =>
    intro f acc hf
    cases f with
    | zero => omega
    | succ f' =>
      have hRestLoc : ∀ x ∈ rest, match x with
          | .localGet k | .localSet k => k < 2 ^ 32 | _ => True :=
        fun x hx => hLoc x (List.mem_cons_of_mem _ hx)
      have hIH := ih hRestLoc f' (i.toWasmInst :: acc) (by simp at hf; omega)
      simp only [encAotSimInsts, List.append_assoc, List.map_cons]
      cases i with
      | i32Const v =>
        rcases decSleb32_encSleb32Fixed v (encAotSimInsts rest ++ [0x0B]) with ⟨iv, hDec, hVal⟩
        simp only [encAotSimInst, List.cons_append, decInstsAux, hDec, hVal]
        simpa [AotSimInst.toWasmInst, List.reverse_cons, List.append_assoc] using hIH
      | localGet k =>
        have hk : k < 2 ^ 32 := hLoc (.localGet k) (List.mem_cons_self ..)
        have hDec := decUleb128_encUleb32Fixed k hk (encAotSimInsts rest ++ [0x0B])
        simp only [encAotSimInst, List.cons_append, decInstsAux, hDec]
        simpa [AotSimInst.toWasmInst, List.reverse_cons, List.append_assoc] using hIH
      | localSet k =>
        have hk : k < 2 ^ 32 := hLoc (.localSet k) (List.mem_cons_self ..)
        have hDec := decUleb128_encUleb32Fixed k hk (encAotSimInsts rest ++ [0x0B])
        simp only [encAotSimInst, List.cons_append, decInstsAux, hDec]
        simpa [AotSimInst.toWasmInst, List.reverse_cons, List.append_assoc] using hIH
      | i32LoadSim =>
        have hDec1 := decUleb128_encUleb32Fixed 2 (by decide)
          (encUleb32Fixed canonicalEpoch2Layout.simBase ++ (encAotSimInsts rest ++ [0x0B]))
        have hDec2 := decUleb128_encUleb32Fixed canonicalEpoch2Layout.simBase (by decide)
          (encAotSimInsts rest ++ [0x0B])
        simp only [encAotSimInst, List.cons_append, List.append_assoc, decInstsAux]
        change (match decUleb128 (encUleb32Fixed 2 ++ (encUleb32Fixed canonicalEpoch2Layout.simBase ++ (encAotSimInsts rest ++ [0x0B]))) with
                | none => none
                | some (al, r1) =>
                  match decUleb128 r1 with
                  | none => none
                  | some (off, r2) => decInstsAux f' r2 (.i32Load al off :: acc)) = _
        rw [hDec1]; dsimp only; rw [hDec2]; dsimp only
        simpa [AotSimInst.toWasmInst, List.reverse_cons, List.append_assoc] using hIH
      | i32StoreSim =>
        have hDec1 := decUleb128_encUleb32Fixed 2 (by decide)
          (encUleb32Fixed canonicalEpoch2Layout.simBase ++ (encAotSimInsts rest ++ [0x0B]))
        have hDec2 := decUleb128_encUleb32Fixed canonicalEpoch2Layout.simBase (by decide)
          (encAotSimInsts rest ++ [0x0B])
        simp only [encAotSimInst, List.cons_append, List.append_assoc, decInstsAux]
        change (match decUleb128 (encUleb32Fixed 2 ++ (encUleb32Fixed canonicalEpoch2Layout.simBase ++ (encAotSimInsts rest ++ [0x0B]))) with
                | none => none
                | some (al, r1) =>
                  match decUleb128 r1 with
                  | none => none
                  | some (off, r2) => decInstsAux f' r2 (.i32Store al off :: acc)) = _
        rw [hDec1]; dsimp only; rw [hDec2]; dsimp only
        simpa [AotSimInst.toWasmInst, List.reverse_cons, List.append_assoc] using hIH
      | i32Add =>
        simp only [encAotSimInst, List.cons_append, List.nil_append, decInstsAux]
        simpa [AotSimInst.toWasmInst, List.reverse_cons, List.append_assoc] using hIH
      | i32Sub =>
        simp only [encAotSimInst, List.cons_append, List.nil_append, decInstsAux]
        simpa [AotSimInst.toWasmInst, List.reverse_cons, List.append_assoc] using hIH
      | i32Mul =>
        simp only [encAotSimInst, List.cons_append, List.nil_append, decInstsAux]
        simpa [AotSimInst.toWasmInst, List.reverse_cons, List.append_assoc] using hIH

/-- Canonical decoded `WasmModule` for `encodeAotTickWasm nLocs insts`. -/
def decodedAotTickModule (nLocs : Nat) (insts : List AotSimInst) : WasmModule := {
  types       := [{ params := [], results := [.i32] }]
  imports     := [{ modName := "deck", fieldName := "memory", kind := .mem 64 64 }]
  funcs       := [{ typeIdx := 0, locals := List.replicate nLocs .i32, body := insts.map AotSimInst.toWasmInst }]
  hasLocalMem := false
  memMinPages := 0
  memMaxPages := 0
  hasTable    := false
  tableMin    := 0
  tableMax    := 0
  exports     := [{ name := "tick", kind := .func, idx := 0 }]
}

private theorem replicate_append {α : Type} (a b : Nat) (x : α) :
    List.replicate a x ++ List.replicate b x = List.replicate (a + b) x := by
  induction a with
  | zero => simp
  | succ n ih => simp [List.replicate_succ, ih, Nat.succ_add]

private theorem abstract_decLocals_encI32Locals
    (decL : Nat → List UInt8 → List WasmValType → Option (List WasmValType × List UInt8))
    (hZero : ∀ bs acc, decL 0 bs acc = some (acc, bs))
    (hSucc : ∀ rem bs acc,
      decL (rem + 1) bs acc =
        match decUleb128 bs with
        | none => none
        | some (cnt, b :: r1) =>
          if cnt > 256 then none
          else match WasmValType.ofByte b with
          | none => none
          | some t => decL rem r1 (acc ++ List.replicate cnt t)
        | _ => none)
    (nLocs : Nat) (hLocs : nLocs < 65536) (tail : List UInt8) :
    (match decUleb128 (encI32Locals nLocs ++ tail) with
     | none => none
     | some (nG, r3) => decL nG r3 []) =
    some (List.replicate nLocs .i32, tail) := by
  have hOf7F : WasmValType.ofByte 0x7F = some .i32 := rfl
  have hGoFull : ∀ (k : Nat) (tl : List UInt8) (acc : List WasmValType),
      decL k (encLocalsGroupsAux k ++ tl) acc = some (acc ++ List.replicate (k * 256) .i32, tl) := by
    intro k
    induction k with
    | zero => intro tl acc; simp [encLocalsGroupsAux, hZero]
    | succ k ih =>
      intro tl acc
      simp only [encLocalsGroupsAux, List.append_assoc, List.cons_append, List.nil_append, hSucc]
      rw [decUleb128_encUleb32Fixed 256 (by decide)]
      dsimp only
      simp only [show ¬ (256 > 256) by decide, ↓reduceIte, hOf7F]
      rw [ih tl (acc ++ List.replicate 256 WasmValType.i32)]
      rw [List.append_assoc, replicate_append, show 256 + k * 256 = (k + 1) * 256 by omega]
  have hGoFullRem : ∀ (k rem : Nat), rem < 256 → ∀ (tl : List UInt8) (acc : List WasmValType),
      decL (k + 1) (encLocalsGroupsAux k ++ encUleb32Fixed rem ++ [0x7F] ++ tl) acc =
        some (acc ++ List.replicate (k * 256 + rem) .i32, tl) := by
    intro k
    induction k with
    | zero =>
      intro rem hrem tl acc
      simp only [encLocalsGroupsAux, List.nil_append, List.append_assoc, List.cons_append, hSucc]
      rw [decUleb128_encUleb32Fixed rem (by omega)]
      dsimp only
      simp only [show ¬ (rem > 256) by omega, ↓reduceIte, hOf7F, hZero]
      simp
    | succ k ih =>
      intro rem hrem tl acc
      simp only [encLocalsGroupsAux, List.append_assoc, List.cons_append, List.nil_append]
      rw [hSucc (k + 1), decUleb128_encUleb32Fixed 256 (by decide)]
      dsimp only
      simp only [show ¬ (256 > 256) by decide, ↓reduceIte, hOf7F]
      have hNext := ih rem hrem tl (acc ++ List.replicate 256 .i32)
      simp only [List.append_assoc, List.cons_append, List.nil_append] at hNext
      rw [hNext, replicate_append, show 256 + (k * 256 + rem) = (k + 1) * 256 + rem by omega]
  unfold encI32Locals
  by_cases hMod : nLocs % 256 = 0
  · simp only [hMod, beq_self_eq_true, ↓reduceIte, List.append_assoc]
    rw [decUleb128_encUleb32Fixed (nLocs / 256) (by omega)]
    dsimp only
    rw [hGoFull (nLocs / 256) tail []]
    simp only [List.nil_append, show (nLocs / 256) * 256 = nLocs by omega]
  · have hModBool : (nLocs % 256 == 0) = false := beq_false_of_ne hMod
    simp only [hModBool, Bool.false_eq_true, ↓reduceIte, List.append_assoc]
    rw [decUleb128_encUleb32Fixed (nLocs / 256 + 1) (by omega)]
    dsimp only
    have hFR := hGoFullRem (nLocs / 256) (nLocs % 256) (Nat.mod_lt _ (by decide)) tail []
    simp only [List.append_assoc] at hFR
    rw [hFR]
    simp only [List.nil_append, show (nLocs / 256) * 256 + nLocs % 256 = nLocs by omega]

/-- Exact `decodeWasmModuleV2` round-trip for `encodeAotTickWasm nLocs insts`. -/
theorem decodeWasmModuleV2_encodeAotTickWasm
    (nLocs : Nat) (insts : List AotSimInst)
    (hLocs : nLocs < 65536)
    (hLocIdx : ∀ i ∈ insts, match i with
      | .localGet k | .localSet k => k < 2 ^ 32
      | _ => True)
    (hCodeLen : (([0x01] : List UInt8) ++ encUleb32Fixed (encI32Locals nLocs ++ encAotSimInsts insts ++ [0x0B]).length ++
                  (encI32Locals nLocs ++ encAotSimInsts insts ++ [0x0B])).length < 1073741824) :
    decodeWasmModuleV2 (encodeAotTickWasm nLocs insts) = some (decodedAotTickModule nLocs insts) := by
  let instBs : List UInt8 := encAotSimInsts insts ++ [0x0B]
  let bodyBs : List UInt8 := encI32Locals nLocs ++ instBs
  let codePayload : List UInt8 := ([0x01] : List UInt8) ++ encUleb32Fixed bodyBs.length ++ bodyBs
  have hBodyBsEq : encI32Locals nLocs ++ encAotSimInsts insts ++ [0x0B] = bodyBs := by
    simp [bodyBs, instBs, List.append_assoc]
  have hCodeLenLt : codePayload.length < 2 ^ 32 := by
    have h1 : codePayload.length < 1073741824 := by
      dsimp only [codePayload]
      rw [← hBodyBsEq]
      exact hCodeLen
    omega
  have hBodyLenLt : bodyBs.length < 2 ^ 32 := by
    have h1 : bodyBs.length < codePayload.length := by
      simp only [codePayload, List.length_append, List.length_cons, List.length_nil, encUleb32Fixed]
      omega
    omega
  have hDecCodeLen := decUleb128_encUleb32Fixed codePayload.length hCodeLenLt codePayload
  have hDecCodeBytes : decBytesExactAux codePayload.length codePayload [] = some (codePayload, []) := by
    simpa using decBytesExactAux_append codePayload [] []
  have hDecBodyLen := decUleb128_encUleb32Fixed bodyBs.length hBodyLenLt bodyBs
  have hDecBodyBytes : decBytesExactAux bodyBs.length bodyBs [] = some (bodyBs, []) := by
    simpa using decBytesExactAux_append bodyBs [] []
  have hInstDec :
      decInstsAux (instBs.length + 1) instBs [] =
        some (insts.map AotSimInst.toWasmInst, 0x0B, []) := by
    have hlen := encAotSimInsts_length_ge insts
    have h := decInstsAux_encAotSimInsts insts hLocIdx (instBs.length + 1) [] (by simp [instBs]; omega)
    simpa [instBs] using h
  unfold encodeAotTickWasm
  dsimp only
  rw [hBodyBsEq]
  unfold decodeWasmModuleV2 aotTickHeaderBytes
  simp only [List.cons_append, List.nil_append]
  have hWrap :
      ∀ (decL : Nat → List UInt8 → List WasmValType → Option (List WasmValType × List UInt8))
        (decCB : List Nat → List UInt8 → List WasmFunc → Option (List WasmFunc))
        (decTail : List UInt8 → WasmModule → List Nat → Option WasmModule),
        (∀ bs acc, decL 0 bs acc = some (acc, bs)) →
        (∀ rem bs acc,
          decL (rem + 1) bs acc =
            match decUleb128 bs with
            | none => none
            | some (cnt, b :: r1) =>
              if cnt > 256 then none
              else match WasmValType.ofByte b with
              | none => none
              | some t => decL rem r1 (acc ++ List.replicate cnt t)
            | _ => none) →
        (∀ acc, decCB [] [] acc = some acc.reverse) →
        (∀ ti tis b bs acc,
          decCB (ti :: tis) (b :: bs) acc =
            match decUleb128 (b :: bs) with
            | none => none
            | some (bLen, r1b) =>
              match decBytesExactAux bLen r1b [] with
              | none => none
              | some (bBs, r2b) =>
                match decUleb128 bBs with
                | none => none
                | some (nG, r3b) =>
                  match decL nG r3b [] with
                  | none => none
                  | some (ls, r4b) =>
                    match decInstsAux (r4b.length + 1) r4b [] with
                    | some (is, 0x0B, []) => decCB tis r2b ({ typeIdx := ti, locals := ls, body := is } :: acc)
                    | _ => none) →
        (∀ m fts, decTail [] m fts = if fts.length == m.funcs.length then some m else none) →
        (match decUleb128 (encUleb32Fixed codePayload.length ++ codePayload) with
         | none => none
         | some (secLen, r1) =>
           match decBytesExactAux secLen r1 [] with
           | none => none
           | some (secBs, rest) =>
             match decUleb128 secBs with
             | none => none
             | some (cnt, rCode) =>
               if (cnt != 1) = true then none
               else match decCB [0] rCode [] with
               | none => none
               | some fns => decTail rest { decodedAotTickModule nLocs insts with funcs := fns } [0]) =
        some (decodedAotTickModule nLocs insts) := by
    intro decL decCB decTail hZ hS hCB0 hCB1 hTail0
    rw [hDecCodeLen]; dsimp only
    rw [hDecCodeBytes]; dsimp only
    have hCnt1 : decUleb128 codePayload = some (1, encUleb32Fixed bodyBs.length ++ bodyBs) := by
      simp [codePayload, decUleb128, decUleb128Aux]
    rw [hCnt1]; dsimp only
    simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
    have hCons : ∃ b0 r0, encUleb32Fixed bodyBs.length ++ bodyBs = b0 :: r0 := by
      simp [encUleb32Fixed]
    rcases hCons with ⟨b0, r0, hEqCons⟩
    rw [hEqCons, hCB1, ← hEqCons, hDecBodyLen]; dsimp only
    rw [hDecBodyBytes]; dsimp only
    have hLoc := abstract_decLocals_encI32Locals decL hZ hS nLocs hLocs instBs
    dsimp only [bodyBs] at hLoc ⊢
    cases hU : decUleb128 (encI32Locals nLocs ++ instBs) with
    | none => simp [hU] at hLoc
    | some p =>
      rcases p with ⟨nG, r3b⟩
      simp only [hU] at hLoc ⊢
      rw [hLoc]; dsimp only
      simp only [hInstDec, hCB0, hTail0]
      rfl
  exact hWrap _ _ _ (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl) (fun _ _ _ _ _ => rfl) (fun _ _ => rfl)

-- ============================================================================
-- Section 2: Static Validation & Abstract-Stack Sandbox Containment
-- ============================================================================

private theorem checkInstListV2_append (maxMem : Nat) (types : List WasmFuncType) (funcs : List WasmFunc)
    (locals : List WasmValType) (labels : List (List WasmValType))
    (is1 is2 : List WasmInst) (ps : PolyStack) :
    checkInstListV2 maxMem types funcs locals labels (is1 ++ is2) ps =
      match checkInstListV2 maxMem types funcs locals labels is1 ps with
      | none => none
      | some ps1 => checkInstListV2 maxMem types funcs locals labels is2 ps1 := by
  induction is1 generalizing ps with
  | nil => simp [checkInstListV2]
  | cons i rest ih =>
    simp only [List.cons_append, checkInstListV2]
    cases checkInstV2 maxMem types funcs locals labels i ps with
    | none => rfl
    | some ps' => exact ih ps'

private theorem compileCpuExpr_valid
    (env : List (String × Nat)) (nLocs : Nat)
    (hEnv : ∀ p ∈ env, p.2 < nLocs) :
    ∀ (e : WrelaExpr) (is : List AotSimInst),
      compileCpuExpr env e = some is →
      (∀ i ∈ is, match i with | .localGet k | .localSet k => k < nLocs | _ => True) ∧
      (∀ (types : List WasmFuncType) (funcs : List WasmFunc) (labels : List (List WasmValType))
         (vals : List (Option WasmValType)),
        checkInstListV2 epoch2FixedMemBytes types funcs (List.replicate nLocs .i32) labels
          (is.map AotSimInst.toWasmInst) { vals := vals, unr := false } =
          some { vals := some .i32 :: vals, unr := false })
  | .litI32 v, is, hComp => by
    simp only [compileCpuExpr, Option.some.injEq] at hComp; subst hComp
    refine ⟨by simp, fun _ _ _ vals => ?_⟩
    simp [AotSimInst.toWasmInst, checkInstListV2, checkInstV2, pushPolyTys]
  | .var nm, is, hComp => by
    simp only [compileCpuExpr] at hComp
    cases hLk : lookupLocalIdx env nm with
    | none => simp [hLk] at hComp
    | some idx =>
      simp only [hLk, Option.map_some, Option.some.injEq] at hComp; subst hComp
      have hIdxLt : idx < nLocs := by
        have hMem : (nm, idx) ∈ env := by
          induction env with
          | nil => simp [lookupLocalIdx] at hLk
          | cons hd tl ih =>
            simp only [lookupLocalIdx] at hLk
            by_cases hq : (hd.1 == nm) = true
            · simp only [hq, ↓reduceIte, Option.some.injEq] at hLk
              have : hd.1 = nm := beq_iff_eq.mp hq
              subst hLk; rw [← this]; exact List.mem_cons_self ..
            · simp only [Bool.not_eq_true] at hq
              simp only [hq, Bool.false_eq_true, ↓reduceIte] at hLk
              exact List.mem_cons_of_mem _ (ih (fun p hp => hEnv p (List.mem_cons_of_mem _ hp)) hLk)
        exact hEnv (nm, idx) hMem
      refine ⟨by simp [hIdxLt], fun _ _ _ vals => ?_⟩
      simp [AotSimInst.toWasmInst, checkInstListV2, checkInstV2, pushPolyTys, hIdxLt]
  | .add a b, is, hComp => by
    simp only [compileCpuExpr] at hComp
    cases ha : compileCpuExpr env a with
    | none => simp [ha] at hComp
    | some isa =>
      cases hb : compileCpuExpr env b with
      | none => simp [ha, hb] at hComp
      | some isb =>
        simp only [ha, hb, Option.some.injEq] at hComp; subst hComp
        rcases compileCpuExpr_valid env nLocs hEnv a isa ha with ⟨hLocA, hChkA⟩
        rcases compileCpuExpr_valid env nLocs hEnv b isb hb with ⟨hLocB, hChkB⟩
        refine ⟨?_, fun types funcs labels vals => ?_⟩
        · intro x hx
          simp only [List.mem_append, List.mem_singleton] at hx
          rcases hx with (hx | hx) | rfl
          · exact hLocA x hx
          · exact hLocB x hx
          · trivial
        · simp only [List.map_append, List.map_cons, List.map_nil, checkInstListV2_append]
          rw [hChkA]; dsimp only; rw [hChkB]; dsimp only
          simp [AotSimInst.toWasmInst, checkInstListV2, checkInstV2, popPolyTys, popPolyTy, pushPolyTys,
            show (WasmValType.i32 == WasmValType.i32) = true from rfl]
  | .sub a b, is, hComp => by
    simp only [compileCpuExpr] at hComp
    cases ha : compileCpuExpr env a with
    | none => simp [ha] at hComp
    | some isa =>
      cases hb : compileCpuExpr env b with
      | none => simp [ha, hb] at hComp
      | some isb =>
        simp only [ha, hb, Option.some.injEq] at hComp; subst hComp
        rcases compileCpuExpr_valid env nLocs hEnv a isa ha with ⟨hLocA, hChkA⟩
        rcases compileCpuExpr_valid env nLocs hEnv b isb hb with ⟨hLocB, hChkB⟩
        refine ⟨?_, fun types funcs labels vals => ?_⟩
        · intro x hx
          simp only [List.mem_append, List.mem_singleton] at hx
          rcases hx with (hx | hx) | rfl
          · exact hLocA x hx
          · exact hLocB x hx
          · trivial
        · simp only [List.map_append, List.map_cons, List.map_nil, checkInstListV2_append]
          rw [hChkA]; dsimp only; rw [hChkB]; dsimp only
          simp [AotSimInst.toWasmInst, checkInstListV2, checkInstV2, popPolyTys, popPolyTy, pushPolyTys,
            show (WasmValType.i32 == WasmValType.i32) = true from rfl]
  | .mul a b, is, hComp => by
    simp only [compileCpuExpr] at hComp
    cases ha : compileCpuExpr env a with
    | none => simp [ha] at hComp
    | some isa =>
      cases hb : compileCpuExpr env b with
      | none => simp [ha, hb] at hComp
      | some isb =>
        simp only [ha, hb, Option.some.injEq] at hComp; subst hComp
        rcases compileCpuExpr_valid env nLocs hEnv a isa ha with ⟨hLocA, hChkA⟩
        rcases compileCpuExpr_valid env nLocs hEnv b isb hb with ⟨hLocB, hChkB⟩
        refine ⟨?_, fun types funcs labels vals => ?_⟩
        · intro x hx
          simp only [List.mem_append, List.mem_singleton] at hx
          rcases hx with (hx | hx) | rfl
          · exact hLocA x hx
          · exact hLocB x hx
          · trivial
        · simp only [List.map_append, List.map_cons, List.map_nil, checkInstListV2_append]
          rw [hChkA]; dsimp only; rw [hChkB]; dsimp only
          simp [AotSimInst.toWasmInst, checkInstListV2, checkInstV2, popPolyTys, popPolyTy, pushPolyTys,
            show (WasmValType.i32 == WasmValType.i32) = true from rfl]
  | .regionLd reg off ty, is, hComp => by
    cases reg with
    | persist => simp [compileCpuExpr] at hComp
    | sim =>
      cases ty with
      | tI32 =>
        simp only [compileCpuExpr] at hComp
        split at hComp
        · simp only [Option.some.injEq] at hComp; subst hComp
          refine ⟨by simp, fun _ _ _ vals => ?_⟩
          simp [AotSimInst.toWasmInst, checkInstListV2, checkInstV2, popPolyTy, pushPolyTys,
            canonicalEpoch2Layout, epoch2FixedMemBytes, epoch2FixedPages, wasmPageBytes,
            show (WasmValType.i32 == WasmValType.i32) = true from rfl]
        · cases hComp
      | tI64 | tF32 | tVec3 | tVec4 | tBool | tStruct _ => simp [compileCpuExpr] at hComp
  | .litF32 _, _, hComp | .vec3Lit _ _ _, _, hComp | .minExpr _ _, _, hComp
  | .fieldGet _ _, _, hComp | .structLit _ _, _, hComp
  | .callFn _ _ _ _, _, hComp | .rawSdfCall _ _, _, hComp => by simp [compileCpuExpr] at hComp

private theorem compileCpuStmts_valid
    (stmts : List WrelaStmt) (env : List (String × Nat)) (nextLoc tot : Nat)
    (is : List AotSimInst)
    (hEnv : ∀ p ∈ env, p.2 < nextLoc)
    (hComp : compileCpuStmts env nextLoc stmts = some (tot, is)) :
    nextLoc ≤ tot ∧
    (∀ i ∈ is, match i with | .localGet k | .localSet k => k < tot | _ => True) ∧
    (∀ (types : List WasmFuncType) (funcs : List WasmFunc) (labels : List (List WasmValType)),
      checkInstListV2 epoch2FixedMemBytes types funcs (List.replicate tot .i32) labels
        (is.map AotSimInst.toWasmInst) { vals := [], unr := false } =
        some { vals := [some .i32], unr := false }) := by
  induction stmts generalizing env nextLoc tot is with
  | nil => simp [compileCpuStmts] at hComp
  | cons s rest ih =>
    cases s with
    | letBind nm ty rhs =>
      cases ty with
      | tI32 =>
        simp only [compileCpuStmts] at hComp
        cases hr : compileCpuExpr env rhs with
        | none => simp [hr] at hComp
        | some ir =>
          cases hRest : compileCpuStmts ((nm, nextLoc) :: env) (nextLoc + 1) rest with
          | none => simp [hr, hRest] at hComp
          | some p =>
            rcases p with ⟨tot', irest⟩
            simp only [hr, hRest, Option.some.injEq, Prod.mk.injEq] at hComp
            rcases hComp with ⟨rfl, rfl⟩
            have hEnv' : ∀ q ∈ ((nm, nextLoc) :: env), q.2 < nextLoc + 1 := by
              intro q hq
              rcases List.mem_cons.mp hq with rfl | hq'
              · omega
              · have := hEnv q hq'; omega
            rcases ih ((nm, nextLoc) :: env) (nextLoc + 1) tot' irest hEnv' hRest with ⟨hLe, hLocRest, hChkRest⟩
            have hEnvTot : ∀ q ∈ env, q.2 < tot' := fun q hq => Nat.lt_of_lt_of_le (hEnv q hq) (by omega)
            rcases compileCpuExpr_valid env tot' hEnvTot rhs ir hr with ⟨hLocR, hChkR⟩
            refine ⟨by omega, ?_, fun types funcs labels => ?_⟩
            · intro x hx
              simp only [List.mem_append, List.mem_singleton] at hx
              rcases hx with (hx | rfl) | hx
              · exact hLocR x hx
              · omega
              · exact hLocRest x hx
            · simp only [List.map_append, List.map_cons, List.map_nil, checkInstListV2_append]
              rw [hChkR]; dsimp only
              simp only [AotSimInst.toWasmInst, checkInstListV2, checkInstV2, List.getElem?_replicate,
                show nextLoc < tot' by omega, ↓reduceIte, popPolyTy,
                show (WasmValType.i32 == WasmValType.i32) = true from rfl]
              exact hChkRest types funcs labels
      | tI64 | tF32 | tVec3 | tVec4 | tBool | tStruct _ => simp [compileCpuStmts] at hComp
    | regionSt reg off val =>
      cases reg with
      | persist => simp [compileCpuStmts] at hComp
      | sim =>
        simp only [compileCpuStmts] at hComp
        split at hComp
        · cases hv : compileCpuExpr env val with
          | none => simp [hv] at hComp
          | some iv =>
            cases hRest : compileCpuStmts env nextLoc rest with
            | none => simp [hv, hRest] at hComp
            | some p =>
              rcases p with ⟨tot', irest⟩
              simp only [hv, hRest, Option.some.injEq, Prod.mk.injEq] at hComp
              rcases hComp with ⟨rfl, rfl⟩
              rcases ih env nextLoc tot' irest hEnv hRest with ⟨hLe, hLocRest, hChkRest⟩
              have hEnvTot : ∀ q ∈ env, q.2 < tot' := fun q hq => Nat.lt_of_lt_of_le (hEnv q hq) hLe
              rcases compileCpuExpr_valid env tot' hEnvTot val iv hv with ⟨hLocV, hChkV⟩
              refine ⟨hLe, ?_, fun types funcs labels => ?_⟩
              · intro x hx
                simp only [List.mem_append, List.mem_singleton] at hx
                rcases hx with ((rfl | hx) | rfl) | hx
                · trivial
                · exact hLocV x hx
                · trivial
                · exact hLocRest x hx
              · simp only [List.map_append, List.map_cons, List.map_nil, checkInstListV2_append]
                have hC : checkInstListV2 epoch2FixedMemBytes types funcs (List.replicate tot' .i32) labels
                    [.i32Const (BitVec.ofNat 32 off)] { vals := [], unr := false } =
                    some { vals := [some .i32], unr := false } := rfl
                simp only [AotSimInst.toWasmInst] at hC ⊢
                rw [hC]; dsimp only
                rw [hChkV]; dsimp only
                have hSt : checkInstListV2 epoch2FixedMemBytes types funcs (List.replicate tot' .i32) labels
                    [.i32Store 2 canonicalEpoch2Layout.simBase] { vals := [some .i32, some .i32], unr := false } =
                    some { vals := [], unr := false } := by
                  simp [checkInstListV2, checkInstV2, canonicalEpoch2Layout, epoch2FixedMemBytes,
                    epoch2FixedPages, wasmPageBytes, popPolyTys, popPolyTy,
                    show (WasmValType.i32 == WasmValType.i32) = true from rfl]
                rw [hSt]; dsimp only
                exact hChkRest types funcs labels
        · cases hComp
    | retExpr val =>
      simp only [compileCpuStmts] at hComp
      cases hv : compileCpuExpr env val with
      | none => simp [hv] at hComp
      | some iv =>
        simp only [hv, Option.some.injEq, Prod.mk.injEq] at hComp
        rcases hComp with ⟨rfl, rfl⟩
        rcases compileCpuExpr_valid env nextLoc hEnv val iv hv with ⟨hLocV, hChkV⟩
        exact ⟨Nat.le_refl _, hLocV, fun types funcs labels => hChkV types funcs labels []⟩
    | forRange _ _ _ | uiCommit _ _ => simp [compileCpuStmts] at hComp

private theorem abstract_sandbox_expr
    {Tag : Type} (anyTag : Tag) (constTag : BitVec 32 → Tag)
    (stepList : List Tag → Bool → List WasmInst → Option (List Tag × Bool))
    (hConst : ∀ v stk rest, stepList stk false (.i32Const v :: rest) = stepList (constTag v :: stk) false rest)
    (hLocalGet : ∀ i stk rest, stepList stk false (.localGet i :: rest) = stepList (anyTag :: stk) false rest)
    (hLoad : ∀ t stk rest, stepList (t :: stk) false (.i32Load 2 canonicalEpoch2Layout.simBase :: rest) = stepList (anyTag :: stk) false rest)
    (hAdd : ∀ t2 t1 stk rest, stepList (t2 :: t1 :: stk) false (.i32Add :: rest) = stepList (anyTag :: stk) false rest)
    (hSub : ∀ t2 t1 stk rest, stepList (t2 :: t1 :: stk) false (.i32Sub :: rest) = stepList (anyTag :: stk) false rest)
    (hMul : ∀ t2 t1 stk rest, stepList (t2 :: t1 :: stk) false (.i32Mul :: rest) = stepList (anyTag :: stk) false rest)
    (env : List (String × Nat)) :
    ∀ (e : WrelaExpr) (is : List AotSimInst),
      compileCpuExpr env e = some is →
      ∀ (stk : List Tag) (rest : List WasmInst),
        ∃ tag, stepList stk false (is.map AotSimInst.toWasmInst ++ rest) = stepList (tag :: stk) false rest
  | .litI32 v, is, hComp => by
    simp only [compileCpuExpr, Option.some.injEq] at hComp; subst hComp
    intro stk rest; exact ⟨constTag v, by simpa [AotSimInst.toWasmInst] using hConst v stk rest⟩
  | .var nm, is, hComp => by
    simp only [compileCpuExpr] at hComp
    cases hLk : lookupLocalIdx env nm with
    | none => simp [hLk] at hComp
    | some idx =>
      simp only [hLk, Option.map_some, Option.some.injEq] at hComp; subst hComp
      intro stk rest; exact ⟨anyTag, by simpa [AotSimInst.toWasmInst] using hLocalGet idx stk rest⟩
  | .add a b, is, hComp => by
    simp only [compileCpuExpr] at hComp
    cases ha : compileCpuExpr env a with
    | none => simp [ha] at hComp
    | some isa =>
      cases hb : compileCpuExpr env b with
      | none => simp [ha, hb] at hComp
      | some isb =>
        simp only [ha, hb, Option.some.injEq] at hComp; subst hComp
        intro stk rest
        simp only [List.map_append, List.map_cons, List.map_nil, List.append_assoc, List.cons_append, List.nil_append]
        rcases abstract_sandbox_expr anyTag constTag stepList hConst hLocalGet hLoad hAdd hSub hMul env a isa ha stk
          (isb.map AotSimInst.toWasmInst ++ AotSimInst.i32Add.toWasmInst :: rest) with ⟨ta, hA⟩
        rcases abstract_sandbox_expr anyTag constTag stepList hConst hLocalGet hLoad hAdd hSub hMul env b isb hb (ta :: stk)
          (AotSimInst.i32Add.toWasmInst :: rest) with ⟨tb, hB⟩
        refine ⟨anyTag, ?_⟩
        rw [hA, hB]; exact hAdd tb ta stk rest
  | .sub a b, is, hComp => by
    simp only [compileCpuExpr] at hComp
    cases ha : compileCpuExpr env a with
    | none => simp [ha] at hComp
    | some isa =>
      cases hb : compileCpuExpr env b with
      | none => simp [ha, hb] at hComp
      | some isb =>
        simp only [ha, hb, Option.some.injEq] at hComp; subst hComp
        intro stk rest
        simp only [List.map_append, List.map_cons, List.map_nil, List.append_assoc, List.cons_append, List.nil_append]
        rcases abstract_sandbox_expr anyTag constTag stepList hConst hLocalGet hLoad hAdd hSub hMul env a isa ha stk
          (isb.map AotSimInst.toWasmInst ++ AotSimInst.i32Sub.toWasmInst :: rest) with ⟨ta, hA⟩
        rcases abstract_sandbox_expr anyTag constTag stepList hConst hLocalGet hLoad hAdd hSub hMul env b isb hb (ta :: stk)
          (AotSimInst.i32Sub.toWasmInst :: rest) with ⟨tb, hB⟩
        refine ⟨anyTag, ?_⟩
        rw [hA, hB]; exact hSub tb ta stk rest
  | .mul a b, is, hComp => by
    simp only [compileCpuExpr] at hComp
    cases ha : compileCpuExpr env a with
    | none => simp [ha] at hComp
    | some isa =>
      cases hb : compileCpuExpr env b with
      | none => simp [ha, hb] at hComp
      | some isb =>
        simp only [ha, hb, Option.some.injEq] at hComp; subst hComp
        intro stk rest
        simp only [List.map_append, List.map_cons, List.map_nil, List.append_assoc, List.cons_append, List.nil_append]
        rcases abstract_sandbox_expr anyTag constTag stepList hConst hLocalGet hLoad hAdd hSub hMul env a isa ha stk
          (isb.map AotSimInst.toWasmInst ++ AotSimInst.i32Mul.toWasmInst :: rest) with ⟨ta, hA⟩
        rcases abstract_sandbox_expr anyTag constTag stepList hConst hLocalGet hLoad hAdd hSub hMul env b isb hb (ta :: stk)
          (AotSimInst.i32Mul.toWasmInst :: rest) with ⟨tb, hB⟩
        refine ⟨anyTag, ?_⟩
        rw [hA, hB]; exact hMul tb ta stk rest
  | .regionLd reg off ty, is, hComp => by
    cases reg with
    | persist => simp [compileCpuExpr] at hComp
    | sim =>
      cases ty with
      | tI32 =>
        simp only [compileCpuExpr] at hComp
        split at hComp
        · simp only [Option.some.injEq] at hComp; subst hComp
          intro stk rest
          simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append, AotSimInst.toWasmInst]
          rw [hConst, hLoad]
          exact ⟨anyTag, rfl⟩
        · cases hComp
      | tI64 | tF32 | tVec3 | tVec4 | tBool | tStruct _ => simp [compileCpuExpr] at hComp
  | .litF32 _, _, hComp | .vec3Lit _ _ _, _, hComp | .minExpr _ _, _, hComp
  | .fieldGet _ _, _, hComp | .structLit _ _, _, hComp
  | .callFn _ _ _ _, _, hComp | .rawSdfCall _ _, _, hComp => by simp [compileCpuExpr] at hComp

private theorem abstract_sandbox_stmts
    {Tag : Type} (anyTag : Tag) (constTag : BitVec 32 → Tag)
    (stepList : List Tag → Bool → List WasmInst → Option (List Tag × Bool))
    (hNil : ∀ stk, stepList stk false [] = some (stk, false))
    (hConst : ∀ v stk rest, stepList stk false (.i32Const v :: rest) = stepList (constTag v :: stk) false rest)
    (hLocalGet : ∀ i stk rest, stepList stk false (.localGet i :: rest) = stepList (anyTag :: stk) false rest)
    (hLocalSet : ∀ i t stk rest, stepList (t :: stk) false (.localSet i :: rest) = stepList stk false rest)
    (hLoad : ∀ t stk rest, stepList (t :: stk) false (.i32Load 2 canonicalEpoch2Layout.simBase :: rest) = stepList (anyTag :: stk) false rest)
    (hStore : ∀ off tv stk rest, regionAccessValid .sim off 4 = true →
      stepList (tv :: constTag (BitVec.ofNat 32 off) :: stk) false (.i32Store 2 canonicalEpoch2Layout.simBase :: rest) = stepList stk false rest)
    (hAdd : ∀ t2 t1 stk rest, stepList (t2 :: t1 :: stk) false (.i32Add :: rest) = stepList (anyTag :: stk) false rest)
    (hSub : ∀ t2 t1 stk rest, stepList (t2 :: t1 :: stk) false (.i32Sub :: rest) = stepList (anyTag :: stk) false rest)
    (hMul : ∀ t2 t1 stk rest, stepList (t2 :: t1 :: stk) false (.i32Mul :: rest) = stepList (anyTag :: stk) false rest)
    (stmts : List WrelaStmt) (env : List (String × Nat)) (nl tot : Nat) (is : List AotSimInst)
    (hComp : compileCpuStmts env nl stmts = some (tot, is)) :
    (stepList [] false (is.map AotSimInst.toWasmInst)).isSome = true := by
  induction stmts generalizing env nl tot is with
  | nil => simp [compileCpuStmts] at hComp
  | cons s rest ih =>
    cases s with
    | letBind nm ty rhs =>
      cases ty with
      | tI32 =>
        simp only [compileCpuStmts] at hComp
        cases hr : compileCpuExpr env rhs with
        | none => simp [hr] at hComp
        | some ir =>
          cases hRest : compileCpuStmts ((nm, nl) :: env) (nl + 1) rest with
          | none => simp [hr, hRest] at hComp
          | some p =>
            rcases p with ⟨tot', irest⟩
            simp only [hr, hRest, Option.some.injEq, Prod.mk.injEq] at hComp
            rcases hComp with ⟨rfl, rfl⟩
            simp only [List.map_append, List.map_cons, List.append_assoc, List.cons_append, List.nil_append, AotSimInst.toWasmInst]
            rcases abstract_sandbox_expr anyTag constTag stepList hConst hLocalGet hLoad hAdd hSub hMul env rhs ir hr []
              (.localSet nl :: irest.map AotSimInst.toWasmInst) with ⟨tr, hR⟩
            rw [hR, hLocalSet]
            exact ih ((nm, nl) :: env) (nl + 1) tot' irest hRest
      | tI64 | tF32 | tVec3 | tVec4 | tBool | tStruct _ => simp [compileCpuStmts] at hComp
    | regionSt reg off val =>
      cases reg with
      | persist => simp [compileCpuStmts] at hComp
      | sim =>
        simp only [compileCpuStmts] at hComp
        split at hComp
        · rename_i hRegOk
          cases hv : compileCpuExpr env val with
          | none => simp [hv] at hComp
          | some iv =>
            cases hRest : compileCpuStmts env nl rest with
            | none => simp [hv, hRest] at hComp
            | some p =>
              rcases p with ⟨tot', irest⟩
              simp only [hv, hRest, Option.some.injEq, Prod.mk.injEq] at hComp
              rcases hComp with ⟨rfl, rfl⟩
              simp only [List.map_append, List.map_cons, List.append_assoc, List.cons_append, List.nil_append, AotSimInst.toWasmInst]
              rw [hConst]
              rcases abstract_sandbox_expr anyTag constTag stepList hConst hLocalGet hLoad hAdd hSub hMul env val iv hv
                [constTag (BitVec.ofNat 32 off)]
                (.i32Store 2 canonicalEpoch2Layout.simBase :: irest.map AotSimInst.toWasmInst) with ⟨tv, hV⟩
              rw [hV, hStore off tv [] _ hRegOk]
              exact ih env nl tot' irest hRest
        · cases hComp
    | retExpr val =>
      simp only [compileCpuStmts] at hComp
      cases hv : compileCpuExpr env val with
      | none => simp [hv] at hComp
      | some iv =>
        simp only [hv, Option.some.injEq, Prod.mk.injEq] at hComp
        rcases hComp with ⟨rfl, rfl⟩
        have := abstract_sandbox_expr anyTag constTag stepList hConst hLocalGet hLoad hAdd hSub hMul env val iv hv [] []
        rcases this with ⟨tv, hV⟩
        simp only [List.append_nil] at hV
        rw [hV, hNil]
        rfl
    | forRange _ _ _ | uiCommit _ _ => simp [compileCpuStmts] at hComp

theorem aotWasmSandboxValid_defaultAotTickWasm :
    aotWasmSandboxValid defaultAotTickWasm = true := by
  decide

theorem aotWasmSandboxValid_compileCpuStmts
    (stmts : List WrelaStmt) (nLocs : Nat) (insts : List AotSimInst)
    (hComp : compileCpuStmts [] 0 stmts = some (nLocs, insts))
    (hLocs : nLocs < 65536)
    (hCodeLen : (([0x01] : List UInt8) ++ encUleb32Fixed (encI32Locals nLocs ++ encAotSimInsts insts ++ [0x0B]).length ++
                  (encI32Locals nLocs ++ encAotSimInsts insts ++ [0x0B])).length < 1073741824) :
    aotWasmSandboxValid (encodeAotTickWasm nLocs insts) = true := by
  rcases compileCpuStmts_valid stmts [] 0 nLocs insts (by intro _ h; cases h) hComp with
    ⟨_, hLocIdx, hChk⟩
  have hLocIdx32 : ∀ i ∈ insts, match i with | .localGet k | .localSet k => k < 2 ^ 32 | _ => True := by
    intro i hi
    have h := hLocIdx i hi
    cases i <;> simp only at h ⊢ <;> omega
  have hDec := decodeWasmModuleV2_encodeAotTickWasm nLocs insts hLocs hLocIdx32 hCodeLen
  unfold aotWasmSandboxValid
  rw [hDec]; dsimp only
  have hStatic : checkStaticModuleV2 (decodedAotTickModule nLocs insts) = true := by
    unfold checkStaticModuleV2 checkStaticModuleWithPagesV2 decodedAotTickModule
    change (true && true && true && true &&
      ((match checkInstListV2 epoch2FixedMemBytes
          [{ params := [], results := [.i32] }]
          [{ typeIdx := 0, locals := List.replicate nLocs .i32, body := insts.map AotSimInst.toWasmInst }]
          (List.replicate nLocs .i32) [[.i32]] (insts.map AotSimInst.toWasmInst) { vals := [], unr := false } with
        | some out => checkPolyEnd [.i32] out
        | none => false) && true)) = true
    rw [hChk]; rfl
  rw [hStatic]
  simp only [decodedAotTickModule, Bool.true_and, Bool.not_false, List.isEmpty_cons,
    List.any_cons, List.any_nil, Bool.or_false, beq_self_eq_true, Bool.and_self]
  change (_ && true) = true
  rw [Bool.and_true]
  refine abstract_sandbox_stmts _ _ _
    (fun _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ _ => rfl)
    (fun _ _ _ => rfl) ?_ (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl)
    stmts [] 0 nLocs insts hComp
  · intro off tv stk rest hRegOk
    unfold regionAccessValid regionCapacity simRegionBytes at hRegOk
    simp only [Bool.and_eq_true, epoch2SimLines, epoch2CacheLineBytes] at hRegOk
    have hOffLe : off ≤ 262140 := by
      have h2 : off + 4 ≤ 4096 * 64 := of_decide_eq_true hRegOk.2
      omega
    have hBvNat : (BitVec.ofNat 32 off).toNat = off := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : off < 2 ^ 32)]
    rw [hBvNat]
    split
    · change (match (if (true && decide (off ≤ 262140)) = true then some (stk, false) else none) with
        | none => none | some (s, u) => _) = _
      simp [hOffLe]
    · split
      · change (match (if (true && decide (off ≤ 262140)) = true then some (stk, false) else none) with
          | none => none | some (s, u) => _) = _
        simp [hOffLe]
      · rename_i hNotSafe
        exact absurd hOffLe hNotSafe

theorem aotWasmSandboxValid_compileTickSimToAotWasm (m : WrelaModuleAst) :
    aotWasmSandboxValid (compileTickSimToAotWasm m) = true := by
  unfold compileTickSimToAotWasm
  cases hFind : m.fns.find? (fun f => f.name == "tick_sim" && !f.isFieldFn && f.params.isEmpty && f.retTy == .tI32) with
  | none => exact aotWasmSandboxValid_defaultAotTickWasm
  | some fn =>
    dsimp only
    cases hComp : compileCpuStmts [] 0 fn.body with
    | none => exact aotWasmSandboxValid_defaultAotTickWasm
    | some p =>
      rcases p with ⟨nLocs, insts⟩
      dsimp only
      let bBs : List UInt8 := encI32Locals nLocs ++ encAotSimInsts insts ++ [0x0B]
      let cPay : List UInt8 := ([0x01] : List UInt8) ++ encUleb32Fixed bBs.length ++ bBs
      by_cases hBnd : nLocs < 65536 ∧ cPay.length < 16000000
      · have hT : (decide (nLocs < 65536) && decide (cPay.length < 16000000)) = true := by
          simp [hBnd.1, hBnd.2]
        change aotWasmSandboxValid (if (decide (nLocs < 65536) && decide (cPay.length < 16000000)) = true then
          encodeAotTickWasm nLocs insts else defaultAotTickWasm) = true
        simp only [hT, ↓reduceIte]
        exact aotWasmSandboxValid_compileCpuStmts fn.body nLocs insts hComp hBnd.1 (Nat.lt_trans hBnd.2 (by decide))
      · have hF : (decide (nLocs < 65536) && decide (cPay.length < 16000000)) = false := by
          by_cases h1 : nLocs < 65536
          · have h2 : ¬ cPay.length < 16000000 := fun h => hBnd ⟨h1, h⟩
            simp [h1, h2]
          · simp [h1]
        change aotWasmSandboxValid (if (decide (nLocs < 65536) && decide (cPay.length < 16000000)) = true then
          encodeAotTickWasm nLocs insts else defaultAotTickWasm) = true
        simp only [hF, Bool.false_eq_true, ↓reduceIte]
        exact aotWasmSandboxValid_defaultAotTickWasm

-- ============================================================================
-- Section 3: General Stateful CPU Operational Refinement & Host Non-Interference
-- ============================================================================

def MemAgrees (simMem : Nat → BitVec 32) (linMem : Nat → UInt8) : Prop :=
  (∀ off, regionAccessValid .sim off 4 = true →
    BitVec.ofNat 32 (readMemBytes linMem (canonicalEpoch2Layout.simBase + off) 4) = simMem off) ∧
  (∀ addr, (addr < canonicalEpoch2Layout.simBase ∨
            canonicalEpoch2Layout.simBase + canonicalEpoch2Layout.simBytes ≤ addr) →
    linMem addr = 0)

private theorem readMemBytes_four (mem : Nat → UInt8) (addr : Nat) :
    readMemBytes mem addr 4 =
      (mem addr).toNat + (mem (addr + 1)).toNat * 256 +
      (mem (addr + 2)).toNat * 65536 + (mem (addr + 3)).toNat * 16777216 := by
  simp only [readMemBytes, show addr + 1 + 1 = addr + 2 by omega, show addr + 2 + 1 = addr + 3 by omega]
  omega

private theorem u8_ofNat_and_FF (x : Nat) :
    (UInt8.ofNat (x &&& 0xFF)).toNat = x % 256 := by
  have hm := Nat.and_two_pow_sub_one_eq_mod x 8
  simp only [show 2 ^ 8 - 1 = 255 by decide, show 2 ^ 8 = 256 by decide] at hm
  rw [show (0xFF : Nat) = 255 from rfl, hm]
  simp [Nat.mod_eq_of_lt (Nat.mod_lt x (by decide : 0 < 256))]

private theorem memAgrees_init (initSim : Nat → BitVec 32) :
    MemAgrees initSim (simImageToLinearMem canonicalEpoch2Layout.simBase initSim) := by
  constructor
  · intro off hReg
    unfold regionAccessValid regionCapacity simRegionBytes at hReg
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, epoch2SimLines, epoch2CacheLineBytes] at hReg
    have hMod : off % 4 = 0 := hReg.1.2
    have hLe : off + 4 ≤ canonicalEpoch2Layout.simBytes := by
      have h2 : off + 4 ≤ 4096 * 64 := of_decide_eq_true hReg.2
      change off + 4 ≤ 262144; omega
    have hByte : ∀ j : Nat, j < 4 →
        simImageToLinearMem canonicalEpoch2Layout.simBase initSim (canonicalEpoch2Layout.simBase + off + j) =
          UInt8.ofNat (((initSim off).toNat >>> (j * 8)) &&& 0xFF) := by
      intro j hj
      unfold simImageToLinearMem
      have hIn : (decide (canonicalEpoch2Layout.simBase ≤ canonicalEpoch2Layout.simBase + off + j) &&
                  decide (canonicalEpoch2Layout.simBase + off + j < canonicalEpoch2Layout.simBase + canonicalEpoch2Layout.simBytes)) = true := by
        simp only [Bool.and_eq_true, decide_eq_true_eq]; omega
      simp only [hIn, ↓reduceIte]
      have hRel : canonicalEpoch2Layout.simBase + off + j - canonicalEpoch2Layout.simBase = off + j := by omega
      rw [hRel]
      have hDiv : (off + j) / 4 * 4 = off := by omega
      have hRem : (off + j) % 4 = j := by omega
      rw [hDiv, hRem]
    rw [readMemBytes_four]
    have hb0 := hByte 0 (by decide); simp only [Nat.add_zero] at hb0
    rw [hb0, hByte 1 (by decide), hByte 2 (by decide), hByte 3 (by decide)]
    apply BitVec.eq_of_toNat_eq
    have hv := (initSim off).isLt
    rw [u8_ofNat_and_FF, u8_ofNat_and_FF, u8_ofNat_and_FF, u8_ofNat_and_FF]
    simp only [Nat.zero_mul, show 1 * 8 = 8 from rfl, show 2 * 8 = 16 from rfl,
      show 3 * 8 = 24 from rfl, Nat.shiftRight_eq_div_pow, BitVec.toNat_ofNat]
    omega
  · intro addr hOut
    unfold simImageToLinearMem
    have hNotIn : (decide (canonicalEpoch2Layout.simBase ≤ addr) &&
                   decide (addr < canonicalEpoch2Layout.simBase + canonicalEpoch2Layout.simBytes)) = false := by
      rcases hOut with h | h <;> simp <;> omega
    simp [hNotIn]

private theorem writeMemBytes_four_at (mem : Nat → UInt8) (base val k : Nat) :
    writeMemBytes mem base val 4 k =
      if k == base then UInt8.ofNat (val % 256)
      else if k == base + 1 then UInt8.ofNat (val / 256 % 256)
      else if k == base + 2 then UInt8.ofNat (val / 65536 % 256)
      else if k == base + 3 then UInt8.ofNat (val / 16777216 % 256)
      else mem k := by
  simp only [writeMemBytes, show base + 1 + 1 = base + 2 by omega, show base + 2 + 1 = base + 3 by omega]
  by_cases h0 : k = base
  · subst h0; simp
  · by_cases h1 : k = base + 1
    · subst h1; simp
    · by_cases h2 : k = base + 2
      · subst h2; simp [show val / 256 / 256 = val / 65536 by omega]
      · by_cases h3 : k = base + 3
        · subst h3; simp [show val / 256 / 256 / 256 = val / 16777216 by omega]
        · simp [h0, h1, h2, h3]

private theorem memAgrees_store
    (simMem : Nat → BitVec 32) (linMem : Nat → UInt8) (off : Nat) (v : BitVec 32)
    (hMem : MemAgrees simMem linMem) (hReg : regionAccessValid .sim off 4 = true) :
    MemAgrees (fun k => if k == off then v else simMem k)
      (writeMemBytes linMem (canonicalEpoch2Layout.simBase + off) v.toNat 4) := by
  unfold regionAccessValid regionCapacity simRegionBytes at hReg
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, epoch2SimLines, epoch2CacheLineBytes] at hReg
  have hOffMod : off % 4 = 0 := hReg.1.2
  have hOffLe : off + 4 ≤ canonicalEpoch2Layout.simBytes := by
    have h2 : off + 4 ≤ 4096 * 64 := of_decide_eq_true hReg.2
    change off + 4 ≤ 262144; omega
  constructor
  · intro off' hReg'
    by_cases hEq : off' = off
    · subst hEq
      simp only [beq_self_eq_true, ↓reduceIte]
      rw [readMemBytes_four, writeMemBytes_four_at, writeMemBytes_four_at,
          writeMemBytes_four_at, writeMemBytes_four_at]
      have hne1 : (canonicalEpoch2Layout.simBase + off' + 1 == canonicalEpoch2Layout.simBase + off') = false := beq_false_of_ne (by omega)
      have hne2 : (canonicalEpoch2Layout.simBase + off' + 2 == canonicalEpoch2Layout.simBase + off') = false := beq_false_of_ne (by omega)
      have hne3 : (canonicalEpoch2Layout.simBase + off' + 2 == canonicalEpoch2Layout.simBase + off' + 1) = false := beq_false_of_ne (by omega)
      have hne4 : (canonicalEpoch2Layout.simBase + off' + 3 == canonicalEpoch2Layout.simBase + off') = false := beq_false_of_ne (by omega)
      have hne5 : (canonicalEpoch2Layout.simBase + off' + 3 == canonicalEpoch2Layout.simBase + off' + 1) = false := beq_false_of_ne (by omega)
      have hne6 : (canonicalEpoch2Layout.simBase + off' + 3 == canonicalEpoch2Layout.simBase + off' + 2) = false := beq_false_of_ne (by omega)
      simp only [beq_self_eq_true, ↓reduceIte, hne1, hne2, hne3, hne4, hne5, hne6, Bool.false_eq_true]
      apply BitVec.eq_of_toNat_eq
      have hv := v.isLt
      have hu8 : ∀ x : Nat, (UInt8.ofNat (x % 256)).toNat = x % 256 := fun x => by
        simp [Nat.mod_eq_of_lt (Nat.mod_lt x (by decide : 0 < 256))]
      rw [hu8, hu8, hu8, hu8, BitVec.toNat_ofNat]
      omega
    · have hReg'Copy := hReg'
      unfold regionAccessValid regionCapacity simRegionBytes at hReg'Copy
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, epoch2SimLines, epoch2CacheLineBytes] at hReg'Copy
      have hOff'Mod : off' % 4 = 0 := hReg'Copy.1.2
      have hDisj : ∀ j < 4, ∀ k < 4, canonicalEpoch2Layout.simBase + off' + j ≠ canonicalEpoch2Layout.simBase + off + k := by
        intro j hj k hk; omega
      have hByteUnch : ∀ j < 4,
          writeMemBytes linMem (canonicalEpoch2Layout.simBase + off) v.toNat 4
            (canonicalEpoch2Layout.simBase + off' + j) =
          linMem (canonicalEpoch2Layout.simBase + off' + j) := by
        intro j hj
        rw [writeMemBytes_four_at]
        have h0 := beq_false_of_ne (hDisj j hj 0 (by decide))
        have h1 := beq_false_of_ne (hDisj j hj 1 (by decide))
        have h2 := beq_false_of_ne (hDisj j hj 2 (by decide))
        have h3 := beq_false_of_ne (hDisj j hj 3 (by decide))
        simp only [Nat.add_zero] at h0
        simp [h0, h1, h2, h3]
      have hEqBool : (off' == off) = false := beq_false_of_ne hEq
      simp only [hEqBool, Bool.false_eq_true, ↓reduceIte]
      rw [readMemBytes_four]
      have hb0 := hByteUnch 0 (by decide); simp only [Nat.add_zero] at hb0
      rw [hb0, hByteUnch 1 (by decide), hByteUnch 2 (by decide), hByteUnch 3 (by decide), ← readMemBytes_four]
      exact hMem.1 off' hReg'
  · intro addr hOut
    rw [writeMemBytes_four_at]
    have h0 : (addr == canonicalEpoch2Layout.simBase + off) = false := beq_false_of_ne (by rcases hOut with h | h <;> omega)
    have h1 : (addr == canonicalEpoch2Layout.simBase + off + 1) = false := beq_false_of_ne (by rcases hOut with h | h <;> omega)
    have h2 : (addr == canonicalEpoch2Layout.simBase + off + 2) = false := beq_false_of_ne (by rcases hOut with h | h <;> omega)
    have h3 : (addr == canonicalEpoch2Layout.simBase + off + 3) = false := beq_false_of_ne (by rcases hOut with h | h <;> omega)
    simp only [h0, h1, h2, h3, Bool.false_eq_true, ↓reduceIte]
    exact hMem.2 addr hOut

def EnvAgrees (wEnv : List (String × BitVec 32)) (cEnv : List (String × Nat))
    (nextLoc : Nat) (locs : Nat → WasmVal) : Prop :=
  (∀ p ∈ cEnv, p.2 < nextLoc) ∧
  (∀ nm,
    (∀ idx, lookupLocalIdx cEnv nm = some idx → ∃ v, evalWrelaCpuExpr wEnv (fun _ => 0#32) (.var nm) = some v ∧ locs idx = .vI32 v) ∧
    (lookupLocalIdx cEnv nm = none → evalWrelaCpuExpr wEnv (fun _ => 0#32) (.var nm) = none))

private theorem evalWrelaCpuExpr_var_indep (wEnv : List (String × BitVec 32)) (m1 m2 : Nat → BitVec 32) (nm : String) :
    evalWrelaCpuExpr wEnv m1 (.var nm) = evalWrelaCpuExpr wEnv m2 (.var nm) := rfl

-- One-step `evalWasmInstV2 256` lemmas (avoiding unfolding `256`!)
private theorem eval256_i32Const (c : BitVec 32) (st : WasmExecState) :
    evalWasmInstV2 256 (.i32Const c) st = some { st with stack := .vI32 c :: st.stack } := rfl
private theorem eval256_localGet (i : Nat) (st : WasmExecState) :
    evalWasmInstV2 256 (.localGet i) st = some { st with stack := st.locals i :: st.stack } := rfl
private theorem eval256_localSet (i : Nat) (v : WasmVal) (rest : List WasmVal) (locs : Nat → WasmVal) (mem : Nat → UInt8) :
    evalWasmInstV2 256 (.localSet i) { locals := locs, stack := v :: rest, mem := mem } =
      some { locals := fun k => if k == i then v else locs k, stack := rest, mem := mem } := rfl
private theorem eval256_i32Add (a b : BitVec 32) (rest : List WasmVal) (locs : Nat → WasmVal) (mem : Nat → UInt8) :
    evalWasmInstV2 256 .i32Add { locals := locs, stack := .vI32 b :: .vI32 a :: rest, mem := mem } =
      some { locals := locs, stack := .vI32 (a + b) :: rest, mem := mem } := rfl
private theorem eval256_i32Sub (a b : BitVec 32) (rest : List WasmVal) (locs : Nat → WasmVal) (mem : Nat → UInt8) :
    evalWasmInstV2 256 .i32Sub { locals := locs, stack := .vI32 b :: .vI32 a :: rest, mem := mem } =
      some { locals := locs, stack := .vI32 (a - b) :: rest, mem := mem } := rfl
private theorem eval256_i32Mul (a b : BitVec 32) (rest : List WasmVal) (locs : Nat → WasmVal) (mem : Nat → UInt8) :
    evalWasmInstV2 256 .i32Mul { locals := locs, stack := .vI32 b :: .vI32 a :: rest, mem := mem } =
      some { locals := locs, stack := .vI32 (a * b) :: rest, mem := mem } := rfl
private theorem eval256_i32Load (al off : Nat) (a : BitVec 32) (rest : List WasmVal) (locs : Nat → WasmVal) (mem : Nat → UInt8)
    (hBnd : memAccessInBounds a.toNat off 4 = true) :
    evalWasmInstV2 256 (.i32Load al off) { locals := locs, stack := .vI32 a :: rest, mem := mem } =
      some { locals := locs, stack := .vI32 (BitVec.ofNat 32 (readMemBytes mem (a.toNat + off) 4)) :: rest, mem := mem } := by
  change (if memAccessInBounds a.toNat off 4 then _ else none) = _
  rw [hBnd]; rfl
private theorem eval256_i32Store (al off : Nat) (a v : BitVec 32) (rest : List WasmVal) (locs : Nat → WasmVal) (mem : Nat → UInt8)
    (hBnd : memAccessInBounds a.toNat off 4 = true) :
    evalWasmInstV2 256 (.i32Store al off) { locals := locs, stack := .vI32 v :: .vI32 a :: rest, mem := mem } =
      some { locals := locs, stack := rest, mem := writeMemBytes mem (a.toNat + off) v.toNat 4 } := by
  change (if memAccessInBounds a.toNat off 4 then _ else none) = _
  rw [hBnd]; rfl

private theorem compileCpuExpr_refines
    (wEnv : List (String × BitVec 32)) (cEnv : List (String × Nat)) (nextLoc : Nat)
    (simMem : Nat → BitVec 32) (locs : Nat → WasmVal) (linMem : Nat → UInt8)
    (hEnv : EnvAgrees wEnv cEnv nextLoc locs)
    (hMem : MemAgrees simMem linMem) :
    ∀ (e : WrelaExpr) (v : BitVec 32),
      evalWrelaCpuExpr wEnv simMem e = some v →
      (compileCpuExpr cEnv e).isSome = true →
      ∃ is, compileCpuExpr cEnv e = some is ∧
        ∀ stk,
          (is.map AotSimInst.toWasmInst).foldlM (fun s i => evalWasmInstV2 256 i s)
            { locals := locs, stack := stk, mem := linMem } =
          some { locals := locs, stack := .vI32 v :: stk, mem := linMem }
  | .litI32 c, v, hEval, _ => by
    simp only [evalWrelaCpuExpr, Option.some.injEq] at hEval; subst hEval
    refine ⟨[.i32Const c], rfl, fun stk => ?_⟩
    simp only [List.map_cons, List.map_nil, List.foldlM_cons, List.foldlM_nil, AotSimInst.toWasmInst]
    rw [eval256_i32Const]; rfl
  | .var nm, v, hEval, hCompOk => by
    cases hLk : lookupLocalIdx cEnv nm with
    | none => simp [compileCpuExpr, hLk] at hCompOk
    | some idx =>
      rcases (hEnv.2 nm).1 idx hLk with ⟨v', hv', hLoc⟩
      rw [evalWrelaCpuExpr_var_indep wEnv simMem (fun _ => 0#32) nm, hv', Option.some.injEq] at hEval
      subst hEval
      refine ⟨[.localGet idx], by simp [compileCpuExpr, hLk], fun stk => ?_⟩
      simp only [List.map_cons, List.map_nil, List.foldlM_cons, List.foldlM_nil, AotSimInst.toWasmInst]
      rw [eval256_localGet]; simp [hLoc]
  | .add a b, v, hEval, hCompOk => by
    simp only [evalWrelaCpuExpr] at hEval
    simp only [compileCpuExpr] at hCompOk
    cases ha : evalWrelaCpuExpr wEnv simMem a with
    | none => simp [ha] at hEval
    | some va =>
      cases hb : evalWrelaCpuExpr wEnv simMem b with
      | none => simp [ha, hb] at hEval
      | some vb =>
        simp only [ha, hb, Option.some.injEq] at hEval; subst hEval
        cases hca : compileCpuExpr cEnv a with
        | none => simp [hca] at hCompOk
        | some isa =>
          cases hcb : compileCpuExpr cEnv b with
          | none => simp [hca, hcb] at hCompOk
          | some isb =>
            rcases compileCpuExpr_refines wEnv cEnv nextLoc simMem locs linMem hEnv hMem a va ha (by simp [hca]) with ⟨isa', hca', hEvA⟩
            rcases compileCpuExpr_refines wEnv cEnv nextLoc simMem locs linMem hEnv hMem b vb hb (by simp [hcb]) with ⟨isb', hcb', hEvB⟩
            rw [hca] at hca'; cases hca'
            rw [hcb] at hcb'; cases hcb'
            refine ⟨isa ++ isb ++ [.i32Add], by simp [compileCpuExpr, hca, hcb], fun stk => ?_⟩
            simp only [List.map_append, List.map_cons, List.map_nil, List.foldlM_append]
            rw [hEvA stk]; dsimp only [bind, Option.bind]
            rw [hEvB (.vI32 va :: stk)]; dsimp only [bind, Option.bind]
            simp only [List.foldlM_cons, List.foldlM_nil, AotSimInst.toWasmInst]
            rw [eval256_i32Add]; rfl
  | .sub a b, v, hEval, hCompOk => by
    simp only [evalWrelaCpuExpr] at hEval
    simp only [compileCpuExpr] at hCompOk
    cases ha : evalWrelaCpuExpr wEnv simMem a with
    | none => simp [ha] at hEval
    | some va =>
      cases hb : evalWrelaCpuExpr wEnv simMem b with
      | none => simp [ha, hb] at hEval
      | some vb =>
        simp only [ha, hb, Option.some.injEq] at hEval; subst hEval
        cases hca : compileCpuExpr cEnv a with
        | none => simp [hca] at hCompOk
        | some isa =>
          cases hcb : compileCpuExpr cEnv b with
          | none => simp [hca, hcb] at hCompOk
          | some isb =>
            rcases compileCpuExpr_refines wEnv cEnv nextLoc simMem locs linMem hEnv hMem a va ha (by simp [hca]) with ⟨isa', hca', hEvA⟩
            rcases compileCpuExpr_refines wEnv cEnv nextLoc simMem locs linMem hEnv hMem b vb hb (by simp [hcb]) with ⟨isb', hcb', hEvB⟩
            rw [hca] at hca'; cases hca'
            rw [hcb] at hcb'; cases hcb'
            refine ⟨isa ++ isb ++ [.i32Sub], by simp [compileCpuExpr, hca, hcb], fun stk => ?_⟩
            simp only [List.map_append, List.map_cons, List.map_nil, List.foldlM_append]
            rw [hEvA stk]; dsimp only [bind, Option.bind]
            rw [hEvB (.vI32 va :: stk)]; dsimp only [bind, Option.bind]
            simp only [List.foldlM_cons, List.foldlM_nil, AotSimInst.toWasmInst]
            rw [eval256_i32Sub]; rfl
  | .mul a b, v, hEval, hCompOk => by
    simp only [evalWrelaCpuExpr] at hEval
    simp only [compileCpuExpr] at hCompOk
    cases ha : evalWrelaCpuExpr wEnv simMem a with
    | none => simp [ha] at hEval
    | some va =>
      cases hb : evalWrelaCpuExpr wEnv simMem b with
      | none => simp [ha, hb] at hEval
      | some vb =>
        simp only [ha, hb, Option.some.injEq] at hEval; subst hEval
        cases hca : compileCpuExpr cEnv a with
        | none => simp [hca] at hCompOk
        | some isa =>
          cases hcb : compileCpuExpr cEnv b with
          | none => simp [hca, hcb] at hCompOk
          | some isb =>
            rcases compileCpuExpr_refines wEnv cEnv nextLoc simMem locs linMem hEnv hMem a va ha (by simp [hca]) with ⟨isa', hca', hEvA⟩
            rcases compileCpuExpr_refines wEnv cEnv nextLoc simMem locs linMem hEnv hMem b vb hb (by simp [hcb]) with ⟨isb', hcb', hEvB⟩
            rw [hca] at hca'; cases hca'
            rw [hcb] at hcb'; cases hcb'
            refine ⟨isa ++ isb ++ [.i32Mul], by simp [compileCpuExpr, hca, hcb], fun stk => ?_⟩
            simp only [List.map_append, List.map_cons, List.map_nil, List.foldlM_append]
            rw [hEvA stk]; dsimp only [bind, Option.bind]
            rw [hEvB (.vI32 va :: stk)]; dsimp only [bind, Option.bind]
            simp only [List.foldlM_cons, List.foldlM_nil, AotSimInst.toWasmInst]
            rw [eval256_i32Mul]; rfl
  | .regionLd reg off ty, v, hEval, hCompOk => by
    cases reg with
    | persist => simp [evalWrelaCpuExpr] at hEval
    | sim =>
      cases ty with
      | tI32 =>
        simp only [evalWrelaCpuExpr, Option.some.injEq] at hEval; subst hEval
        simp only [compileCpuExpr] at hCompOk
        split at hCompOk
        · rename_i hRegOk
          refine ⟨[.i32Const (BitVec.ofNat 32 off), .i32LoadSim], by simp [compileCpuExpr, hRegOk], fun stk => ?_⟩
          have hOffLt : off + 4 ≤ 262144 := by
            unfold regionAccessValid regionCapacity simRegionBytes at hRegOk
            simp only [Bool.and_eq_true, epoch2SimLines, epoch2CacheLineBytes] at hRegOk
            have h2 : off + 4 ≤ 4096 * 64 := of_decide_eq_true hRegOk.2
            omega
          have hBvNat : (BitVec.ofNat 32 off).toNat = off := by
            rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : off < 2 ^ 32)]
          have hInBnd : memAccessInBounds (BitVec.ofNat 32 off).toNat canonicalEpoch2Layout.simBase 4 = true := by
            unfold memAccessInBounds; rw [hBvNat]
            have hE : epoch2FixedMemBytes = 4194304 := rfl
            have hS : canonicalEpoch2Layout.simBase = 262144 := rfl
            rw [hE, hS]
            simp only [decide_eq_true_eq, Bool.and_eq_true]
            exact ⟨by decide, by omega⟩
          have hRead := hMem.1 off hRegOk
          simp only [List.map_cons, List.map_nil, List.foldlM_cons, List.foldlM_nil, AotSimInst.toWasmInst]
          rw [eval256_i32Const]; dsimp only [bind, Option.bind]
          rw [eval256_i32Load 2 canonicalEpoch2Layout.simBase (BitVec.ofNat 32 off) stk locs linMem hInBnd]
          dsimp only [bind, Option.bind]
          rw [hBvNat, show off + canonicalEpoch2Layout.simBase = canonicalEpoch2Layout.simBase + off by omega, hRead]
          rfl
        · simp at hCompOk
      | tI64 | tF32 | tVec3 | tVec4 | tBool | tStruct _ => simp [evalWrelaCpuExpr] at hEval
  | .minExpr _ _, _, hEval, _ | .litF32 _, _, hEval, _ | .vec3Lit _ _ _, _, hEval, _
  | .fieldGet _ _, _, hEval, _ | .structLit _ _, _, hEval, _
  | .callFn _ _ _ _, _, hEval, _ | .rawSdfCall _ _, _, hEval, _ => by simp [evalWrelaCpuExpr] at hEval

private theorem encAotSimInsts_append (xs ys : List AotSimInst) :
    encAotSimInsts (xs ++ ys) = encAotSimInsts xs ++ encAotSimInsts ys := by
  induction xs with
  | nil => simp [encAotSimInsts]
  | cons x tl ih => simp [encAotSimInsts, ih, List.append_assoc]

private theorem compileCpuExpr_complete
    (layer : SourceLayer) (curMod : String) (structs : List WrelaStructDecl)
    (imports : List WrelaImportSig) (priorFns : List WrelaFnDecl) (tEnv : List (String × WrelaTy))
    (wEnv : List (String × BitVec 32)) (cEnv : List (String × Nat))
    (simMem : Nat → BitVec 32) (priorWcets : List (String × Nat))
    (hDom : ∀ nm, (evalWrelaCpuExpr wEnv (fun _ => 0#32) (.var nm)).isSome = true → (lookupLocalIdx cEnv nm).isSome = true) :
    ∀ (e : WrelaExpr) (v : BitVec 32),
      (inferExprTy layer curMod structs imports priorFns false tEnv e).isSome = true →
      evalWrelaCpuExpr wEnv simMem e = some v →
      ∃ is, compileCpuExpr cEnv e = some is ∧
        (encAotSimInsts is).length ≤ 18 * exprWcet curMod imports priorWcets e
  | .litI32 c, _, _, _ => by
    refine ⟨[.i32Const c], rfl, ?_⟩
    simp [encAotSimInsts, encAotSimInst, encSleb32Fixed, exprWcet]
  | .var nm, v, _, hEval => by
    have hSome : (lookupLocalIdx cEnv nm).isSome = true :=
      hDom nm (by simpa [evalWrelaCpuExpr] using Option.isSome_iff_exists.mpr ⟨v, hEval⟩)
    rcases Option.isSome_iff_exists.mp hSome with ⟨idx, hLk⟩
    refine ⟨[.localGet idx], by simp [compileCpuExpr, hLk], ?_⟩
    simp [encAotSimInsts, encAotSimInst, encUleb32Fixed, exprWcet]
  | .add a b, v, hTy, hEval => by
    simp only [evalWrelaCpuExpr] at hEval
    cases ha : evalWrelaCpuExpr wEnv simMem a with
    | none => simp [ha] at hEval
    | some va =>
      cases hb : evalWrelaCpuExpr wEnv simMem b with
      | none => simp [ha, hb] at hEval
      | some vb =>
        have hTyAB : (inferExprTy layer curMod structs imports priorFns false tEnv a).isSome = true ∧
                     (inferExprTy layer curMod structs imports priorFns false tEnv b).isSome = true := by
          unfold inferExprTy at hTy
          cases hta : inferExprTy layer curMod structs imports priorFns false tEnv a <;>
          cases htb : inferExprTy layer curMod structs imports priorFns false tEnv b <;> simp [hta, htb] at hTy ⊢
        rcases compileCpuExpr_complete layer curMod structs imports priorFns tEnv wEnv cEnv simMem priorWcets hDom a va hTyAB.1 ha with ⟨isa, hca, hLenA⟩
        rcases compileCpuExpr_complete layer curMod structs imports priorFns tEnv wEnv cEnv simMem priorWcets hDom b vb hTyAB.2 hb with ⟨isb, hcb, hLenB⟩
        refine ⟨isa ++ isb ++ [.i32Add], by simp [compileCpuExpr, hca, hcb], ?_⟩
        rw [encAotSimInsts_append, encAotSimInsts_append, List.length_append, List.length_append]
        simp only [encAotSimInsts, encAotSimInst, List.length_cons, List.length_nil, List.append_nil, exprWcet]
        omega
  | .sub a b, v, hTy, hEval => by
    simp only [evalWrelaCpuExpr] at hEval
    cases ha : evalWrelaCpuExpr wEnv simMem a with
    | none => simp [ha] at hEval
    | some va =>
      cases hb : evalWrelaCpuExpr wEnv simMem b with
      | none => simp [ha, hb] at hEval
      | some vb =>
        have hTyAB : (inferExprTy layer curMod structs imports priorFns false tEnv a).isSome = true ∧
                     (inferExprTy layer curMod structs imports priorFns false tEnv b).isSome = true := by
          unfold inferExprTy at hTy
          cases hta : inferExprTy layer curMod structs imports priorFns false tEnv a <;>
          cases htb : inferExprTy layer curMod structs imports priorFns false tEnv b <;> simp [hta, htb] at hTy ⊢
        rcases compileCpuExpr_complete layer curMod structs imports priorFns tEnv wEnv cEnv simMem priorWcets hDom a va hTyAB.1 ha with ⟨isa, hca, hLenA⟩
        rcases compileCpuExpr_complete layer curMod structs imports priorFns tEnv wEnv cEnv simMem priorWcets hDom b vb hTyAB.2 hb with ⟨isb, hcb, hLenB⟩
        refine ⟨isa ++ isb ++ [.i32Sub], by simp [compileCpuExpr, hca, hcb], ?_⟩
        rw [encAotSimInsts_append, encAotSimInsts_append, List.length_append, List.length_append]
        simp only [encAotSimInsts, encAotSimInst, List.length_cons, List.length_nil, List.append_nil, exprWcet]
        omega
  | .mul a b, v, hTy, hEval => by
    simp only [evalWrelaCpuExpr] at hEval
    cases ha : evalWrelaCpuExpr wEnv simMem a with
    | none => simp [ha] at hEval
    | some va =>
      cases hb : evalWrelaCpuExpr wEnv simMem b with
      | none => simp [ha, hb] at hEval
      | some vb =>
        have hTyAB : (inferExprTy layer curMod structs imports priorFns false tEnv a).isSome = true ∧
                     (inferExprTy layer curMod structs imports priorFns false tEnv b).isSome = true := by
          unfold inferExprTy at hTy
          cases hta : inferExprTy layer curMod structs imports priorFns false tEnv a <;>
          cases htb : inferExprTy layer curMod structs imports priorFns false tEnv b <;> simp [hta, htb] at hTy ⊢
        rcases compileCpuExpr_complete layer curMod structs imports priorFns tEnv wEnv cEnv simMem priorWcets hDom a va hTyAB.1 ha with ⟨isa, hca, hLenA⟩
        rcases compileCpuExpr_complete layer curMod structs imports priorFns tEnv wEnv cEnv simMem priorWcets hDom b vb hTyAB.2 hb with ⟨isb, hcb, hLenB⟩
        refine ⟨isa ++ isb ++ [.i32Mul], by simp [compileCpuExpr, hca, hcb], ?_⟩
        rw [encAotSimInsts_append, encAotSimInsts_append, List.length_append, List.length_append]
        simp only [encAotSimInsts, encAotSimInst, List.length_cons, List.length_nil, List.append_nil, exprWcet]
        omega
  | .regionLd reg off ty, _, hTy, hEval => by
    cases reg with
    | persist => simp [evalWrelaCpuExpr] at hEval
    | sim =>
      cases ty with
      | tI32 =>
        have hRegOk : regionAccessValid .sim off 4 = true := by
          unfold inferExprTy at hTy
          simp only [Bool.false_eq_true, ↓reduceIte, tyByteSize] at hTy
          split at hTy
          · assumption
          · simp at hTy
        refine ⟨[.i32Const (BitVec.ofNat 32 off), .i32LoadSim], by simp [compileCpuExpr, hRegOk], ?_⟩
        simp only [encAotSimInsts, List.append_nil, List.length_append, exprWcet]
        have h1 : (encAotSimInst (.i32Const (BitVec.ofNat 32 off))).length = 6 := by simp [encAotSimInst, encSleb32Fixed]
        have h2 : (encAotSimInst .i32LoadSim).length = 11 := by decide
        omega
      | tI64 | tF32 | tVec3 | tVec4 | tBool | tStruct _ => simp [evalWrelaCpuExpr] at hEval
  | .minExpr _ _, _, _, hEval | .litF32 _, _, _, hEval | .vec3Lit _ _ _, _, _, hEval
  | .fieldGet _ _, _, _, hEval | .structLit _ _, _, _, hEval
  | .callFn _ _ _ _, _, _, hEval | .rawSdfCall _ _, _, _, hEval => by simp [evalWrelaCpuExpr] at hEval

private theorem evalWrelaCpuExpr_infer_tI32
    (layer : SourceLayer) (curMod : String) (structs : List WrelaStructDecl)
    (imports : List WrelaImportSig) (priorFns : List WrelaFnDecl) (tEnv : List (String × WrelaTy))
    (hTEnv : ∀ p ∈ tEnv, p.2 = .tI32)
    (wEnv : List (String × BitVec 32)) (simMem : Nat → BitVec 32) :
    ∀ (e : WrelaExpr) (v : BitVec 32) (vt : WrelaTy),
      evalWrelaCpuExpr wEnv simMem e = some v →
      inferExprTy layer curMod structs imports priorFns false tEnv e = some vt →
      vt = .tI32
  | .litI32 _, _, _, _, hTy => by simp [inferExprTy] at hTy; exact hTy.symm
  | .var nm, _, vt, _, hTy => by
    simp only [inferExprTy] at hTy
    split at hTy
    · cases hTy
    · induction tEnv with
      | nil => cases hTy
      | cons hd tl ih =>
        have hHd := hTEnv hd (List.mem_cons_self ..)
        change (if hd.1 == nm then some hd.2 else _) = some vt at hTy
        split at hTy
        · simp only [Option.some.injEq] at hTy; rw [← hTy, hHd]
        · exact ih (fun p hp => hTEnv p (List.mem_cons_of_mem _ hp)) hTy
  | .add a b, _, vt, hEval, hTy => by
    simp only [evalWrelaCpuExpr] at hEval
    cases ha : evalWrelaCpuExpr wEnv simMem a with
    | none => simp [ha] at hEval
    | some va =>
      simp only [inferExprTy] at hTy
      cases hta : inferExprTy layer curMod structs imports priorFns false tEnv a with
      | none => simp [hta] at hTy
      | some ta =>
        cases htb : inferExprTy layer curMod structs imports priorFns false tEnv b with
        | none => simp [hta, htb] at hTy
        | some tb =>
          simp only [hta, htb] at hTy
          split at hTy
          · simp only [Option.some.injEq] at hTy; subst hTy
            exact evalWrelaCpuExpr_infer_tI32 layer curMod structs imports priorFns tEnv hTEnv wEnv simMem a va ta ha hta
          · cases hTy
  | .sub a b, _, vt, hEval, hTy => by
    simp only [evalWrelaCpuExpr] at hEval
    cases ha : evalWrelaCpuExpr wEnv simMem a with
    | none => simp [ha] at hEval
    | some va =>
      simp only [inferExprTy] at hTy
      cases hta : inferExprTy layer curMod structs imports priorFns false tEnv a with
      | none => simp [hta] at hTy
      | some ta =>
        cases htb : inferExprTy layer curMod structs imports priorFns false tEnv b with
        | none => simp [hta, htb] at hTy
        | some tb =>
          simp only [hta, htb] at hTy
          split at hTy
          · simp only [Option.some.injEq] at hTy; subst hTy
            exact evalWrelaCpuExpr_infer_tI32 layer curMod structs imports priorFns tEnv hTEnv wEnv simMem a va ta ha hta
          · cases hTy
  | .mul a b, _, vt, hEval, hTy => by
    simp only [evalWrelaCpuExpr] at hEval
    cases ha : evalWrelaCpuExpr wEnv simMem a with
    | none => simp [ha] at hEval
    | some va =>
      simp only [inferExprTy] at hTy
      cases hta : inferExprTy layer curMod structs imports priorFns false tEnv a with
      | none => simp [hta] at hTy
      | some ta =>
        cases htb : inferExprTy layer curMod structs imports priorFns false tEnv b with
        | none => simp [hta, htb] at hTy
        | some tb =>
          simp only [hta, htb] at hTy
          split at hTy
          · simp only [Option.some.injEq] at hTy; subst hTy
            exact evalWrelaCpuExpr_infer_tI32 layer curMod structs imports priorFns tEnv hTEnv wEnv simMem a va ta ha hta
          · cases hTy
  | .regionLd reg off ty, _, _, hEval, hTy => by
    cases reg with
    | persist => simp [evalWrelaCpuExpr] at hEval
    | sim =>
      cases ty with
      | tI32 =>
        simp only [inferExprTy, Bool.false_eq_true, ↓reduceIte, tyByteSize] at hTy
        split at hTy
        · simp only [Option.some.injEq] at hTy; exact hTy.symm
        · cases hTy
      | tI64 | tF32 | tVec3 | tVec4 | tBool | tStruct _ => simp [evalWrelaCpuExpr] at hEval
  | .minExpr _ _, _, _, hEval, _ | .litF32 _, _, _, hEval, _ | .vec3Lit _ _ _, _, _, hEval, _
  | .fieldGet _ _, _, _, hEval, _ | .structLit _ _, _, _, hEval, _
  | .callFn _ _ _ _, _, _, hEval, _ | .rawSdfCall _ _, _, _, hEval, _ => by simp [evalWrelaCpuExpr] at hEval

private theorem compileCpuStmts_refines
    (layer : SourceLayer) (curMod : String) (structs : List WrelaStructDecl)
    (imports : List WrelaImportSig) (priorFns : List WrelaFnDecl) (priorWcets : List (String × Nat))
    (stmts : List WrelaStmt) (tEnv : List (String × WrelaTy))
    (wEnv : List (String × BitVec 32)) (cEnv : List (String × Nat)) (nextLoc : Nat)
    (simMem simMem' : Nat → BitVec 32) (locs : Nat → WasmVal) (linMem : Nat → UInt8)
    (retVal : BitVec 32) (finalSt : WrelaCpuState)
    (hTEnv : ∀ p ∈ tEnv, p.2 = .tI32)
    (hTy : checkStmtListTy layer curMod structs imports priorFns false .tI32 tEnv stmts = true)
    (hEnv : EnvAgrees wEnv cEnv nextLoc locs)
    (hMem : MemAgrees simMem linMem)
    (hEval : evalWrelaCpuStmts stmts { env := wEnv, simMem := simMem, retVal := none } = some finalSt)
    (hFinal : finalSt.retVal = some retVal ∧ finalSt.simMem = simMem') :
    ∃ (tot : Nat) (is : List AotSimInst) (locs' : Nat → WasmVal) (linMem' : Nat → UInt8),
      compileCpuStmts cEnv nextLoc stmts = some (tot, is) ∧
      tot - nextLoc ≤ stmts.length ∧
      (encAotSimInsts is).length ≤ 18 * stmtListWcet curMod imports priorWcets stmts ∧
      (is.map AotSimInst.toWasmInst).foldlM (fun s i => evalWasmInstV2 256 i s)
        { locals := locs, stack := [], mem := linMem } =
        some { locals := locs', stack := [.vI32 retVal], mem := linMem' } ∧
      MemAgrees simMem' linMem' := by
  induction stmts generalizing tEnv wEnv cEnv nextLoc simMem locs linMem with
  | nil =>
    simp only [evalWrelaCpuStmts, Option.some.injEq] at hEval
    rw [← hEval] at hFinal
    cases hFinal.1
  | cons s rest ih =>
    have hDom : ∀ nm, (evalWrelaCpuExpr wEnv (fun _ => 0#32) (.var nm)).isSome = true → (lookupLocalIdx cEnv nm).isSome = true := by
      intro nm hSome
      cases hLk : lookupLocalIdx cEnv nm with
      | some idx => simp
      | none =>
        have hNone := (hEnv.2 nm).2 hLk
        simp [hNone] at hSome
    cases s with
    | letBind nm ty rhs =>
      cases ty with
      | tI32 =>
        simp only [evalWrelaCpuStmts, Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at hEval
        cases hr : evalWrelaCpuExpr wEnv simMem rhs with
        | none => simp [hr] at hEval
        | some vr =>
          simp only [hr] at hEval
          simp only [checkStmtListTy] at hTy
          cases hSt : checkStmtTy layer curMod structs imports priorFns false .tI32 tEnv (.letBind nm .tI32 rhs) with
          | none => simp [hSt] at hTy
          | some tEnv' =>
            simp only [hSt] at hTy
            simp only [checkStmtTy] at hSt
            by_cases hCond : (!nm.isEmpty && tyValid structs .tI32 &&
                (inferExprTy layer curMod structs imports priorFns false tEnv rhs == some .tI32)) = true
            · simp only [hCond, ↓reduceIte, Option.some.injEq] at hSt
              subst hSt
              simp only [Bool.and_eq_true] at hCond
              have hRhsTy : (inferExprTy layer curMod structs imports priorFns false tEnv rhs).isSome = true := by
                cases hInf : inferExprTy layer curMod structs imports priorFns false tEnv rhs with
                | none => simp [hInf] at hCond
                | some _ => rfl
              rcases compileCpuExpr_complete layer curMod structs imports priorFns tEnv wEnv cEnv simMem priorWcets hDom rhs vr hRhsTy hr with
                ⟨ir, hCompR, hLenR⟩
              rcases compileCpuExpr_refines wEnv cEnv nextLoc simMem locs linMem hEnv hMem rhs vr hr
                (by simp [hCompR]) with ⟨ir', hCompR', hExecR⟩
              rw [hCompR] at hCompR'; cases hCompR'
              let locs1 : Nat → WasmVal := fun k => if k == nextLoc then .vI32 vr else locs k
              have hEnv1 : EnvAgrees ((nm, vr) :: wEnv) ((nm, nextLoc) :: cEnv) (nextLoc + 1) locs1 := by
                constructor
                · intro p hp
                  rcases List.mem_cons.mp hp with rfl | hp'
                  · omega
                  · have := hEnv.1 p hp'; omega
                · intro k
                  by_cases hEq : k = nm
                  · subst hEq
                    constructor
                    · intro idx hLk
                      simp only [lookupLocalIdx, beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hLk
                      subst hLk
                      refine ⟨vr, ?_, by simp [locs1]⟩
                      change (if k == k then some vr else _) = some vr
                      simp
                    · intro hNone
                      simp [lookupLocalIdx] at hNone
                  · have hNe : (nm == k) = false := beq_false_of_ne (Ne.symm hEq)
                    constructor
                    · intro idx hLk
                      simp only [lookupLocalIdx, hNe, Bool.false_eq_true, ↓reduceIte] at hLk
                      rcases (hEnv.2 k).1 idx hLk with ⟨v', hv', hLoc'⟩
                      have hIdxLt : idx < nextLoc := by
                        have hMemC : (k, idx) ∈ cEnv := by
                          clear hCompR hExecR hEnv hDom hTy hEval hr hCond hRhsTy hLenR hTEnv
                          induction cEnv with
                          | nil => simp [lookupLocalIdx] at hLk
                          | cons hd tl ihc =>
                            simp only [lookupLocalIdx] at hLk
                            by_cases hq : (hd.1 == k) = true
                            · simp only [hq, ↓reduceIte, Option.some.injEq] at hLk
                              have : hd.1 = k := beq_iff_eq.mp hq
                              subst hLk; rw [← this]; exact List.mem_cons_self ..
                            · simp only [Bool.not_eq_true] at hq
                              simp only [hq, Bool.false_eq_true, ↓reduceIte] at hLk
                              exact List.mem_cons_of_mem _ (ihc hLk)
                        exact hEnv.1 (k, idx) hMemC
                      have hIdxNe : ¬ (idx = nextLoc) := by omega
                      refine ⟨v', ?_, by simp [locs1, hIdxNe, hLoc']⟩
                      change (if nm == k then some vr else evalWrelaCpuExpr wEnv (fun _ => 0#32) (.var k)) = some v'
                      simp [hNe, hv']
                    · intro hNone
                      simp only [lookupLocalIdx, hNe, Bool.false_eq_true, ↓reduceIte] at hNone
                      have hN := (hEnv.2 k).2 hNone
                      change (if nm == k then some vr else evalWrelaCpuExpr wEnv (fun _ => 0#32) (.var k)) = none
                      simp [hNe, hN]
              have hTEnv1 : ∀ p ∈ ((nm, .tI32) :: tEnv), p.2 = .tI32 := by
                intro p hp
                rcases List.mem_cons.mp hp with rfl | hp'
                · rfl
                · exact hTEnv p hp'
              rcases ih ((nm, .tI32) :: tEnv) ((nm, vr) :: wEnv) ((nm, nextLoc) :: cEnv) (nextLoc + 1)
                simMem locs1 linMem hTEnv1 hTy hEnv1 hMem hEval with ⟨tot, irest, locs', linMem', hCompRest, hTotLe, hLenRest, hExecRest, hMem'⟩
              refine ⟨tot, ir ++ [.localSet nextLoc] ++ irest, locs', linMem',
                by simp [compileCpuStmts, hCompR, hCompRest], by simp; omega, ?_, ?_, hMem'⟩
              · rw [encAotSimInsts_append, encAotSimInsts_append, List.length_append, List.length_append]
                have hSetLen : (encAotSimInsts [.localSet nextLoc]).length = 6 := by
                  simp [encAotSimInsts, encAotSimInst, encUleb32Fixed]
                rw [hSetLen]
                simp only [stmtListWcet, stmtWcet]
                omega
              · simp only [List.map_append, List.map_cons, List.map_nil, List.foldlM_append]
                rw [hExecR []]; dsimp only [bind, Option.bind]
                simp only [List.foldlM_cons, List.foldlM_nil, AotSimInst.toWasmInst]
                rw [eval256_localSet]; dsimp only [bind, Option.bind]
                exact hExecRest
            · simp only [Bool.not_eq_true] at hCond
              simp [hCond] at hSt
      | tI64 | tF32 | tVec3 | tVec4 | tBool | tStruct _ => simp [evalWrelaCpuStmts] at hEval
    | regionSt reg off val =>
      cases reg with
      | persist => simp [evalWrelaCpuStmts] at hEval
      | sim =>
        simp only [evalWrelaCpuStmts, Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at hEval
        cases hv : evalWrelaCpuExpr wEnv simMem val with
        | none => simp [hv] at hEval
        | some vv =>
          simp only [hv] at hEval
          simp only [checkStmtListTy] at hTy
          cases hSt : checkStmtTy layer curMod structs imports priorFns false .tI32 tEnv (.regionSt .sim off val) with
          | none => simp [hSt] at hTy
          | some tEnv' =>
            simp only [hSt] at hTy
            simp only [checkStmtTy, Bool.false_eq_true, ↓reduceIte] at hSt
            cases hValTy : inferExprTy layer curMod structs imports priorFns false tEnv val with
            | none => simp [hValTy] at hSt
            | some vt =>
              simp only [hValTy] at hSt
              have hVtEq : vt = .tI32 :=
                evalWrelaCpuExpr_infer_tI32 layer curMod structs imports priorFns tEnv hTEnv wEnv simMem val vv vt hv hValTy
              subst hVtEq
              simp only [tyByteSize] at hSt
              by_cases hRegOk : regionAccessValid .sim off 4 = true
              · simp only [hRegOk, ↓reduceIte, Option.some.injEq] at hSt
                subst hSt
                rcases compileCpuExpr_complete layer curMod structs imports priorFns tEnv wEnv cEnv simMem priorWcets hDom val vv
                  (by simp [hValTy]) hv with ⟨iv, hCompV, hLenV⟩
                rcases compileCpuExpr_refines wEnv cEnv nextLoc simMem locs linMem hEnv hMem val vv hv
                  (by simp [hCompV]) with ⟨iv', hCompV', hExecV⟩
                rw [hCompV] at hCompV'; cases hCompV'
                let simMem1 : Nat → BitVec 32 := fun k => if k == off then vv else simMem k
                let linMem1 : Nat → UInt8 := writeMemBytes linMem (canonicalEpoch2Layout.simBase + off) vv.toNat 4
                have hMem1 : MemAgrees simMem1 linMem1 := memAgrees_store simMem linMem off vv hMem hRegOk
                rcases ih tEnv wEnv cEnv nextLoc simMem1 locs linMem1 hTEnv hTy hEnv hMem1 hEval with
                  ⟨tot, irest, locs', linMem', hCompRest, hTotLe, hLenRest, hExecRest, hMem'⟩
                have hOffLe : off + 4 ≤ 262144 := by
                  unfold regionAccessValid regionCapacity simRegionBytes at hRegOk
                  simp only [Bool.and_eq_true, epoch2SimLines, epoch2CacheLineBytes] at hRegOk
                  have h2 : off + 4 ≤ 4096 * 64 := of_decide_eq_true hRegOk.2
                  omega
                have hBvNat : (BitVec.ofNat 32 off).toNat = off := by
                  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : off < 2 ^ 32)]
                have hInBnd : memAccessInBounds (BitVec.ofNat 32 off).toNat canonicalEpoch2Layout.simBase 4 = true := by
                  unfold memAccessInBounds; rw [hBvNat]
                  have hE : epoch2FixedMemBytes = 4194304 := rfl
                  have hS : canonicalEpoch2Layout.simBase = 262144 := rfl
                  rw [hE, hS]
                  simp only [decide_eq_true_eq, Bool.and_eq_true]
                  exact ⟨by decide, by omega⟩
                have hCompSt : compileCpuStmts cEnv nextLoc (.regionSt .sim off val :: rest) =
                    some (tot, [.i32Const (BitVec.ofNat 32 off)] ++ iv ++ [.i32StoreSim] ++ irest) := by
                  simp only [compileCpuStmts, hRegOk, ↓reduceIte, hCompV, hCompRest]
                refine ⟨tot, [.i32Const (BitVec.ofNat 32 off)] ++ iv ++ [.i32StoreSim] ++ irest, locs', linMem',
                  hCompSt, by simp; omega, ?_, ?_, hMem'⟩
                · rw [encAotSimInsts_append, encAotSimInsts_append, encAotSimInsts_append,
                      List.length_append, List.length_append, List.length_append]
                  have hLenC : (encAotSimInsts [.i32Const (BitVec.ofNat 32 off)]).length = 6 := by
                    simp [encAotSimInsts, encAotSimInst, encSleb32Fixed]
                  have hLenS : (encAotSimInsts [.i32StoreSim]).length = 11 := by decide
                  rw [hLenC, hLenS]
                  simp only [stmtListWcet, stmtWcet]
                  omega
                · simp only [List.map_append, List.map_cons, List.map_nil, List.foldlM_append]
                  simp only [List.foldlM_cons, List.foldlM_nil, AotSimInst.toWasmInst]
                  rw [eval256_i32Const]; dsimp only [bind, Option.bind, pure]
                  rw [hExecV [.vI32 (BitVec.ofNat 32 off)]]; dsimp only [bind, Option.bind, pure]
                  rw [eval256_i32Store 2 canonicalEpoch2Layout.simBase (BitVec.ofNat 32 off) vv [] locs linMem hInBnd]
                  dsimp only [bind, Option.bind, pure]
                  rw [hBvNat, show off + canonicalEpoch2Layout.simBase = canonicalEpoch2Layout.simBase + off by omega]
                  exact hExecRest
              · simp only [Bool.not_eq_true] at hRegOk
                simp [hRegOk] at hSt
    | retExpr val =>
      simp only [evalWrelaCpuStmts, Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at hEval
      cases hv : evalWrelaCpuExpr wEnv simMem val with
      | none => simp [hv] at hEval
      | some vv =>
        simp only [hv, Option.some.injEq] at hEval
        rw [← hEval] at hFinal
        simp only [Option.some.injEq] at hFinal
        rcases hFinal with ⟨rfl, rfl⟩
        simp only [checkStmtListTy] at hTy
        cases hSt : checkStmtTy layer curMod structs imports priorFns false .tI32 tEnv (.retExpr val) with
        | none => simp [hSt] at hTy
        | some tEnv' =>
          simp only [checkStmtTy] at hSt
          by_cases hEqTy : (inferExprTy layer curMod structs imports priorFns false tEnv val == some .tI32) = true
          · have hValTy : (inferExprTy layer curMod structs imports priorFns false tEnv val).isSome = true := by
              cases hInf : inferExprTy layer curMod structs imports priorFns false tEnv val with
              | none => simp [hInf] at hEqTy
              | some _ => rfl
            rcases compileCpuExpr_complete layer curMod structs imports priorFns tEnv wEnv cEnv simMem priorWcets hDom val vv hValTy hv with
              ⟨iv, hCompV, hLenV⟩
            rcases compileCpuExpr_refines wEnv cEnv nextLoc simMem locs linMem hEnv hMem val vv hv
              (by simp [hCompV]) with ⟨iv', hCompV', hExecV⟩
            rw [hCompV] at hCompV'; cases hCompV'
            refine ⟨nextLoc, iv, locs, linMem, by simp [compileCpuStmts, hCompV], by omega, ?_, hExecV [], hMem⟩
            simp only [stmtListWcet, stmtWcet]; omega
          · simp only [Bool.not_eq_true] at hEqTy
            simp [hEqTy] at hSt
    | forRange _ _ _ | uiCommit _ _ => simp [evalWrelaCpuStmts] at hEval

private theorem checkModuleV2_fn_valid (m : WrelaModuleAst) (fn : WrelaFnDecl)
    (hm : checkModuleV2 m = true) (hMem : fn ∈ m.fns) :
    ∃ prior priorWcets,
      checkFnDeclV2 m.layer m.name m.structs m.imports prior priorWcets fn = true := by
  unfold checkModuleV2 at hm
  simp only [Bool.and_eq_true] at hm
  have hFns := hm.2
  revert hFns hMem
  generalize hP : ([] : List WrelaFnDecl) = prior
  generalize hW : ([] : List (String × Nat)) = pw
  clear hP hW
  revert prior pw
  induction m.fns with
  | nil => intro _ _ hMem _; cases hMem
  | cons f rest ih =>
    intro prior pw hMem hCheck
    change (checkFnDeclV2 m.layer m.name m.structs m.imports prior pw f && _) = true at hCheck
    simp only [Bool.and_eq_true] at hCheck
    rcases List.mem_cons.mp hMem with rfl | hMem'
    · exact ⟨prior, pw, hCheck.1⟩
    · exact ih (f :: prior) ((f.name, stmtListWcet m.name m.imports pw f.body) :: pw) hMem' hCheck.2

private theorem stmtWcet_pos (curMod : String) (imports : List WrelaImportSig) (pw : List (String × Nat)) (s : WrelaStmt) :
    1 ≤ stmtWcet curMod imports pw s := by
  cases s <;> simp [stmtWcet]

private theorem stmtListWcet_ge_length (curMod : String) (imports : List WrelaImportSig) (pw : List (String × Nat))
    (ss : List WrelaStmt) :
    ss.length ≤ stmtListWcet curMod imports pw ss := by
  induction ss with
  | nil => simp [stmtListWcet]
  | cons s rest ih =>
    have := stmtWcet_pos curMod imports pw s
    simp only [List.length_cons, stmtListWcet]; omega

private theorem encLocalsGroupsAux_length (k : Nat) :
    (encLocalsGroupsAux k).length = 6 * k := by
  induction k with
  | zero => simp [encLocalsGroupsAux]
  | succ k ih => simp [encLocalsGroupsAux, encUleb32Fixed, ih]; omega

private theorem encI32Locals_length_le (nLocs : Nat) :
    (encI32Locals nLocs).length ≤ 6 * (nLocs / 256) + 11 := by
  unfold encI32Locals
  dsimp only
  split <;> simp [encUleb32Fixed, encLocalsGroupsAux_length] <;> omega

theorem exec_compileTickSimToAotWasm_refines
    (m : WrelaModuleAst) (initSim : Nat → BitVec 32) (retVal : BitVec 32) (simMem : Nat → BitVec 32)
    (hm : checkModuleV2 m = true)
    (hTick : evalModuleTickSimAt initSim m = some (retVal, simMem)) :
    ∃ (modW : WasmModule) (fnW : WasmFunc) (st : WasmExecState),
      decodeWasmModuleV2 (compileTickSimToAotWasm m) = some modW ∧
      modW.hasLocalMem = false ∧
      modW.hasTable = false ∧
      modW.exports.find? (fun ex => ex.name == "tick" && ex.kind == .func) = some { name := "tick", kind := .func, idx := 0 } ∧
      modW.funcs[0]? = some fnW ∧
      modW.types[fnW.typeIdx]? = some { params := [], results := [.i32] } ∧
      evalWasmFuncV2 256 fnW { locals := fun _ => .vI32 0#32, stack := [], mem := simImageToLinearMem canonicalEpoch2Layout.simBase initSim } = some st ∧
      st.stack = [.vI32 retVal] ∧
      MemAgrees simMem st.mem := by
  unfold evalModuleTickSimAt at hTick
  cases hFind : m.fns.find? (fun f : WrelaFnDecl => f.name == "tick_sim" && !f.isFieldFn && f.params.isEmpty && f.retTy == .tI32) with
  | none => simp [hFind] at hTick
  | some fn =>
    simp only [hFind] at hTick
    have hFnMem : fn ∈ m.fns := List.mem_of_find?_eq_some hFind
    have hFnPred : (fn.name == "tick_sim" && !fn.isFieldFn && fn.params.isEmpty && fn.retTy == .tI32) = true :=
      List.find?_some (p := fun f : WrelaFnDecl => f.name == "tick_sim" && !f.isFieldFn && f.params.isEmpty && f.retTy == .tI32) hFind
    simp only [Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_iff, beq_iff_eq] at hFnPred
    rcases hFnPred with ⟨⟨⟨_, hNotField⟩, hParamsEmpty⟩, hRetI32⟩
    cases hEval : evalWrelaCpuStmts fn.body { env := [], simMem := initSim, retVal := none } with
    | none => simp [hEval] at hTick
    | some finalSt =>
      simp only [hEval] at hTick
      cases hRet : finalSt.retVal with
      | none => simp [hRet] at hTick
      | some r =>
        simp only [hRet, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hTick
        rcases hTick with ⟨rfl, rfl⟩
        rcases checkModuleV2_fn_valid m fn hm hFnMem with ⟨prior, priorWcets, hFnChk⟩
        unfold checkFnDeclV2 at hFnChk
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hFnChk
        have hRetI32Eq : fn.retTy = .tI32 := by
          generalize fn.retTy = rt at hRetI32 ⊢
          cases rt <;> first | rfl | cases hRetI32
        have hWcetLe : stmtListWcet m.name m.imports priorWcets fn.body ≤ maxFnWcet := hFnChk.1.2
        have hStmtsTy : checkStmtListTy m.layer m.name m.structs m.imports prior false .tI32 [] fn.body = true := by
          simpa [hNotField, hParamsEmpty, hRetI32Eq] using hFnChk.2
        have hEnv0 : EnvAgrees [] [] 0 (fun _ => .vI32 0#32) := by
          constructor
          · intro _ h; cases h
          · intro nm; exact ⟨(fun _ h => by cases h), (fun _ => rfl)⟩
        rcases compileCpuStmts_refines m.layer m.name m.structs m.imports prior priorWcets
            fn.body [] [] [] 0 initSim finalSt.simMem (fun _ => .vI32 0#32)
            (simImageToLinearMem canonicalEpoch2Layout.simBase initSim) r finalSt
            (by intro _ h; cases h) hStmtsTy hEnv0 (memAgrees_init initSim) hEval ⟨hRet, rfl⟩ with
          ⟨nLocs, insts, locs', linMem', hComp, hLocsLe, hInstBytesLe, hExec, hMem'⟩
        have hBodyLenLe : fn.body.length ≤ maxFnWcet :=
          Nat.le_trans (stmtListWcet_ge_length m.name m.imports priorWcets fn.body) hWcetLe
        have hLocsLt : nLocs < 65536 := by
          have hStrict : ∀ ss env nl tot is, compileCpuStmts env nl ss = some (tot, is) → tot - nl < ss.length := by
            intro ss
            induction ss with
            | nil => intro _ _ _ _ h; cases h
            | cons s rest ihs =>
              intro env nl tot is h
              cases s with
              | letBind nm ty rhs =>
                cases ty with
                | tI32 =>
                  simp only [compileCpuStmts] at h
                  cases hr : compileCpuExpr env rhs <;> simp [hr] at h
                  cases hR : compileCpuStmts ((nm, nl) :: env) (nl + 1) rest <;> simp [hR] at h
                  rcases h with ⟨rfl, rfl⟩
                  have := ihs _ _ _ _ hR; simp; omega
                | tI64 | tF32 | tVec3 | tVec4 | tBool | tStruct _ => simp [compileCpuStmts] at h
              | regionSt reg off val =>
                cases reg with
                | sim =>
                  simp only [compileCpuStmts] at h
                  split at h
                  · cases hv : compileCpuExpr env val <;> simp [hv] at h
                    cases hR : compileCpuStmts env nl rest <;> simp [hR] at h
                    rcases h with ⟨rfl, rfl⟩
                    have := ihs _ _ _ _ hR; simp; omega
                  · cases h
                | persist => simp [compileCpuStmts] at h
              | retExpr val =>
                simp only [compileCpuStmts] at h
                cases hv : compileCpuExpr env val <;> simp [hv] at h
                rcases h with ⟨rfl, rfl⟩; simp
              | forRange _ _ _ | uiCommit _ _ => simp [compileCpuStmts] at h
          have h1 := hStrict fn.body [] 0 nLocs insts hComp
          unfold maxFnWcet at hBodyLenLe
          omega
        have hCodeLenLt : (([0x01] : List UInt8) ++ encUleb32Fixed (encI32Locals nLocs ++ encAotSimInsts insts ++ [0x0B]).length ++
                           (encI32Locals nLocs ++ encAotSimInsts insts ++ [0x0B])).length < 16000000 := by
          have hLocLen := encI32Locals_length_le nLocs
          simp only [List.length_append, List.length_cons, List.length_nil, encUleb32Fixed, maxFnWcet] at hWcetLe ⊢
          omega
        rcases compileCpuStmts_valid fn.body [] 0 nLocs insts (by intro _ h; cases h) hComp with ⟨_, hLocIdx, _⟩
        have hLocIdx32 : ∀ i ∈ insts, match i with | .localGet k | .localSet k => k < 2 ^ 32 | _ => True := by
          intro i hi
          have h := hLocIdx i hi
          cases i <;> simp only at h ⊢ <;> omega
        have hTickBytesEq : compileTickSimToAotWasm m = encodeAotTickWasm nLocs insts := by
          unfold compileTickSimToAotWasm encodeAotTickWasm
          simp only [hFind, hComp, hLocsLt, hCodeLenLt, decide_true, Bool.and_self, ↓reduceIte]
        have hDec := decodeWasmModuleV2_encodeAotTickWasm nLocs insts hLocsLt hLocIdx32 (by omega)
        rw [← hTickBytesEq] at hDec
        refine ⟨decodedAotTickModule nLocs insts,
                { typeIdx := 0, locals := List.replicate nLocs .i32, body := insts.map AotSimInst.toWasmInst },
                { locals := locs', stack := [.vI32 r], mem := linMem' },
                hDec, rfl, rfl, rfl, rfl, rfl, ?_, rfl, hMem'⟩
        simpa [evalWasmFuncV2] using hExec

theorem cpuWasmGeneralRefines_runtime
    (m : WrelaModuleAst) (initSim : Nat → BitVec 32) (retVal : BitVec 32) (simMem : Nat → BitVec 32) (off : Nat)
    (hm : checkModuleV2 m = true)
    (hTick : evalModuleTickSimAt initSim m = some (retVal, simMem))
    (hReg : regionAccessValid .sim off 4 = true) :
    evalAotTickWithMem canonicalEpoch2Layout.simBase off
      (simImageToLinearMem canonicalEpoch2Layout.simBase initSim) (compileTickSimToAotWasm m) 256 =
      some (retVal, simMem off) := by
  rcases exec_compileTickSimToAotWasm_refines m initSim retVal simMem hm hTick with
    ⟨modW, fnW, st, hDec, hNoMem, hNoTab, hExp, hFn, hTy, hEval, hStk, hMem⟩
  unfold evalAotTickWithMem
  rw [hDec]; dsimp only
  rw [hNoMem, hNoTab]
  simp only [Bool.or_self, Bool.false_eq_true, ↓reduceIte, hExp, hFn, hTy, hEval, hStk]
  rw [hMem.1 off hReg]
  rfl

theorem cpuWasmPreservesHost_runtime
    (m : WrelaModuleAst) (initSim : Nat → BitVec 32) (retVal : BitVec 32) (simMem : Nat → BitVec 32) (addr : Nat)
    (hm : checkModuleV2 m = true)
    (hTick : evalModuleTickSimAt initSim m = some (retVal, simMem))
    (hHost : (canonicalEpoch2Layout.undoRingBase ≤ addr ∧ addr + 4 ≤ canonicalEpoch2Layout.undoRingBase + canonicalEpoch2Layout.undoRingBytes) ∨
             (canonicalEpoch2Layout.snapBase ≤ addr ∧ addr + 4 ≤ canonicalEpoch2Layout.snapBase + canonicalEpoch2Layout.simBytes)) :
    evalAotTickWithMem 0 addr
      (simImageToLinearMem canonicalEpoch2Layout.simBase initSim) (compileTickSimToAotWasm m) 256 =
      some (retVal, 0#32) := by
  rcases exec_compileTickSimToAotWasm_refines m initSim retVal simMem hm hTick with
    ⟨modW, fnW, st, hDec, hNoMem, hNoTab, hExp, hFn, hTy, hEval, hStk, hMem⟩
  unfold evalAotTickWithMem
  rw [hDec]; dsimp only
  rw [hNoMem, hNoTab]
  simp only [Bool.or_self, Bool.false_eq_true, ↓reduceIte, hExp, hFn, hTy, hEval, hStk, Nat.zero_add]
  have hZeroByte : ∀ j < 4, st.mem (addr + j) = 0 := by
    intro j hj
    apply hMem.2 (addr + j)
    right
    have hSB : canonicalEpoch2Layout.simBase = 262144 := rfl
    have hSL : canonicalEpoch2Layout.simBytes = 262144 := rfl
    have hUB : canonicalEpoch2Layout.undoRingBase = 524288 := rfl
    have hSnB : canonicalEpoch2Layout.snapBase = 1310720 := rfl
    rcases hHost with ⟨h1, _⟩ | ⟨h1, _⟩ <;> omega
  rw [readMemBytes_four]
  have hb0 := hZeroByte 0 (by decide); simp only [Nat.add_zero] at hb0
  rw [hb0, hZeroByte 1 (by decide), hZeroByte 2 (by decide), hZeroByte 3 (by decide)]
  rfl

-- ============================================================================
-- Section 4: Parametric Rule-Only Sensitivity Across Arbitrary World Scenes
-- ============================================================================

theorem anyWorldScene_checkModuleV2 (modName : String) (g t : BitVec 32)
    (hMod : targetModLayer modName = some .gameWorld)
    (hFin : isFiniteF32Bits g = true) :
    checkModuleV2 (anyWorldScene modName g t) = true := by
  have hNeEmpty : modName.isEmpty = false := by
    cases hEmpty : modName.isEmpty
    · rfl
    · have : modName = "" := by simpa [String.isEmpty] using hEmpty
      subst this; exact absurd hMod (by decide)
  have hMasonryNeMod : ("lib.kit.shapes.masonry" == modName) = false := by
    rw [beq_eq_false_iff_ne]
    intro hEq; subst hEq; exact absurd hMod (by decide)
  have hModLayerEq : (targetModLayer modName == some .gameWorld) = true := by
    rw [hMod]; rfl
  -- Factor out `checkFnDeclV2` for `scene_sdf` and `tick_sim` cleanly!
  let imp0 : WrelaImportSig := {
    modName := "lib.kit.shapes.masonry", fnName := "stone_plinth",
    isFieldFn := true, params := [.tVec3, .tF32], retTy := .tF32, calleeWcet := 8
  }
  let fnSdf : WrelaFnDecl := {
    name := "scene_sdf", isFieldFn := true, params := [("p", .tVec3)], retTy := .tF32,
    body := [.retExpr (.callFn "lib.kit.shapes.masonry" "stone_plinth" [.var "p", .litF32 g] .tF32)]
  }
  let fnTick : WrelaFnDecl := {
    name := "tick_sim", isFieldFn := false, params := [], retTy := .tI32,
    body := [.regionSt .sim 64 (.litI32 t), .retExpr (.litI32 t)]
  }
  have hWcet12 : stmtListWcet modName [imp0] [] fnSdf.body = 12 := by
    simp only [fnSdf, stmtListWcet, stmtWcet, exprWcet, exprListWcet, hMasonryNeMod, Bool.false_eq_true, ↓reduceIte]
    decide
  have hInferCall : inferExprTy .gameWorld modName [] [imp0] [] true [("p", .tVec3)]
      (.callFn "lib.kit.shapes.masonry" "stone_plinth" [.var "p", .litF32 g] .tF32) = some .tF32 := by
    unfold inferExprTy
    simp only [show ("lib.kit.shapes.masonry".isEmpty || "stone_plinth".isEmpty || !tyValid [] .tF32) = false by decide,
      Bool.false_eq_true, ↓reduceIte, hMasonryNeMod]
    change (if (crossModCallAllowed .gameWorld "lib.kit.shapes.masonry" &&
                (imp0.retTy == WrelaTy.tF32) && (!true || imp0.isFieldFn) &&
                checkCallArgsMatch .gameWorld modName [] [imp0] [] true [("p", .tVec3)]
                  [.var "p", .litF32 g] [.tVec3, .tF32]) = true then some WrelaTy.tF32 else none) = some WrelaTy.tF32
    have hArgs : checkCallArgsMatch .gameWorld modName [] [imp0] [] true [("p", .tVec3)]
        [.var "p", .litF32 g] [.tVec3, .tF32] = true := by
      have h1 : inferExprTy .gameWorld modName [] [imp0] [] true [("p", .tVec3)] (.var "p") = some .tVec3 := by
        unfold inferExprTy; rfl
      have h2 : inferExprTy .gameWorld modName [] [imp0] [] true [("p", .tVec3)] (.litF32 g) = some .tF32 := by
        unfold inferExprTy; simp [hFin]
      simp only [checkCallArgsMatch, h1, h2]; rfl
    rw [hArgs]; decide
  have hRuleCheck : checkFnDeclV2 .gameWorld modName [] [imp0] [] [] fnSdf = true := by
    unfold checkFnDeclV2
    rw [hWcet12]
    have hSt : checkStmtListTy .gameWorld modName [] [imp0] [] true .tF32 [("p", .tVec3)] fnSdf.body = true := by
      simp only [fnSdf, checkStmtListTy, checkStmtTy, hInferCall]
      rfl
    rw [hSt]
    simp only [fnSdf, show 12 ≤ maxFnWcet by decide]
    rfl
  have hTickCheck : checkFnDeclV2 .gameWorld modName [] [imp0] [fnSdf] [("scene_sdf", 12)] fnTick = true := by
    have hTickWcet : stmtListWcet modName [imp0] [("scene_sdf", 12)] fnTick.body = 4 := rfl
    have hTickSt : checkStmtListTy .gameWorld modName [] [imp0] [fnSdf] false .tI32 [] fnTick.body = true := by
      simp only [fnTick, checkStmtListTy, checkStmtTy, inferExprTy, tyByteSize, Bool.false_eq_true, ↓reduceIte,
        show regionAccessValid .sim 64 4 = true by decide]
      rfl
    unfold checkFnDeclV2
    rw [hTickWcet, hTickSt]
    simp only [fnTick, show 4 ≤ maxFnWcet by decide]
    rfl
  unfold checkModuleV2 anyWorldScene
  simp only [hNeEmpty, Bool.not_false, hModLayerEq, Bool.true_and]
  change (true && decide ([fnSdf, fnTick].length ≤ maxCallDepth) &&
      true && true && true && (checkImportSig .gameWorld [] imp0 && true) && true &&
      (checkFnDeclV2 .gameWorld modName [] [imp0] [] [] fnSdf &&
       (checkFnDeclV2 .gameWorld modName [] [imp0] [fnSdf] [("scene_sdf", stmtListWcet modName [imp0] [] fnSdf.body)] fnTick && true))) = true
  rw [hWcet12, hRuleCheck, hTickCheck]
  simp only [List.length_cons, List.length_nil, show 0 + 1 + 1 ≤ maxCallDepth by decide,
    show checkImportSig .gameWorld [] imp0 = true by decide]
  rfl

theorem anyWorldScene_evalAotTickAt (modName : String) (g t : BitVec 32)
    (hMod : targetModLayer modName = some .gameWorld)
    (hFin : isFiniteF32Bits g = true) :
    evalAotTickAt canonicalEpoch2Layout.simBase 64 (compileTickSimToAotWasm (anyWorldScene modName g t)) 256 =
      some (t, t) := by
  have hm := anyWorldScene_checkModuleV2 modName g t hMod hFin
  have hTick : evalModuleTickSimAt (fun _ => 0#32) (anyWorldScene modName g t) =
      some (t, fun k => if k == 64 then t else 0#32) := rfl
  have hRef := cpuWasmGeneralRefines_runtime (anyWorldScene modName g t) (fun _ => 0#32) t
    (fun k => if k == 64 then t else 0#32) 64 hm hTick (by decide)
  have hInitZero : simImageToLinearMem canonicalEpoch2Layout.simBase (fun _ => 0#32) = (fun _ => 0) := by
    funext addr
    unfold simImageToLinearMem
    split
    · dsimp only
      simp [show (0#32).toNat = 0 from rfl, Nat.zero_shiftRight]
    · rfl
  rw [hInitZero] at hRef
  simpa [evalAotTickAt] using hRef

end Wrela.Proof.Epoch2.LowerCpuAot
