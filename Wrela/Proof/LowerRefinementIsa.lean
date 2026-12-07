/-
Stage C Pure-Kernel Lowering Refinement Proofs — Part 1 (`Wrela.Proof.LowerRefinementIsa`).

Pure-Kernel Tier (zero `bv_decide`, zero `sorry`, zero custom axioms, zero wildcards on closed enums).
Directly imports production `Wrela.Impl.Frontend.Lower` and proves:
1. Bit-exact `PhaseIsa` & `FluxIsa` instruction encode/decode round-trip lemmas (`encPhaseR`,
   `encPhaseI`, `encPhaseIf`, `encPhaseElse`, `encPhaseBr`, `encodeFluxWord`).
2. Compositional `evalPhaseStream` & `evalFluxStream` execution lemmas + `emitConst32_sound` +
   `emitConst64_sound` + compositional `Certifier.validatePhaseStream` (`PhaseSegCert`).
3. Complete Leg 2 proofs (`lowerPhaseExprImpl` + `optLowerPhaseImpl`).
4. Complete Leg 3 proofs (`lowerFluxExprImpl` + `optLowerFluxImpl` + `sanitizeF32Impl`).
-/

import Wrela.Spec.Genesis
import Wrela.Spec.PhaseIsa
import Wrela.Spec.FluxIsa
import Wrela.Spec.Certifier
import Wrela.Spec.CompilerTV
import Wrela.Spec.LowerRefinement
import Wrela.Impl.Frontend.Lower

namespace Wrela.Proof.LowerRefinementIsa

open Wrela.Spec.Genesis
open Wrela.Spec.PhaseIsa
open Wrela.Spec.FluxIsa
open Wrela.Spec.Certifier
open Wrela.Spec.CompilerTV
open Wrela.Spec.LowerRefinement
open Wrela.Impl.Frontend.Lower

-- ============================================================================
-- Section 1: Pure Bit-Field & Register-File Lemmas (Zero `bv_decide`)
-- ============================================================================

theorem reg32Get_set_same (regs : List (BitVec 32)) (i : Nat) (v : BitVec 32) (hi : i < regs.length) :
    reg32Get (reg32Set regs i v) i = v := by
  unfold reg32Get reg32Set
  simp [List.getD_eq_getElem?_getD, List.getElem?_set_self hi]

theorem reg32Get_set_ne (regs : List (BitVec 32)) (i j : Nat) (v : BitVec 32) (hne : i ≠ j) :
    reg32Get (reg32Set regs i v) j = reg32Get regs j := by
  unfold reg32Get reg32Set
  simp [List.getD_eq_getElem?_getD, List.getElem?_set_ne hne]

theorem reg64Get_set_same (regs : List (BitVec 64)) (i : Nat) (v : BitVec 64) (hi : i < regs.length) :
    reg64Get (reg64Set regs i v) i = v := by
  unfold reg64Get reg64Set
  simp [List.getD_eq_getElem?_getD, List.getElem?_set_self hi]

theorem reg64Get_set_ne (regs : List (BitVec 64)) (i j : Nat) (v : BitVec 64) (hne : i ≠ j) :
    reg64Get (reg64Set regs i v) j = reg64Get regs j := by
  unfold reg64Get reg64Set
  simp [List.getD_eq_getElem?_getD, List.getElem?_set_ne hne]

theorem intListGet_set_same (xs : List Int) (i : Nat) (v : Int) (hi : i < xs.length) :
    intListGet (intListSet xs i v) i = v := by
  unfold intListGet intListSet
  simp [List.getD_eq_getElem?_getD, List.getElem?_set_self hi]

theorem intListGet_set_ne (xs : List Int) (i j : Nat) (v : Int) (hne : i ≠ j) :
    intListGet (intListSet xs i v) j = intListGet xs j := by
  unfold intListGet intListSet
  simp [List.getD_eq_getElem?_getD, List.getElem?_set_ne hne]

theorem reg32Set_length (regs : List (BitVec 32)) (i : Nat) (v : BitVec 32) :
    (reg32Set regs i v).length = regs.length := List.length_set

theorem reg64Set_length (regs : List (BitVec 64)) (i : Nat) (v : BitVec 64) :
    (reg64Set regs i v).length = regs.length := List.length_set

theorem intListSet_length (xs : List Int) (i : Nat) (v : Int) :
    (intListSet xs i v).length = xs.length := List.length_set

/-- Bitwise disjoint-field OR equals arithmetic sum when low `k` bits of `b` are zero. -/
theorem nat_lor_shift_eq_add (a b k : Nat) (ha : a < 2 ^ k) :
    a ||| (b <<< k) = a + b * 2 ^ k := by
  rw [Nat.shiftLeft_eq]
  induction k generalizing a with
  | zero =>
    have ha0 : a = 0 := by omega
    subst ha0; simp
  | succ k ih =>
    have hdiv : a / 2 < 2 ^ k := by
      have : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ]; omega
      omega
    have h1 := ih (a / 2) hdiv
    apply Nat.eq_of_testBit_eq
    intro i
    cases i with
    | zero =>
      rw [Nat.testBit_or, Nat.testBit_zero, Nat.testBit_zero, Nat.testBit_zero]
      have hmul : (b * 2 ^ (k + 1)) % 2 = 0 := by
        rw [Nat.pow_succ, ← Nat.mul_assoc]; omega
      have hadd : (a + b * 2 ^ (k + 1)) % 2 = a % 2 := by omega
      simp [hmul, hadd]
    | succ j =>
      have hL : (a ||| b * 2 ^ (k + 1)).testBit (j + 1) = ((a / 2) ||| (b * 2 ^ k)).testBit j := by
        rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_succ, Nat.testBit_succ]
        have : (b * 2 ^ (k + 1)) / 2 = b * 2 ^ k := by
          rw [Nat.pow_succ, ← Nat.mul_assoc]; exact Nat.mul_div_cancel _ (by decide)
        rw [this]
      have hR : (a + b * 2 ^ (k + 1)).testBit (j + 1) = (a / 2 + b * 2 ^ k).testBit j := by
        rw [Nat.testBit_succ]
        have : (a + b * 2 ^ (k + 1)) / 2 = a / 2 + b * 2 ^ k := by
          rw [Nat.pow_succ, ← Nat.mul_assoc, Nat.add_mul_div_right _ _ (by decide)]
        rw [this]
      rw [hL, hR, h1]

private theorem encPhaseR_toNat (op : PhaseOp) (rd ra rb rc : BitVec 6) :
    (encPhaseR op rd ra rb rc).toNat =
      op.code.toNat + rd.toNat * 128 + ra.toNat * 8192 + rb.toNat * 524288 + rc.toNat * 33554432 := by
  unfold encPhaseR
  have hc := op.code.isLt
  have hd := rd.isLt
  have ha := ra.isLt
  have hb := rb.isLt
  have hrc := rc.isLt
  simp only [BitVec.toNat_or, BitVec.toNat_shiftLeft, BitVec.toNat_setWidth]
  have m1 : op.code.toNat % 2 ^ 32 = op.code.toNat := Nat.mod_eq_of_lt (by omega)
  have m2 : rd.toNat % 2 ^ 32 = rd.toNat := Nat.mod_eq_of_lt (by omega)
  have m3 : ra.toNat % 2 ^ 32 = ra.toNat := Nat.mod_eq_of_lt (by omega)
  have m4 : rb.toNat % 2 ^ 32 = rb.toNat := Nat.mod_eq_of_lt (by omega)
  have m5 : rc.toNat % 2 ^ 32 = rc.toNat := Nat.mod_eq_of_lt (by omega)
  rw [m1, m2, m3, m4, m5]
  have s2 : rd.toNat <<< 7 % 2 ^ 32 = rd.toNat <<< 7 := by rw [Nat.shiftLeft_eq]; exact Nat.mod_eq_of_lt (by omega)
  have s3 : ra.toNat <<< 13 % 2 ^ 32 = ra.toNat <<< 13 := by rw [Nat.shiftLeft_eq]; exact Nat.mod_eq_of_lt (by omega)
  have s4 : rb.toNat <<< 19 % 2 ^ 32 = rb.toNat <<< 19 := by rw [Nat.shiftLeft_eq]; exact Nat.mod_eq_of_lt (by omega)
  have s5 : rc.toNat <<< 25 % 2 ^ 32 = rc.toNat <<< 25 := by rw [Nat.shiftLeft_eq]; exact Nat.mod_eq_of_lt (by omega)
  rw [s2, s3, s4, s5]
  rw [nat_lor_shift_eq_add _ _ 7 (by omega)]
  rw [nat_lor_shift_eq_add _ _ 13 (by omega)]
  rw [nat_lor_shift_eq_add _ _ 19 (by omega)]
  rw [nat_lor_shift_eq_add _ _ 25 (by omega)]

private theorem encPhaseI_toNat (op : PhaseOp) (rd ra : BitVec 6) (imm13 : BitVec 13) :
    (encPhaseI op rd ra imm13).toNat =
      op.code.toNat + rd.toNat * 128 + ra.toNat * 8192 + imm13.toNat * 524288 := by
  unfold encPhaseI
  have hc := op.code.isLt; have hd := rd.isLt; have ha := ra.isLt; have hi := imm13.isLt
  simp only [BitVec.toNat_or, BitVec.toNat_shiftLeft, BitVec.toNat_setWidth]
  rw [Nat.mod_eq_of_lt (by omega : op.code.toNat < 2 ^ 32),
      Nat.mod_eq_of_lt (by omega : rd.toNat < 2 ^ 32),
      Nat.mod_eq_of_lt (by omega : ra.toNat < 2 ^ 32),
      Nat.mod_eq_of_lt (by omega : imm13.toNat < 2 ^ 32)]
  have s2 : rd.toNat <<< 7 % 2 ^ 32 = rd.toNat <<< 7 := by rw [Nat.shiftLeft_eq]; exact Nat.mod_eq_of_lt (by omega)
  have s3 : ra.toNat <<< 13 % 2 ^ 32 = ra.toNat <<< 13 := by rw [Nat.shiftLeft_eq]; exact Nat.mod_eq_of_lt (by omega)
  have s4 : imm13.toNat <<< 19 % 2 ^ 32 = imm13.toNat <<< 19 := by rw [Nat.shiftLeft_eq]; exact Nat.mod_eq_of_lt (by omega)
  rw [s2, s3, s4]
  rw [nat_lor_shift_eq_add _ _ 7 (by omega)]
  rw [nat_lor_shift_eq_add _ _ 13 (by omega)]
  rw [nat_lor_shift_eq_add _ _ 19 (by omega)]

private theorem encPhaseIf_toNat (rd : BitVec 6) (rel19 : BitVec 19) :
    (encPhaseIf rd rel19).toNat =
      PhaseOp.ifOp.code.toNat + rd.toNat * 128 + rel19.toNat * 8192 := by
  unfold encPhaseIf
  have hd := rd.isLt; have hr := rel19.isLt
  simp only [BitVec.toNat_or, BitVec.toNat_shiftLeft, BitVec.toNat_setWidth]
  have hc : PhaseOp.ifOp.code.toNat = 101 := rfl
  rw [Nat.mod_eq_of_lt (by omega : PhaseOp.ifOp.code.toNat < 2 ^ 32),
      Nat.mod_eq_of_lt (by omega : rd.toNat < 2 ^ 32),
      Nat.mod_eq_of_lt (by omega : rel19.toNat < 2 ^ 32)]
  have s2 : rd.toNat <<< 7 % 2 ^ 32 = rd.toNat <<< 7 := by rw [Nat.shiftLeft_eq]; exact Nat.mod_eq_of_lt (by omega)
  have s3 : rel19.toNat <<< 13 % 2 ^ 32 = rel19.toNat <<< 13 := by rw [Nat.shiftLeft_eq]; exact Nat.mod_eq_of_lt (by omega)
  rw [s2, s3]
  rw [nat_lor_shift_eq_add _ _ 7 (by omega)]
  rw [nat_lor_shift_eq_add _ _ 13 (by omega)]

private theorem encPhaseElse_toNat (rel25 : BitVec 25) :
    (encPhaseElse rel25).toNat = PhaseOp.elseOp.code.toNat + rel25.toNat * 128 := by
  unfold encPhaseElse
  have hr := rel25.isLt
  simp only [BitVec.toNat_or, BitVec.toNat_shiftLeft, BitVec.toNat_setWidth]
  have hc : PhaseOp.elseOp.code.toNat = 98 := rfl
  rw [Nat.mod_eq_of_lt (by omega : PhaseOp.elseOp.code.toNat < 2 ^ 32),
      Nat.mod_eq_of_lt (by omega : rel25.toNat < 2 ^ 32)]
  have s2 : rel25.toNat <<< 7 % 2 ^ 32 = rel25.toNat <<< 7 := by rw [Nat.shiftLeft_eq]; exact Nat.mod_eq_of_lt (by omega)
  rw [s2, nat_lor_shift_eq_add _ _ 7 (by omega)]

private theorem encPhaseBr_toNat (op : PhaseOp) (rd : BitVec 6) (simm13 : BitVec 13) :
    (encPhaseBr op rd simm13).toNat =
      op.code.toNat + rd.toNat * 128 + simm13.toNat * 524288 := by
  unfold encPhaseBr
  have hc := op.code.isLt; have hd := rd.isLt; have hi := simm13.isLt
  simp only [BitVec.toNat_or, BitVec.toNat_shiftLeft, BitVec.toNat_setWidth]
  rw [Nat.mod_eq_of_lt (by omega : op.code.toNat < 2 ^ 32),
      Nat.mod_eq_of_lt (by omega : rd.toNat < 2 ^ 32),
      Nat.mod_eq_of_lt (by omega : simm13.toNat < 2 ^ 32)]
  have s2 : rd.toNat <<< 7 % 2 ^ 32 = rd.toNat <<< 7 := by rw [Nat.shiftLeft_eq]; exact Nat.mod_eq_of_lt (by omega)
  have s3 : simm13.toNat <<< 19 % 2 ^ 32 = simm13.toNat <<< 19 := by rw [Nat.shiftLeft_eq]; exact Nat.mod_eq_of_lt (by omega)
  rw [s2, s3]
  rw [nat_lor_shift_eq_add _ _ 7 (by omega)]
  rw [nat_lor_shift_eq_add _ _ 19 (by omega)]

theorem decodePhaseWord_encPhaseR (op : PhaseOp) (rd ra rb rc : BitVec 6) :
    ∃ inst, decodePhaseWord (encPhaseR op rd ra rb rc) = some inst ∧
      inst.op = op ∧ inst.rd = rd ∧ inst.ra = ra ∧ inst.rb = rb ∧ inst.rc = rc := by
  have hw := encPhaseR_toNat op rd ra rb rc
  have hc := op.code.isLt; have hd := rd.isLt; have ha := ra.isLt; have hb := rb.isLt; have hrc := rc.isLt
  have hcode : (encPhaseR op rd ra rb rc).truncate 7 = op.code := by
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_setWidth, hw]; omega
  unfold decodePhaseWord
  rw [hcode]; dsimp only; rw [phaseOp_ofCode_code]
  refine ⟨_, rfl, rfl, ?_, ?_, ?_, ?_⟩
  · apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, hw]; omega
  · apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, hw]; omega
  · apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, hw]; omega
  · apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, hw]; omega

theorem decodePhaseWord_encPhaseI (op : PhaseOp) (rd ra : BitVec 6) (imm13 : BitVec 13) :
    ∃ inst, decodePhaseWord (encPhaseI op rd ra imm13) = some inst ∧
      inst.op = op ∧ inst.rd = rd ∧ inst.ra = ra ∧ inst.imm13 = imm13 := by
  have hw := encPhaseI_toNat op rd ra imm13
  have hc := op.code.isLt; have hd := rd.isLt; have ha := ra.isLt; have hi := imm13.isLt
  have hcode : (encPhaseI op rd ra imm13).truncate 7 = op.code := by
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_setWidth, hw]; omega
  unfold decodePhaseWord
  rw [hcode]; dsimp only; rw [phaseOp_ofCode_code]
  refine ⟨_, rfl, rfl, ?_, ?_, ?_⟩
  · apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, hw]; omega
  · apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, hw]; omega
  · apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, hw]; omega

theorem decodePhaseWord_encPhaseIf (rd : BitVec 6) (rel19 : BitVec 19) :
    ∃ inst, decodePhaseWord (encPhaseIf rd rel19) = some inst ∧
      inst.op = .ifOp ∧ inst.rd = rd ∧ ((encPhaseIf rd rel19 >>> 13).truncate 19) = rel19 := by
  have hw := encPhaseIf_toNat rd rel19
  have hd := rd.isLt; have hr := rel19.isLt
  have hc : PhaseOp.ifOp.code.toNat = 101 := rfl
  have hcode : (encPhaseIf rd rel19).truncate 7 = PhaseOp.ifOp.code := by
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_setWidth, hw]; omega
  unfold decodePhaseWord
  rw [hcode]; dsimp only; rw [phaseOp_ofCode_code]
  refine ⟨_, rfl, rfl, ?_, ?_⟩
  · apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, hw]; omega
  · apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, hw]; omega

theorem decodePhaseWord_encPhaseElse (rel25 : BitVec 25) :
    ∃ inst, decodePhaseWord (encPhaseElse rel25) = some inst ∧
      inst.op = .elseOp ∧ inst.rel25 = rel25 := by
  have hw := encPhaseElse_toNat rel25
  have hr := rel25.isLt
  have hc : PhaseOp.elseOp.code.toNat = 98 := rfl
  have hcode : (encPhaseElse rel25).truncate 7 = PhaseOp.elseOp.code := by
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_setWidth, hw]; omega
  unfold decodePhaseWord
  rw [hcode]; dsimp only; rw [phaseOp_ofCode_code]
  refine ⟨_, rfl, rfl, ?_⟩
  apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, hw]; omega

theorem decodePhaseWord_encPhaseBr (op : PhaseOp) (rd : BitVec 6) (simm13 : BitVec 13) :
    ∃ inst, decodePhaseWord (encPhaseBr op rd simm13) = some inst ∧
      inst.op = op ∧ inst.rd = rd ∧ inst.imm13 = simm13 := by
  have hw := encPhaseBr_toNat op rd simm13
  have hc := op.code.isLt; have hd := rd.isLt; have hi := simm13.isLt
  have hcode : (encPhaseBr op rd simm13).truncate 7 = op.code := by
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_setWidth, hw]; omega
  unfold decodePhaseWord
  rw [hcode]; dsimp only; rw [phaseOp_ofCode_code]
  refine ⟨_, rfl, rfl, ?_, ?_⟩
  · apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, hw]; omega
  · apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, hw]; omega

private theorem encodeFluxWord_nonMacro_eq (op : FluxOp) (dst ra rb rc : BitVec 6) (ex : Bool)
    (hNonMacro : op ≠ .macroCall) :
    encodeFluxWord { op := op, dst := dst, ra := ra, rb := rb, rc := rc, exact := ex } =
      op.code.zeroExtend 32 ||| (dst.zeroExtend 32 <<< 7) ||| (ra.zeroExtend 32 <<< 13) |||
      (rb.zeroExtend 32 <<< 19) ||| (rc.zeroExtend 32 <<< 25) |||
      (if ex then 1#32 <<< 31 else 0#32) := by
  cases op <;> first | exact absurd rfl hNonMacro | rfl

private theorem fluxOp_nonMacro_not_macroRange (op : FluxOp) (hNonMacro : op ≠ .macroCall) :
    (decide (96 ≤ op.code.toNat) && decide (op.code.toNat ≤ 125)) = false := by
  cases op <;> first | exact absurd rfl hNonMacro | rfl

private theorem bit31_getLsbD (ex : Bool) (k : Nat) (hk : k < 31) :
    (if ex = true then (1#32 <<< 31) else 0#32).getLsbD k = false := by
  cases ex with
  | false => simp
  | true =>
    simp only [↓reduceIte, BitVec.getLsbD_shiftLeft, hk, decide_true, Bool.not_true,
      Bool.and_false, Bool.false_and]

private theorem fluxPack_fields (c : BitVec 7) (dst ra rb rc : BitVec 6) (ex : Bool) :
    let w := c.zeroExtend 32 ||| (dst.zeroExtend 32 <<< 7) ||| (ra.zeroExtend 32 <<< 13) |||
      (rb.zeroExtend 32 <<< 19) ||| (rc.zeroExtend 32 <<< 25) |||
      (if ex then 1#32 <<< 31 else 0#32)
    w.truncate 7 = c ∧
    (w >>> 7).truncate 6 = dst ∧
    (w >>> 13).truncate 6 = ra ∧
    (w >>> 19).truncate 6 = rb ∧
    (w >>> 25).truncate 6 = rc ∧
    (((w >>> 31) &&& 1#32) == 1#32) = ex := by
  intro w
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [w, BitVec.getLsbD_setWidth, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft,
      bit31_getLsbD ex i (by omega), show i < 7 by omega, show i < 13 by omega,
      show i < 19 by omega, show i < 25 by omega, show i < 32 by omega,
      decide_true, Bool.not_true, Bool.true_and, Bool.and_false, Bool.false_and, Bool.or_false]
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    have h7 : 7 + i < 31 := by omega
    have hcF : c.getLsbD (7 + i) = false := BitVec.getLsbD_of_ge c (7 + i) (by omega)
    simp only [w, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft,
      bit31_getLsbD ex (7 + i) h7, hcF, show i < 6 by omega, show i < 32 by omega, show 7 + i < 32 by omega,
      show ¬(7 + i < 7) by omega, show 7 + i < 13 by omega, show 7 + i < 19 by omega, show 7 + i < 25 by omega,
      Nat.add_sub_cancel_left, decide_true, decide_false, Bool.not_true, Bool.not_false,
      Bool.true_and, Bool.and_false, Bool.false_and, Bool.or_false, Bool.false_or]
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    have h13 : 13 + i < 31 := by omega
    have hcF : c.getLsbD (13 + i) = false := BitVec.getLsbD_of_ge c (13 + i) (by omega)
    have hdF : dst.getLsbD (13 + i - 7) = false := BitVec.getLsbD_of_ge dst (13 + i - 7) (by omega)
    simp only [w, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft,
      bit31_getLsbD ex (13 + i) h13, hcF, hdF, show i < 6 by omega, show i < 32 by omega, show 13 + i < 32 by omega,
      show ¬(13 + i < 7) by omega, show ¬(13 + i < 13) by omega, show 13 + i < 19 by omega, show 13 + i < 25 by omega,
      Nat.add_sub_cancel_left, decide_true, decide_false, Bool.not_true, Bool.not_false,
      Bool.true_and, Bool.and_false, Bool.false_and, Bool.or_false, Bool.false_or]
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    have h19 : 19 + i < 31 := by omega
    have hcF : c.getLsbD (19 + i) = false := BitVec.getLsbD_of_ge c (19 + i) (by omega)
    have hdF : dst.getLsbD (19 + i - 7) = false := BitVec.getLsbD_of_ge dst (19 + i - 7) (by omega)
    have haF : ra.getLsbD (19 + i - 13) = false := BitVec.getLsbD_of_ge ra (19 + i - 13) (by omega)
    simp only [w, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft,
      bit31_getLsbD ex (19 + i) h19, hcF, hdF, haF, show i < 6 by omega, show i < 32 by omega, show 19 + i < 32 by omega,
      show ¬(19 + i < 7) by omega, show ¬(19 + i < 13) by omega, show ¬(19 + i < 19) by omega, show 19 + i < 25 by omega,
      Nat.add_sub_cancel_left, decide_true, decide_false, Bool.not_true, Bool.not_false,
      Bool.true_and, Bool.and_false, Bool.false_and, Bool.or_false, Bool.false_or]
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    have h25 : 25 + i < 31 := by omega
    have hcF : c.getLsbD (25 + i) = false := BitVec.getLsbD_of_ge c (25 + i) (by omega)
    have hdF : dst.getLsbD (25 + i - 7) = false := BitVec.getLsbD_of_ge dst (25 + i - 7) (by omega)
    have haF : ra.getLsbD (25 + i - 13) = false := BitVec.getLsbD_of_ge ra (25 + i - 13) (by omega)
    have hbF : rb.getLsbD (25 + i - 19) = false := BitVec.getLsbD_of_ge rb (25 + i - 19) (by omega)
    simp only [w, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft,
      bit31_getLsbD ex (25 + i) h25, hcF, hdF, haF, hbF, show i < 6 by omega, show i < 32 by omega, show 25 + i < 32 by omega,
      show ¬(25 + i < 7) by omega, show ¬(25 + i < 13) by omega, show ¬(25 + i < 19) by omega, show ¬(25 + i < 25) by omega,
      Nat.add_sub_cancel_left, decide_true, decide_false, Bool.not_false,
      Bool.true_and, Bool.and_false, Bool.or_false, Bool.false_or]
  · have hEq : ((w >>> 31) &&& 1#32) = (if ex then 1#32 else 0#32) := by
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      cases i with
      | zero =>
        cases ex <;> simp [w]
      | succ j =>
        have h1j : (1#32).getLsbD (j + 1) = false := by
          simp [BitVec.getLsbD_ofNat, Nat.testBit_succ]
        cases ex <;> simp [h1j]
    rw [hEq]; cases ex <;> rfl

theorem decodeFluxWord_encode_nonMacro (op : FluxOp) (dst ra rb rc : BitVec 6) (ex : Bool)
    (hNonMacro : op ≠ .macroCall) :
    decodeFluxWord (encodeFluxWord { op := op, dst := dst, ra := ra, rb := rb, rc := rc, exact := ex }) =
      some { op := op, dst := dst, ra := ra, rb := rb, rc := rc, exact := ex, macroSlot := 0 } := by
  have hnotMac := fluxOp_nonMacro_not_macroRange op hNonMacro
  rw [encodeFluxWord_nonMacro_eq op dst ra rb rc ex hNonMacro]
  have ⟨htrunc7, hdstEq, hraEq, hrbEq, hrcEq, hexEq⟩ := fluxPack_fields op.code dst ra rb rc ex
  unfold decodeFluxWord
  rw [htrunc7]; dsimp only; rw [fluxOp_ofCode_code]
  dsimp only
  simp only [hnotMac, Bool.false_eq_true, ↓reduceIte, hdstEq, hraEq, hrbEq, hrcEq, hexEq]

-- ============================================================================
-- Section 2: Compositional `evalPhaseStream` & `evalFluxStream` Helpers
-- ============================================================================

theorem evalPhaseStream_add (words : List (BitVec 32)) (k1 k2 : Nat) (s : PhaseExecState) :
    evalPhaseStream words (k1 + k2) s = evalPhaseStream words k2 (evalPhaseStream words k1 s) := by
  induction k1 generalizing s with
  | zero => simp [evalPhaseStream]
  | succ k1 ih =>
    have hsucc : (k1 + 1) + k2 = (k1 + k2) + 1 := by omega
    rw [hsucc]
    simp only [evalPhaseStream]
    by_cases hstop : (s.halted || s.trapped) = true
    · simp only [hstop, ↓reduceIte]
      have hId : ∀ n, evalPhaseStream words n s = s := by
        intro n; cases n with | zero => rfl | succ n' => simp [evalPhaseStream, hstop]
      exact (hId k2).symm
    · simp only [hstop, Bool.false_eq_true, ↓reduceIte]
      by_cases hpc : s.pc ≥ words.length
      · simp only [hpc, ↓reduceIte]
        have hId : ∀ n, evalPhaseStream words n { s with halted := true, trapped := true } =
            { s with halted := true, trapped := true } := by
          intro n; cases n with | zero => rfl | succ n' => simp [evalPhaseStream]
        exact (hId k2).symm
      · simp only [hpc, ↓reduceIte]
        exact ih (stepPhaseWord (words.getD s.pc 0#32) s)

theorem evalPhaseStream_step (words : List (BitVec 32)) (s : PhaseExecState) {w : BitVec 32}
    (hnh : s.halted = false) (hnt : s.trapped = false) (hpc : s.pc < words.length)
    (hw : words.getD s.pc 0#32 = w) :
    evalPhaseStream words 1 s = stepPhaseWord w s := by
  have hge : ¬(s.pc ≥ words.length) := by omega
  simp only [evalPhaseStream, hnh, hnt, Bool.or_self, Bool.false_eq_true, ↓reduceIte, hge, hw]

theorem list_getD_slice {α : Type} (pre seg suf : List α) (d : α) (i : Nat) (hi : i < seg.length) :
    (pre ++ seg ++ suf).getD (pre.length + i) d = seg.getD i d := by
  simp only [List.getD_eq_getElem?_getD, List.append_assoc]
  rw [List.getElem?_append_right (Nat.le_add_right _ _)]
  simp only [Nat.add_sub_cancel_left]
  rw [List.getElem?_append_left hi]

theorem evalFluxStream_add (acc : AccuracyClass) (pool : List Int) (words : List (BitVec 32))
    (k1 k2 : Nat) (s : FluxExecState) :
    evalFluxStream acc pool words (k1 + k2) s =
      evalFluxStream acc pool words k2 (evalFluxStream acc pool words k1 s) := by
  induction k1 generalizing s with
  | zero => simp [evalFluxStream]
  | succ k1 ih =>
    have hsucc : (k1 + 1) + k2 = (k1 + k2) + 1 := by omega
    rw [hsucc]
    simp only [evalFluxStream]
    by_cases hstop : (s.halted || s.trapped) = true
    · simp only [hstop, ↓reduceIte]
      have hId : ∀ n, evalFluxStream acc pool words n s = s := by
        intro n; cases n with | zero => rfl | succ n' => simp [evalFluxStream, hstop]
      exact (hId k2).symm
    · simp only [hstop, Bool.false_eq_true, ↓reduceIte]
      by_cases hpc : s.pc ≥ words.length
      · simp only [hpc, ↓reduceIte]
        have hId : ∀ n, evalFluxStream acc pool words n { s with halted := true } =
            { s with halted := true } := by
          intro n; cases n with | zero => rfl | succ n' => simp [evalFluxStream]
        exact (hId k2).symm
      · simp only [hpc, ↓reduceIte]
        exact ih (stepFluxWord acc pool (words.getD s.pc 0#32) s)

theorem evalFluxStream_step (acc : AccuracyClass) (pool : List Int) (words : List (BitVec 32))
    (s : FluxExecState) {w : BitVec 32} (hnh : s.halted = false) (hnt : s.trapped = false)
    (hpc : s.pc < words.length) (hw : words.getD s.pc 0#32 = w) :
    evalFluxStream acc pool words 1 s = stepFluxWord acc pool w s := by
  have hge : ¬(s.pc ≥ words.length) := by omega
  simp only [evalFluxStream, hnh, hnt, Bool.or_self, Bool.false_eq_true, ↓reduceIte, hge, hw]

theorem signExtend32_ofNat13_small (k : Nat) (hk : k < 4096) :
    BitVec.signExtend 32 (BitVec.ofNat 13 k) = BitVec.ofNat 32 k := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_signExtend]
  have hmsb : (BitVec.ofNat 13 k).msb = false := by
    rw [BitVec.msb_eq_decide]
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : k < 2 ^ 13)]
    exact decide_eq_false (by omega)
  simp [hmsb, Nat.mod_eq_of_lt (by omega : k < 2 ^ 13), Nat.mod_eq_of_lt (by omega : k < 2 ^ 32)]

theorem signExtend32_ofInt13_neg (n : Nat) (hn : 1 ≤ n) (hle : n ≤ 4096) :
    (BitVec.signExtend 32 (BitVec.ofInt 13 (-(n : Int)))).toInt = -(n : Int) := by
  have h1 : (BitVec.ofInt 13 (-(n : Int))).toInt = -(n : Int) := by
    rw [BitVec.toInt_ofInt]
    have hbmod : Int.bmod (-(n : Int)) (2 ^ 13) = -(n : Int) := by
      rw [Int.bmod_eq_of_le (by omega) (by omega)]
    exact hbmod
  rw [BitVec.toInt_signExtend_of_le (by omega), h1]

theorem signExt13Int_ofInt13_neg (n : Nat) (hn : 1 ≤ n) (hle : n ≤ 4096) :
    signExt13Int (BitVec.ofInt 13 (-(n : Int))) = -(n : Int) := by
  unfold signExt13Int
  have hnat : (BitVec.ofInt 13 (-(n : Int))).toNat = 8192 - n := by
    rw [BitVec.toNat_ofInt]
    have : (-(n : Int)) % (2 ^ 13 : Nat) = ((8192 - n : Nat) : Int) := by omega
    rw [this]; rfl
  have hge : 8192 - n ≥ 4096 := by omega
  simp [hnat, hge]; omega

theorem reg6_toNat (r : Nat) (hr : r < 64) : (reg6 r).toNat = r := by
  unfold reg6; simp [Nat.mod_eq_of_lt hr]

-- ============================================================================
-- Section 3: Constant Materialization Soundness (`emitConst32` & `emitConst64`)
-- ============================================================================

private theorem reconstruct_bv32 (v : BitVec 32) :
    let c2 : BitVec 32 := BitVec.ofNat 32 ((v >>> 22).toNat &&& 0x3FF)
    let c1 : BitVec 32 := BitVec.ofNat 32 ((v >>> 11).toNat &&& 0x7FF)
    let c0 : BitVec 32 := BitVec.ofNat 32 (v.toNat &&& 0x7FF)
    ((((c2 <<< 11) ||| c1) <<< 11) ||| c0) = v := by
  dsimp only
  apply BitVec.eq_of_toNat_eq
  have hv := v.isLt
  have hc2 : (v >>> 22).toNat &&& 0x3FF = v.toNat / 4194304 := by
    simp only [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    have hlt : v.toNat / 2 ^ 22 < 2 ^ 10 := by omega
    have hmask : (v.toNat / 2 ^ 22) &&& (2 ^ 10 - 1) = (v.toNat / 2 ^ 22) % 2 ^ 10 :=
      Nat.and_two_pow_sub_one_eq_mod _ 10
    change (v.toNat / 2 ^ 22) &&& (2 ^ 10 - 1) = v.toNat / 4194304
    rw [hmask, Nat.mod_eq_of_lt hlt]
  have hc1 : (v >>> 11).toNat &&& 0x7FF = (v.toNat / 2048) % 2048 := by
    simp only [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    exact Nat.and_two_pow_sub_one_eq_mod (v.toNat / 2 ^ 11) 11
  have hc0 : v.toNat &&& 0x7FF = v.toNat % 2048 :=
    Nat.and_two_pow_sub_one_eq_mod v.toNat 11
  rw [hc2, hc1, hc0]
  simp only [BitVec.toNat_or, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (by omega : v.toNat / 4194304 < 2 ^ 32),
      Nat.mod_eq_of_lt (by omega : (v.toNat / 2048) % 2048 < 2 ^ 32),
      Nat.mod_eq_of_lt (by omega : v.toNat % 2048 < 2 ^ 32)]
  have h1 : (v.toNat / 4194304) <<< 11 % 2 ^ 32 = (v.toNat / 4194304) <<< 11 := by
    rw [Nat.shiftLeft_eq]; exact Nat.mod_eq_of_lt (by omega)
  rw [h1]
  have hlor1 : (v.toNat / 4194304) <<< 11 ||| (v.toNat / 2048) % 2048 =
      (v.toNat / 2048) % 2048 + v.toNat / 4194304 * 2 ^ 11 := by
    rw [Nat.or_comm]; exact nat_lor_shift_eq_add _ _ 11 (by omega)
  rw [hlor1]
  have h2 : ((v.toNat / 2048) % 2048 + v.toNat / 4194304 * 2 ^ 11) <<< 11 % 2 ^ 32 =
      ((v.toNat / 2048) % 2048 + v.toNat / 4194304 * 2 ^ 11) <<< 11 := by
    rw [Nat.shiftLeft_eq]; exact Nat.mod_eq_of_lt (by omega)
  rw [h2]
  have hlor2 : ((v.toNat / 2048) % 2048 + v.toNat / 4194304 * 2 ^ 11) <<< 11 ||| v.toNat % 2048 =
      v.toNat % 2048 + ((v.toNat / 2048) % 2048 + v.toNat / 4194304 * 2 ^ 11) * 2 ^ 11 := by
    rw [Nat.or_comm]; exact nat_lor_shift_eq_add _ _ 11 (by omega)
  rw [hlor2]
  omega

/-- Executing `emitConst32 dst v` inside `pre ++ emitConst32 dst v ++ suf` takes 5 steps,
    advances `pc` by `5`, sets `regs32[dst] = v`, and preserves all other registers! -/
theorem emitConst32_sound (pre suf : List (BitVec 32)) (dst : Nat) (v : BitVec 32)
    (hdst : dst < 64) (s : PhaseExecState)
    (hpc : s.pc = pre.length) (hnh : s.halted = false) (hnt : s.trapped = false)
    (hl32 : s.regs32.length = 64) :
    evalPhaseStream (pre ++ emitConst32 dst v ++ suf) 5 s =
      { s with pc := pre.length + 5, regs32 := reg32Set s.regs32 dst v } := by
  let ws := pre ++ emitConst32 dst v ++ suf
  have hlen : (emitConst32 dst v).length = 5 := rfl
  have hlt : ∀ i < 5, pre.length + i < ws.length := by
    intro i hi; simp [ws, hlen]; omega
  let c2 : BitVec 13 := BitVec.ofNat 13 ((v >>> 22).toNat &&& 0x3FF)
  let c1 : BitVec 13 := BitVec.ofNat 13 ((v >>> 11).toNat &&& 0x7FF)
  let c0 : BitVec 13 := BitVec.ofNat 13 (v.toNat &&& 0x7FF)
  have hc2Lt : ((v >>> 22).toNat &&& 0x3FF) < 4096 := by
    have : (v >>> 22).toNat &&& 0x3FF = (v >>> 22).toNat % 2 ^ 10 := Nat.and_two_pow_sub_one_eq_mod _ 10
    omega
  have hc1Lt : ((v >>> 11).toNat &&& 0x7FF) < 4096 := by
    have : (v >>> 11).toNat &&& 0x7FF = (v >>> 11).toNat % 2 ^ 11 := Nat.and_two_pow_sub_one_eq_mod _ 11
    omega
  have hc0Lt : (v.toNat &&& 0x7FF) < 4096 := by
    have : v.toNat &&& 0x7FF = v.toNat % 2 ^ 11 := Nat.and_two_pow_sub_one_eq_mod _ 11
    omega
  have hw0 : ws.getD pre.length 0#32 = encPhaseI .constI13 (reg6 dst) 0#6 c2 := by
    simp [ws, emitConst32, c2]
  have hw1 : ws.getD (pre.length + 1) 0#32 = encPhaseI .i32Shli (reg6 dst) (reg6 dst) 11#13 := by
    simp [ws, emitConst32]
  have hw2 : ws.getD (pre.length + 2) 0#32 = encPhaseI .i32Ori (reg6 dst) (reg6 dst) c1 := by
    simp [ws, emitConst32, c1]
  have hw3 : ws.getD (pre.length + 3) 0#32 = encPhaseI .i32Shli (reg6 dst) (reg6 dst) 11#13 := by
    simp [ws, emitConst32]
  have hw4 : ws.getD (pre.length + 4) 0#32 = encPhaseI .i32Ori (reg6 dst) (reg6 dst) c0 := by
    simp [ws, emitConst32, c0]
  have hstep1 : stepPhaseWord (encPhaseI .constI13 (reg6 dst) 0#6 c2) s =
      { s with pc := pre.length + 1, regs32 := reg32Set s.regs32 dst (BitVec.ofNat 32 ((v >>> 22).toNat &&& 0x3FF)) } := by
    rcases decodePhaseWord_encPhaseI .constI13 (reg6 dst) 0#6 c2 with ⟨inst, hd, hop, hrd, _, himm⟩
    unfold stepPhaseWord; rw [hd]; dsimp only
    simp only [hop, phaseInstStoreAllowed, PhaseOp.isStore, hrd, himm, hpc, reg6_toNat dst hdst,
      Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    rw [show c2 = BitVec.ofNat 13 ((v >>> 22).toNat &&& 0x3FF) from rfl,
        signExtend32_ofNat13_small _ hc2Lt]
  have hsetId1 : ∀ a b, reg32Set (reg32Set s.regs32 dst a) dst b = reg32Set s.regs32 dst b := by
    intro a b; unfold reg32Set; exact List.set_set ..
  have h5 : (5 : Nat) = 1 + (1 + (1 + (1 + 1))) := rfl
  have hw0s : ws.getD s.pc 0#32 = encPhaseI .constI13 (reg6 dst) 0#6 c2 := by rw [hpc]; exact hw0
  rw [h5, evalPhaseStream_add, evalPhaseStream_step ws s hnh hnt (by rw [hpc]; exact hlt 0 (by omega)) hw0s, hstep1]
  rw [evalPhaseStream_add, evalPhaseStream_step ws _ (by exact hnh) (by exact hnt) (hlt 1 (by omega)) hw1]
  rcases decodePhaseWord_encPhaseI .i32Shli (reg6 dst) (reg6 dst) 11#13 with ⟨i1, hd1, hop1, hrd1, hra1, himm1⟩
  have hst1 : ∀ (x : BitVec 32) (pcn : Nat),
      stepPhaseWord (encPhaseI .i32Shli (reg6 dst) (reg6 dst) 11#13) { s with pc := pcn, regs32 := reg32Set s.regs32 dst x } =
      { s with pc := pcn + 1, regs32 := reg32Set s.regs32 dst (x <<< 11) } := by
    intro x pcn
    unfold stepPhaseWord; rw [hd1]; dsimp only
    simp [hop1, phaseInstStoreAllowed, PhaseOp.isStore, hrd1, hra1, himm1,
      reg6_toNat dst hdst, reg32Get_set_same _ dst _ (by omega : dst < s.regs32.length), hsetId1]
  rw [hst1]
  rw [evalPhaseStream_add, evalPhaseStream_step ws _ (by exact hnh) (by exact hnt) (hlt 2 (by omega)) hw2]
  rcases decodePhaseWord_encPhaseI .i32Ori (reg6 dst) (reg6 dst) c1 with ⟨i2, hd2, hop2, hrd2, hra2, himm2⟩
  have hst2 : ∀ (x : BitVec 32),
      stepPhaseWord (encPhaseI .i32Ori (reg6 dst) (reg6 dst) c1) { s with pc := pre.length + 2, regs32 := reg32Set s.regs32 dst x } =
      { s with pc := pre.length + 3, regs32 := reg32Set s.regs32 dst (x ||| BitVec.ofNat 32 ((v >>> 11).toNat &&& 0x7FF)) } := by
    intro x
    unfold stepPhaseWord; rw [hd2]; dsimp only
    simp only [hop2, phaseInstStoreAllowed, PhaseOp.isStore, hrd2, hra2, himm2,
      reg6_toNat dst hdst, reg32Get_set_same _ dst _ (by omega : dst < s.regs32.length),
      hsetId1, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    rw [show c1 = BitVec.ofNat 13 ((v >>> 11).toNat &&& 0x7FF) from rfl,
        signExtend32_ofNat13_small _ hc1Lt]
  rw [hst2, evalPhaseStream_add]
  have hstep3 := evalPhaseStream_step ws
    { s with pc := pre.length + 3, regs32 := reg32Set s.regs32 dst (BitVec.ofNat 32 ((v >>> 22).toNat &&& 0x3FF) <<< 11 ||| BitVec.ofNat 32 ((v >>> 11).toNat &&& 0x7FF)) }
    hnh hnt (hlt 3 (by omega)) hw3
  rw [hstep3, hst1]
  rw [evalPhaseStream_step ws _ (by exact hnh) (by exact hnt) (hlt 4 (by omega)) hw4]
  rcases decodePhaseWord_encPhaseI .i32Ori (reg6 dst) (reg6 dst) c0 with ⟨i4, hd4, hop4, hrd4, hra4, himm4⟩
  unfold stepPhaseWord; rw [hd4]; dsimp only
  simp only [hop4, phaseInstStoreAllowed, PhaseOp.isStore, hrd4, hra4, himm4,
    reg6_toNat dst hdst, reg32Get_set_same _ dst _ (by omega : dst < s.regs32.length),
    hsetId1, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  rw [show c0 = BitVec.ofNat 13 (v.toNat &&& 0x7FF) from rfl,
      signExtend32_ofNat13_small _ hc0Lt]
  have hrec := reconstruct_bv32 v
  dsimp only at hrec
  rw [hrec]

private theorem reconstruct_bv64 (v : BitVec 64) :
    let c5 : BitVec 64 := BitVec.ofNat 64 ((v >>> 55).toNat &&& 0x1FF)
    let c4 : BitVec 64 := BitVec.ofNat 64 ((v >>> 44).toNat &&& 0x7FF)
    let c3 : BitVec 64 := BitVec.ofNat 64 ((v >>> 33).toNat &&& 0x7FF)
    let c2 : BitVec 64 := BitVec.ofNat 64 ((v >>> 22).toNat &&& 0x7FF)
    let c1 : BitVec 64 := BitVec.ofNat 64 ((v >>> 11).toNat &&& 0x7FF)
    let c0 : BitVec 64 := BitVec.ofNat 64 (v.toNat &&& 0x7FF)
    ((((((((((c5 <<< 11) ||| c4) <<< 11) ||| c3) <<< 11) ||| c2) <<< 11) ||| c1) <<< 11) ||| c0) = v := by
  dsimp only
  apply BitVec.eq_of_toNat_eq
  have hv := v.isLt
  have m11 : ∀ n : Nat, n &&& 0x7FF = n % 2048 := fun n => Nat.and_two_pow_sub_one_eq_mod n 11
  have m9 : ∀ n : Nat, n &&& 0x1FF = n % 512 := fun n => Nat.and_two_pow_sub_one_eq_mod n 9
  simp only [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, m11, m9, BitVec.toNat_or, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat]
  have stepMod : ∀ (acc ck : Nat), acc < 2 ^ 53 → ck < 2048 →
      ((acc <<< 11) % 2 ^ 64) ||| (ck % 2 ^ 64) = acc * 2048 + ck := by
    intro acc ck hacc hck
    rw [Nat.mod_eq_of_lt (by omega : ck < 2 ^ 64)]
    have hsh : (acc <<< 11) % 2 ^ 64 = acc <<< 11 := by
      rw [Nat.shiftLeft_eq]; exact Nat.mod_eq_of_lt (by omega)
    rw [hsh]
    have hlor : acc <<< 11 ||| ck = ck + acc * 2 ^ 11 := by
      rw [Nat.or_comm]; exact nat_lor_shift_eq_add ck acc 11 (by omega)
    rw [hlor]; omega
  rw [Nat.mod_eq_of_lt (by omega : v.toNat / 2 ^ 55 % 512 < 2 ^ 64)]
  rw [stepMod (v.toNat / 2 ^ 55 % 512) (v.toNat / 2 ^ 44 % 2048) (by omega) (by omega)]
  rw [stepMod (v.toNat / 2 ^ 55 % 512 * 2048 + v.toNat / 2 ^ 44 % 2048) (v.toNat / 2 ^ 33 % 2048) (by omega) (by omega)]
  rw [stepMod ((v.toNat / 2 ^ 55 % 512 * 2048 + v.toNat / 2 ^ 44 % 2048) * 2048 + v.toNat / 2 ^ 33 % 2048)
      (v.toNat / 2 ^ 22 % 2048) (by omega) (by omega)]
  rw [stepMod (((v.toNat / 2 ^ 55 % 512 * 2048 + v.toNat / 2 ^ 44 % 2048) * 2048 + v.toNat / 2 ^ 33 % 2048) * 2048 +
      v.toNat / 2 ^ 22 % 2048) (v.toNat / 2 ^ 11 % 2048) (by omega) (by omega)]
  rw [stepMod ((((v.toNat / 2 ^ 55 % 512 * 2048 + v.toNat / 2 ^ 44 % 2048) * 2048 + v.toNat / 2 ^ 33 % 2048) * 2048 +
      v.toNat / 2 ^ 22 % 2048) * 2048 + v.toNat / 2 ^ 11 % 2048) (v.toNat % 2048) (by omega) (by omega)]
  omega

/-- Helper: executing 1 chunk (`i64Shl; constI13; convert; i64Or`) of `emitConst64` in 4 steps. -/
private theorem emitConst64_chunk_sound (pre suf : List (BitVec 32)) (dst tmp sh : Nat)
    (ck : Nat) (hck : ck < 4096) (hdst : dst < 64) (htmp : tmp < 64) (hsh : sh < 64)
    (hne1 : dst ≠ tmp) (_hne2 : dst ≠ sh) (_hne3 : tmp ≠ sh)
    (s : PhaseExecState) (acc : BitVec 64)
    (hpc : s.pc = pre.length) (hnh : s.halted = false) (hnt : s.trapped = false)
    (hl32 : s.regs32.length = 64) (hl64 : s.regs64.length = 64)
    (hAcc : reg64Get s.regs64 dst = acc) (hShVal : reg64Get s.regs64 sh = BitVec.ofNat 64 11) :
    let chunk : List (BitVec 32) :=
      [ encPhaseR .i64Shl (reg6 dst) (reg6 dst) (reg6 sh),
        encPhaseI .constI13 (reg6 tmp) 0#6 (BitVec.ofNat 13 ck),
        encPhaseR .convert (reg6 tmp) (reg6 tmp) 0#6,
        encPhaseR .i64Or (reg6 dst) (reg6 dst) (reg6 tmp) ]
    evalPhaseStream (pre ++ chunk ++ suf) 4 s =
      { s with
        pc := pre.length + 4,
        regs32 := reg32Set s.regs32 tmp (BitVec.ofNat 32 ck),
        regs64 := reg64Set (reg64Set s.regs64 tmp (BitVec.ofNat 64 ck)) dst ((acc <<< 11) ||| BitVec.ofNat 64 ck) } := by
  intro chunk
  let ws := pre ++ chunk ++ suf
  have hlt : ∀ i < 4, pre.length + i < ws.length := by
    intro i hi; simp [ws, chunk]; omega
  have hw0 : ws.getD pre.length 0#32 = encPhaseR .i64Shl (reg6 dst) (reg6 dst) (reg6 sh) := by
    simp [ws, chunk]
  have hw1 : ws.getD (pre.length + 1) 0#32 = encPhaseI .constI13 (reg6 tmp) 0#6 (BitVec.ofNat 13 ck) := by
    simp [ws, chunk]
  have hw2 : ws.getD (pre.length + 2) 0#32 = encPhaseR .convert (reg6 tmp) (reg6 tmp) 0#6 := by
    simp [ws, chunk]
  have hw3 : ws.getD (pre.length + 3) 0#32 = encPhaseR .i64Or (reg6 dst) (reg6 dst) (reg6 tmp) := by
    simp [ws, chunk]
  have h4 : (4 : Nat) = 1 + (1 + (1 + 1)) := rfl
  have hw0s : ws.getD s.pc 0#32 = encPhaseR .i64Shl (reg6 dst) (reg6 dst) (reg6 sh) := by rw [hpc]; exact hw0
  rw [h4, evalPhaseStream_add, evalPhaseStream_step ws s hnh hnt (by rw [hpc]; exact hlt 0 (by omega)) hw0s]
  rcases decodePhaseWord_encPhaseR .i64Shl (reg6 dst) (reg6 dst) (reg6 sh) 0#6 with ⟨i0, hd0, hop0, hrd0, hra0, hrb0, _⟩
  have hst0 : stepPhaseWord (encPhaseR .i64Shl (reg6 dst) (reg6 dst) (reg6 sh)) s =
      { s with pc := pre.length + 1, regs64 := reg64Set s.regs64 dst (acc <<< 11) } := by
    unfold stepPhaseWord; rw [hd0]; dsimp only
    simp [hop0, phaseInstStoreAllowed, PhaseOp.isStore, hrd0, hra0, hrb0,
      reg6_toNat dst hdst, reg6_toNat sh hsh, hAcc, hShVal, hpc]
  rw [hst0, evalPhaseStream_add, evalPhaseStream_step ws _ (by exact hnh) (by exact hnt) (hlt 1 (by omega)) hw1]
  rcases decodePhaseWord_encPhaseI .constI13 (reg6 tmp) 0#6 (BitVec.ofNat 13 ck) with ⟨i1, hd1, hop1, hrd1, _, himm1⟩
  have hst1 : stepPhaseWord (encPhaseI .constI13 (reg6 tmp) 0#6 (BitVec.ofNat 13 ck))
      { s with pc := pre.length + 1, regs64 := reg64Set s.regs64 dst (acc <<< 11) } =
      { s with pc := pre.length + 2,
               regs32 := reg32Set s.regs32 tmp (BitVec.ofNat 32 ck),
               regs64 := reg64Set s.regs64 dst (acc <<< 11) } := by
    unfold stepPhaseWord; rw [hd1]; dsimp only
    simp [hop1, phaseInstStoreAllowed, PhaseOp.isStore, hrd1, himm1,
      reg6_toNat tmp htmp, signExtend32_ofNat13_small ck hck]
  rw [hst1, evalPhaseStream_add]
  have hstep2 := evalPhaseStream_step ws
    { s with pc := pre.length + 2, regs32 := reg32Set s.regs32 tmp (BitVec.ofNat 32 ck),
             regs64 := reg64Set s.regs64 dst (acc <<< 11) }
    hnh hnt (hlt 2 (by omega)) hw2
  rw [hstep2]
  rcases decodePhaseWord_encPhaseR .convert (reg6 tmp) (reg6 tmp) 0#6 0#6 with ⟨i2, hd2, hop2, hrd2, hra2, _, _⟩
  have hzext : (BitVec.ofNat 32 ck).zeroExtend 64 = BitVec.ofNat 64 ck := by
    apply BitVec.eq_of_toNat_eq; simp [Nat.mod_eq_of_lt (by omega : ck < 2 ^ 32), Nat.mod_eq_of_lt (by omega : ck < 2 ^ 64)]
  have hst2 : stepPhaseWord (encPhaseR .convert (reg6 tmp) (reg6 tmp) 0#6)
      { s with pc := pre.length + 2,
               regs32 := reg32Set s.regs32 tmp (BitVec.ofNat 32 ck),
               regs64 := reg64Set s.regs64 dst (acc <<< 11) } =
      { s with pc := pre.length + 3,
               regs32 := reg32Set s.regs32 tmp (BitVec.ofNat 32 ck),
               regs64 := reg64Set (reg64Set s.regs64 dst (acc <<< 11)) tmp (BitVec.ofNat 64 ck) } := by
    unfold stepPhaseWord; rw [hd2]; dsimp only
    simp [hop2, phaseInstStoreAllowed, PhaseOp.isStore, hrd2, hra2,
      reg6_toNat tmp htmp, reg32Get_set_same _ tmp _ (by omega : tmp < s.regs32.length), hzext]
  rw [hst2, evalPhaseStream_step ws _ (by exact hnh) (by exact hnt) (hlt 3 (by omega)) hw3]
  rcases decodePhaseWord_encPhaseR .i64Or (reg6 dst) (reg6 dst) (reg6 tmp) 0#6 with ⟨i3, hd3, hop3, hrd3, hra3, hrb3, _⟩
  unfold stepPhaseWord; rw [hd3]; dsimp only
  simp only [hop3, phaseInstStoreAllowed, PhaseOp.isStore, hrd3, hra3, hrb3,
    reg6_toNat dst hdst, reg6_toNat tmp htmp,
    reg64Get_set_same (reg64Set s.regs64 dst (acc <<< 11)) tmp (BitVec.ofNat 64 ck) (by rw [reg64Set_length]; omega),
    reg64Get_set_ne (reg64Set s.regs64 dst (acc <<< 11)) tmp dst (BitVec.ofNat 64 ck) hne1.symm,
    reg64Get_set_same s.regs64 dst (acc <<< 11) (by omega : dst < s.regs64.length),
    Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  have hcomm : ∀ (rs : List (BitVec 64)) (v1 v2 v3 : BitVec 64),
      reg64Set (reg64Set (reg64Set rs dst v1) tmp v2) dst v3 = reg64Set (reg64Set rs tmp v2) dst v3 := by
    intro rs v1 v2 v3
    unfold reg64Set
    rw [List.set_comm v1 v2 hne1, List.set_set]
  rw [hcomm]

/-- Executing `emitConst64 dst (dst+1) (dst+2) v` takes 24 steps, advances `pc` by `24`,
    sets `regs64[dst] = v`, and preserves ALL registers strictly below `dst` (and `> dst + 2`)! -/
theorem emitConst64_sound (pre suf : List (BitVec 32)) (dst : Nat) (v : BitVec 64)
    (hdst : dst + 2 < 64) (s : PhaseExecState)
    (hpc : s.pc = pre.length) (hnh : s.halted = false) (hnt : s.trapped = false)
    (hl32 : s.regs32.length = 64) (hl64 : s.regs64.length = 64) :
    ∃ s', evalPhaseStream (pre ++ emitConst64 dst (dst + 1) (dst + 2) v ++ suf) 24 s = s' ∧
      s'.pc = pre.length + 24 ∧ s'.halted = false ∧ s'.trapped = false ∧
      s'.regs32.length = 64 ∧ s'.regs64.length = 64 ∧
      reg64Get s'.regs64 dst = v ∧
      (∀ r, r < dst → reg32Get s'.regs32 r = reg32Get s.regs32 r ∧ reg64Get s'.regs64 r = reg64Get s.regs64 r) := by
  let tmp := dst + 1
  let sh := dst + 2
  let k5 := (v >>> 55).toNat &&& 0x1FF
  let k4 := (v >>> 44).toNat &&& 0x7FF
  let k3 := (v >>> 33).toNat &&& 0x7FF
  let k2 := (v >>> 22).toNat &&& 0x7FF
  let k1 := (v >>> 11).toNat &&& 0x7FF
  let k0 := v.toNat &&& 0x7FF
  have hkLt11 : ∀ n : Nat, (n &&& 0x7FF) < 4096 := fun n => by
    have : 0x7FF = 2 ^ 11 - 1 := rfl; rw [this, Nat.and_two_pow_sub_one_eq_mod]; omega
  have hk5Lt : k5 < 4096 := by
    have : 0x1FF = 2 ^ 9 - 1 := rfl; simp only [k5, this, Nat.and_two_pow_sub_one_eq_mod]; omega
  have hk4Lt : k4 < 4096 := hkLt11 _
  have hk3Lt : k3 < 4096 := hkLt11 _
  have hk2Lt : k2 < 4096 := hkLt11 _
  have hk1Lt : k1 < 4096 := hkLt11 _
  have hk0Lt : k0 < 4096 := hkLt11 _
  let hdr : List (BitVec 32) :=
    [ encPhaseI .constI13 (reg6 sh) 0#6 11#13,
      encPhaseR .convert (reg6 sh) (reg6 sh) 0#6,
      encPhaseI .constI13 (reg6 dst) 0#6 (BitVec.ofNat 13 k5),
      encPhaseR .convert (reg6 dst) (reg6 dst) 0#6 ]
  let mkC (ck : Nat) : List (BitVec 32) :=
    [ encPhaseR .i64Shl (reg6 dst) (reg6 dst) (reg6 sh),
      encPhaseI .constI13 (reg6 tmp) 0#6 (BitVec.ofNat 13 ck),
      encPhaseR .convert (reg6 tmp) (reg6 tmp) 0#6,
      encPhaseR .i64Or (reg6 dst) (reg6 dst) (reg6 tmp) ]
  have hEq : emitConst64 dst tmp sh v = hdr ++ mkC k4 ++ mkC k3 ++ mkC k2 ++ mkC k1 ++ mkC k0 := by
    simp [emitConst64, hdr, mkC, k5, k4, k3, k2, k1, k0]
  rw [hEq]
  let ws := pre ++ (hdr ++ mkC k4 ++ mkC k3 ++ mkC k2 ++ mkC k1 ++ mkC k0) ++ suf
  -- Execute 4-word header
  have hHdr : evalPhaseStream ws 4 s =
      { s with
        pc := pre.length + 4,
        regs32 := reg32Set (reg32Set s.regs32 sh (BitVec.ofNat 32 11)) dst (BitVec.ofNat 32 k5),
        regs64 := reg64Set (reg64Set s.regs64 sh (BitVec.ofNat 64 11)) dst (BitVec.ofNat 64 k5) } := by
    let sufH := mkC k4 ++ mkC k3 ++ mkC k2 ++ mkC k1 ++ mkC k0 ++ suf
    have hwsH : ws = pre ++ hdr ++ sufH := by
      simp [ws, sufH, List.append_assoc]
    have hlt : ∀ i < 4, pre.length + i < ws.length := by
      intro i hi; rw [hwsH]; simp [hdr]; omega
    have hw0 : ws.getD pre.length 0#32 = encPhaseI .constI13 (reg6 sh) 0#6 11#13 := by
      rw [hwsH]; simp [hdr]
    have hw1 : ws.getD (pre.length + 1) 0#32 = encPhaseR .convert (reg6 sh) (reg6 sh) 0#6 := by
      rw [hwsH]; simp [hdr]
    have hw2 : ws.getD (pre.length + 2) 0#32 = encPhaseI .constI13 (reg6 dst) 0#6 (BitVec.ofNat 13 k5) := by
      rw [hwsH]; simp [hdr]
    have hw3 : ws.getD (pre.length + 3) 0#32 = encPhaseR .convert (reg6 dst) (reg6 dst) 0#6 := by
      rw [hwsH]; simp [hdr]
    have h4 : (4 : Nat) = 1 + (1 + (1 + 1)) := rfl
    have hw0s : ws.getD s.pc 0#32 = encPhaseI .constI13 (reg6 sh) 0#6 11#13 := by rw [hpc]; exact hw0
    rw [h4, evalPhaseStream_add, evalPhaseStream_step ws s hnh hnt (by rw [hpc]; exact hlt 0 (by omega)) hw0s]
    rcases decodePhaseWord_encPhaseI .constI13 (reg6 sh) 0#6 11#13 with ⟨i0, hd0, hop0, hrd0, _, himm0⟩
    have hs11 : BitVec.signExtend 32 11#13 = BitVec.ofNat 32 11 := by decide
    have hst0 : stepPhaseWord (encPhaseI .constI13 (reg6 sh) 0#6 11#13) s =
        { s with pc := pre.length + 1, regs32 := reg32Set s.regs32 sh (BitVec.ofNat 32 11) } := by
      unfold stepPhaseWord; rw [hd0]; dsimp only
      simp [hop0, phaseInstStoreAllowed, PhaseOp.isStore, hrd0, himm0,
        reg6_toNat sh (by omega), hs11, hpc]
    rw [hst0, evalPhaseStream_add, evalPhaseStream_step ws _ (by exact hnh) (by exact hnt) (hlt 1 (by omega)) hw1]
    rcases decodePhaseWord_encPhaseR .convert (reg6 sh) (reg6 sh) 0#6 0#6 with ⟨i1, hd1, hop1, hrd1, hra1, _, _⟩
    have hz11 : (BitVec.ofNat 32 11).zeroExtend 64 = BitVec.ofNat 64 11 := by decide
    have hst1 : stepPhaseWord (encPhaseR .convert (reg6 sh) (reg6 sh) 0#6)
        { s with pc := pre.length + 1, regs32 := reg32Set s.regs32 sh (BitVec.ofNat 32 11) } =
        { s with pc := pre.length + 2, regs32 := reg32Set s.regs32 sh (BitVec.ofNat 32 11),
                 regs64 := reg64Set s.regs64 sh (BitVec.ofNat 64 11) } := by
      unfold stepPhaseWord; rw [hd1]; dsimp only
      simp [hop1, phaseInstStoreAllowed, PhaseOp.isStore, hrd1, hra1,
        reg6_toNat sh (by omega), reg32Get_set_same _ sh _ (by omega : sh < s.regs32.length), hz11]
    rw [hst1, evalPhaseStream_add]
    have hstep2 := evalPhaseStream_step ws
      { s with pc := pre.length + 2, regs32 := reg32Set s.regs32 sh (BitVec.ofNat 32 11),
               regs64 := reg64Set s.regs64 sh (BitVec.ofNat 64 11) }
      hnh hnt (hlt 2 (by omega)) hw2
    rw [hstep2]
    rcases decodePhaseWord_encPhaseI .constI13 (reg6 dst) 0#6 (BitVec.ofNat 13 k5) with ⟨i2, hd2, hop2, hrd2, _, himm2⟩
    have hst2 : stepPhaseWord (encPhaseI .constI13 (reg6 dst) 0#6 (BitVec.ofNat 13 k5))
        { s with pc := pre.length + 2, regs32 := reg32Set s.regs32 sh (BitVec.ofNat 32 11),
                 regs64 := reg64Set s.regs64 sh (BitVec.ofNat 64 11) } =
        { s with pc := pre.length + 3,
                 regs32 := reg32Set (reg32Set s.regs32 sh (BitVec.ofNat 32 11)) dst (BitVec.ofNat 32 k5),
                 regs64 := reg64Set s.regs64 sh (BitVec.ofNat 64 11) } := by
      unfold stepPhaseWord; rw [hd2]; dsimp only
      simp [hop2, phaseInstStoreAllowed, PhaseOp.isStore, hrd2, himm2,
        reg6_toNat dst (by omega), signExtend32_ofNat13_small k5 hk5Lt]
    rw [hst2, evalPhaseStream_step ws _ (by exact hnh) (by exact hnt) (hlt 3 (by omega)) hw3]
    rcases decodePhaseWord_encPhaseR .convert (reg6 dst) (reg6 dst) 0#6 0#6 with ⟨i3, hd3, hop3, hrd3, hra3, _, _⟩
    have hzk5 : (BitVec.ofNat 32 k5).zeroExtend 64 = BitVec.ofNat 64 k5 := by
      apply BitVec.eq_of_toNat_eq; simp [Nat.mod_eq_of_lt (by omega : k5 < 2 ^ 32), Nat.mod_eq_of_lt (by omega : k5 < 2 ^ 64)]
    unfold stepPhaseWord; rw [hd3]; dsimp only
    simp [hop3, phaseInstStoreAllowed, PhaseOp.isStore, hrd3, hra3,
      reg6_toNat dst (by omega),
      reg32Get_set_same (reg32Set s.regs32 sh (BitVec.ofNat 32 11)) dst (BitVec.ofNat 32 k5) (by rw [reg32Set_length]; omega),
      hzk5]
  -- Chain the 5 chunks cleanly via `emitConst64_chunk_sound`
  let s0 := evalPhaseStream ws 4 s
  have hStep : ∀ (p0 p1 : List (BitVec 32)) (ck : Nat) (hck : ck < 4096) (st : PhaseExecState) (acc : BitVec 64),
      ws = p0 ++ mkC ck ++ p1 →
      st.pc = p0.length → st.halted = false → st.trapped = false →
      st.regs32.length = 64 → st.regs64.length = 64 →
      reg64Get st.regs64 dst = acc → reg64Get st.regs64 sh = BitVec.ofNat 64 11 →
      (∀ r, r < dst → reg32Get st.regs32 r = reg32Get s.regs32 r ∧ reg64Get st.regs64 r = reg64Get s.regs64 r) →
      let st' := evalPhaseStream ws 4 st
      st'.pc = p0.length + 4 ∧ st'.halted = false ∧ st'.trapped = false ∧
      st'.regs32.length = 64 ∧ st'.regs64.length = 64 ∧
      reg64Get st'.regs64 dst = ((acc <<< 11) ||| BitVec.ofNat 64 ck) ∧
      reg64Get st'.regs64 sh = BitVec.ofNat 64 11 ∧
      (∀ r, r < dst → reg32Get st'.regs32 r = reg32Get s.regs32 r ∧ reg64Get st'.regs64 r = reg64Get s.regs64 r) := by
    intro p0 p1 ck hck st acc hwsEq hpc' hnh' hnt' hl32' hl64' hAcc' hSh' hPres'
    have hrun := emitConst64_chunk_sound p0 p1 dst tmp sh ck hck (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) st acc hpc' hnh' hnt' hl32' hl64' hAcc' hSh'
    dsimp only
    rw [hwsEq, hrun]
    refine ⟨rfl, hnh', hnt', by rw [reg32Set_length, hl32'], by rw [reg64Set_length, reg64Set_length, hl64'],
      ?_, ?_, ?_⟩
    · exact reg64Get_set_same _ dst _ (by rw [reg64Set_length]; omega)
    · rw [reg64Get_set_ne _ dst sh _ (by omega), reg64Get_set_ne _ tmp sh _ (by omega), hSh']
    · intro r hr
      refine ⟨?_, ?_⟩
      · rw [reg32Get_set_ne _ tmp r _ (by omega)]; exact (hPres' r hr).1
      · rw [reg64Get_set_ne _ dst r _ (by omega), reg64Get_set_ne _ tmp r _ (by omega)]; exact (hPres' r hr).2
  have hs0_pc : s0.pc = (pre ++ hdr).length := by simp [s0, hHdr, hdr]
  have hs0_nh : s0.halted = false := by simp [s0, hHdr, hnh]
  have hs0_nt : s0.trapped = false := by simp [s0, hHdr, hnt]
  have hs0_l32 : s0.regs32.length = 64 := by simp [s0, hHdr, reg32Set_length, hl32]
  have hs0_l64 : s0.regs64.length = 64 := by simp [s0, hHdr, reg64Set_length, hl64]
  have hs0_acc : reg64Get s0.regs64 dst = BitVec.ofNat 64 k5 := by
    simp only [s0, hHdr]; exact reg64Get_set_same _ dst _ (by rw [reg64Set_length]; omega)
  have hs0_sh : reg64Get s0.regs64 sh = BitVec.ofNat 64 11 := by
    simp only [s0, hHdr]
    rw [reg64Get_set_ne _ dst sh _ (by omega), reg64Get_set_same _ sh _ (by omega)]
  have hs0_pres : ∀ r, r < dst → reg32Get s0.regs32 r = reg32Get s.regs32 r ∧ reg64Get s0.regs64 r = reg64Get s.regs64 r := by
    intro r hr; simp only [s0, hHdr]
    exact ⟨by rw [reg32Get_set_ne _ dst r _ (by omega), reg32Get_set_ne _ sh r _ (by omega)],
           by rw [reg64Get_set_ne _ dst r _ (by omega), reg64Get_set_ne _ sh r _ (by omega)]⟩
  have h1 := hStep (pre ++ hdr) (mkC k3 ++ mkC k2 ++ mkC k1 ++ mkC k0 ++ suf) k4 hk4Lt s0 _
    (by simp [ws, List.append_assoc]) hs0_pc hs0_nh hs0_nt hs0_l32 hs0_l64 hs0_acc hs0_sh hs0_pres
  let s1 := evalPhaseStream ws 4 s0
  have h2 := hStep (pre ++ hdr ++ mkC k4) (mkC k2 ++ mkC k1 ++ mkC k0 ++ suf) k3 hk3Lt s1 _
    (by simp [ws, List.append_assoc]) (by have := h1.1; simp [s1, mkC] at this ⊢; omega) h1.2.1 h1.2.2.1 h1.2.2.2.1 h1.2.2.2.2.1
    h1.2.2.2.2.2.1 h1.2.2.2.2.2.2.1 h1.2.2.2.2.2.2.2
  let s2 := evalPhaseStream ws 4 s1
  have h3 := hStep (pre ++ hdr ++ mkC k4 ++ mkC k3) (mkC k1 ++ mkC k0 ++ suf) k2 hk2Lt s2 _
    (by simp [ws, List.append_assoc]) (by have := h2.1; simp [s2, mkC] at this ⊢; omega) h2.2.1 h2.2.2.1 h2.2.2.2.1 h2.2.2.2.2.1
    h2.2.2.2.2.2.1 h2.2.2.2.2.2.2.1 h2.2.2.2.2.2.2.2
  let s3 := evalPhaseStream ws 4 s2
  have h4 := hStep (pre ++ hdr ++ mkC k4 ++ mkC k3 ++ mkC k2) (mkC k0 ++ suf) k1 hk1Lt s3 _
    (by simp [ws, List.append_assoc]) (by have := h3.1; simp [s3, mkC] at this ⊢; omega) h3.2.1 h3.2.2.1 h3.2.2.2.1 h3.2.2.2.2.1
    h3.2.2.2.2.2.1 h3.2.2.2.2.2.2.1 h3.2.2.2.2.2.2.2
  let s4 := evalPhaseStream ws 4 s3
  have h5 := hStep (pre ++ hdr ++ mkC k4 ++ mkC k3 ++ mkC k2 ++ mkC k1) suf k0 hk0Lt s4 _
    (by simp [ws, List.append_assoc]) (by have := h4.1; simp [s4, mkC] at this ⊢; omega) h4.2.1 h4.2.2.1 h4.2.2.2.1 h4.2.2.2.2.1
    h4.2.2.2.2.2.1 h4.2.2.2.2.2.2.1 h4.2.2.2.2.2.2.2
  let s5 := evalPhaseStream ws 4 s4
  have hEq24 : evalPhaseStream ws 24 s = s5 := by
    have : (24 : Nat) = 4 + 4 + 4 + 4 + 4 + 4 := rfl
    rw [this, evalPhaseStream_add, evalPhaseStream_add, evalPhaseStream_add, evalPhaseStream_add, evalPhaseStream_add]
  refine ⟨s5, hEq24, ?_, h5.2.1, h5.2.2.1, h5.2.2.2.1, h5.2.2.2.2.1, ?_, h5.2.2.2.2.2.2.2⟩
  · have hpc5 := h5.1; simp [hdr, mkC] at hpc5; omega
  · have hrec := reconstruct_bv64 v
    dsimp only at hrec
    simpa [k5, k4, k3, k2, k1, k0] using h5.2.2.2.2.2.1.trans hrec

-- ============================================================================
-- Section 4: Compositional Stage 0 `Certifier.validatePhaseStream` Framework
-- ============================================================================

/-- Pure-Kernel compositional certification invariant for structured `PhaseIsa` segments:
    every word is modeled + store-allowed (non-Format-E), balanced relative to `baseDepth`,
    and every branch target emitted inside `seg` lands strictly in `[pc0, pc0 + seg.length)`. -/
def PhaseSegCert (seg : List (BitVec 32)) : Prop :=
  (∀ w ∈ seg, ∃ inst, decodePhaseWord w = some inst ∧ phaseOpModeled inst.op = true ∧
      phaseInstStoreAllowed inst = true ∧ inst.op.format ≠ .fmtE) ∧
  (∀ (total pc0 depth : Nat) (validPcs : List Nat) (targets : List Int) (tail : List (BitVec 32)),
    ∃ (validPcs' : List Nat) (targets' : List Int),
      (∀ p, p ∈ validPcs → p ∈ validPcs') ∧
      (∀ p, pc0 ≤ p → p < pc0 + seg.length → p ∈ validPcs') ∧
      (∀ t, t ∈ targets' → t ∈ targets ∨ (pc0 ≤ t ∧ t < pc0 + seg.length)) ∧
      validatePhaseStream.pass1 total pc0 false depth validPcs targets (seg ++ tail) =
      validatePhaseStream.pass1 total (pc0 + seg.length) false depth validPcs' targets' tail)

private theorem pass1_nil (total pc : Nat) (vp : List Nat) (tg : List Int) :
    validatePhaseStream.pass1 total pc false 0 vp tg [] =
      tg.all (fun t => t >= 0 && t.toNat < total && vp.contains t.toNat) := rfl

private theorem pass1_cons_valid (total pc depth : Nat) (vp : List Nat) (tg : List Int)
    (w : BitVec 32) (rest : List (BitVec 32)) (inst : PhaseInst)
    (hd : decodePhaseWord w = some inst)
    (hst : phaseInstStoreAllowed inst = true)
    (hNotE : (inst.op.format == .fmtE) = false) :
    validatePhaseStream.pass1 total pc false depth vp tg (w :: rest) =
      let (depthOk, depth', targets') :=
        match inst.op with
        | .block | .loop => (true, depth + 1, tg)
        | .ifOp =>
          let rel := ((w >>> 13).truncate 19).toNat
          (true, depth + 1, ((pc + rel + 1 : Nat) : Int) :: tg)
        | .elseOp =>
          let rel := inst.rel25.toNat
          (depth > 0, depth, ((pc + rel + 1 : Nat) : Int) :: tg)
        | .endOp => (depth > 0, depth - 1, tg)
        | .br | .brIf | .brIfZ =>
          let tgt : Int := (pc : Int) + signExt13Int inst.imm13
          (depth > 0, depth, tgt :: tg)
        | .brFar =>
          match rest with
          | w1 :: _ => (depth > 0, depth, (w1.toNat : Int) :: tg)
          | [] => (false, depth, tg)
        | .brTable =>
          match rest with
          | w1 :: _ => (depth > 0, depth, (w1.toNat : Int) :: tg)
          | [] => (false, depth, tg)
        | .nop | .trap | .mov | .select | .convert | .memCopyR | .memFillR
        | .i32Add | .i32Sub | .i32Mul | .i32DivS | .i32DivU | .i32RemS | .i32RemU | .i32And | .i32Or
        | .i32Xor | .i32Shl | .i32ShrS | .i32ShrU | .i32Unary | .i32Cmp
        | .i64Add | .i64Sub | .i64Mul | .i64DivS | .i64DivU | .i64RemS | .i64RemU | .i64And | .i64Or | .i64Xor
        | .i64Shl | .i64ShrS | .i64ShrU | .i64Cmp
        | .f32Add | .f32Sub | .f32Mul | .f32Div | .f32Min | .f32Max | .f32Unary | .f32Cmp
        | .f64Add | .f64Sub | .f64Mul | .f64Div
        | .f64Min | .f64Max | .f64Unary | .f64Cmp
        | .v128F32x4Add | .v128F32x4Sub | .v128F32x4Mul | .v128F32x4Div
        | .v128F32x4Misc | .v128I32x4Bit | .v128Lane
        | .q32Alu | .motorOp | .vec3Op | .strictMath | .hashPrng
        | .constI13 | .constPool | .i32Addi | .i32Andi | .i32Ori | .i32Xori
        | .i32Shli | .i32ShriS | .i32ShriU | .i32CmpiEq | .i32CmpiLtS | .i32CmpiLtU
        | .scratchAlloc | .scratchReset | .fluxRef | .regionSize
        | .ldU8 | .ldI8 | .ldU16 | .ldI16 | .ld32 | .ld64 | .ld128
        | .st8 | .st16 | .st32 | .st64 | .st128 | .ldIdx | .stIdx
        | .retOp | .call | .callIndirect | .tailCall | .tailCallIndirect
        | .capSimOp | .capFluxOp | .capGraphSpatialOp | .capIoOp
        | .const64 | .constV128 | .ldWide | .stWide | .graphPassDesc | .opExt =>
          (true, depth, tg)
      if !depthOk then false
      else validatePhaseStream.pass1 total (pc + 1) false depth' (pc :: vp) targets' rest := by
  have hstep : validatePhaseStream.pass1 total pc false depth vp tg (w :: rest) =
      if false then validatePhaseStream.pass1 total (pc + 1) false depth vp tg rest
      else match decodePhaseWord w with
      | none => false
      | some i =>
        if !phaseInstStoreAllowed i then false
        else
          let isWide := i.op.format == .fmtE
          if isWide && rest.isEmpty then false
          else
            let validPcs' := pc :: vp
            let (depthOk, depth', targets') :=
              match i.op with
              | .block | .loop => (true, depth + 1, tg)
              | .ifOp =>
                let rel := ((w >>> 13).truncate 19).toNat
                (true, depth + 1, ((pc + rel + 1 : Nat) : Int) :: tg)
              | .elseOp =>
                let rel := i.rel25.toNat
                (depth > 0, depth, ((pc + rel + 1 : Nat) : Int) :: tg)
              | .endOp => (depth > 0, depth - 1, tg)
              | .br | .brIf | .brIfZ =>
                let tgt : Int := (pc : Int) + signExt13Int i.imm13
                (depth > 0, depth, tgt :: tg)
              | .brFar =>
                match rest with
                | w1 :: _ => (depth > 0, depth, (w1.toNat : Int) :: tg)
                | [] => (false, depth, tg)
              | .brTable =>
                match rest with
                | w1 :: _ => (depth > 0, depth, (w1.toNat : Int) :: tg)
                | [] => (false, depth, tg)
              | .nop | .trap | .mov | .select | .convert | .memCopyR | .memFillR
              | .i32Add | .i32Sub | .i32Mul | .i32DivS | .i32DivU | .i32RemS | .i32RemU | .i32And | .i32Or
              | .i32Xor | .i32Shl | .i32ShrS | .i32ShrU | .i32Unary | .i32Cmp
              | .i64Add | .i64Sub | .i64Mul | .i64DivS | .i64DivU | .i64RemS | .i64RemU | .i64And | .i64Or | .i64Xor
              | .i64Shl | .i64ShrS | .i64ShrU | .i64Cmp
              | .f32Add | .f32Sub | .f32Mul | .f32Div | .f32Min | .f32Max | .f32Unary | .f32Cmp
              | .f64Add | .f64Sub | .f64Mul | .f64Div
              | .f64Min | .f64Max | .f64Unary | .f64Cmp
              | .v128F32x4Add | .v128F32x4Sub | .v128F32x4Mul | .v128F32x4Div
              | .v128F32x4Misc | .v128I32x4Bit | .v128Lane
              | .q32Alu | .motorOp | .vec3Op | .strictMath | .hashPrng
              | .constI13 | .constPool | .i32Addi | .i32Andi | .i32Ori | .i32Xori
              | .i32Shli | .i32ShriS | .i32ShriU | .i32CmpiEq | .i32CmpiLtS | .i32CmpiLtU
              | .scratchAlloc | .scratchReset | .fluxRef | .regionSize
              | .ldU8 | .ldI8 | .ldU16 | .ldI16 | .ld32 | .ld64 | .ld128
              | .st8 | .st16 | .st32 | .st64 | .st128 | .ldIdx | .stIdx
              | .retOp | .call | .callIndirect | .tailCall | .tailCallIndirect
              | .capSimOp | .capFluxOp | .capGraphSpatialOp | .capIoOp
              | .const64 | .constV128 | .ldWide | .stWide | .graphPassDesc | .opExt =>
                (true, depth, tg)
            if !depthOk then false
            else validatePhaseStream.pass1 total (pc + 1) isWide depth' validPcs' targets' rest := rfl
  rw [hstep]
  simp only [Bool.false_eq_true, ↓reduceIte, hd, hst, Bool.not_true, hNotE, Bool.false_and]

theorem phaseWordsValid_of_segCert (words : List (BitVec 32)) (maxW : Nat)
    (hne : (!words.isEmpty) = true) (hlen : words.length ≤ maxW) (hc : PhaseSegCert words) :
    phaseWordsValid words maxW = true := by
  unfold phaseWordsValid
  simp only [Bool.and_eq_true, hne, true_and]
  refine ⟨?_, ?_⟩
  · unfold validatePhaseStream
    have hnotlt : ¬(words.length > maxW) := by omega
    simp only [hnotlt, ↓reduceIte]
    have hpass := hc.2 words.length 0 0 [] [] []
    rcases hpass with ⟨vp', tg', _, hInRange, hTg, hEq⟩
    rw [List.append_nil] at hEq
    rw [hEq, pass1_nil, List.all_eq_true]
    intro t ht
    rcases hTg t ht with hNil | ⟨hLo, hHi⟩
    · cases hNil
    · simp only [Bool.and_eq_true, decide_eq_true_eq]
      refine ⟨⟨by omega, by omega⟩, ?_⟩
      exact List.elem_eq_true_of_mem (hInRange t.toNat (by omega) (by omega))
  · rw [List.all_eq_true]
    intro w hw
    rcases hc.1 w hw with ⟨inst, hd, hm, hst, _⟩
    simp [hd, hm, hst]

private theorem phaseOp_isStore_false_of_modeled (op : PhaseOp) (hm : phaseOpModeled op = true) :
    op.isStore = false := by
  cases op <;> first | rfl | cases hm

private theorem phaseOp_format_beq_fmtE_false (op : PhaseOp) (hm : phaseOpModeled op = true) :
    (op.format == .fmtE) = false := by
  cases op <;> first | rfl | cases hm

private theorem phaseOp_format_ne_fmtE_of_modeled (op : PhaseOp) (hm : phaseOpModeled op = true) :
    op.format ≠ .fmtE := by
  have hb := phaseOp_format_beq_fmtE_false op hm
  intro h; rw [h] at hb; cases hb

private theorem pass1_cons_nonCtrl (total pc depth : Nat) (vp : List Nat) (tg : List Int)
    (w : BitVec 32) (rest : List (BitVec 32)) (inst : PhaseInst)
    (hd : decodePhaseWord w = some inst)
    (hm : phaseOpModeled inst.op = true)
    (hst : phaseInstStoreAllowed inst = true)
    (hnonCtrl : inst.op ≠ .block ∧ inst.op ≠ .loop ∧ inst.op ≠ .ifOp ∧ inst.op ≠ .elseOp ∧
                inst.op ≠ .endOp ∧ inst.op ≠ .br ∧ inst.op ≠ .brIf ∧ inst.op ≠ .brIfZ) :
    validatePhaseStream.pass1 total pc false depth vp tg (w :: rest) =
      validatePhaseStream.pass1 total (pc + 1) false depth (pc :: vp) tg rest := by
  have hWideF : (inst.op.format == .fmtE) = false := phaseOp_format_beq_fmtE_false inst.op hm
  rw [pass1_cons_valid total pc depth vp tg w rest inst hd hst hWideF]
  rcases inst with ⟨op, rd, ra, rb, rc, imm13, reg, uoff11, scale, rel25⟩
  dsimp only at hm hnonCtrl ⊢
  rcases hnonCtrl with ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
  cases op <;> first
    | exact absurd hm Bool.false_ne_true
    | exact absurd rfl h1
    | exact absurd rfl h2
    | exact absurd rfl h3
    | exact absurd rfl h4
    | exact absurd rfl h5
    | exact absurd rfl h6
    | exact absurd rfl h7
    | exact absurd rfl h8
    | (dsimp only; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte])

/-- Any single non-branching modeled `PhaseOp` word satisfies `PhaseSegCert [w]`. -/
theorem phaseSegCert_single (w : BitVec 32) (inst : PhaseInst)
    (hd : decodePhaseWord w = some inst)
    (hm : phaseOpModeled inst.op = true)
    (hst : phaseInstStoreAllowed inst = true)
    (hnonCtrl : inst.op ≠ .block ∧ inst.op ≠ .loop ∧ inst.op ≠ .ifOp ∧ inst.op ≠ .elseOp ∧
                inst.op ≠ .endOp ∧ inst.op ≠ .br ∧ inst.op ≠ .brIf ∧ inst.op ≠ .brIfZ) :
    PhaseSegCert [w] := by
  have hNotE : inst.op.format ≠ .fmtE := phaseOp_format_ne_fmtE_of_modeled inst.op hm
  refine ⟨?_, ?_⟩
  · intro w' hw'; simp at hw'; subst hw'; exact ⟨inst, hd, hm, hst, hNotE⟩
  · intro total pc0 depth validPcs targets tail
    refine ⟨pc0 :: validPcs, targets,
      fun p hp => List.mem_cons_of_mem pc0 hp,
      fun p h1 h2 => by have : p = pc0 := by simp at h2; omega
                        subst this; exact List.mem_cons_self ..,
      fun t ht => Or.inl ht, ?_⟩
    rw [List.singleton_append, List.length_singleton]
    exact pass1_cons_nonCtrl total pc0 depth validPcs targets w tail inst hd hm hst hnonCtrl

theorem phaseSegCert_nil : PhaseSegCert [] := by
  refine ⟨fun _ h => (by cases h), ?_⟩
  intro total pc0 depth validPcs targets tail
  refine ⟨validPcs, targets, fun _ h => h, ?_, fun _ h => Or.inl h, by simp⟩
  intro p h1 h2; simp at h2; omega

theorem phaseSegCert_append {s1 s2 : List (BitVec 32)} (h1 : PhaseSegCert s1) (h2 : PhaseSegCert s2) :
    PhaseSegCert (s1 ++ s2) := by
  refine ⟨?_, ?_⟩
  · intro w hw
    rcases List.mem_append.mp hw with hw1 | hw2
    · exact h1.1 w hw1
    · exact h2.1 w hw2
  · intro total pc0 depth validPcs targets tail
    rcases h1.2 total pc0 depth validPcs targets (s2 ++ tail) with ⟨vp1, tg1, hvp1a, hvp1b, htg1, heq1⟩
    rcases h2.2 total (pc0 + s1.length) depth vp1 tg1 tail with ⟨vp2, tg2, hvp2a, hvp2b, htg2, heq2⟩
    refine ⟨vp2, tg2, fun p hp => hvp2a p (hvp1a p hp), ?_, ?_, ?_⟩
    · intro p hlo hhi
      simp only [List.length_append] at hhi
      by_cases hlt : p < pc0 + s1.length
      · exact hvp2a p (hvp1b p hlo hlt)
      · exact hvp2b p (by omega) (by omega)
    · intro t ht
      rcases htg2 t ht with ht1 | ⟨hlo2, hhi2⟩
      · rcases htg1 t ht1 with ht0 | ⟨hlo1, hhi1⟩
        · exact Or.inl ht0
        · exact Or.inr ⟨hlo1, by simp only [List.length_append]; omega⟩
      · exact Or.inr ⟨by omega, by simp only [List.length_append]; omega⟩
    · rw [List.append_assoc, heq1, heq2, List.length_append, Nat.add_assoc]

/-- Balanced structured `ifOp rd (tw.length + 1) ++ tw ++ elseOp ew.length ++ ew ++ endOp`
    satisfies `PhaseSegCert` whenever `tw` and `ew` do and jump offsets fit in 19/25 bits! -/
theorem phaseSegCert_ifElse {rd : BitVec 6} {tw ew : List (BitVec 32)}
    (htw : PhaseSegCert tw) (hew : PhaseSegCert ew)
    (hTlen : tw.length + 1 < 2 ^ 19) (hElen : ew.length < 2 ^ 25) :
    PhaseSegCert ([encPhaseIf rd (BitVec.ofNat 19 (tw.length + 1))] ++ tw ++
                  [encPhaseElse (BitVec.ofNat 25 ew.length)] ++ ew ++
                  [encPhaseR .endOp 0#6 0#6 0#6]) := by
  let wIf := encPhaseIf rd (BitVec.ofNat 19 (tw.length + 1))
  let wElse := encPhaseElse (BitVec.ofNat 25 ew.length)
  let wEnd := encPhaseR .endOp 0#6 0#6 0#6
  rcases decodePhaseWord_encPhaseIf rd (BitVec.ofNat 19 (tw.length + 1)) with ⟨iIf, hdIf, hopIf, _, hrelIf⟩
  rcases decodePhaseWord_encPhaseElse (BitVec.ofNat 25 ew.length) with ⟨iElse, hdElse, hopElse, hrelElse⟩
  rcases decodePhaseWord_encPhaseR .endOp 0#6 0#6 0#6 0#6 with ⟨iEnd, hdEnd, hopEnd, _, _, _, _⟩
  refine ⟨?_, ?_⟩
  · intro w hw
    simp only [List.mem_append, List.mem_singleton] at hw
    rcases hw with (((h1 | h2) | h3) | h4) | h5
    · subst h1; exact ⟨iIf, hdIf, by simp [hopIf, phaseOpModeled], by simp [phaseInstStoreAllowed, hopIf, PhaseOp.isStore], by simp [hopIf, PhaseOp.format]⟩
    · exact htw.1 w h2
    · subst h3; exact ⟨iElse, hdElse, by simp [hopElse, phaseOpModeled], by simp [phaseInstStoreAllowed, hopElse, PhaseOp.isStore], by simp [hopElse, PhaseOp.format]⟩
    · exact hew.1 w h4
    · subst h5; exact ⟨iEnd, hdEnd, by simp [hopEnd, phaseOpModeled], by simp [phaseInstStoreAllowed, hopEnd, PhaseOp.isStore], by simp [hopEnd, PhaseOp.format]⟩
  · intro total pc0 depth validPcs targets tail
    let tIf : Int := ((pc0 + (tw.length + 1) + 1 : Nat) : Int)
    let tElse : Int := ((pc0 + 1 + tw.length + ew.length + 1 : Nat) : Int)
    rcases htw.2 total (pc0 + 1) (depth + 1) (pc0 :: validPcs) (tIf :: targets)
      (wElse :: (ew ++ wEnd :: tail)) with ⟨vp1, tg1, hvp1a, hvp1b, htg1, heq1⟩
    rcases hew.2 total (pc0 + 1 + tw.length + 1) (depth + 1) ((pc0 + 1 + tw.length) :: vp1) (tElse :: tg1)
      (wEnd :: tail) with ⟨vp2, tg2, hvp2a, hvp2b, htg2, heq2⟩
    refine ⟨(pc0 + 1 + tw.length + 1 + ew.length) :: vp2, tg2, ?_, ?_, ?_, ?_⟩
    · intro p hp; exact List.mem_cons_of_mem _ (hvp2a p (List.mem_cons_of_mem _ (hvp1a p (List.mem_cons_of_mem _ hp))))
    · intro p hlo hhi
      simp only [List.length_append, List.length_singleton] at hhi
      by_cases h0 : p = pc0
      · subst h0; exact List.mem_cons_of_mem _ (hvp2a _ (List.mem_cons_of_mem _ (hvp1a _ (List.mem_cons_self ..))))
      · by_cases h1 : p < pc0 + 1 + tw.length
        · exact List.mem_cons_of_mem _ (hvp2a p (List.mem_cons_of_mem _ (hvp1b p (by omega) h1)))
        · by_cases h2 : p = pc0 + 1 + tw.length
          · subst h2; exact List.mem_cons_of_mem _ (hvp2a _ (List.mem_cons_self ..))
          · by_cases h3 : p < pc0 + 1 + tw.length + 1 + ew.length
            · exact List.mem_cons_of_mem _ (hvp2b p (by omega) h3)
            · have : p = pc0 + 1 + tw.length + 1 + ew.length := by omega
              subst this; exact List.mem_cons_self ..
    · intro t ht
      have hLenEq : ([wIf] ++ tw ++ [wElse] ++ ew ++ [wEnd]).length = 1 + tw.length + 1 + ew.length + 1 := by
        simp [List.length_append]; omega
      rw [hLenEq]
      rcases htg2 t ht with ht1 | ⟨hlo2, hhi2⟩
      · rcases List.mem_cons.mp ht1 with rfl | ht1'
        · exact Or.inr ⟨by simp [tElse]; omega, by simp [tElse]; omega⟩
        · rcases htg1 t ht1' with ht0 | ⟨hlo1, hhi1⟩
          · rcases List.mem_cons.mp ht0 with rfl | ht0'
            · exact Or.inr ⟨by simp [tIf]; omega, by simp [tIf]; omega⟩
            · exact Or.inl ht0'
          · exact Or.inr ⟨by omega, by omega⟩
      · exact Or.inr ⟨by omega, by omega⟩
    · have hReassoc : ([wIf] ++ tw ++ [wElse] ++ ew ++ [wEnd]) ++ tail =
          wIf :: (tw ++ (wElse :: (ew ++ (wEnd :: tail)))) := by simp [List.append_assoc]
      rw [hReassoc]
      -- Step 1: `wIf`
      have hRelIfNat : ((wIf >>> 13).truncate 19).toNat = tw.length + 1 := by
        rw [hrelIf, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hTlen]
      rw [pass1_cons_valid total pc0 depth validPcs targets wIf _ iIf hdIf
          (by simp [phaseInstStoreAllowed, hopIf, PhaseOp.isStore]) (by simp [hopIf, PhaseOp.format]; rfl)]
      simp only [hopIf, hRelIfNat, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      -- Step 2: `tw`
      change validatePhaseStream.pass1 total (pc0 + 1) false (depth + 1) (pc0 :: validPcs) (tIf :: targets)
        (tw ++ (wElse :: (ew ++ (wEnd :: tail)))) = _
      rw [heq1]
      -- Step 3: `wElse`
      have hDepGt : decide (depth + 1 > 0) = true := decide_eq_true (by omega)
      have hRelElseNat : iElse.rel25.toNat = ew.length := by
        rw [hrelElse, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hElen]
      rw [pass1_cons_valid total (pc0 + 1 + tw.length) (depth + 1) vp1 tg1 wElse _ iElse hdElse
          (by simp [phaseInstStoreAllowed, hopElse, PhaseOp.isStore]) (by simp [hopElse, PhaseOp.format]; rfl)]
      simp only [hopElse, hDepGt, hRelElseNat, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      -- Step 4: `ew`
      change validatePhaseStream.pass1 total (pc0 + 1 + tw.length + 1) false (depth + 1)
        ((pc0 + 1 + tw.length) :: vp1) (tElse :: tg1) (ew ++ (wEnd :: tail)) = _
      rw [heq2]
      -- Step 5: `wEnd`
      rw [pass1_cons_valid total (pc0 + 1 + tw.length + 1 + ew.length) (depth + 1) vp2 tg2 wEnd _ iEnd hdEnd
          (by simp [phaseInstStoreAllowed, hopEnd, PhaseOp.isStore]) (by simp [hopEnd, PhaseOp.format]; rfl)]
      simp only [hopEnd, hDepGt, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Nat.add_sub_cancel]
      have hPcEnd : pc0 + 1 + tw.length + 1 + ew.length + 1 =
          pc0 + ([wIf] ++ tw ++ [wElse] ++ ew ++ [wEnd]).length := by
        simp [List.length_append]; omega
      rw [hPcEnd]

/-- Balanced structured `while` loop `[loop] ++ cw ++ [ifOp rd (bw.length + 1)] ++ bw ++
    [br (-backOff), endOp, endOp]` satisfies `PhaseSegCert`! -/
theorem phaseSegCert_while {rd : BitVec 6} {cw bw : List (BitVec 32)}
    (hcw : PhaseSegCert cw) (hbw : PhaseSegCert bw)
    (hcwPos : 1 ≤ cw.length) (hBlen : bw.length + 1 < 2 ^ 19)
    (hBack : cw.length + 1 + bw.length ≤ 4096) :
    let backOff := cw.length + 1 + bw.length
    PhaseSegCert ([encPhaseR .loop 0#6 0#6 0#6] ++ cw ++
                  [encPhaseIf rd (BitVec.ofNat 19 (bw.length + 1))] ++ bw ++
                  [encPhaseBr .br 0#6 (BitVec.ofInt 13 (-(backOff : Int))),
                   encPhaseR .endOp 0#6 0#6 0#6,
                   encPhaseR .endOp 0#6 0#6 0#6]) := by
  intro backOff
  let wLoop := encPhaseR .loop 0#6 0#6 0#6
  let wIf := encPhaseIf rd (BitVec.ofNat 19 (bw.length + 1))
  let wBr := encPhaseBr .br 0#6 (BitVec.ofInt 13 (-(backOff : Int)))
  let wEnd := encPhaseR .endOp 0#6 0#6 0#6
  rcases decodePhaseWord_encPhaseR .loop 0#6 0#6 0#6 0#6 with ⟨iLoop, hdLoop, hopLoop, _, _, _, _⟩
  rcases decodePhaseWord_encPhaseIf rd (BitVec.ofNat 19 (bw.length + 1)) with ⟨iIf, hdIf, hopIf, _, hrelIf⟩
  rcases decodePhaseWord_encPhaseBr .br 0#6 (BitVec.ofInt 13 (-(backOff : Int))) with ⟨iBr, hdBr, hopBr, _, himmBr⟩
  rcases decodePhaseWord_encPhaseR .endOp 0#6 0#6 0#6 0#6 with ⟨iEnd, hdEnd, hopEnd, _, _, _, _⟩
  refine ⟨?_, ?_⟩
  · intro w hw
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with (((h1 | h2) | h3) | h4) | (h5 | h6 | h7)
    · subst h1; exact ⟨iLoop, hdLoop, by simp [hopLoop, phaseOpModeled], by simp [phaseInstStoreAllowed, hopLoop, PhaseOp.isStore], by simp [hopLoop, PhaseOp.format]⟩
    · exact hcw.1 w h2
    · subst h3; exact ⟨iIf, hdIf, by simp [hopIf, phaseOpModeled], by simp [phaseInstStoreAllowed, hopIf, PhaseOp.isStore], by simp [hopIf, PhaseOp.format]⟩
    · exact hbw.1 w h4
    · subst h5; exact ⟨iBr, hdBr, by simp [hopBr, phaseOpModeled], by simp [phaseInstStoreAllowed, hopBr, PhaseOp.isStore], by simp [hopBr, PhaseOp.format]⟩
    · subst h6; exact ⟨iEnd, hdEnd, by simp [hopEnd, phaseOpModeled], by simp [phaseInstStoreAllowed, hopEnd, PhaseOp.isStore], by simp [hopEnd, PhaseOp.format]⟩
    · subst h7; exact ⟨iEnd, hdEnd, by simp [hopEnd, phaseOpModeled], by simp [phaseInstStoreAllowed, hopEnd, PhaseOp.isStore], by simp [hopEnd, PhaseOp.format]⟩
  · intro total pc0 depth validPcs targets tail
    let tIf : Int := ((pc0 + 1 + cw.length + (bw.length + 1) + 1 : Nat) : Int)
    let pcBr : Nat := pc0 + 1 + cw.length + 1 + bw.length
    let tBr : Int := (pcBr : Int) + signExt13Int (BitVec.ofInt 13 (-(backOff : Int)))
    rcases hcw.2 total (pc0 + 1) (depth + 1) (pc0 :: validPcs) targets
      (wIf :: (bw ++ wBr :: wEnd :: wEnd :: tail)) with ⟨vp1, tg1, hvp1a, hvp1b, htg1, heq1⟩
    rcases hbw.2 total (pc0 + 1 + cw.length + 1) (depth + 2) ((pc0 + 1 + cw.length) :: vp1) (tIf :: tg1)
      (wBr :: wEnd :: wEnd :: tail) with ⟨vp2, tg2, hvp2a, hvp2b, htg2, heq2⟩
    refine ⟨(pcBr + 2) :: (pcBr + 1) :: pcBr :: vp2, tBr :: tg2, ?_, ?_, ?_, ?_⟩
    · intro p hp
      exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (hvp2a p (List.mem_cons_of_mem _ (hvp1a p (List.mem_cons_of_mem _ hp))))))
    · intro p hlo hhi
      simp only [List.length_append, List.length_cons, List.length_nil] at hhi
      by_cases h0 : p = pc0
      · subst h0; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          (hvp2a _ (List.mem_cons_of_mem _ (hvp1a _ (List.mem_cons_self ..))))))
      · by_cases h1 : p < pc0 + 1 + cw.length
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
            (hvp2a p (List.mem_cons_of_mem _ (hvp1b p (by omega) h1)))))
        · by_cases h2 : p = pc0 + 1 + cw.length
          · subst h2; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
              (hvp2a _ (List.mem_cons_self ..))))
          · by_cases h3 : p < pcBr
            · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                (hvp2b p (by omega) h3)))
            · by_cases h4 : p = pcBr
              · subst h4; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
              · by_cases h5 : p = pcBr + 1
                · subst h5; exact List.mem_cons_of_mem _ (List.mem_cons_self ..)
                · have : p = pcBr + 2 := by omega
                  subst this; exact List.mem_cons_self ..
    · intro t ht
      have hLenEq : ([wLoop] ++ cw ++ [wIf] ++ bw ++ [wBr, wEnd, wEnd]).length = 1 + cw.length + 1 + bw.length + 3 := by
        simp [List.length_append]; omega
      rw [hLenEq]
      have hSext : signExt13Int (BitVec.ofInt 13 (-(backOff : Int))) = -(backOff : Int) :=
        signExt13Int_ofInt13_neg backOff (by omega) hBack
      have htBrEq : tBr = (pc0 + 1 : Int) := by
        change (pcBr : Int) + signExt13Int (BitVec.ofInt 13 (-(backOff : Int))) = (pc0 + 1 : Int)
        rw [hSext]; simp only [pcBr, backOff]; omega
      rcases List.mem_cons.mp ht with rfl | ht2
      · exact Or.inr ⟨by rw [htBrEq]; omega, by rw [htBrEq]; omega⟩
      · rcases htg2 t ht2 with ht1 | ⟨hlo2, hhi2⟩
        · rcases List.mem_cons.mp ht1 with rfl | ht1'
          · exact Or.inr ⟨by simp [tIf]; omega, by simp [tIf]; omega⟩
          · rcases htg1 t ht1' with ht0 | ⟨hlo1, hhi1⟩
            · exact Or.inl ht0
            · exact Or.inr ⟨by omega, by omega⟩
        · exact Or.inr ⟨by omega, by omega⟩
    · have hReassoc : ([wLoop] ++ cw ++ [wIf] ++ bw ++ [wBr, wEnd, wEnd]) ++ tail =
          wLoop :: (cw ++ (wIf :: (bw ++ (wBr :: wEnd :: wEnd :: tail)))) := by simp [List.append_assoc]
      rw [hReassoc]
      -- Step 1: `wLoop`
      rw [pass1_cons_valid total pc0 depth validPcs targets wLoop _ iLoop hdLoop
          (by simp [phaseInstStoreAllowed, hopLoop, PhaseOp.isStore]) (by simp [hopLoop, PhaseOp.format]; rfl)]
      simp only [hopLoop, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      -- Step 2: `cw`
      rw [heq1]
      -- Step 3: `wIf`
      have hRelIfNat : ((wIf >>> 13).truncate 19).toNat = bw.length + 1 := by
        rw [hrelIf, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hBlen]
      rw [pass1_cons_valid total (pc0 + 1 + cw.length) (depth + 1) vp1 tg1 wIf _ iIf hdIf
          (by simp [phaseInstStoreAllowed, hopIf, PhaseOp.isStore]) (by simp [hopIf, PhaseOp.format]; rfl)]
      simp only [hopIf, hRelIfNat, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      -- Step 4: `bw`
      change validatePhaseStream.pass1 total (pc0 + 1 + cw.length + 1) false (depth + 2)
        ((pc0 + 1 + cw.length) :: vp1) (tIf :: tg1) (bw ++ (wBr :: wEnd :: wEnd :: tail)) = _
      rw [heq2]
      -- Step 5: `wBr`
      have hD2 : decide (depth + 2 > 0) = true := decide_eq_true (by omega)
      have hD1 : decide (depth + 1 > 0) = true := decide_eq_true (by omega)
      have hPcBr : pc0 + 1 + cw.length + 1 + bw.length = pcBr := rfl
      rw [hPcBr]
      rw [pass1_cons_valid total pcBr (depth + 2) vp2 tg2 wBr _ iBr hdBr
          (by simp [phaseInstStoreAllowed, hopBr, PhaseOp.isStore]) (by simp [hopBr, PhaseOp.format]; rfl)]
      simp only [hopBr, himmBr, hD2, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      -- Step 6: `wEnd`
      rw [pass1_cons_valid total (pcBr + 1) (depth + 2) (pcBr :: vp2) (tBr :: tg2) wEnd _ iEnd hdEnd
          (by simp [phaseInstStoreAllowed, hopEnd, PhaseOp.isStore]) (by simp [hopEnd, PhaseOp.format]; rfl)]
      have hSub1 : depth + 2 - 1 = depth + 1 := by omega
      simp only [hopEnd, hD2, hSub1, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      -- Step 7: `wEnd`
      rw [pass1_cons_valid total (pcBr + 2) (depth + 1) ((pcBr + 1) :: pcBr :: vp2) (tBr :: tg2) wEnd _ iEnd hdEnd
          (by simp [phaseInstStoreAllowed, hopEnd, PhaseOp.isStore]) (by simp [hopEnd, PhaseOp.format]; rfl)]
      simp only [hopEnd, hD1, Nat.add_sub_cancel, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      have hPcEnd : pcBr + 3 = pc0 + ([wLoop] ++ cw ++ [wIf] ++ bw ++ [wBr, wEnd, wEnd]).length := by
        simp [pcBr, List.length_append]; omega
      rw [hPcEnd]

theorem phaseSegCert_encPhaseI (op : PhaseOp) (rd ra : BitVec 6) (imm : BitVec 13)
    (hm : phaseOpModeled op = true)
    (hnc : op ≠ .block ∧ op ≠ .loop ∧ op ≠ .ifOp ∧ op ≠ .elseOp ∧ op ≠ .endOp ∧ op ≠ .br ∧ op ≠ .brIf ∧ op ≠ .brIfZ) :
    PhaseSegCert [encPhaseI op rd ra imm] := by
  rcases decodePhaseWord_encPhaseI op rd ra imm with ⟨i, hd, hop, _, _, _⟩
  exact phaseSegCert_single (encPhaseI op rd ra imm) i hd (by rw [hop]; exact hm)
    (by simp [phaseInstStoreAllowed, hop, phaseOp_isStore_false_of_modeled op hm])
    (by rw [hop]; exact hnc)

theorem phaseSegCert_encPhaseR (op : PhaseOp) (rd ra rb : BitVec 6)
    (hm : phaseOpModeled op = true)
    (hnc : op ≠ .block ∧ op ≠ .loop ∧ op ≠ .ifOp ∧ op ≠ .elseOp ∧ op ≠ .endOp ∧ op ≠ .br ∧ op ≠ .brIf ∧ op ≠ .brIfZ) :
    PhaseSegCert [encPhaseR op rd ra rb] := by
  rcases decodePhaseWord_encPhaseR op rd ra rb 0#6 with ⟨i, hd, hop, _, _, _, _⟩
  exact phaseSegCert_single (encPhaseR op rd ra rb) i hd (by rw [hop]; exact hm)
    (by simp [phaseInstStoreAllowed, hop, phaseOp_isStore_false_of_modeled op hm])
    (by rw [hop]; exact hnc)

theorem phaseSegCert_emitConst32 (dst : Nat) (v : BitVec 32) :
    PhaseSegCert (emitConst32 dst v) := by
  unfold emitConst32
  have h1 := phaseSegCert_encPhaseI .constI13 (reg6 dst) 0#6 (BitVec.ofNat 13 ((v >>> 22).toNat &&& 0x3FF)) rfl (by decide)
  have h2 := phaseSegCert_encPhaseI .i32Shli (reg6 dst) (reg6 dst) 11#13 rfl (by decide)
  have h3 := phaseSegCert_encPhaseI .i32Ori (reg6 dst) (reg6 dst) (BitVec.ofNat 13 ((v >>> 11).toNat &&& 0x7FF)) rfl (by decide)
  have h4 := phaseSegCert_encPhaseI .i32Shli (reg6 dst) (reg6 dst) 11#13 rfl (by decide)
  have h5 := phaseSegCert_encPhaseI .i32Ori (reg6 dst) (reg6 dst) (BitVec.ofNat 13 (v.toNat &&& 0x7FF)) rfl (by decide)
  simpa [List.append_assoc] using
    phaseSegCert_append h1 (phaseSegCert_append h2 (phaseSegCert_append h3 (phaseSegCert_append h4 h5)))

theorem phaseSegCert_emitConst64 (dst tmp sh : Nat) (v : BitVec 64) :
    PhaseSegCert (emitConst64 dst tmp sh v) := by
  have hStep : ∀ ck : BitVec 13, PhaseSegCert
      [ encPhaseR .i64Shl (reg6 dst) (reg6 dst) (reg6 sh),
        encPhaseI .constI13 (reg6 tmp) 0#6 ck,
        encPhaseR .convert (reg6 tmp) (reg6 tmp) 0#6,
        encPhaseR .i64Or (reg6 dst) (reg6 dst) (reg6 tmp) ] := by
    intro ck
    simpa [List.append_assoc] using
      phaseSegCert_append (phaseSegCert_encPhaseR .i64Shl (reg6 dst) (reg6 dst) (reg6 sh) rfl (by decide))
        (phaseSegCert_append (phaseSegCert_encPhaseI .constI13 (reg6 tmp) 0#6 ck rfl (by decide))
          (phaseSegCert_append (phaseSegCert_encPhaseR .convert (reg6 tmp) (reg6 tmp) 0#6 rfl (by decide))
            (phaseSegCert_encPhaseR .i64Or (reg6 dst) (reg6 dst) (reg6 tmp) rfl (by decide))))
  unfold emitConst64
  have hHdr : PhaseSegCert
      [ encPhaseI .constI13 (reg6 sh) 0#6 11#13,
        encPhaseR .convert (reg6 sh) (reg6 sh) 0#6,
        encPhaseI .constI13 (reg6 dst) 0#6 (BitVec.ofNat 13 ((v >>> 55).toNat &&& 0x1FF)),
        encPhaseR .convert (reg6 dst) (reg6 dst) 0#6 ] := by
    simpa [List.append_assoc] using
      phaseSegCert_append (phaseSegCert_encPhaseI .constI13 (reg6 sh) 0#6 11#13 rfl (by decide))
        (phaseSegCert_append (phaseSegCert_encPhaseR .convert (reg6 sh) (reg6 sh) 0#6 rfl (by decide))
          (phaseSegCert_append (phaseSegCert_encPhaseI .constI13 (reg6 dst) 0#6 (BitVec.ofNat 13 ((v >>> 55).toNat &&& 0x1FF)) rfl (by decide))
            (phaseSegCert_encPhaseR .convert (reg6 dst) (reg6 dst) 0#6 rfl (by decide))))
  exact phaseSegCert_append
    (phaseSegCert_append (phaseSegCert_append (phaseSegCert_append (phaseSegCert_append hHdr (hStep _)) (hStep _)) (hStep _)) (hStep _))
    (hStep _)


end Wrela.Proof.LowerRefinementIsa
