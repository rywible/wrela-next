/-
Epoch 2 GPU `FluxV2` Instruction Semantics, 3D SDF Scene Sensitivity & Core Register-Compiler
Soundness (`Wrela.Proof.Epoch2.LowerGpuWords`).

Modular foundation for `Wrela.Proof.Epoch2.LowerGpuField` (`<= 2,500` lines Rule 11):
1. `FluxV2` instruction decode, operational stepping, `validateFluxV2Stream` / `Region` /
   `BrickSubTapes` / `macroMdtSlotsInBounds` / `nonNopFluxWords` lemmas.
2. Static validity, `geomF12` injectivity (Pure-Kernel), and runtime `envBase` spatial sensitivity
   (Pure-Kernel) for `emitScene21SdfFluxV2` and `emitScene22SdfFluxV2`.
3. `FExpr` semantics, `RegsMatch`, `PoolsValid`, `compileNoClobber_sound`, `two_child_pool_step`,
   and `compileDestructive_sound`.
-/

import Wrela.Spec.Epoch2.FluxV2Isa
import Wrela.Spec.Epoch2.CryptoWreel
import Wrela.Spec.Epoch2.Certifier
import Wrela.Spec.Epoch2.LowerRefinement
import Wrela.Proof.Epoch2.FluxV2Isa
import Wrela.Proof.Epoch2.CryptoWreel
import Wrela.Impl.Frontend.LowerV2

namespace Wrela.Proof.Epoch2.LowerGpuWords

open Wrela.Spec.Epoch2.ApproxConst
open Wrela.Spec.Epoch2.FluxV2Isa
open Wrela.Spec.Epoch2.CryptoWreel
open Wrela.Spec.Epoch2.WgslVm
open Wrela.Spec.Epoch2.WgslSemantics
open Wrela.Spec.Epoch2.Certifier
open Wrela.Spec.Epoch2.FrontendSema
open Wrela.Spec.Epoch2.LowerRefinement
open Wrela.Proof.Epoch2.FluxV2Isa
open Wrela.Impl.Frontend.LowerV2

-- ============================================================================
-- Section 1: Low-Level `FluxV2` Instruction Decode, Stepping & Validation
-- ============================================================================

def SafeFieldWord (w : BitVec 32) : Prop :=
  ∃ inst : FluxV2Inst,
    decodeFluxV2Word w = some inst ∧
    inst.rawBit = false ∧
    (inst.op = .const4 ∨ inst.op = .env4 ∨ inst.op = .add4 ∨ inst.op = .sub4 ∨
     inst.op = .mul4 ∨ inst.op = .min4 ∨ inst.op = .max4 ∨ inst.op = .absNeg4 ∨
     inst.op = .dot34 ∨ inst.op = .sqrt4 ∨ inst.op = .swiz4 ∨ inst.op = .storeOut)

theorem decode_mkFluxInst (op : FluxV2Op) (dst ra rb : Nat) (imm : BitVec 13)
    (hv : instEncodingValid op false imm = true) :
    decodeFluxV2Word (mkFluxInst op dst ra rb imm) =
      some { op := op, rawBit := false, toAcc := (dst == 0),
             dst := BitVec.ofNat 3 dst, ra := BitVec.ofNat 3 ra, rb := BitVec.ofNat 3 rb,
             bcastB := .xyzw, imm13 := imm } := by
  exact decode_encode_fluxV2 _ hv

theorem writeReg_of_lt8 (dst : Nat) (h : dst < 8) :
    (if (dst == 0) = true then 0 else (BitVec.ofNat 3 dst).toNat) = dst := by
  by_cases hz : dst = 0
  · subst hz; rfl
  · simp only [beq_false_of_ne hz, Bool.false_eq_true, ↓reduceIte, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt h

theorem reg_toNat_of_lt8 (r : Nat) (h : r < 8) : (BitVec.ofNat 3 r).toNat = r := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]

theorem isValidF12Imm13_f32ToF12Bits (bits : BitVec 32) :
    isValidF12Imm13 (f32ToF12Bits bits) = true := by
  unfold f32ToF12Bits
  dsimp only
  split
  · decide
  · rename_i hNot
    simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, Nat.not_le] at hNot
    have hExp5Lo : 1 ≤ ((bits >>> 23) &&& 0xFF#32).toNat - 112 := by omega
    have hExp5Hi : ((bits >>> 23) &&& 0xFF#32).toNat - 112 ≤ 30 := by omega
    have hSignLt : ((bits >>> 31) &&& 1#32).toNat < 2 := by
      simp only [BitVec.toNat_and, show (1#32).toNat = 1 from rfl]
      exact Nat.lt_of_le_of_lt Nat.and_le_right (by decide)
    have hMantLt : ((bits >>> 17) &&& 0x3F#32).toNat < 64 := by
      simp only [BitVec.toNat_and, show (0x3F#32).toNat = 63 from rfl]
      exact Nat.lt_of_le_of_lt Nat.and_le_right (by decide)
    have hValidBv : ∀ (s e m : BitVec 13), s < 2#13 → 1#13 ≤ e → e ≤ 30#13 → m < 64#13 →
        isValidF12Imm13 ((s <<< 11) ||| (e <<< 6) ||| m) = true := by
      intro s e m hs he1 he30 hm
      unfold isValidF12Imm13
      let v : BitVec 13 := (s <<< 11) ||| (e <<< 6) ||| m
      have he1N : 1 ≤ e.toNat := by have := BitVec.le_def.mp he1; simpa using this
      have he30N : e.toNat ≤ 30 := by have := BitVec.le_def.mp he30; simpa using this
      have hmN : m.toNat < 64 := by have := BitVec.lt_def.mp hm; simpa using this
      have hExpEq : ((v >>> 6) &&& 0x1F#13) = e := by
        apply BitVec.eq_of_getElem_eq; intro i hi
        simp only [v, BitVec.getElem_and, BitVec.getElem_ushiftRight]
        by_cases h5 : i < 5
        · have hM5 : (0x1F#13 : BitVec 13)[i] = true := by
            simp only [BitVec.getElem_eq_testBit_toNat, BitVec.toNat_ofNat,
              show (0x1F : Nat) % 2 ^ 13 = 2 ^ 5 - 1 by decide, Nat.testBit_two_pow_sub_one, decide_eq_true h5]
          have hmHi : m[6 + i]'(by omega) = false := by
            rw [BitVec.getElem_eq_testBit_toNat]
            have hPow : 2 ^ 6 ≤ 2 ^ (6 + i) := Nat.pow_le_pow_right (by decide) (by omega)
            exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hmN hPow)
          simp [hM5, hmHi, show 6 + i < 13 by omega, show 6 + i < 11 by omega, show ¬ 6 + i < 6 by omega]
        · have hM5 : (0x1F#13 : BitVec 13)[i] = false := by
            simp only [BitVec.getElem_eq_testBit_toNat, BitVec.toNat_ofNat,
              show (0x1F : Nat) % 2 ^ 13 = 2 ^ 5 - 1 by decide, Nat.testBit_two_pow_sub_one, decide_eq_false h5]
          have heHi : e[i] = false := by
            rw [BitVec.getElem_eq_testBit_toNat]
            have hPow : 2 ^ 5 ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) (by omega)
            exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by omega) hPow)
          simp [hM5, heHi]
      have hExpNe31 : (e != 0x1F#13) = true := bne_iff_ne.mpr fun h => by
        have := congrArg BitVec.toNat h; simp at this; omega
      have hLowExp : (((v &&& 0x0FFF#13) >>> 6) &&& 0x1F#13) = e := by
        rw [← hExpEq]
        apply BitVec.eq_of_getElem_eq; intro i hi
        have hcases :
            i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨
            i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 := by omega
        rcases hcases with
          rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
      have hNeNeg0 : ((v &&& 0x0FFF#13) != 0x0800#13) = true := bne_iff_ne.mpr fun h => by
        have hE0 : (((v &&& 0x0FFF#13) >>> 6) &&& 0x1F#13) = 0#13 := by rw [h]; decide
        rw [hLowExp] at hE0
        have := congrArg BitVec.toNat hE0; simp at this; omega
      change ((((v >>> 6) &&& 0x1F#13) != 0x1F#13) && ((v &&& 0x0FFF#13) != 0x0800#13)) = true
      rw [hExpEq, hExpNe31, hNeNeg0]; rfl
    let sNat := ((bits >>> 31) &&& 1#32).toNat
    let eNat := ((bits >>> 23) &&& 0xFF#32).toNat - 112
    let mNat := ((bits >>> 17) &&& 0x3F#32).toNat
    have hEqBv : BitVec.ofNat 13 ((sNat <<< 11) ||| (eNat <<< 6) ||| mNat) =
        ((BitVec.ofNat 13 sNat <<< 11) ||| (BitVec.ofNat 13 eNat <<< 6) ||| BitVec.ofNat 13 mNat) := by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_ofNat, BitVec.toNat_or, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
      have hOrLt : ∀ a b, a < 8192 → b < 8192 → (a ||| b) < 8192 := by
        intro a b ha hb
        simpa [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] using (BitVec.ofNat 13 a ||| BitVec.ofNat 13 b).isLt
      have hSumLt : (sNat * 2 ^ 11) ||| (eNat * 2 ^ 6) ||| mNat < 8192 := by
        apply hOrLt; · apply hOrLt <;> omega
        · omega
      rw [Nat.mod_eq_of_lt hSumLt, Nat.mod_eq_of_lt (by omega : sNat < 8192),
          Nat.mod_eq_of_lt (by omega : eNat < 8192), Nat.mod_eq_of_lt (by omega : mNat < 8192),
          Nat.mod_eq_of_lt (by omega : sNat * 2 ^ 11 < 8192),
          Nat.mod_eq_of_lt (by omega : eNat * 2 ^ 6 < 8192)]
    rw [hEqBv]
    exact hValidBv (BitVec.ofNat 13 sNat) (BitVec.ofNat 13 eNat) (BitVec.ofNat 13 mNat)
      (by simp [BitVec.lt_def]; omega) (by simp [BitVec.le_def]; omega)
      (by simp [BitVec.le_def]; omega) (by simp [BitVec.lt_def]; omega)

theorem safe_mkConst4 (dst : Nat) (c : BitVec 13) (hc : isValidF12Imm13 c = true) :
    SafeFieldWord (mkConst4 dst c) := by
  refine ⟨_, decode_mkFluxInst .const4 dst 0 0 c (by simp [instEncodingValid, hc]), rfl, Or.inl rfl⟩

theorem safe_mkEnv4 (dst idx : Nat) : SafeFieldWord (mkEnv4 dst idx) := by
  refine ⟨_, decode_mkFluxInst .env4 dst 0 0 (BitVec.ofNat 13 idx) rfl, rfl, Or.inr (Or.inl rfl)⟩

theorem safe_mkBin4 (op : FBinOp) (dst ra rb : Nat) : SafeFieldWord (mkBin4 op dst ra rb) := by
  cases op with
  | add => exact ⟨_, decode_mkFluxInst .add4 dst ra rb 0#13 rfl, rfl, Or.inr (Or.inr (Or.inl rfl))⟩
  | sub => exact ⟨_, decode_mkFluxInst .sub4 dst ra rb 0#13 rfl, rfl, Or.inr (Or.inr (Or.inr (Or.inl rfl)))⟩
  | mul => exact ⟨_, decode_mkFluxInst .mul4 dst ra rb 0#13 rfl, rfl, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))⟩
  | min => exact ⟨_, decode_mkFluxInst .min4 dst ra rb 0#13 rfl, rfl, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))⟩

theorem safe_mkStoreOut (ra : Nat) : SafeFieldWord (mkStoreOut ra) := by
  refine ⟨_, decode_mkFluxInst .storeOut 0 ra 0 0#13 rfl, rfl, ?_⟩
  right; right; right; right; right; right; right; right; right; right; right; rfl

theorem step_mkConst4 (envBase : BitVec 32) (st : FluxGeomEvalState) (dst : Nat) (c : BitVec 13)
    (hd : dst < 8) (hc : isValidF12Imm13 c = true) :
    stepFluxGeomWord envBase st (mkConst4 dst c) =
      { st with regs := fun r => if r == dst then c.zeroExtend 32 else st.regs r } := by
  unfold stepFluxGeomWord mkConst4
  rw [decode_mkFluxInst .const4 dst 0 0 c (by simp [instEncodingValid, hc])]
  simp only [writeReg_of_lt8 dst hd]

theorem step_mkEnv4 (envBase : BitVec 32) (st : FluxGeomEvalState) (dst idx : Nat)
    (hd : dst < 8) (hIdx : idx < 8192) :
    stepFluxGeomWord envBase st (mkEnv4 dst idx) =
      { st with regs := fun r => if r == dst then envBase + BitVec.ofNat 32 idx else st.regs r } := by
  unfold stepFluxGeomWord mkEnv4
  rw [decode_mkFluxInst .env4 dst 0 0 (BitVec.ofNat 13 idx) rfl]
  simp only [writeReg_of_lt8 dst hd]
  have hExt : (BitVec.ofNat 13 idx).zeroExtend 32 = BitVec.ofNat 32 idx := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt hIdx, Nat.mod_eq_of_lt (by omega)]
  rw [hExt]

def _root_.Wrela.Impl.Frontend.LowerV2.FBinOp.eval (op : FBinOp) (va vb : BitVec 32) : BitVec 32 :=
  match op with
  | .add => va + vb
  | .sub => va - vb
  | .mul => va * vb
  | .min => if va ≤ vb then va else vb

theorem step_mkBin4 (envBase : BitVec 32) (st : FluxGeomEvalState) (op : FBinOp)
    (dst ra rb : Nat) (hd : dst < 8) (ha : ra < 8) (hb : rb < 8) :
    stepFluxGeomWord envBase st (mkBin4 op dst ra rb) =
      { st with regs := fun r => if r == dst then op.eval (st.regs ra) (st.regs rb) else st.regs r } := by
  unfold stepFluxGeomWord
  cases op <;> simp only [mkBin4, FBinOp.toFluxOp, FBinOp.eval]
  · rw [decode_mkFluxInst .add4 dst ra rb 0#13 rfl]
    simp only [writeReg_of_lt8 dst hd, reg_toNat_of_lt8 ra ha, reg_toNat_of_lt8 rb hb]
  · rw [decode_mkFluxInst .sub4 dst ra rb 0#13 rfl]
    simp only [writeReg_of_lt8 dst hd, reg_toNat_of_lt8 ra ha, reg_toNat_of_lt8 rb hb]
  · rw [decode_mkFluxInst .mul4 dst ra rb 0#13 rfl]
    simp only [writeReg_of_lt8 dst hd, reg_toNat_of_lt8 ra ha, reg_toNat_of_lt8 rb hb]
  · rw [decode_mkFluxInst .min4 dst ra rb 0#13 rfl]
    simp only [writeReg_of_lt8 dst hd, reg_toNat_of_lt8 ra ha, reg_toNat_of_lt8 rb hb]

theorem step_mkStoreOut (envBase : BitVec 32) (st : FluxGeomEvalState) (ra : Nat) (ha : ra < 8) :
    stepFluxGeomWord envBase st (mkStoreOut ra) =
      { st with outVal := some (wgslCanonicalizeZero32 (st.regs ra)) } := by
  unfold stepFluxGeomWord mkStoreOut
  rw [decode_mkFluxInst .storeOut 0 ra 0 0#13 rfl]
  simp only [reg_toNat_of_lt8 ra ha]

theorem validateFluxV2StreamState_of_safe (ws : List (BitVec 32))
    (hLen : ws.length ≤ maxTraceVmProgOps)
    (hSafe : ∀ w ∈ ws, SafeFieldWord w) :
    validateFluxV2StreamState .traceVm defaultLowerRawCert false 0#8 ws = some 0#8 := by
  unfold validateFluxV2StreamState
  have hPre : (!WgslPassTag.traceVm.isVmPass || decide (ws.length > WgslPassTag.traceVm.maxProgOps)) = false := by
    have hMax : WgslPassTag.traceVm.maxProgOps = maxTraceVmProgOps := rfl
    have hVm : WgslPassTag.traceVm.isVmPass = true := rfl
    rw [hMax, hVm]; simp [Nat.not_lt.mpr hLen]
  simp only [hPre, Bool.false_eq_true, ↓reduceIte]
  suffices hGo : ∀ xs : List (BitVec 32), (∀ w ∈ xs, SafeFieldWord w) →
      validateFluxV2StreamState.go .traceVm defaultLowerRawCert false 0#8 0#8 0#8 xs = some 0#8 from
    hGo ws hSafe
  intro xs
  induction xs with
  | nil => intro _; rfl
  | cons w rest ih =>
    intro hAll
    rcases hAll w (List.mem_cons_self ..) with ⟨inst, hDec, hRaw, hOp⟩
    unfold validateFluxV2StreamState.go
    rw [hDec]
    have hRest := ih (fun x hx => hAll x (List.mem_cons_of_mem _ hx))
    rcases hOp with h | h | h | h | h | h | h | h | h | h | h | h <;>
      (simp only [h, hRaw, FluxV2Op.allowedInPass, FluxV2Op.usesWorkgroupBarrier, FluxV2Op.readsAcc,
        BitVec.zero_and, bne_self_eq_false, Bool.false_eq_true, Bool.or_false, Bool.not_true,
        Bool.not_false, Bool.false_and, ↓reduceIte]; exact hRest)

theorem validateFluxV2Stream_of_safe (ws : List (BitVec 32))
    (hLen : ws.length ≤ maxTraceVmProgOps)
    (hSafe : ∀ w ∈ ws, SafeFieldWord w) :
    validateFluxV2Stream .traceVm defaultLowerRawCert ws = true := by
  unfold validateFluxV2Stream validateFluxV2StreamAux
  rw [validateFluxV2StreamState_of_safe ws hLen hSafe]; rfl

theorem validateFluxV2Region_of_safe (ws : List (BitVec 32))
    (hLen : ws.length ≤ maxTraceVmProgOps)
    (hSafe : ∀ w ∈ ws, SafeFieldWord w) :
    validateFluxV2Region .traceVm defaultLowerRawCert 4096 (.hyperblock ws) = true := by
  unfold validateFluxV2Region validateFluxV2RegionState
  rw [validateFluxV2StreamState_of_safe ws hLen hSafe]
  have hWcet : (FluxV2Region.hyperblock ws).wcet = ws.length := rfl
  have hOps : (FluxV2Region.hyperblock ws).staticOps = ws.length := rfl
  have hMax : WgslPassTag.traceVm.maxProgOps = maxTraceVmProgOps := rfl
  rw [hWcet, hOps, hMax]
  have hLe4096 : ws.length ≤ 4096 := Nat.le_trans hLen (by decide)
  simp [WgslPassTag.isVmPass, hLen, hLe4096]

private theorem decU32LE_encU32LE (v : UInt32) (tail : List UInt8) :
    decU32LE (encU32LE v ++ tail) = some (v, tail) :=
  Wrela.Proof.Epoch2.CryptoWreel.decU32LE_encU32LE v tail

theorem validateBrickSubTapes_single_of_safe (ws : List (BitVec 32))
    (hPos : 0 < ws.length) (hLen : ws.length ≤ maxTraceVmProgOps)
    (hSafe : ∀ w ∈ ws, SafeFieldWord w) :
    validateBrickSubTapes .traceVm defaultLowerRawCert ws 1
      (encU32LE 0 ++ encU32LE (UInt32.ofNat ws.length)) = true := by
  unfold validateBrickSubTapes validateBrickSubTapesAux
  have hHdrLen : (encU32LE 0 ++ encU32LE (UInt32.ofNat ws.length)).length = 8 := by
    simp [encU32LE]
  simp only [hHdrLen]
  rw [decU32LE_encU32LE 0 (encU32LE (UInt32.ofNat ws.length))]
  dsimp only
  have hDec2 : decU32LE (encU32LE (UInt32.ofNat ws.length)) = some (UInt32.ofNat ws.length, []) := by
    simpa using decU32LE_encU32LE (UInt32.ofNat ws.length) []
  rw [hDec2]; dsimp only
  have hToNat : (UInt32.ofNat ws.length).toNat = ws.length := by
    simp only [UInt32.toNat_ofNat']
    exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt hLen (by decide))
  simp only [UInt32.toNat_zero, List.drop_zero, hToNat, List.take_length,
    show WgslPassTag.traceVm.maxProgOps = maxTraceVmProgOps from rfl,
    validateFluxV2Stream_of_safe ws hLen hSafe, hPos, hLen, decide_true, beq_self_eq_true,
    Bool.and_self, ↓reduceIte]
  rfl

theorem macroMdtSlotsInBounds_of_safe (ws : List (BitVec 32))
    (hSafe : ∀ w ∈ ws, SafeFieldWord w) :
    macroMdtSlotsInBounds 0 ws = true := by
  unfold macroMdtSlotsInBounds
  rw [List.all_eq_true]
  intro w hw
  rcases hSafe w hw with ⟨inst, hDec, _, hOp⟩
  rw [hDec]; dsimp only
  rcases hOp with h | h | h | h | h | h | h | h | h | h | h | h <;> (rw [h]; rfl)

theorem nonNopFluxWords_of_safe (ws : List (BitVec 32))
    (hSafe : ∀ w ∈ ws, SafeFieldWord w) :
    nonNopFluxWords ws = ws := by
  induction ws with
  | nil => rfl
  | cons w rest ih =>
    rcases hSafe w (List.mem_cons_self ..) with ⟨inst, hDec, _, hOp⟩
    have hNeNop : (inst.op != .nop) = true := by
      rcases hOp with h | h | h | h | h | h | h | h | h | h | h | h <;> (rw [h]; rfl)
    simp only [nonNopFluxWords, List.filter_cons, hDec, hNeNop, ↓reduceIte]
    exact congrArg (w :: ·) (ih (fun x hx => hSafe x (List.mem_cons_of_mem _ hx)))

-- ============================================================================
-- Section 2: `emitScene21SdfFluxV2` & `emitScene22SdfFluxV2` Proofs
-- ============================================================================

private def scene21PrefixWords : List (BitVec 32) :=
  [ mkEnv4 1 0,
    mkFluxInst .swiz4 2 1 0 0x055#13,
    mkConst4 4 0x400#13,
    mkFluxInst .add4 2 2 4 0#13,
    mkFluxInst .absNeg4 4 1 0 0#13,
    mkConst4 5 0x380#13,
    mkFluxInst .sub4 4 4 5 0#13,
    mkConst4 6 0x000#13,
    mkFluxInst .max4 4 4 6 0#13,
    mkFluxInst .dot34 4 4 4 0#13,
    mkFluxInst .sqrt4 4 4 0 0#13,
    mkConst4 5 0x340#13,
    mkFluxInst .add4 4 4 5 0#13,
    mkFluxInst .dot34 5 1 1 0#13,
    mkFluxInst .sqrt4 5 5 0 0#13,
    mkFluxInst .min4 0 5 4 0#13,
    mkFluxInst .min4 0 0 2 0#13 ]

private def scene22PrefixWords : List (BitVec 32) :=
  [ mkEnv4 1 0,
    mkFluxInst .absNeg4 4 1 0 0#13,
    mkConst4 5 0x3F0#13,
    mkFluxInst .swiz4 6 4 0 0x000#13,
    mkFluxInst .sub4 6 6 5 0#13,
    mkFluxInst .mul4 6 6 6 0#13,
    mkFluxInst .swiz4 7 1 0 0x0AA#13,
    mkFluxInst .mul4 7 7 7 0#13,
    mkFluxInst .add4 6 6 7 0#13,
    mkFluxInst .sqrt4 6 6 0 0#13,
    mkConst4 5 0x3B0#13,
    mkFluxInst .add4 6 6 5 0#13,
    mkFluxInst .swiz4 2 1 0 0x055#13,
    mkConst4 5 0x3E0#13,
    mkFluxInst .sub4 7 2 5 0#13,
    mkFluxInst .absNeg4 7 7 0 0#13,
    mkConst4 5 0x3C0#13,
    mkFluxInst .add4 7 7 5 0#13,
    mkFluxInst .swiz4 4 4 0 0x0AA#13,
    mkFluxInst .add4 4 4 5 0#13,
    mkFluxInst .max4 7 7 4 0#13,
    mkConst4 5 0x410#13,
    mkFluxInst .add4 2 2 5 0#13,
    mkFluxInst .min4 0 6 7 0#13,
    mkFluxInst .min4 0 0 2 0#13 ]

theorem emitScene21SdfFluxV2_eq_append (g : BitVec 13) :
    emitScene21SdfFluxV2 g = scene21PrefixWords ++ [mkConst4 3 g, mkFluxInst .sub4 0 0 3 0#13, mkStoreOut 0] := rfl

theorem emitScene22SdfFluxV2_eq_append (g : BitVec 13) :
    emitScene22SdfFluxV2 g = scene22PrefixWords ++ [mkConst4 3 g, mkFluxInst .sub4 0 0 3 0#13, mkStoreOut 0] := rfl

private theorem scene21Prefix_safe : ∀ w ∈ scene21PrefixWords, SafeFieldWord w := by
  intro w hw
  simp only [scene21PrefixWords, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact safe_mkEnv4 1 0
  · exact ⟨_, decode_mkFluxInst .swiz4 2 1 0 0x055#13 rfl, rfl, by simp⟩
  · exact safe_mkConst4 4 0x400#13 rfl
  · exact ⟨_, decode_mkFluxInst .add4 2 2 4 0#13 rfl, rfl, by simp⟩
  · exact ⟨_, decode_mkFluxInst .absNeg4 4 1 0 0#13 rfl, rfl, by simp⟩
  · exact safe_mkConst4 5 0x380#13 rfl
  · exact ⟨_, decode_mkFluxInst .sub4 4 4 5 0#13 rfl, rfl, by simp⟩
  · exact safe_mkConst4 6 0x000#13 rfl
  · exact ⟨_, decode_mkFluxInst .max4 4 4 6 0#13 rfl, rfl, by simp⟩
  · exact ⟨_, decode_mkFluxInst .dot34 4 4 4 0#13 rfl, rfl, by simp⟩
  · exact ⟨_, decode_mkFluxInst .sqrt4 4 4 0 0#13 rfl, rfl, by simp⟩
  · exact safe_mkConst4 5 0x340#13 rfl
  · exact ⟨_, decode_mkFluxInst .add4 4 4 5 0#13 rfl, rfl, by simp⟩
  · exact ⟨_, decode_mkFluxInst .dot34 5 1 1 0#13 rfl, rfl, by simp⟩
  · exact ⟨_, decode_mkFluxInst .sqrt4 5 5 0 0#13 rfl, rfl, by simp⟩
  · exact ⟨_, decode_mkFluxInst .min4 0 5 4 0#13 rfl, rfl, by simp⟩
  · exact ⟨_, decode_mkFluxInst .min4 0 0 2 0#13 rfl, rfl, by simp⟩

private theorem scene22Prefix_safe : ∀ w ∈ scene22PrefixWords, SafeFieldWord w := by
  intro w hw
  simp only [scene22PrefixWords, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact safe_mkEnv4 1 0
  · exact ⟨_, decode_mkFluxInst .absNeg4 4 1 0 0#13 rfl, rfl, by simp⟩
  · exact safe_mkConst4 5 0x3F0#13 rfl
  · exact ⟨_, decode_mkFluxInst .swiz4 6 4 0 0x000#13 rfl, rfl, by simp⟩
  · exact ⟨_, decode_mkFluxInst .sub4 6 6 5 0#13 rfl, rfl, by simp⟩
  · exact ⟨_, decode_mkFluxInst .mul4 6 6 6 0#13 rfl, rfl, by simp⟩
  · exact ⟨_, decode_mkFluxInst .swiz4 7 1 0 0x0AA#13 rfl, rfl, by simp⟩
  · exact ⟨_, decode_mkFluxInst .mul4 7 7 7 0#13 rfl, rfl, by simp⟩
  · exact ⟨_, decode_mkFluxInst .add4 6 6 7 0#13 rfl, rfl, by simp⟩
  · exact ⟨_, decode_mkFluxInst .sqrt4 6 6 0 0#13 rfl, rfl, by simp⟩
  · exact safe_mkConst4 5 0x3B0#13 rfl
  · exact ⟨_, decode_mkFluxInst .add4 6 6 5 0#13 rfl, rfl, by simp⟩
  · exact ⟨_, decode_mkFluxInst .swiz4 2 1 0 0x055#13 rfl, rfl, by simp⟩
  · exact safe_mkConst4 5 0x3E0#13 rfl
  · exact ⟨_, decode_mkFluxInst .sub4 7 2 5 0#13 rfl, rfl, by simp⟩
  · exact ⟨_, decode_mkFluxInst .absNeg4 7 7 0 0#13 rfl, rfl, by simp⟩
  · exact safe_mkConst4 5 0x3C0#13 rfl
  · exact ⟨_, decode_mkFluxInst .add4 7 7 5 0#13 rfl, rfl, by simp⟩
  · exact ⟨_, decode_mkFluxInst .swiz4 4 4 0 0x0AA#13 rfl, rfl, by simp⟩
  · exact ⟨_, decode_mkFluxInst .add4 4 4 5 0#13 rfl, rfl, by simp⟩
  · exact ⟨_, decode_mkFluxInst .max4 7 7 4 0#13 rfl, rfl, by simp⟩
  · exact safe_mkConst4 5 0x410#13 rfl
  · exact ⟨_, decode_mkFluxInst .add4 2 2 5 0#13 rfl, rfl, by simp⟩
  · exact ⟨_, decode_mkFluxInst .min4 0 6 7 0#13 rfl, rfl, by simp⟩
  · exact ⟨_, decode_mkFluxInst .min4 0 0 2 0#13 rfl, rfl, by simp⟩

theorem emitScene21SdfFluxV2_safe (g : BitVec 13) (hg : isValidF12Imm13 g = true) :
    ∀ w ∈ emitScene21SdfFluxV2 g, SafeFieldWord w := by
  rw [emitScene21SdfFluxV2_eq_append]
  intro w hw
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with h | rfl | rfl | rfl
  · exact scene21Prefix_safe w h
  · exact safe_mkConst4 3 g hg
  · exact safe_mkBin4 .sub 0 0 3
  · exact safe_mkStoreOut 0

theorem emitScene22SdfFluxV2_safe (g : BitVec 13) (hg : isValidF12Imm13 g = true) :
    ∀ w ∈ emitScene22SdfFluxV2 g, SafeFieldWord w := by
  rw [emitScene22SdfFluxV2_eq_append]
  intro w hw
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with h | rfl | rfl | rfl
  · exact scene22Prefix_safe w h
  · exact safe_mkConst4 3 g hg
  · exact safe_mkBin4 .sub 0 0 3
  · exact safe_mkStoreOut 0

theorem emitScene21SdfFluxV2_length (g : BitVec 13) : (emitScene21SdfFluxV2 g).length = 20 := rfl
theorem emitScene22SdfFluxV2_length (g : BitVec 13) : (emitScene22SdfFluxV2 g).length = 28 := rfl

private theorem eval_suffix_sub_geom (envBase : BitVec 32) (prefixWs : List (BitVec 32))
    (g : BitVec 13) (hg : isValidF12Imm13 g = true) :
    evalFluxV2GeomStreamAt envBase (prefixWs ++ [mkConst4 3 g, mkFluxInst .sub4 0 0 3 0#13, mkStoreOut 0]) =
      some (wgslCanonicalizeZero32
        ((prefixWs.foldl (stepFluxGeomWord envBase) { regs := fun _ => 0#32, outVal := none }).regs 0 -
          g.zeroExtend 32)) := by
  unfold evalFluxV2GeomStreamAt
  rw [List.foldl_append]
  simp only [List.foldl_cons, List.foldl_nil]
  rw [step_mkConst4 envBase _ 3 g (by decide) hg]
  have hSub : mkFluxInst .sub4 0 0 3 0#13 = mkBin4 .sub 0 0 3 := rfl
  rw [hSub, step_mkBin4 envBase _ .sub 0 0 3 (by decide) (by decide) (by decide)]
  rw [step_mkStoreOut envBase _ 0 (by decide)]
  simp [FBinOp.eval]

private theorem wgslCanon_eq_canonicalize (x : BitVec 32) :
    wgslCanonicalizeZero32 x = (if x == 0x80000000#32 then 0#32 else x) := by
  unfold wgslCanonicalizeZero32
  by_cases h0 : x = 0#32
  · subst h0; decide
  · by_cases hn : x = 0x80000000#32
    · subst hn; decide
    · have hAnd : ((x &&& 0x7FFFFFFF#32) == 0#32) = false := by
        apply beq_false_of_ne; intro hEq
        have hLow : x.toNat % 2 ^ 31 = 0 := by
          have := congrArg BitVec.toNat hEq
          rw [BitVec.toNat_and, show (0x7FFFFFFF#32).toNat = 2 ^ 31 - 1 by decide,
              Nat.and_two_pow_sub_one_eq_mod, show (0#32).toNat = 0 from rfl] at this
          exact this
        have hx := x.isLt
        have hCases : x.toNat = 0 ∨ x.toNat = 2 ^ 31 := by omega
        rcases hCases with hz | hneg
        · exact h0 (BitVec.eq_of_toNat_eq hz)
        · exact hn (BitVec.eq_of_toNat_eq hneg)
      rw [hAnd, beq_false_of_ne hn]

private theorem wgslCanon_ne_of_sub_ne (a b : BitVec 32)
    (hNe : a ≠ b) (hNot0Neg0 : ¬ (a = 0#32 ∧ b = 0x80000000#32)) (hNotNeg00 : ¬ (a = 0x80000000#32 ∧ b = 0#32)) :
    wgslCanonicalizeZero32 a ≠ wgslCanonicalizeZero32 b := by
  rw [wgslCanon_eq_canonicalize, wgslCanon_eq_canonicalize]
  by_cases ha : a = 0x80000000#32 <;> by_cases hb : b = 0x80000000#32
  · exact absurd (ha.trans hb.symm) hNe
  · subst ha
    have hbf : (b == 0x80000000#32) = false := beq_false_of_ne hb
    simp only [beq_self_eq_true, ↓reduceIte, hbf, Bool.false_eq_true]
    intro hEq; exact hNotNeg00 ⟨rfl, hEq.symm⟩
  · subst hb
    have haf : (a == 0x80000000#32) = false := beq_false_of_ne ha
    simp only [beq_self_eq_true, ↓reduceIte, haf, Bool.false_eq_true]
    intro hEq; exact hNot0Neg0 ⟨hEq, rfl⟩
  · have haf : (a == 0x80000000#32) = false := beq_false_of_ne ha
    have hbf : (b == 0x80000000#32) = false := beq_false_of_ne hb
    simp only [haf, hbf, Bool.false_eq_true, ↓reduceIte]
    exact hNe

theorem wgslCanon_sub_f12_inj (base : BitVec 32) (g1 g2 : BitVec 13) (hNe : g1 ≠ g2) :
    wgslCanonicalizeZero32 (base - g1.zeroExtend 32) ≠
    wgslCanonicalizeZero32 (base - g2.zeroExtend 32) := by
  have hg1Lt : (g1.zeroExtend 32).toNat < 8192 := by
    simp only [BitVec.toNat_setWidth]
    rw [Nat.mod_eq_of_lt (Nat.lt_trans g1.isLt (by decide : 2 ^ 13 < 2 ^ 32))]; exact g1.isLt
  have hg2Lt : (g2.zeroExtend 32).toNat < 8192 := by
    simp only [BitVec.toNat_setWidth]
    rw [Nat.mod_eq_of_lt (Nat.lt_trans g2.isLt (by decide : 2 ^ 13 < 2 ^ 32))]; exact g2.isLt
  have hgNeNat : (g1.zeroExtend 32).toNat ≠ (g2.zeroExtend 32).toNat := fun h => by
    apply hNe; apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth] at h
    rw [Nat.mod_eq_of_lt (Nat.lt_trans g1.isLt (by decide : 2 ^ 13 < 2 ^ 32)),
        Nat.mod_eq_of_lt (Nat.lt_trans g2.isLt (by decide : 2 ^ 13 < 2 ^ 32))] at h
    exact h
  apply wgslCanon_ne_of_sub_ne
  · intro hEq
    have h1 := congrArg BitVec.toNat (show base - g1.zeroExtend 32 = base - g2.zeroExtend 32 from hEq)
    simp only [BitVec.toNat_sub] at h1
    have hb := base.isLt; omega
  · rintro ⟨h1, h2⟩
    have hn1 := congrArg BitVec.toNat h1
    have hn2 := congrArg BitVec.toNat h2
    simp only [BitVec.toNat_sub, show (0#32).toNat = 0 from rfl, show (0x80000000#32).toNat = 2147483648 from rfl] at hn1 hn2
    have hb := base.isLt; omega
  · rintro ⟨h1, h2⟩
    have hn1 := congrArg BitVec.toNat h1
    have hn2 := congrArg BitVec.toNat h2
    simp only [BitVec.toNat_sub, show (0#32).toNat = 0 from rfl, show (0x80000000#32).toNat = 2147483648 from rfl] at hn1 hn2
    have hb := base.isLt; omega

theorem emitScene21SdfFluxV2_eval_isSome (envBase : BitVec 32) (g : BitVec 13)
    (hg : isValidF12Imm13 g = true) :
    (evalFluxV2GeomStreamAt envBase (emitScene21SdfFluxV2 g)).isSome = true := by
  rw [emitScene21SdfFluxV2_eq_append, eval_suffix_sub_geom _ _ _ hg]; rfl

theorem emitScene22SdfFluxV2_eval_isSome (envBase : BitVec 32) (g : BitVec 13)
    (hg : isValidF12Imm13 g = true) :
    (evalFluxV2GeomStreamAt envBase (emitScene22SdfFluxV2 g)).isSome = true := by
  rw [emitScene22SdfFluxV2_eq_append, eval_suffix_sub_geom _ _ _ hg]; rfl

theorem emitScene21SdfFluxV2_geom_inj (envBase : BitVec 32) (g1 g2 : BitVec 13)
    (hg1 : isValidF12Imm13 g1 = true) (hg2 : isValidF12Imm13 g2 = true) (hNe : g1 ≠ g2) :
    evalFluxV2GeomStreamAt envBase (emitScene21SdfFluxV2 g1) ≠
    evalFluxV2GeomStreamAt envBase (emitScene21SdfFluxV2 g2) := by
  rw [emitScene21SdfFluxV2_eq_append, emitScene21SdfFluxV2_eq_append,
      eval_suffix_sub_geom _ _ _ hg1, eval_suffix_sub_geom _ _ _ hg2]
  intro hEq
  exact wgslCanon_sub_f12_inj _ g1 g2 hNe (Option.some.inj hEq)

theorem emitScene22SdfFluxV2_geom_inj (envBase : BitVec 32) (g1 g2 : BitVec 13)
    (hg1 : isValidF12Imm13 g1 = true) (hg2 : isValidF12Imm13 g2 = true) (hNe : g1 ≠ g2) :
    evalFluxV2GeomStreamAt envBase (emitScene22SdfFluxV2 g1) ≠
    evalFluxV2GeomStreamAt envBase (emitScene22SdfFluxV2 g2) := by
  rw [emitScene22SdfFluxV2_eq_append, emitScene22SdfFluxV2_eq_append,
      eval_suffix_sub_geom _ _ _ hg1, eval_suffix_sub_geom _ _ _ hg2]
  intro hEq
  exact wgslCanon_sub_f12_inj _ g1 g2 hNe (Option.some.inj hEq)

private theorem wgslCanon_sub_const_ne (x y : BitVec 32) (g13 : BitVec 13)
    (hxy : x ≠ y) (hSub : (x - y) ≠ 0x80000000#32) :
    wgslCanonicalizeZero32 (x - g13.zeroExtend 32) ≠
    wgslCanonicalizeZero32 (y - g13.zeroExtend 32) := by
  apply wgslCanon_ne_of_sub_ne
  · intro hEq
    have hn := congrArg BitVec.toNat hEq
    simp only [BitVec.toNat_sub] at hn
    have hx := x.isLt; have hy := y.isLt; have hg' := (g13.zeroExtend 32).isLt
    exact hxy (BitVec.eq_of_toNat_eq (by omega))
  · rintro ⟨h1, h2⟩
    apply hSub; apply BitVec.eq_of_toNat_eq
    have hn1 := congrArg BitVec.toNat h1
    have hn2 := congrArg BitVec.toNat h2
    simp only [BitVec.toNat_sub, show (0#32).toNat = 0 from rfl, show (0x80000000#32).toNat = 2147483648 from rfl] at hn1 hn2 ⊢
    have hx := x.isLt; have hy := y.isLt; have hg' := (g13.zeroExtend 32).isLt; omega
  · rintro ⟨h1, h2⟩
    apply hSub; apply BitVec.eq_of_toNat_eq
    have hn1 := congrArg BitVec.toNat h1
    have hn2 := congrArg BitVec.toNat h2
    simp only [BitVec.toNat_sub, show (0#32).toNat = 0 from rfl, show (0x80000000#32).toNat = 2147483648 from rfl] at hn1 hn2 ⊢
    have hx := x.isLt; have hy := y.isLt; have hg' := (g13.zeroExtend 32).isLt; omega

theorem emitScene21SdfFluxV2_spatial_sens (g : BitVec 13) (hg : isValidF12Imm13 g = true) :
    evalFluxV2GeomStreamAt 0#32 (emitScene21SdfFluxV2 g) ≠
    evalFluxV2GeomStreamAt 1#32 (emitScene21SdfFluxV2 g) := by
  rw [emitScene21SdfFluxV2_eq_append, eval_suffix_sub_geom _ _ _ hg, eval_suffix_sub_geom _ _ _ hg]
  intro hEq
  have h := Option.some.inj hEq
  let b0 : BitVec 32 := (scene21PrefixWords.foldl (stepFluxGeomWord 0#32) { regs := fun _ => 0#32, outVal := none }).regs 0
  let b1 : BitVec 32 := (scene21PrefixWords.foldl (stepFluxGeomWord 1#32) { regs := fun _ => 0#32, outVal := none }).regs 0
  have hDiff : b0 ≠ b1 := by decide
  have hSubNe : (b0 - b1) ≠ 0x80000000#32 := by decide
  exact wgslCanon_sub_const_ne b0 b1 g hDiff hSubNe h

theorem emitScene22SdfFluxV2_spatial_sens (g : BitVec 13) (hg : isValidF12Imm13 g = true) :
    evalFluxV2GeomStreamAt 0#32 (emitScene22SdfFluxV2 g) ≠
    evalFluxV2GeomStreamAt 1#32 (emitScene22SdfFluxV2 g) := by
  rw [emitScene22SdfFluxV2_eq_append, eval_suffix_sub_geom _ _ _ hg, eval_suffix_sub_geom _ _ _ hg]
  intro hEq
  have h := Option.some.inj hEq
  let b0 : BitVec 32 := (scene22PrefixWords.foldl (stepFluxGeomWord 0#32) { regs := fun _ => 0#32, outVal := none }).regs 0
  let b1 : BitVec 32 := (scene22PrefixWords.foldl (stepFluxGeomWord 1#32) { regs := fun _ => 0#32, outVal := none }).regs 0
  have hDiff : b0 ≠ b1 := by decide
  have hSubNe : (b0 - b1) ≠ 0x80000000#32 := by decide
  exact wgslCanon_sub_const_ne b0 b1 g hDiff hSubNe h

-- ============================================================================
-- Section 3: Pure Algebraic `FExpr` Semantics & `compileNoClobber` / `Destructive`
-- ============================================================================

def _root_.Wrela.Impl.Frontend.LowerV2.FExpr.eval (envBase : BitVec 32) (valEnv : Nat → BitVec 32) : FExpr → BitVec 32
  | .lit c => c.zeroExtend 32
  | .param i => envBase + BitVec.ofNat 32 i
  | .lvar id => valEnv id
  | .bin op a b => op.eval (a.eval envBase valEnv) (b.eval envBase valEnv)

def _root_.Wrela.Impl.Frontend.LowerV2.FExpr.wf : FExpr → Prop
  | .lit c => isValidF12Imm13 c = true
  | .param i => i < 8192
  | .lvar id => id < 9000
  | .bin _ a b => a.wf ∧ b.wf

def RegsMatch (valEnv : Nat → BitVec 32) (live : List (Nat × Nat)) (regs : Nat → BitVec 32) : Prop :=
  ∀ p ∈ live, p.2 < 8 ∧ (p.1 < 9000 → regs p.2 = valEnv p.1)

theorem FExpr.eval_congr {envBase : BitVec 32} {v1 v2 : Nat → BitVec 32} (e : FExpr)
    (h : ∀ id, e.usesVar id = true → v1 id = v2 id) :
    e.eval envBase v1 = e.eval envBase v2 := by
  induction e with
  | lit _ | param _ => rfl
  | lvar id => exact h id (by simp [FExpr.usesVar])
  | bin op a b iha ihb =>
    simp only [FExpr.eval]
    rw [iha (fun id hi => h id (by simp [FExpr.usesVar, hi])),
        ihb (fun id hi => h id (by simp [FExpr.usesVar, hi]))]

theorem FExpr.inlineMap_wf (m : List (Nat × FExpr)) (e : FExpr)
    (hm : ∀ p ∈ m, p.2.wf) (he : e.wf) :
    (e.inlineMap m).wf := by
  induction e with
  | lit _ | param _ => exact he
  | lvar id =>
    simp only [FExpr.inlineMap]
    cases hf : m.find? (fun p => p.1 == id) with
    | none => exact he
    | some p => exact hm p (List.mem_of_find?_eq_some hf)
  | bin op a b iha ihb =>
    exact ⟨iha he.1, ihb he.2⟩

theorem FExpr.inlineMap_eval (envBase : BitVec 32) (valEnv : Nat → BitVec 32)
    (m : List (Nat × FExpr)) (e : FExpr)
    (hm : ∀ p ∈ m, valEnv p.1 = p.2.eval envBase valEnv) :
    (e.inlineMap m).eval envBase valEnv = e.eval envBase valEnv := by
  induction e with
  | lit _ | param _ => rfl
  | lvar id =>
    simp only [FExpr.inlineMap]
    cases hf : m.find? (fun p => p.1 == id) with
    | none => rfl
    | some p =>
      have hMem := List.mem_of_find?_eq_some hf
      have hEq : p.1 = id := beq_iff_eq.mp (List.find?_some (p := fun q : Nat × FExpr => q.1 == id) hf)
      simp only [FExpr.eval]; rw [← hEq, hm p hMem]
  | bin op a b iha ihb =>
    simp only [FExpr.inlineMap, FExpr.eval, iha, ihb]

theorem lookupReg_mem (live : List (Nat × Nat)) (id r : Nat)
    (h : (live.find? (fun p => p.1 == id)).map Prod.snd = some r) :
    (id, r) ∈ live := by
  cases hf : live.find? (fun p => p.1 == id) with
  | none => simp [hf] at h
  | some p =>
    simp only [hf, Option.map_some, Option.some.injEq] at h
    have hMem := List.mem_of_find?_eq_some hf
    have hId : p.1 = id := beq_iff_eq.mp (List.find?_some (p := fun q : Nat × Nat => q.1 == id) hf)
    rcases p with ⟨pid, pr⟩
    dsimp only at h hId
    subst h; subst hId; exact hMem

theorem foldl_mkBin4_step (envBase : BitVec 32) (st : FluxGeomEvalState)
    (op : FBinOp) (dst ra rb : Nat) (hd : dst < 8) (ha : ra < 8) (hb : rb < 8) :
    let st' := stepFluxGeomWord envBase st (mkBin4 op dst ra rb)
    st'.outVal = st.outVal ∧
    st'.regs dst = op.eval (st.regs ra) (st.regs rb) ∧
    (∀ k, k ≠ dst → st'.regs k = st.regs k) := by
  dsimp only
  rw [step_mkBin4 envBase st op dst ra rb hd ha hb]
  refine ⟨rfl, by simp, fun k hk => by simp [beq_false_of_ne hk]⟩

private theorem compileNoClobber_bin_combine
    (envBase : BitVec 32) (valEnv : Nat → BitVec 32)
    (op : FBinOp) (a b : FExpr)
    (live : List (Nat × Nat)) (dst : Nat) (restFree : List Nat)
    (ra rb : Nat) (wa wb : List (BitVec 32))
    (hd : dst < 8) (hDisj : ∀ p ∈ live, p.2 ∉ (dst :: restFree))
    (hraLt : ra < 8) (hrbLt : rb < 8) (hraNotRest : ra ∉ restFree)
    (hSafeA : ∀ w ∈ wa, SafeFieldWord w) (hSafeB : ∀ w ∈ wb, SafeFieldWord w)
    (hEvalA : ∀ st : FluxGeomEvalState, RegsMatch valEnv live st.regs →
      let st1 := wa.foldl (stepFluxGeomWord envBase) st
      st1.outVal = st.outVal ∧ st1.regs ra = a.eval envBase valEnv ∧
      (∀ k, k ∉ (dst :: restFree) → st1.regs k = st.regs k))
    (hEvalB : ∀ st1 : FluxGeomEvalState, RegsMatch valEnv live st1.regs →
      let st2 := wb.foldl (stepFluxGeomWord envBase) st1
      st2.outVal = st1.outVal ∧ st2.regs rb = b.eval envBase valEnv ∧
      (∀ k, k ∉ restFree → st2.regs k = st1.regs k)) :
    dst < 8 ∧
    ((wa ++ wb ++ [mkBin4 op dst ra rb]) = [] → ∃ id, (id, dst) ∈ live) ∧
    ((wa ++ wb ++ [mkBin4 op dst ra rb]) ≠ [] → dst ∈ (dst :: restFree)) ∧
    (∀ w ∈ (wa ++ wb ++ [mkBin4 op dst ra rb]), SafeFieldWord w) ∧
    (∀ st : FluxGeomEvalState, RegsMatch valEnv live st.regs →
      let st' := (wa ++ wb ++ [mkBin4 op dst ra rb]).foldl (stepFluxGeomWord envBase) st
      st'.outVal = st.outVal ∧
      st'.regs dst = (FExpr.bin op a b).eval envBase valEnv ∧
      (∀ k, k ∉ (dst :: restFree) → st'.regs k = st.regs k)) := by
  refine ⟨hd, fun h => by simp at h, fun _ => List.mem_cons_self .., ?_, fun st hRegs => ?_⟩
  · intro w hw
    simp only [List.mem_append, List.mem_singleton] at hw
    rcases hw with (hw | hw) | rfl
    · exact hSafeA w hw
    · exact hSafeB w hw
    · exact safe_mkBin4 op dst ra rb
  · dsimp only
    simp only [List.foldl_append, List.foldl_cons, List.foldl_nil]
    rcases hEvalA st hRegs with ⟨hOut1, hRa1, hPres1⟩
    have hRegs1 : RegsMatch valEnv live (wa.foldl (stepFluxGeomWord envBase) st).regs := by
      intro p hp
      exact ⟨(hRegs p hp).1, fun hlt => by rw [hPres1 p.2 (hDisj p hp), (hRegs p hp).2 hlt]⟩
    rcases hEvalB _ hRegs1 with ⟨hOut2, hRb2, hPres2⟩
    rcases foldl_mkBin4_step envBase _ op dst ra rb hd hraLt hrbLt with ⟨hOut3, hDst3, hPres3⟩
    refine ⟨by rw [hOut3, hOut2, hOut1], ?_, fun k hk => ?_⟩
    · rw [hDst3, hPres2 ra hraNotRest, hRa1, hRb2]; rfl
    · have hkNe : k ≠ dst := fun h => hk (h ▸ List.mem_cons_self ..)
      have hkNotRest : k ∉ restFree := fun h => hk (List.mem_cons_of_mem _ h)
      rw [hPres3 k hkNe, hPres2 k hkNotRest, hPres1 k hk]

private theorem compileNoClobber_bin_combine_rev
    (envBase : BitVec 32) (valEnv : Nat → BitVec 32)
    (op : FBinOp) (a b : FExpr)
    (live : List (Nat × Nat)) (dst : Nat) (restFree : List Nat)
    (ra rb : Nat) (wa wb : List (BitVec 32))
    (hd : dst < 8) (hDisj : ∀ p ∈ live, p.2 ∉ (dst :: restFree))
    (hraLt : ra < 8) (hrbLt : rb < 8) (hrbNotRest : rb ∉ restFree)
    (hSafeA : ∀ w ∈ wa, SafeFieldWord w) (hSafeB : ∀ w ∈ wb, SafeFieldWord w)
    (hEvalB : ∀ st : FluxGeomEvalState, RegsMatch valEnv live st.regs →
      let st1 := wb.foldl (stepFluxGeomWord envBase) st
      st1.outVal = st.outVal ∧ st1.regs rb = b.eval envBase valEnv ∧
      (∀ k, k ∉ (dst :: restFree) → st1.regs k = st.regs k))
    (hEvalA : ∀ st1 : FluxGeomEvalState, RegsMatch valEnv live st1.regs →
      let st2 := wa.foldl (stepFluxGeomWord envBase) st1
      st2.outVal = st1.outVal ∧ st2.regs ra = a.eval envBase valEnv ∧
      (∀ k, k ∉ restFree → st2.regs k = st1.regs k)) :
    dst < 8 ∧
    ((wb ++ wa ++ [mkBin4 op dst ra rb]) = [] → ∃ id, (id, dst) ∈ live) ∧
    ((wb ++ wa ++ [mkBin4 op dst ra rb]) ≠ [] → dst ∈ (dst :: restFree)) ∧
    (∀ w ∈ (wb ++ wa ++ [mkBin4 op dst ra rb]), SafeFieldWord w) ∧
    (∀ st : FluxGeomEvalState, RegsMatch valEnv live st.regs →
      let st' := (wb ++ wa ++ [mkBin4 op dst ra rb]).foldl (stepFluxGeomWord envBase) st
      st'.outVal = st.outVal ∧
      st'.regs dst = (FExpr.bin op a b).eval envBase valEnv ∧
      (∀ k, k ∉ (dst :: restFree) → st'.regs k = st.regs k)) := by
  refine ⟨hd, fun h => by simp at h, fun _ => List.mem_cons_self .., ?_, fun st hRegs => ?_⟩
  · intro w hw
    simp only [List.mem_append, List.mem_singleton] at hw
    rcases hw with (hw | hw) | rfl
    · exact hSafeB w hw
    · exact hSafeA w hw
    · exact safe_mkBin4 op dst ra rb
  · dsimp only
    simp only [List.foldl_append, List.foldl_cons, List.foldl_nil]
    rcases hEvalB st hRegs with ⟨hOut1, hRb1, hPres1⟩
    have hRegs1 : RegsMatch valEnv live (wb.foldl (stepFluxGeomWord envBase) st).regs := by
      intro p hp
      exact ⟨(hRegs p hp).1, fun hlt => by rw [hPres1 p.2 (hDisj p hp), (hRegs p hp).2 hlt]⟩
    rcases hEvalA _ hRegs1 with ⟨hOut2, hRa2, hPres2⟩
    rcases foldl_mkBin4_step envBase _ op dst ra rb hd hraLt hrbLt with ⟨hOut3, hDst3, hPres3⟩
    refine ⟨by rw [hOut3, hOut2, hOut1], ?_, fun k hk => ?_⟩
    · rw [hDst3, hRa2, hPres2 rb hrbNotRest, hRb1]; rfl
    · have hkNe : k ≠ dst := fun h => hk (h ▸ List.mem_cons_self ..)
      have hkNotRest : k ∉ restFree := fun h => hk (List.mem_cons_of_mem _ h)
      rw [hPres3 k hkNe, hPres2 k hkNotRest, hPres1 k hk]

theorem compileNoClobber_non_lvar_dst (live : List (Nat × Nat)) (dst : Nat) (restFree : List Nat)
    (e : FExpr) (r : Nat) (ws : List (BitVec 32))
    (hNotLvar : ∀ id, e ≠ .lvar id)
    (hComp : compileNoClobber live (dst :: restFree) e = some (r, ws)) :
    r = dst ∧ ws ≠ [] := by
  cases e with
  | lvar id => exact absurd rfl (hNotLvar id)
  | lit c => simp [compileNoClobber] at hComp; rcases hComp with ⟨rfl, rfl⟩; exact ⟨rfl, by simp⟩
  | param i => simp [compileNoClobber] at hComp; rcases hComp with ⟨rfl, rfl⟩; exact ⟨rfl, by simp⟩
  | bin op a b =>
    unfold compileNoClobber at hComp
    dsimp only at hComp
    cases a <;> cases b <;> dsimp only at hComp
    all_goals
      first
      | (split at hComp
         · simp only [Option.some.injEq, Prod.mk.injEq] at hComp
           rcases hComp with ⟨rfl, rfl⟩; exact ⟨rfl, by simp⟩
         · cases hComp)
      | (split at hComp <;>
          (split at hComp
           · cases hComp
           · split at hComp
             · cases hComp
             · simp only [Option.some.injEq, Prod.mk.injEq] at hComp
               rcases hComp with ⟨rfl, rfl⟩; exact ⟨rfl, by simp⟩))

theorem compileNoClobber_sound
    (envBase : BitVec 32) (valEnv : Nat → BitVec 32)
    (live : List (Nat × Nat)) (free : List Nat) (e : FExpr) (r : Nat) (ws : List (BitVec 32))
    (hLiveLt : ∀ p ∈ live, p.2 < 8)
    (hFreeLt : ∀ f ∈ free, f < 8)
    (hFreeNodup : free.Nodup)
    (hDisj : ∀ p ∈ live, p.2 ∉ free)
    (hWf : e.wf)
    (hComp : compileNoClobber live free e = some (r, ws)) :
    r < 8 ∧
    (ws = [] → ∃ id, (id, r) ∈ live) ∧
    (ws ≠ [] → r ∈ free) ∧
    (∀ w ∈ ws, SafeFieldWord w) ∧
    (∀ st : FluxGeomEvalState, RegsMatch valEnv live st.regs →
      let st' := ws.foldl (stepFluxGeomWord envBase) st
      st'.outVal = st.outVal ∧
      st'.regs r = e.eval envBase valEnv ∧
      (∀ k, k ∉ free → st'.regs k = st.regs k)) := by
  induction e generalizing free r ws with
  | lvar id =>
    unfold compileNoClobber lookupReg at hComp
    cases hf : live.find? (fun p => p.1 == id) with
    | none => simp [hf] at hComp
    | some p =>
      simp only [hf, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hComp
      rcases hComp with ⟨rfl, rfl⟩
      have hMem : (id, p.2) ∈ live := lookupReg_mem live id p.2 (by simp [hf])
      refine ⟨hLiveLt (id, p.2) hMem, (fun _ => ⟨id, hMem⟩), (fun h => absurd rfl h),
        (fun _ h => by cases h), (fun st hRegs => ⟨rfl, (hRegs (id, p.2) hMem).2 hWf, fun _ _ => rfl⟩)⟩
  | lit c =>
    cases free with
    | nil => simp [compileNoClobber] at hComp
    | cons dst restFree =>
      simp only [compileNoClobber, Option.some.injEq, Prod.mk.injEq] at hComp
      rcases hComp with ⟨rfl, rfl⟩
      have hd : dst < 8 := hFreeLt dst (List.mem_cons_self ..)
      refine ⟨hd, (fun h => by cases h), (fun _ => List.mem_cons_self ..),
        (fun w hw => by simp at hw; subst hw; exact safe_mkConst4 dst c hWf), (fun st _ => ?_)⟩
      dsimp only
      simp only [List.foldl_cons, List.foldl_nil, step_mkConst4 envBase st dst c hd hWf, FExpr.eval]
      refine ⟨trivial, by simp, fun k hk => ?_⟩
      have hNe : k ≠ dst := fun he => hk (he ▸ List.mem_cons_self ..)
      simp [beq_false_of_ne hNe]
  | param i =>
    cases free with
    | nil => simp [compileNoClobber] at hComp
    | cons dst restFree =>
      simp only [compileNoClobber, Option.some.injEq, Prod.mk.injEq] at hComp
      rcases hComp with ⟨rfl, rfl⟩
      have hd : dst < 8 := hFreeLt dst (List.mem_cons_self ..)
      refine ⟨hd, (fun h => by cases h), (fun _ => List.mem_cons_self ..),
        (fun w hw => by simp at hw; subst hw; exact safe_mkEnv4 dst i), (fun st _ => ?_)⟩
      dsimp only
      simp only [List.foldl_cons, List.foldl_nil, step_mkEnv4 envBase st dst i hd hWf, FExpr.eval]
      refine ⟨trivial, by simp, fun k hk => ?_⟩
      have hNe : k ≠ dst := fun he => hk (he ▸ List.mem_cons_self ..)
      simp [beq_false_of_ne hNe]
  | bin op a b iha ihb =>
    cases free with
    | nil => simp [compileNoClobber] at hComp
    | cons dst restFree =>
      have hd : dst < 8 := hFreeLt dst (List.mem_cons_self ..)
      have hRestLt : ∀ f ∈ restFree, f < 8 := fun f hf => hFreeLt f (List.mem_cons_of_mem _ hf)
      have hRestNodup : restFree.Nodup := (List.nodup_cons.mp hFreeNodup).2
      have hDstNotRest : dst ∉ restFree := (List.nodup_cons.mp hFreeNodup).1
      have hRestDisj : ∀ p ∈ live, p.2 ∉ restFree := fun p hp hm => hDisj p hp (List.mem_cons_of_mem _ hm)
      have hWa : a.wf := hWf.1
      have hWb : b.wf := hWf.2
      match a, b with
      | .lvar ia, .lvar ib =>
        unfold compileNoClobber lookupReg at hComp; dsimp only at hComp
        cases hfa : live.find? (fun p => p.1 == ia) with
        | none => simp [hfa] at hComp
        | some pa =>
          cases hfb : live.find? (fun p => p.1 == ib) with
          | none => simp [hfa, hfb] at hComp
          | some pb =>
            simp only [hfa, hfb, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hComp
            rcases hComp with ⟨rfl, rfl⟩
            have hMa : (ia, pa.2) ∈ live := lookupReg_mem live ia pa.2 (by simp [hfa])
            have hMb : (ib, pb.2) ∈ live := lookupReg_mem live ib pb.2 (by simp [hfb])
            refine ⟨hd, (fun h => by cases h), (fun _ => List.mem_cons_self ..),
              (fun w hw => by simp at hw; subst hw; exact safe_mkBin4 op dst pa.2 pb.2), (fun st hRegs => ?_)⟩
            simp only [List.foldl_cons, List.foldl_nil]
            rcases foldl_mkBin4_step envBase st op dst pa.2 pb.2 hd (hLiveLt (ia, pa.2) hMa) (hLiveLt (ib, pb.2) hMb) with ⟨hOut, hDst, hPres⟩
            exact ⟨hOut, by rw [hDst, (hRegs (ia, pa.2) hMa).2 hWa, (hRegs (ib, pb.2) hMb).2 hWb]; rfl,
              fun k hk => hPres k (fun he => hk (he ▸ List.mem_cons_self ..))⟩
      | .lvar ia, .lit c | .lvar ia, .param c | .lvar ia, .bin _ _ _ =>
        unfold compileNoClobber lookupReg at hComp; dsimp only at hComp
        cases hfa : live.find? (fun p => p.1 == ia) with
        | none => simp [hfa] at hComp
        | some pa =>
          simp only [hfa, Option.map_some] at hComp
          cases hcb : compileNoClobber live (dst :: restFree) _ with
          | none => rw [hcb] at hComp; cases hComp
          | some pb =>
            rcases pb with ⟨rb, wb⟩
            rw [hcb] at hComp
            simp only [Option.some.injEq, Prod.mk.injEq] at hComp
            rcases hComp with ⟨rfl, rfl⟩
            have hMa : (ia, pa.2) ∈ live := lookupReg_mem live ia pa.2 (by simp [hfa])
            rcases ihb (dst :: restFree) rb wb hFreeLt hFreeNodup hDisj hWb hcb with ⟨hrbLt, _, _, hSafeB, hEvalB⟩
            refine ⟨hd, (fun h => by simp at h), (fun _ => List.mem_cons_self ..), ?_, (fun st hRegs => ?_)⟩
            · intro w hw; simp only [List.mem_append, List.mem_singleton] at hw
              rcases hw with hw | rfl
              · exact hSafeB w hw
              · exact safe_mkBin4 op dst pa.2 rb
            · dsimp only; simp only [List.foldl_append, List.foldl_cons, List.foldl_nil]
              rcases hEvalB st hRegs with ⟨hOut1, hRb1, hPres1⟩
              rcases foldl_mkBin4_step envBase _ op dst pa.2 rb hd (hLiveLt (ia, pa.2) hMa) hrbLt with ⟨hOut2, hDst2, hPres2⟩
              refine ⟨by rw [hOut2, hOut1], ?_, fun k hk => by rw [hPres2 k (fun he => hk (he ▸ List.mem_cons_self ..)), hPres1 k hk]⟩
              rw [hDst2, hPres1 pa.2 (hDisj (ia, pa.2) hMa), (hRegs (ia, pa.2) hMa).2 hWa, hRb1]; rfl
      | .lit c, .lvar ib | .param c, .lvar ib | .bin _ _ _, .lvar ib =>
        unfold compileNoClobber lookupReg at hComp; dsimp only at hComp
        cases hfb : live.find? (fun p => p.1 == ib) with
        | none => simp [hfb] at hComp
        | some pb =>
          simp only [hfb, Option.map_some] at hComp
          cases hca : compileNoClobber live (dst :: restFree) _ with
          | none => rw [hca] at hComp; cases hComp
          | some pa =>
            rcases pa with ⟨ra, wa⟩
            rw [hca] at hComp
            simp only [Option.some.injEq, Prod.mk.injEq] at hComp
            rcases hComp with ⟨rfl, rfl⟩
            have hMb : (ib, pb.2) ∈ live := lookupReg_mem live ib pb.2 (by simp [hfb])
            rcases iha (dst :: restFree) ra wa hFreeLt hFreeNodup hDisj hWa hca with ⟨hraLt, _, _, hSafeA, hEvalA⟩
            refine ⟨hd, (fun h => by simp at h), (fun _ => List.mem_cons_self ..), ?_, (fun st hRegs => ?_)⟩
            · intro w hw; simp only [List.mem_append, List.mem_singleton] at hw
              rcases hw with hw | rfl
              · exact hSafeA w hw
              · exact safe_mkBin4 op dst ra pb.2
            · dsimp only; simp only [List.foldl_append, List.foldl_cons, List.foldl_nil]
              rcases hEvalA st hRegs with ⟨hOut1, hRa1, hPres1⟩
              rcases foldl_mkBin4_step envBase _ op dst ra pb.2 hd hraLt (hLiveLt (ib, pb.2) hMb) with ⟨hOut2, hDst2, hPres2⟩
              refine ⟨by rw [hOut2, hOut1], ?_, fun k hk => by rw [hPres2 k (fun he => hk (he ▸ List.mem_cons_self ..)), hPres1 k hk]⟩
              rw [hDst2, hRa1, hPres1 pb.2 (hDisj (ib, pb.2) hMb), (hRegs (ib, pb.2) hMb).2 hWb]; rfl
      | .lit _, .lit _ | .lit _, .param _ | .lit _, .bin _ _ _
      | .param _, .lit _ | .param _, .param _ | .param _, .bin _ _ _
      | .bin _ _ _, .lit _ | .bin _ _ _, .param _ | .bin _ _ _, .bin _ _ _ =>
        unfold compileNoClobber at hComp
        dsimp only at hComp
        split at hComp
        · cases hca : compileNoClobber live (dst :: restFree) _ with
          | none => rw [hca] at hComp; cases hComp
          | some pa =>
            rcases pa with ⟨ra, wa⟩
            rw [hca] at hComp
            cases hcb : compileNoClobber live restFree _ with
            | none => rw [hcb] at hComp; cases hComp
            | some pb =>
              rcases pb with ⟨rb, wb⟩
              rw [hcb] at hComp
              simp only [Option.some.injEq, Prod.mk.injEq] at hComp
              rcases hComp with ⟨rfl, rfl⟩
              have hRaEq : ra = dst := (compileNoClobber_non_lvar_dst live dst restFree _ ra wa (fun _ h => by cases h) hca).1
              rcases iha (dst :: restFree) ra wa hFreeLt hFreeNodup hDisj hWa hca with ⟨hraLt, _, _, hSafeA, hEvalA⟩
              rcases ihb restFree rb wb hRestLt hRestNodup hRestDisj hWb hcb with ⟨hrbLt, _, _, hSafeB, hEvalB⟩
              exact compileNoClobber_bin_combine envBase valEnv op _ _ live dst restFree ra rb wa wb
                hd hDisj hraLt hrbLt (hRaEq ▸ hDstNotRest) hSafeA hSafeB hEvalA hEvalB
        · cases hcb : compileNoClobber live (dst :: restFree) _ with
          | none => rw [hcb] at hComp; cases hComp
          | some pb =>
            rcases pb with ⟨rb, wb⟩
            rw [hcb] at hComp
            cases hca : compileNoClobber live restFree _ with
            | none => rw [hca] at hComp; cases hComp
            | some pa =>
              rcases pa with ⟨ra, wa⟩
              rw [hca] at hComp
              simp only [Option.some.injEq, Prod.mk.injEq] at hComp
              rcases hComp with ⟨rfl, rfl⟩
              have hRbEq : rb = dst := (compileNoClobber_non_lvar_dst live dst restFree _ rb wb (fun _ h => by cases h) hcb).1
              rcases ihb (dst :: restFree) rb wb hFreeLt hFreeNodup hDisj hWb hcb with ⟨hrbLt, _, _, hSafeB, hEvalB⟩
              rcases iha restFree ra wa hRestLt hRestNodup hRestDisj hWa hca with ⟨hraLt, _, _, hSafeA, hEvalA⟩
              exact compileNoClobber_bin_combine_rev envBase valEnv op _ _ live dst restFree ra rb wa wb
                hd hDisj hraLt hrbLt (hRbEq ▸ hDstNotRest) hSafeA hSafeB hEvalB hEvalA

def PoolsValid (keep dead : List (Nat × Nat)) (free : List Nat) : Prop :=
  (∀ p ∈ keep, p.2 < 8) ∧
  (∀ p ∈ dead, p.2 < 8) ∧
  (∀ r ∈ free, r < 8) ∧
  free.Nodup ∧
  (dead.map Prod.snd).Nodup ∧
  (∀ p ∈ keep, p.2 ∉ dead.map Prod.snd) ∧
  (∀ p ∈ keep, p.2 ∉ free) ∧
  (∀ p ∈ dead, p.2 ∉ free)

theorem nodup_filter {α : Type} {xs : List α} (p : α → Bool) (h : xs.Nodup) :
    (xs.filter p).Nodup := by
  induction xs with
  | nil => simp
  | cons x rest ih =>
    rcases List.nodup_cons.mp h with ⟨hNot, hRest⟩
    simp only [List.filter_cons]
    split
    · exact List.nodup_cons.mpr ⟨fun hm => hNot (List.mem_filter.mp hm).1, ih hRest⟩
    · exact ih hRest

theorem nodup_map_filter_snd (xs : List (Nat × Nat)) (p : Nat × Nat → Bool)
    (h : (xs.map Prod.snd).Nodup) :
    ((xs.filter p).map Prod.snd).Nodup := by
  induction xs with
  | nil => simp
  | cons x rest ih =>
    rcases List.nodup_cons.mp h with ⟨hNot, hRest⟩
    simp only [List.filter_cons]
    split
    · simp only [List.map_cons]
      refine List.nodup_cons.mpr ⟨fun hm => ?_, ih hRest⟩
      rcases List.mem_map.mp hm with ⟨q, hq, hEq⟩
      exact hNot (List.mem_map.mpr ⟨q, (List.mem_filter.mp hq).1, hEq⟩)
    · exact ih hRest

theorem nodup_append_of_disj {α : Type} {xs ys : List α}
    (hx : xs.Nodup) (hy : ys.Nodup) (hd : ∀ x ∈ xs, x ∉ ys) :
    (xs ++ ys).Nodup := by
  rw [List.nodup_append]
  exact ⟨hx, hy, fun a ha b hb hEq => hd a ha (hEq ▸ hb)⟩

theorem dead_snd_inj {dead : List (Nat × Nat)} (hNodup : (dead.map Prod.snd).Nodup)
    {p q : Nat × Nat} (hp : p ∈ dead) (hq : q ∈ dead) (hEq : q.2 = p.2) : p = q := by
  induction dead with
  | nil => cases hp
  | cons d rest ih =>
    rcases List.nodup_cons.mp hNodup with ⟨hNotD, hRestD⟩
    rcases List.mem_cons.mp hp with rfl | hp' <;> rcases List.mem_cons.mp hq with rfl | hq'
    · rfl
    · exact absurd (List.mem_map.mpr ⟨q, hq', hEq⟩) hNotD
    · exact absurd (List.mem_map.mpr ⟨p, hp', hEq.symm⟩) hNotD
    · exact ih hRestD hp' hq'

theorem two_child_pool_step
    (envBase : BitVec 32) (valEnv : Nat → BitVec 32)
    (e1 e2 : FExpr) (keep dead deadUsed : List (Nat × Nat)) (free' : List Nat)
    (hPoolK : ∀ p ∈ keep, p.2 < 8)
    (hPoolD : ∀ p ∈ dead, p.2 < 8)
    (hFree'Lt : ∀ f ∈ free', f < 8)
    (hFree'Nodup : free'.Nodup)
    (hDeadNodup : (dead.map Prod.snd).Nodup)
    (hKeepDeadDisj : ∀ p ∈ keep, p.2 ∉ dead.map Prod.snd)
    (hDisjAll : ∀ p ∈ (keep ++ deadUsed), p.2 ∉ free')
    (hDeadUsedSub : ∀ p ∈ deadUsed, p ∈ dead)
    (hDeadUsedNodup : (deadUsed.map Prod.snd).Nodup)
    (r1 r2 dst : Nat) (w1 w2 : List (BitVec 32))
    (hPick :
      (if !(keep.map Prod.snd).contains r1 then some r1
       else if !(keep.map Prod.snd).contains r2 then some r2
       else ((deadUsed.map Prod.snd ++ free').filter (fun rr => !(keep.map Prod.snd).contains rr)).head?) = some dst)
    (hRun1 : PoolsValid (keep ++ deadUsed.filter (fun p => e2.usesVar p.1))
                        (deadUsed.filter (fun p => !e2.usesVar p.1)) free' →
      r1 < 8 ∧ (∀ w ∈ w1, SafeFieldWord w) ∧
      ∀ st, RegsMatch valEnv (keep ++ deadUsed.filter (fun p => e2.usesVar p.1)) st.regs →
            RegsMatch valEnv (deadUsed.filter (fun p => !e2.usesVar p.1)) st.regs →
        let st1 := w1.foldl (stepFluxGeomWord envBase) st
        st1.outVal = st.outVal ∧ st1.regs r1 = e1.eval envBase valEnv ∧
        (∀ p ∈ (keep ++ deadUsed.filter (fun p => e2.usesVar p.1)), st1.regs p.2 = st.regs p.2))
    (hRun2 :
      let deadKeep2 := deadUsed.filter (fun p => e2.usesVar p.1)
      let deadOnly1 := deadUsed.filter (fun p => !e2.usesVar p.1)
      let reclaimed := (deadOnly1.map Prod.snd ++ free').filter (· != r1)
      let deadKeep2' := deadKeep2.filter (fun p => p.2 != r1)
      let keepFor2 := keep ++ deadKeep2.filter (fun p => p.2 == r1) ++
        (if (keep ++ deadKeep2).any (fun p => p.2 == r1) then [] else [(9999, r1)])
      PoolsValid keepFor2 deadKeep2' reclaimed →
      r2 < 8 ∧ (∀ w ∈ w2, SafeFieldWord w) ∧
      ∀ st1, RegsMatch valEnv keepFor2 st1.regs → RegsMatch valEnv deadKeep2' st1.regs →
        let st2 := w2.foldl (stepFluxGeomWord envBase) st1
        st2.outVal = st1.outVal ∧ st2.regs r2 = e2.eval envBase valEnv ∧
        (∀ p ∈ keepFor2, st2.regs p.2 = st1.regs p.2)) :
    r1 < 8 ∧ r2 < 8 ∧ dst < 8 ∧ dst ∉ keep.map Prod.snd ∧
    (∀ w ∈ w1, SafeFieldWord w) ∧ (∀ w ∈ w2, SafeFieldWord w) ∧
    (∀ st : FluxGeomEvalState, RegsMatch valEnv keep st.regs → RegsMatch valEnv dead st.regs →
      let st2 := (w1 ++ w2).foldl (stepFluxGeomWord envBase) st
      st2.outVal = st.outVal ∧
      st2.regs r1 = e1.eval envBase valEnv ∧
      st2.regs r2 = e2.eval envBase valEnv ∧
      (∀ p ∈ keep, st2.regs p.2 = st.regs p.2)) := by
  let deadKeep2 := deadUsed.filter (fun p => e2.usesVar p.1)
  let deadOnly1 := deadUsed.filter (fun p => !e2.usesVar p.1)
  have hPool1 : PoolsValid (keep ++ deadKeep2) deadOnly1 free' := by
    refine ⟨?_, ?_, hFree'Lt, hFree'Nodup, ?_, ?_, ?_, ?_⟩
    · intro p hp
      rcases List.mem_append.mp hp with hp | hp
      · exact hPoolK p hp
      · exact hPoolD p (hDeadUsedSub p (List.mem_filter.mp hp).1)
    · intro p hp; exact hPoolD p (hDeadUsedSub p (List.mem_filter.mp hp).1)
    · exact nodup_map_filter_snd _ _ hDeadUsedNodup
    · intro p hp hm
      rcases List.mem_map.mp hm with ⟨q, hq, hEq⟩
      rcases List.mem_filter.mp hq with ⟨hqU, hqNot2⟩
      have hqD := hDeadUsedSub q hqU
      rcases List.mem_append.mp hp with hp | hp
      · exact hKeepDeadDisj p hp (List.mem_map.mpr ⟨q, hqD, hEq⟩)
      · rcases List.mem_filter.mp hp with ⟨hpU, hp2⟩
        have := dead_snd_inj hDeadNodup (hDeadUsedSub p hpU) hqD hEq
        subst this; simp [hp2] at hqNot2
    · intro p hp hm
      rcases List.mem_append.mp hp with hp | hp
      · exact hDisjAll p (List.mem_append_left _ hp) hm
      · exact hDisjAll p (List.mem_append_right _ (List.mem_filter.mp hp).1) hm
    · intro p hp hm
      exact hDisjAll p (List.mem_append_right _ (List.mem_filter.mp hp).1) hm
  rcases hRun1 hPool1 with ⟨hr1Lt, hSafe1, hEv1⟩
  let reclaimed := (deadOnly1.map Prod.snd ++ free').filter (· != r1)
  let deadKeep2' := deadKeep2.filter (fun p => p.2 != r1)
  let keepFor2 := keep ++ deadKeep2.filter (fun p => p.2 == r1) ++
    (if (keep ++ deadKeep2).any (fun p => p.2 == r1) then [] else [(9999, r1)])
  have hPool2 : PoolsValid keepFor2 deadKeep2' reclaimed := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro p hp
      rcases List.mem_append.mp hp with hp | hp
      · rcases List.mem_append.mp hp with hp | hp
        · exact hPoolK p hp
        · exact hPoolD p (hDeadUsedSub p (List.mem_filter.mp (List.mem_filter.mp hp).1).1)
      · split at hp
        · cases hp
        · simp at hp; subst hp; exact hr1Lt
    · intro p hp; exact hPoolD p (hDeadUsedSub p (List.mem_filter.mp (List.mem_filter.mp hp).1).1)
    · intro f hf
      rcases List.mem_append.mp (List.mem_filter.mp hf).1 with hf | hf
      · rcases List.mem_map.mp hf with ⟨q, hq, rfl⟩
        exact hPoolD q (hDeadUsedSub q (List.mem_filter.mp hq).1)
      · exact hFree'Lt f hf
    · refine nodup_filter _ (nodup_append_of_disj hPool1.2.2.2.2.1 hFree'Nodup ?_)
      intro x hx hm
      rcases List.mem_map.mp hx with ⟨q, hq, rfl⟩
      exact hPool1.2.2.2.2.2.2.2 q hq hm
    · exact nodup_map_filter_snd _ _ (nodup_map_filter_snd _ _ hDeadUsedNodup)
    · intro p hp hm
      rcases List.mem_map.mp hm with ⟨q, hq, hEq⟩
      rcases List.mem_filter.mp hq with ⟨hq2, hqNeR1⟩
      have hqD := hDeadUsedSub q (List.mem_filter.mp hq2).1
      rcases List.mem_append.mp hp with hp | hp
      · rcases List.mem_append.mp hp with hp | hp
        · exact hKeepDeadDisj p hp (List.mem_map.mpr ⟨q, hqD, hEq⟩)
        · rcases List.mem_filter.mp hp with ⟨_, hpEqR1⟩
          have hEqR1 : p.2 = r1 := beq_iff_eq.mp hpEqR1
          rw [hEqR1] at hEq; simp [hEq] at hqNeR1
      · split at hp
        · cases hp
        · simp only [List.mem_singleton] at hp; subst hp
          dsimp only at hEq; simp [hEq] at hqNeR1
    · intro p hp hm
      rcases List.mem_filter.mp hm with ⟨hmIn, hmNeR1⟩
      rcases List.mem_append.mp hp with hp | hp
      · rcases List.mem_append.mp hp with hp | hp
        · rcases List.mem_append.mp hmIn with hmIn | hmIn
          · exact hPool1.2.2.2.2.2.1 p (List.mem_append_left _ hp) hmIn
          · exact hPool1.2.2.2.2.2.2.1 p (List.mem_append_left _ hp) hmIn
        · rcases List.mem_filter.mp hp with ⟨_, hpEqR1⟩
          have : p.2 = r1 := beq_iff_eq.mp hpEqR1
          simp [this] at hmNeR1
      · split at hp
        · cases hp
        · simp only [List.mem_singleton] at hp; subst hp; simp at hmNeR1
    · intro p hp hm
      rcases List.mem_filter.mp hm with ⟨hmIn, _⟩
      rcases List.mem_filter.mp hp with ⟨hp2, _⟩
      rcases List.mem_append.mp hmIn with hmIn | hmIn
      · exact hPool1.2.2.2.2.2.1 p (List.mem_append_right _ hp2) hmIn
      · exact hPool1.2.2.2.2.2.2.1 p (List.mem_append_right _ hp2) hmIn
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
  dsimp only
  rw [List.foldl_append]
  have hKeep1 : RegsMatch valEnv (keep ++ deadKeep2) st.regs := by
    intro p hp
    rcases List.mem_append.mp hp with hp | hp
    · exact hKeep p hp
    · exact hDead p (hDeadUsedSub p (List.mem_filter.mp hp).1)
  have hDead1 : RegsMatch valEnv deadOnly1 st.regs := fun p hp =>
    hDead p (hDeadUsedSub p (List.mem_filter.mp hp).1)
  rcases hEv1 st hKeep1 hDead1 with ⟨hOut1, hVal1, hPres1⟩
  have hKeep2 : RegsMatch valEnv keepFor2 (w1.foldl (stepFluxGeomWord envBase) st).regs := by
    intro p hp
    rcases List.mem_append.mp hp with hp | hp
    · rcases List.mem_append.mp hp with hp | hp
      · exact ⟨(hKeep p hp).1, fun hlt => by rw [hPres1 p (List.mem_append_left _ hp), (hKeep p hp).2 hlt]⟩
      · have hp2 := (List.mem_filter.mp hp).1
        have hpD := hDeadUsedSub p (List.mem_filter.mp hp2).1
        exact ⟨(hDead p hpD).1, fun hlt => by rw [hPres1 p (List.mem_append_right _ hp2), (hDead p hpD).2 hlt]⟩
    · split at hp
      · cases hp
      · simp only [List.mem_singleton] at hp; subst hp
        exact ⟨hr1Lt, fun hlt => by omega⟩
  have hDead2 : RegsMatch valEnv deadKeep2' (w1.foldl (stepFluxGeomWord envBase) st).regs := by
    intro p hp
    have hp2 := (List.mem_filter.mp hp).1
    have hpD := hDeadUsedSub p (List.mem_filter.mp hp2).1
    exact ⟨(hDead p hpD).1, fun hlt => by rw [hPres1 p (List.mem_append_right _ hp2), (hDead p hpD).2 hlt]⟩
  rcases hEv2 _ hKeep2 hDead2 with ⟨hOut2, hVal2, hPres2⟩
  have hR1InKeepFor2 : ∃ p ∈ keepFor2, p.2 = r1 := by
    by_cases hAny : (keep ++ deadKeep2).any (fun p => p.2 == r1) = true
    · rcases List.any_eq_true.mp hAny with ⟨p, hpIn, hpEq⟩
      have hEq : p.2 = r1 := beq_iff_eq.mp hpEq
      rcases List.mem_append.mp hpIn with hpK | hpDK
      · exact ⟨p, List.mem_append_left _ (List.mem_append_left _ hpK), hEq⟩
      · exact ⟨p, List.mem_append_left _ (List.mem_append_right _ (List.mem_filter.mpr ⟨hpDK, hpEq⟩)), hEq⟩
    · simp only [Bool.not_eq_true] at hAny
      exact ⟨(9999, r1), List.mem_append_right _ (by simp [hAny]), rfl⟩
  rcases hR1InKeepFor2 with ⟨pr1, hPr1Mem, hPr1Eq⟩
  refine ⟨by rw [hOut2, hOut1], ?_, hVal2, fun p hp => ?_⟩
  · rw [← hPr1Eq, hPres2 pr1 hPr1Mem, hPr1Eq, hVal1]
  · rw [hPres2 p (List.mem_append_left _ (List.mem_append_left _ hp)), hPres1 p (List.mem_append_left _ hp)]

private theorem compileDestructive_nc_sound
    (envBase : BitVec 32) (valEnv : Nat → BitVec 32)
    (e : FExpr) (keep dead : List (Nat × Nat)) (free : List Nat) (r : Nat) (ws : List (BitVec 32))
    (hPool : PoolsValid keep dead free) (hWf : e.wf)
    (hNC : compileNoClobber (keep ++ dead.filter (fun p => e.usesVar p.1))
        (free ++ (dead.filter (fun p => !e.usesVar p.1)).map Prod.snd) e = some (r, ws)) :
    r < 8 ∧ (∀ w ∈ ws, SafeFieldWord w) ∧
    (∀ st : FluxGeomEvalState,
      RegsMatch valEnv keep st.regs → RegsMatch valEnv dead st.regs →
      let st' := ws.foldl (stepFluxGeomWord envBase) st
      st'.outVal = st.outVal ∧
      st'.regs r = e.eval envBase valEnv ∧
      (∀ p ∈ keep, st'.regs p.2 = st.regs p.2)) := by
  have hFree'Lt : ∀ f ∈ (free ++ (dead.filter (fun p => !e.usesVar p.1)).map Prod.snd), f < 8 := by
    intro f hf
    rcases List.mem_append.mp hf with hf | hf
    · exact hPool.2.2.1 f hf
    · rcases List.mem_map.mp hf with ⟨q, hq, rfl⟩
      exact hPool.2.1 q (List.mem_filter.mp hq).1
  have hFree'Nodup : (free ++ (dead.filter (fun p => !e.usesVar p.1)).map Prod.snd).Nodup := by
    refine nodup_append_of_disj hPool.2.2.2.1 (nodup_map_filter_snd _ _ hPool.2.2.2.2.1) ?_
    intro x hx hm
    rcases List.mem_map.mp hm with ⟨q, hq, rfl⟩
    exact hPool.2.2.2.2.2.2.2 q (List.mem_filter.mp hq).1 hx
  have hLiveLt : ∀ p ∈ (keep ++ dead.filter (fun p => e.usesVar p.1)), p.2 < 8 := by
    intro p hp
    rcases List.mem_append.mp hp with hp | hp
    · exact hPool.1 p hp
    · exact hPool.2.1 p (List.mem_filter.mp hp).1
  have hDisj : ∀ p ∈ (keep ++ dead.filter (fun p => e.usesVar p.1)),
      p.2 ∉ (free ++ (dead.filter (fun p => !e.usesVar p.1)).map Prod.snd) := by
    intro p hp hm
    rcases List.mem_append.mp hp with hp | hp
    · rcases List.mem_append.mp hm with hm | hm
      · exact hPool.2.2.2.2.2.2.1 p hp hm
      · rcases List.mem_map.mp hm with ⟨q, hq, hEq⟩
        exact hPool.2.2.2.2.2.1 p hp (List.mem_map.mpr ⟨q, (List.mem_filter.mp hq).1, hEq⟩)
    · rcases List.mem_filter.mp hp with ⟨hpD, hpUse⟩
      rcases List.mem_append.mp hm with hm | hm
      · exact hPool.2.2.2.2.2.2.2 p hpD hm
      · rcases List.mem_map.mp hm with ⟨q, hq, hEq⟩
        rcases List.mem_filter.mp hq with ⟨hqD, hqNotUse⟩
        have := dead_snd_inj hPool.2.2.2.2.1 hpD hqD hEq; subst this; simp [hpUse] at hqNotUse
  rcases compileNoClobber_sound envBase valEnv _ _ e r ws hLiveLt hFree'Lt hFree'Nodup hDisj hWf hNC with
    ⟨hrLt, _, _, hSafe, hEval⟩
  refine ⟨hrLt, hSafe, fun st hKeep hDead => ?_⟩
  have hAll : RegsMatch valEnv (keep ++ dead.filter (fun p => e.usesVar p.1)) st.regs := by
    intro p hp
    rcases List.mem_append.mp hp with hp | hp
    · exact hKeep p hp
    · exact hDead p (List.mem_filter.mp hp).1
  rcases hEval st hAll with ⟨hOut, hVal, hPres⟩
  exact ⟨hOut, hVal, fun p hp => hPres p.2 (hDisj p (List.mem_append_left _ hp))⟩

theorem compileDestructive_sound
    (envBase : BitVec 32) (valEnv : Nat → BitVec 32)
    (e : FExpr) (keep dead : List (Nat × Nat)) (free : List Nat) (r : Nat) (ws : List (BitVec 32))
    (hPool : PoolsValid keep dead free)
    (hWf : e.wf)
    (hComp : compileDestructive keep dead free e = some (r, ws)) :
    r < 8 ∧
    (∀ w ∈ ws, SafeFieldWord w) ∧
    (∀ st : FluxGeomEvalState,
      RegsMatch valEnv keep st.regs → RegsMatch valEnv dead st.regs →
      let st' := ws.foldl (stepFluxGeomWord envBase) st
      st'.outVal = st.outVal ∧
      st'.regs r = e.eval envBase valEnv ∧
      (∀ p ∈ keep, st'.regs p.2 = st.regs p.2)) := by
  induction e generalizing keep dead free r ws with
  | lit c =>
    unfold compileDestructive at hComp; dsimp only at hComp
    cases hNC : compileNoClobber (keep ++ dead.filter (fun p => (FExpr.lit c).usesVar p.1))
        (free ++ (dead.filter (fun p => !(FExpr.lit c).usesVar p.1)).map Prod.snd) (.lit c) with
    | none => rw [hNC] at hComp; cases hComp
    | some res => rw [hNC] at hComp; simp only [Option.some.injEq] at hComp; subst hComp
                  exact compileDestructive_nc_sound envBase valEnv (.lit c) keep dead free r ws hPool hWf hNC
  | param i =>
    unfold compileDestructive at hComp; dsimp only at hComp
    cases hNC : compileNoClobber (keep ++ dead.filter (fun p => (FExpr.param i).usesVar p.1))
        (free ++ (dead.filter (fun p => !(FExpr.param i).usesVar p.1)).map Prod.snd) (.param i) with
    | none => rw [hNC] at hComp; cases hComp
    | some res => rw [hNC] at hComp; simp only [Option.some.injEq] at hComp; subst hComp
                  exact compileDestructive_nc_sound envBase valEnv (.param i) keep dead free r ws hPool hWf hNC
  | lvar id =>
    unfold compileDestructive at hComp; dsimp only at hComp
    cases hNC : compileNoClobber (keep ++ dead.filter (fun p => (FExpr.lvar id).usesVar p.1))
        (free ++ (dead.filter (fun p => !(FExpr.lvar id).usesVar p.1)).map Prod.snd) (.lvar id) with
    | none => rw [hNC] at hComp; cases hComp
    | some res => rw [hNC] at hComp; simp only [Option.some.injEq] at hComp; subst hComp
                  exact compileDestructive_nc_sound envBase valEnv (.lvar id) keep dead free r ws hPool hWf hNC
  | bin op a b iha ihb =>
    unfold compileDestructive at hComp
    dsimp only at hComp
    let deadUsed := dead.filter (fun p => (FExpr.bin op a b).usesVar p.1)
    let deadUnusedRegs := (dead.filter (fun p => !(FExpr.bin op a b).usesVar p.1)).map Prod.snd
    let free' := free ++ deadUnusedRegs
    let allLive := keep ++ deadUsed
    have hFree'Lt : ∀ f ∈ free', f < 8 := by
      intro f hf
      rcases List.mem_append.mp hf with hf | hf
      · exact hPool.2.2.1 f hf
      · rcases List.mem_map.mp hf with ⟨q, hq, rfl⟩
        exact hPool.2.1 q (List.mem_filter.mp hq).1
    have hFree'Nodup : free'.Nodup := by
      refine nodup_append_of_disj hPool.2.2.2.1 (nodup_map_filter_snd _ _ hPool.2.2.2.2.1) ?_
      intro x hx hm
      rcases List.mem_map.mp hm with ⟨q, hq, rfl⟩
      exact hPool.2.2.2.2.2.2.2 q (List.mem_filter.mp hq).1 hx
    have hAllLiveLt : ∀ p ∈ allLive, p.2 < 8 := by
      intro p hp
      rcases List.mem_append.mp hp with hp | hp
      · exact hPool.1 p hp
      · exact hPool.2.1 p (List.mem_filter.mp hp).1
    have hDisjAll : ∀ p ∈ allLive, p.2 ∉ free' := by
      intro p hp hm
      rcases List.mem_append.mp hp with hp | hp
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
    cases hNC : compileNoClobber allLive free' (.bin op a b) with
    | some res =>
      rw [hNC] at hComp
      simp only [Option.some.injEq] at hComp; subst hComp
      rcases compileNoClobber_sound envBase valEnv allLive free' (.bin op a b) r ws
        hAllLiveLt hFree'Lt hFree'Nodup hDisjAll hWf hNC with ⟨hrLt, _, _, hSafe, hEval⟩
      refine ⟨hrLt, hSafe, fun st hKeep hDead => ?_⟩
      have hAll : RegsMatch valEnv allLive st.regs := by
        intro p hp
        rcases List.mem_append.mp hp with hp | hp
        · exact hKeep p hp
        · exact hDead p (List.mem_filter.mp hp).1
      rcases hEval st hAll with ⟨hOut, hVal, hPres⟩
      exact ⟨hOut, hVal, fun p hp => hPres p.2 (hDisjAll p (List.mem_append_left _ hp))⟩
    | none =>
      rw [hNC] at hComp; dsimp only at hComp
      have hDUsub : ∀ p ∈ deadUsed, p ∈ dead := fun p hp => (List.mem_filter.mp hp).1
      have hDUnodup : (deadUsed.map Prod.snd).Nodup := nodup_map_filter_snd _ _ hPool.2.2.2.2.1
      split at hComp
      · rename_i res hAB
        simp only [Option.some.injEq] at hComp; subst hComp
        cases hC1 : compileDestructive (keep ++ deadUsed.filter (fun p => b.usesVar p.1))
            (deadUsed.filter (fun p => !b.usesVar p.1)) free' a with
        | none => rw [hC1] at hAB; cases hAB
        | some p1 =>
          rcases p1 with ⟨r1, w1⟩; rw [hC1] at hAB; dsimp only at hAB
          cases hC2 : compileDestructive _ _ _ b with
          | none => rw [hC2] at hAB; cases hAB
          | some p2 =>
            rcases p2 with ⟨r2, w2⟩; rw [hC2] at hAB; dsimp only at hAB
            cases hPk : (if !(keep.map Prod.snd).contains r1 then some r1
                         else if !(keep.map Prod.snd).contains r2 then some r2
                         else ((deadUsed.map Prod.snd ++ free').filter (fun rr => !(keep.map Prod.snd).contains rr)).head?) with
            | none => rw [hPk] at hAB; cases hAB
            | some dst =>
              rw [hPk] at hAB
              simp only [Option.some.injEq, Prod.mk.injEq] at hAB
              rcases hAB with ⟨rfl, rfl⟩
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
              · dsimp only
                rw [List.foldl_append]; simp only [List.foldl_cons, List.foldl_nil]
                rcases hEv12 st hKeep hDead with ⟨hOut12, hV1, hV2, hPres12⟩
                rcases foldl_mkBin4_step envBase _ op dst r1 r2 hdstLt hr1Lt hr2Lt with ⟨hOut3, hDst3, hPres3⟩
                refine ⟨by rw [hOut3, hOut12], by rw [hDst3, hV1, hV2]; rfl, fun p hp => ?_⟩
                have hNe : p.2 ≠ dst := fun he => hdstNotK (he ▸ List.mem_map.mpr ⟨p, hp, rfl⟩)
                rw [hPres3 p.2 hNe, hPres12 p hp]
      · cases hC1 : compileDestructive (keep ++ deadUsed.filter (fun p => a.usesVar p.1))
            (deadUsed.filter (fun p => !a.usesVar p.1)) free' b with
        | none => rw [hC1] at hComp; cases hComp
        | some p1 =>
          rcases p1 with ⟨r2, w2⟩; rw [hC1] at hComp; dsimp only at hComp
          cases hC2 : compileDestructive _ _ _ a with
          | none => rw [hC2] at hComp; cases hComp
          | some p2 =>
            rcases p2 with ⟨r1, w1⟩; rw [hC2] at hComp; dsimp only at hComp
            cases hPk : (if !(keep.map Prod.snd).contains r2 then some r2
                         else if !(keep.map Prod.snd).contains r1 then some r1
                         else ((deadUsed.map Prod.snd ++ free').filter (fun rr => !(keep.map Prod.snd).contains rr)).head?) with
            | none => rw [hPk] at hComp; cases hComp
            | some dst =>
              rw [hPk] at hComp
              simp only [Option.some.injEq, Prod.mk.injEq] at hComp
              rcases hComp with ⟨rfl, rfl⟩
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
              · dsimp only
                rw [List.foldl_append]; simp only [List.foldl_cons, List.foldl_nil]
                rcases hEv21 st hKeep hDead with ⟨hOut21, hV2, hV1, hPres21⟩
                rcases foldl_mkBin4_step envBase _ op dst r1 r2 hdstLt hr1Lt hr2Lt with ⟨hOut3, hDst3, hPres3⟩
                refine ⟨by rw [hOut3, hOut21], by rw [hDst3, hV1, hV2]; rfl, fun p hp => ?_⟩
                have hNe : p.2 ≠ dst := fun he => hdstNotK (he ▸ List.mem_map.mpr ⟨p, hp, rfl⟩)
                rw [hPres3 p.2 hNe, hPres21 p hp]

end Wrela.Proof.Epoch2.LowerGpuWords
