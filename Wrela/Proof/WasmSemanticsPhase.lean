/-
Stage D WASM Runtime Proof for Full `PhaseIsa` VM Refinement (`deck_phase_run`)
— Clause 4 of `VerifiedWasmSemantics` (`Wrela.Proof.WasmSemanticsPhase`).

Proves bit-exact simulation between `evalWasmBytesCall emitDeckWasmBytes "deck_phase_run"`
and `LowerRefinement.evalPhaseStream` across ALL `53` modeled `PhaseOp`s and ALL `75`
unmodeled/illegal 7-bit opcodes, with exact `[0x44000, 0x4430C)` memory frame preservation.

Zero `sorry`, zero custom axioms, zero `Lean.*`/`Mathlib.*` imports, zero wildcards.
-/

import Wrela.Spec.PhaseIsa
import Wrela.Spec.LowerRefinement
import Wrela.Spec.WasmSemantics
import Wrela.Impl.Deck.EmitPhaseVm
import Wrela.Impl.Deck.EmitWasm
import Wrela.Proof.WasmSemanticsCodec
import Wrela.Proof.WasmSemanticsCore

namespace Wrela.Proof.WasmSemanticsPhase

open Wrela.Spec.PhaseIsa
open Wrela.Spec.LowerRefinement
open Wrela.Spec.WasmSemantics
open Wrela.Impl.Deck.EmitPhaseVm
open Wrela.Impl.Deck.EmitWasm
open Wrela.Proof.WasmSemanticsCodec
open Wrela.Proof.WasmSemanticsCore

-- ============================================================================
-- Section 1: Frame Relation, Bit-Field Lemmas & `PhaseMemRel` Update Helpers
-- ============================================================================

def PhaseFrame (m' m : WasmMem) : Prop :=
  ∀ addr, addr < wasmMemPhaseReg32Base ∨ wasmMemPhaseStateBase + 12 ≤ addr → m'.bytes addr = m.bytes addr

theorem phaseFrame_refl (m : WasmMem) : PhaseFrame m m := fun _ _ => rfl

theorem phaseFrame_trans {m1 m2 m3 : WasmMem} (h1 : PhaseFrame m3 m2) (h2 : PhaseFrame m2 m1) :
    PhaseFrame m3 m1 := fun a ha => (h1 a ha).trans (h2 a ha)

private theorem bv_and_mask_toNat (x : BitVec 32) (n : Nat) (hn : n < 32) :
    (x &&& BitVec.ofNat 32 (2 ^ n - 1)).toNat = (x.truncate n).toNat := by
  have hEq : (x &&& BitVec.ofNat 32 (2 ^ n - 1)) = (x.truncate n).zeroExtend 32 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_setWidth, BitVec.getLsbD_ofNat, hi, decide_true, Bool.true_and]
    by_cases hIn : i < n
    · have hBit : (2 ^ n - 1).testBit i = true := by
        rw [Nat.testBit_two_pow_sub_one]; exact decide_eq_true hIn
      simp [hIn, hBit]
    · have hBit : (2 ^ n - 1).testBit i = false := by
        rw [Nat.testBit_two_pow_sub_one]; exact decide_eq_false hIn
      simp [hIn, hBit]
  rw [hEq, BitVec.toNat_setWidth, Nat.mod_eq_of_lt]
  exact Nat.lt_trans (BitVec.isLt _) (Nat.pow_lt_pow_right (by omega) hn)

private theorem bv_sshiftRight19_eq_signExtend13 (w : BitVec 32) :
    BitVec.sshiftRight w 19 = BitVec.signExtend 32 ((w >>> 19).truncate 13) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [BitVec.getLsbD_sshiftRight, BitVec.getLsbD_signExtend]
  simp only [hi, decide_true, Bool.true_and]
  by_cases h13 : i < 13
  · have hNot32 : ¬(32 ≤ i) := by omega
    have hAdd : i + 19 < 32 := by omega
    simp [h13, hNot32, hAdd, Nat.add_comm]
  · have hNot32 : ¬(32 ≤ i) := by omega
    simp [h13, hNot32, BitVec.msb_eq_getLsbD_last]; omega

private theorem bv_ushiftRight19_eq_zext13 (w : BitVec 32) :
    w >>> 19 = ((w >>> 19).truncate 13).zeroExtend 32 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_setWidth, hi, decide_true, Bool.true_and]
  by_cases h13 : i < 13
  · simp [h13]
  · simp [h13, BitVec.getLsbD_of_ge w (19 + i) (by omega)]

private theorem bv_ushiftRight7_toNat (w : BitVec 32) :
    (w >>> 7).toNat = ((w >>> 7).truncate 25).toNat := by
  have h : w >>> 7 = ((w >>> 7).truncate 25).zeroExtend 32 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_setWidth, hi, decide_true, Bool.true_and]
    by_cases h25 : i < 25
    · simp [h25]
    · simp [h25, BitVec.getLsbD_of_ge w (7 + i) (by omega)]
  conv => lhs; rw [h]
  rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans (BitVec.isLt _) (by decide))]

private theorem bv_ushiftRight13_toNat (w : BitVec 32) :
    (w >>> 13).toNat = ((w >>> 13).truncate 19).toNat := by
  have h : w >>> 13 = ((w >>> 13).truncate 19).zeroExtend 32 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_setWidth, hi, decide_true, Bool.true_and]
    by_cases h19 : i < 19
    · simp [h19]
    · simp [h19, BitVec.getLsbD_of_ge w (13 + i) (by omega)]
  conv => lhs; rw [h]
  rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans (BitVec.isLt _) (by decide))]

private theorem reg32Get_reg32Set (regs : List (BitVec 32)) (hLen : regs.length = 64)
    (rd r : Nat) (hrd : rd < 64) (v : BitVec 32) :
    reg32Get (reg32Set regs rd v) r = if r = rd then v else reg32Get regs r := by
  unfold reg32Get reg32Set
  by_cases hEq : r = rd
  · subst hEq
    simp [List.getD, List.getElem?_set_self (by omega : r < regs.length)]
  · simp [hEq, List.getD, List.getElem?_set_ne (by omega : rd ≠ r)]

private theorem reg64Get_reg64Set (regs : List (BitVec 64)) (hLen : regs.length = 64)
    (rd r : Nat) (hrd : rd < 64) (v : BitVec 64) :
    reg64Get (reg64Set regs rd v) r = if r = rd then v else reg64Get regs r := by
  unfold reg64Get reg64Set
  by_cases hEq : r = rd
  · subst hEq
    simp [List.getD, List.getElem?_set_self (by omega : r < regs.length)]
  · simp [hEq, List.getD, List.getElem?_set_ne (by omega : rd ≠ r)]

private theorem reg32Set_length (regs : List (BitVec 32)) (rd : Nat) (v : BitVec 32) :
    (reg32Set regs rd v).length = regs.length := by
  unfold reg32Set; simp

private theorem reg64Set_length (regs : List (BitVec 64)) (rd : Nat) (v : BitVec 64) :
    (reg64Set regs rd v).length = regs.length := by
  unfold reg64Set; simp

private theorem phaseMemRel_setReg32 {mem m1 : WasmMem} {words : List (BitVec 32)} {st : PhaseExecState}
    (hRel : PhaseMemRel mem words st) {rd : Nat} (hrd : rd < 64) (v : BitVec 32)
    (hW : wasmWriteU32LE mem (wasmMemPhaseReg32Base + rd * 4) v = some m1) :
    PhaseMemRel m1 words { st with regs32 := reg32Set st.regs32 rd v } ∧ PhaseFrame m1 mem := by
  rcases hRel with ⟨hP, hWL, hPcLt, hL32, hL64, hProg, hR32, hR64, hPc, hHalt, hTrap⟩
  have hP1 : m1.pages = 16 := (wasmWriteU32LE_pages hW).trans hP
  refine ⟨⟨hP1, hWL, hPcLt, by rw [reg32Set_length, hL32], hL64, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro i hi
    rw [wasmReadU32LE_writeU32LE_disjoint hW (Or.inl (by unfold wasmMemPhaseProgBase wasmMemPhaseReg32Base; omega))]
    exact hProg i hi
  · intro r hr
    rw [reg32Get_reg32Set st.regs32 hL32 rd r hrd v]
    by_cases hEq : r = rd
    · subst hEq; simp [wasmReadU32LE_writeU32LE_same hW]
    · simp only [hEq, ↓reduceIte]
      rw [wasmReadU32LE_writeU32LE_disjoint hW (by omega)]
      exact hR32 r hr
  · intro r hr
    rw [wasmReadU64LE_writeU32LE_disjoint hW (Or.inr (by unfold wasmMemPhaseReg32Base wasmMemPhaseReg64Base; omega))]
    exact hR64 r hr
  · rw [wasmReadU32LE_writeU32LE_disjoint hW (Or.inr (by unfold wasmMemPhaseReg32Base wasmMemPhaseStateBase; omega))]
    exact hPc
  · rw [wasmReadU32LE_writeU32LE_disjoint hW (Or.inr (by unfold wasmMemPhaseReg32Base wasmMemPhaseStateBase; omega))]
    exact hHalt
  · rw [wasmReadU32LE_writeU32LE_disjoint hW (Or.inr (by unfold wasmMemPhaseReg32Base wasmMemPhaseStateBase; omega))]
    exact hTrap
  · intro addr ha
    exact wasmWriteU32LE_bytes_ne hW (by unfold wasmMemPhaseReg32Base wasmMemPhaseStateBase at ha; unfold wasmMemPhaseReg32Base; omega)

private theorem phaseMemRel_setReg64 {mem m1 : WasmMem} {words : List (BitVec 32)} {st : PhaseExecState}
    (hRel : PhaseMemRel mem words st) {rd : Nat} (hrd : rd < 64) (v : BitVec 64)
    (hW : wasmWriteU64LE mem (wasmMemPhaseReg64Base + rd * 8) v = some m1) :
    PhaseMemRel m1 words { st with regs64 := reg64Set st.regs64 rd v } ∧ PhaseFrame m1 mem := by
  rcases hRel with ⟨hP, hWL, hPcLt, hL32, hL64, hProg, hR32, hR64, hPc, hHalt, hTrap⟩
  have hP1 : m1.pages = 16 := (wasmWriteU64LE_pages hW).trans hP
  refine ⟨⟨hP1, hWL, hPcLt, hL32, by rw [reg64Set_length, hL64], ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro i hi
    rw [wasmReadU32LE_writeU64LE_disjoint hW (Or.inl (by unfold wasmMemPhaseProgBase wasmMemPhaseReg64Base; omega))]
    exact hProg i hi
  · intro r hr
    rw [wasmReadU32LE_writeU64LE_disjoint hW (Or.inl (by unfold wasmMemPhaseReg32Base wasmMemPhaseReg64Base; omega))]
    exact hR32 r hr
  · intro r hr
    rw [reg64Get_reg64Set st.regs64 hL64 rd r hrd v]
    by_cases hEq : r = rd
    · subst hEq; simp [wasmReadU64LE_writeU64LE_same hW]
    · simp only [hEq, ↓reduceIte]
      rw [wasmReadU64LE_writeU64LE_disjoint hW (by omega)]
      exact hR64 r hr
  · rw [wasmReadU32LE_writeU64LE_disjoint hW (Or.inr (by unfold wasmMemPhaseReg64Base wasmMemPhaseStateBase; omega))]
    exact hPc
  · rw [wasmReadU32LE_writeU64LE_disjoint hW (Or.inr (by unfold wasmMemPhaseReg64Base wasmMemPhaseStateBase; omega))]
    exact hHalt
  · rw [wasmReadU32LE_writeU64LE_disjoint hW (Or.inr (by unfold wasmMemPhaseReg64Base wasmMemPhaseStateBase; omega))]
    exact hTrap
  · intro addr ha
    exact wasmWriteU64LE_bytes_ne hW (by unfold wasmMemPhaseReg32Base wasmMemPhaseStateBase at ha; unfold wasmMemPhaseReg64Base; omega)

private theorem phaseMemRel_setPc {mem m1 : WasmMem} {words : List (BitVec 32)} {st : PhaseExecState}
    (hRel : PhaseMemRel mem words st) {newPc : Nat} (hNewLt : newPc < 4294967296)
    (hW : wasmWriteU32LE mem wasmMemPhaseStateBase (BitVec.ofNat 32 newPc) = some m1) :
    PhaseMemRel m1 words { st with pc := newPc } ∧ PhaseFrame m1 mem := by
  rcases hRel with ⟨hP, hWL, _, hL32, hL64, hProg, hR32, hR64, _, hHalt, hTrap⟩
  have hP1 : m1.pages = 16 := (wasmWriteU32LE_pages hW).trans hP
  refine ⟨⟨hP1, hWL, hNewLt, hL32, hL64, ?_, ?_, ?_, wasmReadU32LE_writeU32LE_same hW, ?_, ?_⟩, ?_⟩
  · intro i hi
    rw [wasmReadU32LE_writeU32LE_disjoint hW (Or.inl (by unfold wasmMemPhaseProgBase wasmMemPhaseStateBase; omega))]
    exact hProg i hi
  · intro r hr
    rw [wasmReadU32LE_writeU32LE_disjoint hW (Or.inl (by unfold wasmMemPhaseReg32Base wasmMemPhaseStateBase; omega))]
    exact hR32 r hr
  · intro r hr
    rw [wasmReadU64LE_writeU32LE_disjoint hW (Or.inl (by unfold wasmMemPhaseReg64Base wasmMemPhaseStateBase; omega))]
    exact hR64 r hr
  · rw [wasmReadU32LE_writeU32LE_disjoint hW (Or.inr (by omega))]; exact hHalt
  · rw [wasmReadU32LE_writeU32LE_disjoint hW (Or.inr (by omega))]; exact hTrap
  · intro addr ha
    exact wasmWriteU32LE_bytes_ne hW (by unfold wasmMemPhaseReg32Base wasmMemPhaseStateBase at ha; unfold wasmMemPhaseStateBase; omega)

private theorem phaseMemRel_setHalted {mem m1 : WasmMem} {words : List (BitVec 32)} {st : PhaseExecState}
    (hRel : PhaseMemRel mem words st)
    (hW : wasmWriteU32LE mem (wasmMemPhaseStateBase + 4) 1#32 = some m1) :
    PhaseMemRel m1 words { st with halted := true } ∧ PhaseFrame m1 mem := by
  rcases hRel with ⟨hP, hWL, hPcLt, hL32, hL64, hProg, hR32, hR64, hPc, _, hTrap⟩
  have hP1 : m1.pages = 16 := (wasmWriteU32LE_pages hW).trans hP
  refine ⟨⟨hP1, hWL, hPcLt, hL32, hL64, ?_, ?_, ?_, ?_, wasmReadU32LE_writeU32LE_same hW, ?_⟩, ?_⟩
  · intro i hi
    rw [wasmReadU32LE_writeU32LE_disjoint hW (Or.inl (by unfold wasmMemPhaseProgBase wasmMemPhaseStateBase; omega))]
    exact hProg i hi
  · intro r hr
    rw [wasmReadU32LE_writeU32LE_disjoint hW (Or.inl (by unfold wasmMemPhaseReg32Base wasmMemPhaseStateBase; omega))]
    exact hR32 r hr
  · intro r hr
    rw [wasmReadU64LE_writeU32LE_disjoint hW (Or.inl (by unfold wasmMemPhaseReg64Base wasmMemPhaseStateBase; omega))]
    exact hR64 r hr
  · rw [wasmReadU32LE_writeU32LE_disjoint hW (Or.inl (by omega))]; exact hPc
  · rw [wasmReadU32LE_writeU32LE_disjoint hW (Or.inr (by omega))]; exact hTrap
  · intro addr ha
    exact wasmWriteU32LE_bytes_ne hW (by unfold wasmMemPhaseReg32Base wasmMemPhaseStateBase at ha; unfold wasmMemPhaseStateBase; omega)

private theorem phaseMemRel_setTrap {mem m1 m2 : WasmMem} {words : List (BitVec 32)} {st : PhaseExecState}
    (hRel : PhaseMemRel mem words st)
    (hW1 : wasmWriteU32LE mem (wasmMemPhaseStateBase + 4) 1#32 = some m1)
    (hW2 : wasmWriteU32LE m1 (wasmMemPhaseStateBase + 8) 1#32 = some m2) :
    PhaseMemRel m2 words { st with halted := true, trapped := true } ∧ PhaseFrame m2 mem := by
  rcases phaseMemRel_setHalted hRel hW1 with ⟨⟨hP1, hWL, hPcLt, hL32, hL64, hProg, hR32, hR64, hPc, hHalt, _⟩, hFr1⟩
  have hP2 : m2.pages = 16 := (wasmWriteU32LE_pages hW2).trans hP1
  refine ⟨⟨hP2, hWL, hPcLt, hL32, hL64, ?_, ?_, ?_, ?_, ?_, wasmReadU32LE_writeU32LE_same hW2⟩, ?_⟩
  · intro i hi
    rw [wasmReadU32LE_writeU32LE_disjoint hW2 (Or.inl (by unfold wasmMemPhaseProgBase wasmMemPhaseStateBase; omega))]
    exact hProg i hi
  · intro r hr
    rw [wasmReadU32LE_writeU32LE_disjoint hW2 (Or.inl (by unfold wasmMemPhaseReg32Base wasmMemPhaseStateBase; omega))]
    exact hR32 r hr
  · intro r hr
    rw [wasmReadU64LE_writeU32LE_disjoint hW2 (Or.inl (by unfold wasmMemPhaseReg64Base wasmMemPhaseStateBase; omega))]
    exact hR64 r hr
  · rw [wasmReadU32LE_writeU32LE_disjoint hW2 (Or.inl (by omega))]; exact hPc
  · rw [wasmReadU32LE_writeU32LE_disjoint hW2 (Or.inl (by omega))]; exact hHalt
  · exact phaseFrame_trans
      (fun addr ha => wasmWriteU32LE_bytes_ne hW2 (by unfold wasmMemPhaseReg32Base wasmMemPhaseStateBase at ha; unfold wasmMemPhaseStateBase; omega))
      hFr1

-- ============================================================================
-- Section 2: `emitOpCase` & Micro-Snippet Evaluation Combinators
-- ============================================================================

private theorem eval_emitOpCase_ne (locTys : List WasmValType) (locs : List WasmVal)
    (opLocal : Nat) (op : BitVec 32) (code : Int) (body rest : List WasmInst)
    (mem : WasmMem) (f : Nat) (res : WasmExecOutcome)
    (hLoc : locs[opLocal]? = some (.vI32 op))
    (hNe : op ≠ BitVec.ofInt 32 code)
    (hRest : wasmStepInst.wasmEvalInsts deckWasmAst defaultF32Oracle locTys f rest [] locs mem = res)
    (hNoFuel : res ≠ .outOfFuel) :
    wasmStepInst.wasmEvalInsts deckWasmAst defaultF32Oracle locTys (f + 16)
      (emitOpCase opLocal code body ++ rest) [] locs mem = res := by
  have hSkip : wasmStepInst.wasmEvalInsts deckWasmAst defaultF32Oracle locTys 10
      (emitOpCase opLocal code body) [] locs mem = .ok [] locs mem := by
    have hBeq : (op == BitVec.ofInt 32 code) = false := beq_eq_false_iff_ne.mpr hNe
    unfold emitOpCase
    simp [wasmStepInst.wasmEvalInsts, wasmStepInst, popI32, hLoc, hBeq, checkBlockExitExact]
  have hApp := wasmEvalInsts_append_ok hSkip hRest hNoFuel
  exact wasmEvalInsts_mono hApp hNoFuel (by unfold emitOpCase; simp; omega)

private theorem eval_emitOpCase_eq (locTys : List WasmValType) (locs locs' : List WasmVal)
    (opLocal : Nat) (op : BitVec 32) (code : Int) (body rest : List WasmInst)
    (mem m' : WasmMem) (f : Nat)
    (hLoc : locs[opLocal]? = some (.vI32 op))
    (hEq : op = BitVec.ofInt 32 code)
    (hBody : wasmStepInst.wasmEvalInsts deckWasmAst defaultF32Oracle locTys f body [] locs mem = .ok [] locs' m') :
    wasmStepInst.wasmEvalInsts deckWasmAst defaultF32Oracle locTys (f + body.length + 24)
      (emitOpCase opLocal code body ++ rest) [] locs mem = .ret [.vI32 0#32] m' := by
  have hRet : wasmStepInst.wasmEvalInsts deckWasmAst defaultF32Oracle locTys 4
      [.i32Const 0, .ret] [] locs' m' = .ret [.vI32 0#32] m' := by
    simp [wasmStepInst.wasmEvalInsts, wasmStepInst]
  have hIn := wasmEvalInsts_append_ok hBody hRet (by intro hc; cases hc)
  have hHit : wasmStepInst.wasmEvalInsts deckWasmAst defaultF32Oracle locTys (f + body.length + 18)
      (emitOpCase opLocal code body) [] locs mem = .ret [.vI32 0#32] m' := by
    have hPre : wasmStepInst.wasmEvalInsts deckWasmAst defaultF32Oracle locTys 6
        [.localGet opLocal, .i32Const code, .i32Eq] [] locs mem = .ok [.vI32 1#32] locs mem := by
      simp [wasmStepInst.wasmEvalInsts, wasmStepInst, popI32, hLoc, hEq]
    have hIf : wasmStepInst.wasmEvalInsts deckWasmAst defaultF32Oracle locTys (f + body.length + 8)
        [.ifElse .empty (body ++ [.i32Const 0, .ret]) []] [.vI32 1#32] locs mem = .ret [.vI32 0#32] m' := by
      have hFuel : f + body.length + 8 = (f + body.length + 7) + 1 := by omega
      rw [hFuel, wasmStepInst.wasmEvalInsts.eq_def]; dsimp only
      have hFuel2 : f + body.length + 7 = (f + body.length + 6) + 1 := by omega
      rw [hFuel2, wasmStepInst.eq_def]; dsimp only
      simp only [popI32, show (1#32 != 0#32) = true from rfl, ↓reduceIte]
      rw [wasmEvalInsts_mono hIn (by intro hc; cases hc) (by omega)]
    have hA := wasmEvalInsts_append_ok hPre hIf (by intro hc; cases hc)
    exact wasmEvalInsts_mono hA (by intro hc; cases hc) (by simp; omega)
  have hAll := wasmEvalInsts_append_ret hHit (ys := rest)
  exact wasmEvalInsts_mono hAll (by intro hc; cases hc) (by omega)

private theorem eval_emitPhaseSetTrap (locTys : List WasmValType) (locs : List WasmVal)
    (words : List (BitVec 32)) (st : PhaseExecState) (mem : WasmMem)
    (hRel : PhaseMemRel mem words st) :
    ∃ m',
      wasmStepInst.wasmEvalInsts deckWasmAst defaultF32Oracle locTys 12 emitPhaseSetTrap [] locs mem = .ok [] locs m' ∧
      PhaseMemRel m' words { st with halted := true, trapped := true } ∧
      PhaseFrame m' mem := by
  have hSz : ∀ m : WasmMem, m.pages = 16 → wasmMemByteSize m = 1048576 := fun m hm => by
    unfold wasmMemByteSize; rw [hm]
  rcases wasmWriteU32LE_exists mem (wasmMemPhaseStateBase + 4) 1#32
      (by rw [hSz mem hRel.1]; unfold wasmMemPhaseStateBase; omega) with ⟨m1, hm1⟩
  have hP1 : m1.pages = 16 := (wasmWriteU32LE_pages hm1).trans hRel.1
  rcases wasmWriteU32LE_exists m1 (wasmMemPhaseStateBase + 8) 1#32
      (by rw [hSz m1 hP1]; unfold wasmMemPhaseStateBase; omega) with ⟨m2, hm2⟩
  rcases phaseMemRel_setTrap hRel hm1 hm2 with ⟨hR2, hFr2⟩
  refine ⟨m2, ?_, hR2, hFr2⟩
  unfold emitPhaseSetTrap
  simp [wasmStepInst.wasmEvalInsts, wasmStepInst, popI32, hm1, hm2]

private theorem eval_emitPhaseAdvPc (locTys : List WasmValType) (locs : List WasmVal)
    (words : List (BitVec 32)) (st : PhaseExecState) (mem : WasmMem)
    (hRel : PhaseMemRel mem words st) (hPcLt : st.pc + 1 < 4294967296) :
    ∃ m',
      wasmStepInst.wasmEvalInsts deckWasmAst defaultF32Oracle locTys 12 emitPhaseAdvPc [] locs mem = .ok [] locs m' ∧
      PhaseMemRel m' words { st with pc := st.pc + 1 } ∧
      PhaseFrame m' mem := by
  have hSz : wasmMemByteSize mem = 1048576 := by unfold wasmMemByteSize; rw [hRel.1]
  rcases wasmWriteU32LE_exists mem wasmMemPhaseStateBase (BitVec.ofNat 32 (st.pc + 1))
      (by rw [hSz]; unfold wasmMemPhaseStateBase; omega) with ⟨m1, hm1⟩
  rcases phaseMemRel_setPc hRel hPcLt hm1 with ⟨hR1, hFr1⟩
  have hAdd : BitVec.ofNat 32 st.pc + 1#32 = BitVec.ofNat 32 (st.pc + 1) := by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_ofNat]
  refine ⟨m1, ?_, hR1, hFr1⟩
  unfold emitPhaseAdvPc emitPhaseStorePc
  have hPcR := hRel.2.2.2.2.2.2.2.2.1
  simp [wasmStepInst.wasmEvalInsts, wasmStepInst, popI32, hPcR, hAdd, hm1]

private theorem eval_emitStoreReg32_advPc (locTys : List WasmValType) (locs : List WasmVal)
    (rdLocal : Nat) (rd : BitVec 32) (valExpr : List WasmInst) (v : BitVec 32) (fExpr : Nat)
    (words : List (BitVec 32)) (st : PhaseExecState) (mem : WasmMem)
    (hRel : PhaseMemRel mem words st) (hPcLt : st.pc + 1 < 4294967296)
    (hRdLoc : locs[rdLocal]? = some (.vI32 rd)) (hRdLt : rd.toNat < 64)
    (hExpr : ∀ st0, wasmStepInst.wasmEvalInsts deckWasmAst defaultF32Oracle locTys fExpr valExpr st0 locs mem =
      .ok (.vI32 v :: st0) locs mem) :
    ∃ m',
      wasmStepInst.wasmEvalInsts deckWasmAst defaultF32Oracle locTys (fExpr + 2 * valExpr.length + 40)
        (emitStoreReg32 rdLocal valExpr ++ emitPhaseAdvPc) [] locs mem = .ok [] locs m' ∧
      PhaseMemRel m' words { st with pc := st.pc + 1, regs32 := reg32Set st.regs32 rd.toNat v } ∧
      PhaseFrame m' mem := by
  have hSz : wasmMemByteSize mem = 1048576 := by unfold wasmMemByteSize; rw [hRel.1]
  rcases wasmWriteU32LE_exists mem (wasmMemPhaseReg32Base + rd.toNat * 4) v
      (by rw [hSz]; unfold wasmMemPhaseReg32Base; omega) with ⟨m1, hm1⟩
  rcases phaseMemRel_setReg32 hRel hRdLt v hm1 with ⟨hRel1, hFr1⟩
  rcases eval_emitPhaseAdvPc locTys locs words _ m1 hRel1 hPcLt with ⟨m2, hAdv, hRel2, hFr2⟩
  have hRd4 : (rd * 4#32).toNat + wasmMemPhaseReg32Base = wasmMemPhaseReg32Base + rd.toNat * 4 := by
    rw [BitVec.toNat_mul]; have h4 : (4#32).toNat = 4 := rfl; rw [h4, Nat.mod_eq_of_lt (by omega)]; omega
  have hAddr : wasmStepInst.wasmEvalInsts deckWasmAst defaultF32Oracle locTys 8
      [.localGet rdLocal, .i32Const 4, .i32Mul] [] locs mem = .ok [.vI32 (rd * 4#32)] locs mem := by
    simp [wasmStepInst.wasmEvalInsts, wasmStepInst, popI32, hRdLoc]
  have hSt : wasmStepInst.wasmEvalInsts deckWasmAst defaultF32Oracle locTys 4
      [.i32Store 2 wasmMemPhaseReg32Base] [.vI32 v, .vI32 (rd * 4#32)] locs mem = .ok [] locs m1 := by
    have hm1' : wasmWriteU32LE mem ((rd * 4#32).toNat + wasmMemPhaseReg32Base) v = some m1 := by
      rw [hRd4]; exact hm1
    simp only [wasmStepInst.wasmEvalInsts, wasmStepInst, popI32, hm1']
  have h1 := wasmEvalInsts_append_ok hAddr (hExpr [.vI32 (rd * 4#32)]) (by intro hc; cases hc)
  have h12 := wasmEvalInsts_append_ok h1 hSt (by intro hc; cases hc)
  have hAll := wasmEvalInsts_append_ok h12 hAdv (by intro hc; cases hc)
  refine ⟨m2, ?_, hRel2, phaseFrame_trans hFr2 hFr1⟩
  unfold emitStoreReg32
  simpa [List.append_assoc] using wasmEvalInsts_mono hAll (by intro hc; cases hc) (by simp; omega)

private theorem eval_emitStoreReg64_advPc (locTys : List WasmValType) (locs : List WasmVal)
    (rdLocal : Nat) (rd : BitVec 32) (valExpr : List WasmInst) (v : BitVec 64) (fExpr : Nat)
    (words : List (BitVec 32)) (st : PhaseExecState) (mem : WasmMem)
    (hRel : PhaseMemRel mem words st) (hPcLt : st.pc + 1 < 4294967296)
    (hRdLoc : locs[rdLocal]? = some (.vI32 rd)) (hRdLt : rd.toNat < 64)
    (hExpr : ∀ st0, wasmStepInst.wasmEvalInsts deckWasmAst defaultF32Oracle locTys fExpr valExpr st0 locs mem =
      .ok (.vI64 v :: st0) locs mem) :
    ∃ m',
      wasmStepInst.wasmEvalInsts deckWasmAst defaultF32Oracle locTys (fExpr + 2 * valExpr.length + 40)
        (emitStoreReg64 rdLocal valExpr ++ emitPhaseAdvPc) [] locs mem = .ok [] locs m' ∧
      PhaseMemRel m' words { st with pc := st.pc + 1, regs64 := reg64Set st.regs64 rd.toNat v } ∧
      PhaseFrame m' mem := by
  have hSz : wasmMemByteSize mem = 1048576 := by unfold wasmMemByteSize; rw [hRel.1]
  rcases wasmWriteU64LE_exists mem (wasmMemPhaseReg64Base + rd.toNat * 8) v
      (by rw [hSz]; unfold wasmMemPhaseReg64Base; omega) with ⟨m1, hm1⟩
  rcases phaseMemRel_setReg64 hRel hRdLt v hm1 with ⟨hRel1, hFr1⟩
  rcases eval_emitPhaseAdvPc locTys locs words _ m1 hRel1 hPcLt with ⟨m2, hAdv, hRel2, hFr2⟩
  have hRd8 : (rd * 8#32).toNat + wasmMemPhaseReg64Base = wasmMemPhaseReg64Base + rd.toNat * 8 := by
    rw [BitVec.toNat_mul]; have h8 : (8#32).toNat = 8 := rfl; rw [h8, Nat.mod_eq_of_lt (by omega)]; omega
  have hAddr : wasmStepInst.wasmEvalInsts deckWasmAst defaultF32Oracle locTys 8
      [.localGet rdLocal, .i32Const 8, .i32Mul] [] locs mem = .ok [.vI32 (rd * 8#32)] locs mem := by
    simp [wasmStepInst.wasmEvalInsts, wasmStepInst, popI32, hRdLoc]
  have hSt : wasmStepInst.wasmEvalInsts deckWasmAst defaultF32Oracle locTys 4
      [.i64Store 3 wasmMemPhaseReg64Base] [.vI64 v, .vI32 (rd * 8#32)] locs mem = .ok [] locs m1 := by
    have hm1' : wasmWriteU64LE mem ((rd * 8#32).toNat + wasmMemPhaseReg64Base) v = some m1 := by
      rw [hRd8]; exact hm1
    simp only [wasmStepInst.wasmEvalInsts, wasmStepInst, popI32, popI64, hm1']
  have h1 := wasmEvalInsts_append_ok hAddr (hExpr [.vI32 (rd * 8#32)]) (by intro hc; cases hc)
  have h12 := wasmEvalInsts_append_ok h1 hSt (by intro hc; cases hc)
  have hAll := wasmEvalInsts_append_ok h12 hAdv (by intro hc; cases hc)
  refine ⟨m2, ?_, hRel2, phaseFrame_trans hFr2 hFr1⟩
  unfold emitStoreReg64
  simpa [List.append_assoc] using wasmEvalInsts_mono hAll (by intro hc; cases hc) (by simp; omega)

-- ============================================================================
-- Section 3: Internal Calls `phase_div_s32/s64`, `phase_rem_s32/s64`
-- ============================================================================

private theorem call_phase_div_s32 (a b : BitVec 32) (locTys : List WasmValType)
    (st locs : List WasmVal) (mem : WasmMem) :
    wasmStepInst deckWasmAst defaultF32Oracle locTys 30 (.call fnIdxPhaseDivS32)
      (.vI32 b :: .vI32 a :: st) locs mem =
      .ok (.vI32 (trapFreeDivS32 a b) :: st) locs mem := by
  rw [wasmStepInst.eq_def]; dsimp only [fnIdxPhaseDivS32]
  have hFn : deckWasmAst.funcs[8]? = some deckPhaseDivS32Func := rfl
  have hFt : deckWasmAst.types[2]? = some { params := [.i32, .i32], results := [.i32] } := rfl
  have hTi : deckPhaseDivS32Func.typeIdx = 2 := rfl
  have hLoc : deckPhaseDivS32Func.locals = [] := rfl
  simp only [hFn, hTi, hFt, popArgs, List.length_cons, List.length_nil, List.nil_append, List.cons_append,
    checkValTypes, WasmVal.valType, wasmValType_beq_self, Bool.and_true, Bool.not_true,
    Bool.false_eq_true, ↓reduceIte, hLoc, List.append_nil, List.map_nil]
  unfold deckPhaseDivS32Func trapFreeDivS32
  by_cases hb0 : b = 0#32
  · subst hb0
    simp [wasmStepInst.wasmEvalInsts, wasmStepInst, popI32, checkBlockExitExact, checkValTypes, WasmVal.valType, wasmValType_beq_self]
  · have hb0F : (b == 0#32) = false := beq_eq_false_iff_ne.mpr hb0
    by_cases hMin : a = 0x80000000#32 ∧ b = 0xFFFFFFFF#32
    · rcases hMin with ⟨rfl, rfl⟩
      simp [wasmStepInst.wasmEvalInsts, wasmStepInst, popI32, checkBlockExitExact, checkValTypes, WasmVal.valType, wasmValType_beq_self]
    · have hCond0 : ((if a = 0x80000000#32 then 1#32 else 0#32) &&& (if b = 0xFFFFFFFF#32 then 1#32 else 0#32)) = 0#32 := by
        by_cases h1 : a = 0x80000000#32 <;> by_cases h2 : b = 0xFFFFFFFF#32 <;> simp_all
      simp [wasmStepInst.wasmEvalInsts, wasmStepInst, popI32, hb0F, hCond0, hMin,
        checkBlockExitExact, checkValTypes, WasmVal.valType, wasmValType_beq_self]

private theorem call_phase_rem_s32 (a b : BitVec 32) (locTys : List WasmValType)
    (st locs : List WasmVal) (mem : WasmMem) :
    wasmStepInst deckWasmAst defaultF32Oracle locTys 30 (.call fnIdxPhaseRemS32)
      (.vI32 b :: .vI32 a :: st) locs mem =
      .ok (.vI32 (trapFreeRemS32 a b) :: st) locs mem := by
  rw [wasmStepInst.eq_def]; dsimp only [fnIdxPhaseRemS32]
  have hFn : deckWasmAst.funcs[9]? = some deckPhaseRemS32Func := rfl
  have hFt : deckWasmAst.types[2]? = some { params := [.i32, .i32], results := [.i32] } := rfl
  have hTi : deckPhaseRemS32Func.typeIdx = 2 := rfl
  have hLoc : deckPhaseRemS32Func.locals = [] := rfl
  simp only [hFn, hTi, hFt, popArgs, List.length_cons, List.length_nil, List.nil_append, List.cons_append,
    checkValTypes, WasmVal.valType, wasmValType_beq_self, Bool.and_true, Bool.not_true,
    Bool.false_eq_true, ↓reduceIte, hLoc, List.append_nil, List.map_nil]
  unfold deckPhaseRemS32Func trapFreeRemS32
  by_cases hb0 : b = 0#32
  · subst hb0
    simp [wasmStepInst.wasmEvalInsts, wasmStepInst, popI32, checkBlockExitExact, checkValTypes, WasmVal.valType, wasmValType_beq_self]
  · have hb0F : (b == 0#32) = false := beq_eq_false_iff_ne.mpr hb0
    by_cases hMin : a = 0x80000000#32 ∧ b = 0xFFFFFFFF#32
    · rcases hMin with ⟨rfl, rfl⟩
      simp [wasmStepInst.wasmEvalInsts, wasmStepInst, popI32, checkBlockExitExact, checkValTypes, WasmVal.valType, wasmValType_beq_self]
    · have hCond0 : ((if a = 0x80000000#32 then 1#32 else 0#32) &&& (if b = 0xFFFFFFFF#32 then 1#32 else 0#32)) = 0#32 := by
        by_cases h1 : a = 0x80000000#32 <;> by_cases h2 : b = 0xFFFFFFFF#32 <;> simp_all
      simp [wasmStepInst.wasmEvalInsts, wasmStepInst, popI32, hb0F, hCond0, hMin,
        checkBlockExitExact, checkValTypes, WasmVal.valType, wasmValType_beq_self]

private theorem call_phase_div_s64 (a b : BitVec 64) (locTys : List WasmValType)
    (st locs : List WasmVal) (mem : WasmMem) :
    wasmStepInst deckWasmAst defaultF32Oracle locTys 30 (.call fnIdxPhaseDivS64)
      (.vI64 b :: .vI64 a :: st) locs mem =
      .ok (.vI64 (trapFreeDivS64 a b) :: st) locs mem := by
  rw [wasmStepInst.eq_def]; dsimp only [fnIdxPhaseDivS64]
  have hFn : deckWasmAst.funcs[16]? = some phaseDivS64Func := rfl
  have hFt : deckWasmAst.types[7]? = some { params := [.i64, .i64], results := [.i64] } := rfl
  have hTi : phaseDivS64Func.typeIdx = 7 := rfl
  have hLoc : phaseDivS64Func.locals = [] := rfl
  simp only [hFn, hTi, hFt, popArgs, List.length_cons, List.length_nil, List.nil_append, List.cons_append,
    checkValTypes, WasmVal.valType, wasmValType_beq_self, Bool.and_true, Bool.not_true,
    Bool.false_eq_true, ↓reduceIte, hLoc, List.append_nil, List.map_nil]
  unfold phaseDivS64Func trapFreeDivS64
  by_cases hb0 : b = 0#64
  · subst hb0
    simp [wasmStepInst.wasmEvalInsts, wasmStepInst, popI32, popI64, checkBlockExitExact, checkValTypes, WasmVal.valType, wasmValType_beq_self]
  · have hb0F : (b == 0#64) = false := beq_eq_false_iff_ne.mpr hb0
    by_cases hMin : a = 0x8000000000000000#64 ∧ b = 0xFFFFFFFFFFFFFFFF#64
    · rcases hMin with ⟨rfl, rfl⟩
      simp [wasmStepInst.wasmEvalInsts, wasmStepInst, popI32, popI64, checkBlockExitExact, checkValTypes, WasmVal.valType, wasmValType_beq_self]
    · have hCond0 : ((if a = 0x8000000000000000#64 then 1#32 else 0#32) &&&
                     (if b = 0xFFFFFFFFFFFFFFFF#64 then 1#32 else 0#32)) = 0#32 := by
        by_cases h1 : a = 0x8000000000000000#64 <;> by_cases h2 : b = 0xFFFFFFFFFFFFFFFF#64 <;> simp_all
      simp [wasmStepInst.wasmEvalInsts, wasmStepInst, popI32, popI64, hb0F, hCond0, hMin,
        checkBlockExitExact, checkValTypes, WasmVal.valType, wasmValType_beq_self]

private theorem call_phase_rem_s64 (a b : BitVec 64) (locTys : List WasmValType)
    (st locs : List WasmVal) (mem : WasmMem) :
    wasmStepInst deckWasmAst defaultF32Oracle locTys 30 (.call fnIdxPhaseRemS64)
      (.vI64 b :: .vI64 a :: st) locs mem =
      .ok (.vI64 (trapFreeRemS64 a b) :: st) locs mem := by
  rw [wasmStepInst.eq_def]; dsimp only [fnIdxPhaseRemS64]
  have hFn : deckWasmAst.funcs[17]? = some phaseRemS64Func := rfl
  have hFt : deckWasmAst.types[7]? = some { params := [.i64, .i64], results := [.i64] } := rfl
  have hTi : phaseRemS64Func.typeIdx = 7 := rfl
  have hLoc : phaseRemS64Func.locals = [] := rfl
  simp only [hFn, hTi, hFt, popArgs, List.length_cons, List.length_nil, List.nil_append, List.cons_append,
    checkValTypes, WasmVal.valType, wasmValType_beq_self, Bool.and_true, Bool.not_true,
    Bool.false_eq_true, ↓reduceIte, hLoc, List.append_nil, List.map_nil]
  unfold phaseRemS64Func trapFreeRemS64
  by_cases hb0 : b = 0#64
  · subst hb0
    simp [wasmStepInst.wasmEvalInsts, wasmStepInst, popI32, popI64, checkBlockExitExact, checkValTypes, WasmVal.valType, wasmValType_beq_self]
  · have hb0F : (b == 0#64) = false := beq_eq_false_iff_ne.mpr hb0
    by_cases hMin : a = 0x8000000000000000#64 ∧ b = 0xFFFFFFFFFFFFFFFF#64
    · rcases hMin with ⟨rfl, rfl⟩
      simp [wasmStepInst.wasmEvalInsts, wasmStepInst, popI32, popI64, checkBlockExitExact, checkValTypes, WasmVal.valType, wasmValType_beq_self]
    · have hCond0 : ((if a = 0x8000000000000000#64 then 1#32 else 0#32) &&&
                     (if b = 0xFFFFFFFFFFFFFFFF#64 then 1#32 else 0#32)) = 0#32 := by
        by_cases h1 : a = 0x8000000000000000#64 <;> by_cases h2 : b = 0xFFFFFFFFFFFFFFFF#64 <;> simp_all
      simp [wasmStepInst.wasmEvalInsts, wasmStepInst, popI32, popI64, hb0F, hCond0, hMin,
        checkBlockExitExact, checkValTypes, WasmVal.valType, wasmValType_beq_self]

-- ============================================================================
-- Section 4: Band Dispatchers (`R32`, `R64`, `Imm`, `Ctrl`) & `phase_step_one`
-- ============================================================================

private def stepR32Spec (op rd ra rb rc : Nat) (s : PhaseExecState) : PhaseExecState :=
  let va := reg32Get s.regs32 ra
  let vb := reg32Get s.regs32 rb
  let vc := reg32Get s.regs32 rc
  let set32 := fun v => { s with pc := s.pc + 1, regs32 := reg32Set s.regs32 rd v }
  let set64 := fun v => { s with pc := s.pc + 1, regs64 := reg64Set s.regs64 rd v }
  match op with
  | 0  => { s with pc := s.pc + 1 }
  | 2  => set32 va
  | 3  => set32 (if vc != 0#32 then va else vb)
  | 4  => set64 (va.zeroExtend 64)
  | 7  => set32 (va + vb)
  | 8  => set32 (va - vb)
  | 9  => set32 (va * vb)
  | 10 => set32 (trapFreeDivS32 va vb)
  | 11 => set32 (trapFreeDivU32 va vb)
  | 12 => set32 (trapFreeRemS32 va vb)
  | 13 => set32 (trapFreeRemU32 va vb)
  | 14 => set32 (va &&& vb)
  | 15 => set32 (va ||| vb)
  | 16 => set32 (va ^^^ vb)
  | 17 => set32 (va <<< (vb.toNat % 32))
  | 18 => set32 (BitVec.sshiftRight va (vb.toNat % 32))
  | 19 => set32 (va >>> (vb.toNat % 32))
  | 20 => set32 (~~~va)
  | 21 => set32 (if BitVec.slt va vb then 1#32 else 0#32)
  | _  => { s with halted := true, trapped := true }

private def stepR64Spec (op rd ra rb : Nat) (s : PhaseExecState) : PhaseExecState :=
  let va := reg64Get s.regs64 ra
  let vb := reg64Get s.regs64 rb
  let set64 := fun v => { s with pc := s.pc + 1, regs64 := reg64Set s.regs64 rd v }
  match op with
  | 22 => set64 (va + vb)
  | 23 => set64 (va - vb)
  | 24 => set64 (va * vb)
  | 25 => set64 (trapFreeDivS64 va vb)
  | 26 => set64 (trapFreeDivU64 va vb)
  | 27 => set64 (trapFreeRemS64 va vb)
  | 28 => set64 (trapFreeRemU64 va vb)
  | 29 => set64 (va &&& vb)
  | 30 => set64 (va ||| vb)
  | 31 => set64 (va ^^^ vb)
  | 32 => set64 (va <<< (vb.toNat % 64))
  | 33 => set64 (BitVec.sshiftRight va (vb.toNat % 64))
  | 34 => set64 (va >>> (vb.toNat % 64))
  | 35 => { s with pc := s.pc + 1, regs32 := reg32Set s.regs32 rd (if BitVec.slt va vb then 1#32 else 0#32) }
  | _  => { s with halted := true, trapped := true }

private def stepImmSpec (w : BitVec 32) (op rd ra : Nat) (s : PhaseExecState) : PhaseExecState :=
  let va := reg32Get s.regs32 ra
  let imm13 := (w >>> 19).truncate 13
  let simm13 := BitVec.signExtend 32 imm13
  let set32 := fun v => { s with pc := s.pc + 1, regs32 := reg32Set s.regs32 rd v }
  match op with
  | 64 => set32 simm13
  | 66 => set32 (va + simm13)
  | 67 => set32 (va &&& simm13)
  | 68 => set32 (va ||| simm13)
  | 69 => set32 (va ^^^ simm13)
  | 70 => set32 (va <<< (imm13.toNat % 32))
  | 71 => set32 (BitVec.sshiftRight va (imm13.toNat % 32))
  | 72 => set32 (va >>> (imm13.toNat % 32))
  | 73 => set32 (if va == simm13 then 1#32 else 0#32)
  | 74 => set32 (if BitVec.slt va simm13 then 1#32 else 0#32)
  | 75 => set32 (if va < imm13.zeroExtend 32 then 1#32 else 0#32)
  | _  => { s with halted := true, trapped := true }

private def stepCtrlSpec (w : BitVec 32) (op rd : Nat) (s : PhaseExecState) : PhaseExecState :=
  let cond := reg32Get s.regs32 rd
  let simm13 := BitVec.signExtend 32 ((w >>> 19).truncate 13)
  let tgt : Int := (s.pc : Int) + simm13.toInt
  let doTrap := { s with halted := true, trapped := true }
  match op with
  | 96  => { s with pc := s.pc + 1 }
  | 97  => { s with pc := s.pc + 1 }
  | 98  => { s with pc := s.pc + ((w >>> 7).truncate 25).toNat + 1 }
  | 99  => { s with pc := s.pc + 1 }
  | 100 => { s with halted := true }
  | 101 => { s with pc := if cond != 0#32 then s.pc + 1 else s.pc + ((w >>> 13).truncate 19).toNat + 1 }
  | 102 => if tgt ≥ 0 then { s with pc := tgt.toNat } else doTrap
  | 103 => if cond != 0#32 then (if tgt ≥ 0 then { s with pc := tgt.toNat } else doTrap) else { s with pc := s.pc + 1 }
  | 104 => if cond == 0#32 then (if tgt ≥ 0 then { s with pc := tgt.toNat } else doTrap) else { s with pc := s.pc + 1 }
  | _   => doTrap

private theorem eval_call_phaseStepR32 (op rd ra rb rc : BitVec 32)
    (locTys : List WasmValType) (stk locs : List WasmVal)
    (words : List (BitVec 32)) (st : PhaseExecState) (mem : WasmMem)
    (hRel : PhaseMemRel mem words st) (hPcLt : st.pc < 4096)
    (hOpLt : op.toNat < 22) (hRd : rd.toNat < 64) (hRa : ra.toNat < 64)
    (hRb : rb.toNat < 64) (hRc : rc.toNat < 64) :
    ∃ m',
      wasmStepInst deckWasmAst defaultF32Oracle locTys 480 (.call fnIdxPhaseStepR32)
        (.vI32 rc :: .vI32 rb :: .vI32 ra :: .vI32 rd :: .vI32 op :: stk) locs mem =
        .ok (.vI32 0#32 :: stk) locs m' ∧
      PhaseMemRel m' words (stepR32Spec op.toNat rd.toNat ra.toNat rb.toNat rc.toNat st) ∧
      PhaseFrame m' mem := by
  let va := reg32Get st.regs32 ra.toNat
  let vb := reg32Get st.regs32 rb.toNat
  let vc := reg32Get st.regs32 rc.toNat
  let r32Tys : List WasmValType := [.i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32]
  let locs0 : List WasmVal := [.vI32 op, .vI32 rd, .vI32 ra, .vI32 rb, .vI32 rc, .vI32 0#32, .vI32 0#32, .vI32 0#32]
  let locs1 : List WasmVal := [.vI32 op, .vI32 rd, .vI32 ra, .vI32 rb, .vI32 rc, .vI32 va, .vI32 vb, .vI32 vc]
  have hPre : wasmStepInst.wasmEvalInsts deckWasmAst defaultF32Oracle r32Tys 30
      (emitLoadReg32 2 ++ [.localSet 5] ++ emitLoadReg32 3 ++ [.localSet 6] ++ emitLoadReg32 4 ++ [.localSet 7])
      [] locs0 mem = .ok [] locs1 mem := by
    have hA : (ra * 4#32).toNat + wasmMemPhaseReg32Base = wasmMemPhaseReg32Base + ra.toNat * 4 := by
      rw [BitVec.toNat_mul]; have : (4#32).toNat = 4 := rfl; rw [this, Nat.mod_eq_of_lt (by omega)]; omega
    have hB : (rb * 4#32).toNat + wasmMemPhaseReg32Base = wasmMemPhaseReg32Base + rb.toNat * 4 := by
      rw [BitVec.toNat_mul]; have : (4#32).toNat = 4 := rfl; rw [this, Nat.mod_eq_of_lt (by omega)]; omega
    have hC : (rc * 4#32).toNat + wasmMemPhaseReg32Base = wasmMemPhaseReg32Base + rc.toNat * 4 := by
      rw [BitVec.toNat_mul]; have : (4#32).toNat = 4 := rfl; rw [this, Nat.mod_eq_of_lt (by omega)]; omega
    have hRaR : wasmReadU32LE mem ((ra * 4#32).toNat + wasmMemPhaseReg32Base) = some va := by
      rw [hA]; exact hRel.2.2.2.2.2.2.1 ra.toNat hRa
    have hRbR : wasmReadU32LE mem ((rb * 4#32).toNat + wasmMemPhaseReg32Base) = some vb := by
      rw [hB]; exact hRel.2.2.2.2.2.2.1 rb.toNat hRb
    have hRcR : wasmReadU32LE mem ((rc * 4#32).toNat + wasmMemPhaseReg32Base) = some vc := by
      rw [hC]; exact hRel.2.2.2.2.2.2.1 rc.toNat hRc
    simp at hRaR hRbR hRcR
    unfold emitLoadReg32
    simp [locs0, locs1, r32Tys, wasmStepInst.wasmEvalInsts, wasmStepInst, popI32,
      hRaR, hRbR, hRcR, WasmVal.valType, wasmValType_beq_self, List.set]
  -- Evaluate the case chain by exhaustive case split on `op.toNat < 22`
  have hCases : ∃ m' res,
      wasmStepInst.wasmEvalInsts deckWasmAst defaultF32Oracle r32Tys 380
        (phaseStepR32Func.body.drop 15) [] locs1 mem = res ∧
      (res = .ret [.vI32 0#32] m' ∨ res = .ok [.vI32 0#32] locs1 m') ∧
      PhaseMemRel m' words (stepR32Spec op.toNat rd.toNat ra.toNat rb.toNat rc.toNat st) ∧
      PhaseFrame m' mem := by
    have hEqBv : ∀ n : Nat, op.toNat = n → op = BitVec.ofInt 32 (Int.ofNat n) := fun n hn => by
      apply BitVec.eq_of_toNat_eq; rw [bv32_ofInt_ofNat, BitVec.toNat_ofNat, hn, Nat.mod_eq_of_lt (by omega)]
    have hNeBv : ∀ k : Int, 0 ≤ k → k < 128 → (op.toNat : Int) ≠ k → op ≠ BitVec.ofInt 32 k := fun k hk0 hk1 hn hEq => by
      cases k with
      | ofNat n =>
        simp only [Int.ofNat_eq_natCast] at hk1 hn
        have := congrArg BitVec.toNat hEq
        rw [bv32_ofInt_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this
        omega
      | negSucc _ => omega
    have hLoc0 : locs1[0]? = some (.vI32 op) := rfl
    have hLoc1 : locs1[1]? = some (.vI32 rd) := rfl
    -- Helper to run a single-instruction 32-bit binary/unary/select store + advPc
    have hRun32 : ∀ (expr : List WasmInst) (v : BitVec 32) (fE : Nat),
        (∀ s0, wasmStepInst.wasmEvalInsts deckWasmAst defaultF32Oracle r32Tys fE expr s0 locs1 mem = .ok (.vI32 v :: s0) locs1 mem) →
        ∃ m', wasmStepInst.wasmEvalInsts deckWasmAst defaultF32Oracle r32Tys (fE + 2 * expr.length + 40)
            (emitStoreReg32 1 expr ++ emitPhaseAdvPc) [] locs1 mem = .ok [] locs1 m' ∧
          PhaseMemRel m' words { st with pc := st.pc + 1, regs32 := reg32Set st.regs32 rd.toNat v } ∧
          PhaseFrame m' mem := fun expr v fE hE =>
      eval_emitStoreReg32_advPc r32Tys locs1 1 rd expr v fE words st mem hRel (by omega) hLoc1 hRd hE
    -- Macro-style step through all 22 values of `op.toNat`
    have hCasesNat : op.toNat = 0 ∨ op.toNat = 2 ∨ op.toNat = 3 ∨ op.toNat = 4 ∨
        op.toNat = 7 ∨ op.toNat = 8 ∨ op.toNat = 9 ∨ op.toNat = 10 ∨ op.toNat = 11 ∨
        op.toNat = 12 ∨ op.toNat = 13 ∨ op.toNat = 14 ∨ op.toNat = 15 ∨ op.toNat = 16 ∨
        op.toNat = 17 ∨ op.toNat = 18 ∨ op.toNat = 19 ∨ op.toNat = 20 ∨ op.toNat = 21 ∨
        (op.toNat = 1 ∨ op.toNat = 5 ∨ op.toNat = 6) := by omega
    have hDrop : phaseStepR32Func.body.drop 15 =
        emitOpCase 0 0 emitPhaseAdvPc ++
        (emitOpCase 0 2 (emitStoreReg32 1 [.localGet 5] ++ emitPhaseAdvPc) ++
        (emitOpCase 0 3 (emitStoreReg32 1 [.localGet 5, .localGet 6, .localGet 7, .select] ++ emitPhaseAdvPc) ++
        (emitOpCase 0 4 (emitStoreReg64 1 [.localGet 5, .i64ExtendI32U] ++ emitPhaseAdvPc) ++
        (emitOpCase 0 7 (emitStoreReg32 1 [.localGet 5, .localGet 6, .i32Add] ++ emitPhaseAdvPc) ++
        (emitOpCase 0 8 (emitStoreReg32 1 [.localGet 5, .localGet 6, .i32Sub] ++ emitPhaseAdvPc) ++
        (emitOpCase 0 9 (emitStoreReg32 1 [.localGet 5, .localGet 6, .i32Mul] ++ emitPhaseAdvPc) ++
        (emitOpCase 0 10 (emitStoreReg32 1 [.localGet 5, .localGet 6, .call fnIdxPhaseDivS32] ++ emitPhaseAdvPc) ++
        (emitOpCase 0 11 (emitStoreReg32 1 [.localGet 6, .i32Eqz, .ifElse (.val .i32) [.i32Const 0] [.localGet 5, .localGet 6, .i32DivU]] ++ emitPhaseAdvPc) ++
        (emitOpCase 0 12 (emitStoreReg32 1 [.localGet 5, .localGet 6, .call fnIdxPhaseRemS32] ++ emitPhaseAdvPc) ++
        (emitOpCase 0 13 (emitStoreReg32 1 [.localGet 6, .i32Eqz, .ifElse (.val .i32) [.i32Const 0] [.localGet 5, .localGet 6, .i32RemU]] ++ emitPhaseAdvPc) ++
        (emitOpCase 0 14 (emitStoreReg32 1 [.localGet 5, .localGet 6, .i32And] ++ emitPhaseAdvPc) ++
        (emitOpCase 0 15 (emitStoreReg32 1 [.localGet 5, .localGet 6, .i32Or] ++ emitPhaseAdvPc) ++
        (emitOpCase 0 16 (emitStoreReg32 1 [.localGet 5, .localGet 6, .i32Xor] ++ emitPhaseAdvPc) ++
        (emitOpCase 0 17 (emitStoreReg32 1 [.localGet 5, .localGet 6, .i32Shl] ++ emitPhaseAdvPc) ++
        (emitOpCase 0 18 (emitStoreReg32 1 [.localGet 5, .localGet 6, .i32ShrS] ++ emitPhaseAdvPc) ++
        (emitOpCase 0 19 (emitStoreReg32 1 [.localGet 5, .localGet 6, .i32ShrU] ++ emitPhaseAdvPc) ++
        (emitOpCase 0 20 (emitStoreReg32 1 [.localGet 5, .i32Const (-1), .i32Xor] ++ emitPhaseAdvPc) ++
        (emitOpCase 0 21 (emitStoreReg32 1 [.localGet 5, .localGet 6, .i32LtS] ++ emitPhaseAdvPc) ++
        (emitPhaseSetTrap ++ [.i32Const 0]))))))))))))))))))) := rfl
    rw [hDrop]
    have hSkipRet := fun {code : Int} {body rest : List WasmInst} {f : Nat} {m' : WasmMem}
        (hNe : op ≠ BitVec.ofInt 32 code)
        (hR : wasmStepInst.wasmEvalInsts deckWasmAst defaultF32Oracle r32Tys f rest [] locs1 mem = .ret [.vI32 0#32] m') =>
      eval_emitOpCase_ne r32Tys locs1 0 op code body rest mem f (.ret [.vI32 0#32] m') hLoc0 hNe hR (by intro hc; cases hc)
    have hSkipOk := fun {code : Int} {body rest : List WasmInst} {f : Nat} {m' : WasmMem}
        (hNe : op ≠ BitVec.ofInt 32 code)
        (hR : wasmStepInst.wasmEvalInsts deckWasmAst defaultF32Oracle r32Tys f rest [] locs1 mem = .ok [.vI32 0#32] locs1 m') =>
      eval_emitOpCase_ne r32Tys locs1 0 op code body rest mem f (.ok [.vI32 0#32] locs1 m') hLoc0 hNe hR (by intro hc; cases hc)
    have hHit := fun {code : Int} {body rest : List WasmInst} {m' : WasmMem} {f : Nat}
        (hEq : op = BitVec.ofInt 32 code) (hB : wasmStepInst.wasmEvalInsts deckWasmAst defaultF32Oracle r32Tys f body [] locs1 mem = .ok [] locs1 m') =>
      eval_emitOpCase_eq r32Tys locs1 locs1 0 op code body rest mem m' f hLoc0 hEq hB
    have hFinish : ∀ {m' : WasmMem} {f : Nat} {body : List WasmInst},
        wasmStepInst.wasmEvalInsts deckWasmAst defaultF32Oracle r32Tys f body [] locs1 mem = .ret [.vI32 0#32] m' →
        f ≤ 380 →
        PhaseMemRel m' words (stepR32Spec op.toNat rd.toNat ra.toNat rb.toNat rc.toNat st) →
        PhaseFrame m' mem →
        ∃ m' res, wasmStepInst.wasmEvalInsts deckWasmAst defaultF32Oracle r32Tys 380 body [] locs1 mem = res ∧
          (res = .ret [.vI32 0#32] m' ∨ res = .ok [.vI32 0#32] locs1 m') ∧
          PhaseMemRel m' words (stepR32Spec op.toNat rd.toNat ra.toNat rb.toNat rc.toNat st) ∧
          PhaseFrame m' mem := fun {m' _ _} hE hf hR hF =>
      ⟨m', .ret [.vI32 0#32] m', wasmEvalInsts_mono hE (by intro hc; cases hc) hf, Or.inl rfl, hR, hF⟩
    rcases hCasesNat with h0 | h2 | h3 | h4 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15 | h16 | h17 | h18 | h19 | h20 | h21 | hTrap
    · -- op = 0 (nop)
      rcases eval_emitPhaseAdvPc r32Tys locs1 words st mem hRel (by omega) with ⟨m', hB, hR, hF⟩
      exact hFinish (hHit (hEqBv 0 h0) hB) (by decide) (by simpa [stepR32Spec, h0] using hR) hF
    · -- op = 2 (mov)
      rcases hRun32 [.localGet 5] va 4 (fun s0 => by simp [locs1, wasmStepInst.wasmEvalInsts, wasmStepInst]) with ⟨m', hB, hR, hF⟩
      exact hFinish (hSkipRet (hNeBv 0 (by decide) (by decide) (by omega)) (hHit (hEqBv 2 h2) hB)) (by decide) (by simpa [stepR32Spec, h2] using hR) hF
    · -- op = 3 (select)
      rcases hRun32 [.localGet 5, .localGet 6, .localGet 7, .select] (if vc != 0#32 then va else vb) 10
          (fun s0 => by
            by_cases hVc : vc = 0#32 <;>
              simp [hVc, locs1, wasmStepInst.wasmEvalInsts, wasmStepInst, popI32, WasmVal.valType, wasmValType_beq_self]) with ⟨m', hB, hR, hF⟩
      exact hFinish (hSkipRet (hNeBv 0 (by decide) (by decide) (by omega)) (hSkipRet (hNeBv 2 (by decide) (by decide) (by omega)) (hHit (hEqBv 3 h3) hB))) (by decide) (by simpa [stepR32Spec, h3] using hR) hF
    · -- op = 4 (convert i32 -> i64 zext)
      rcases eval_emitStoreReg64_advPc r32Tys locs1 1 rd [.localGet 5, .i64ExtendI32U] (va.zeroExtend 64) 6 words st mem hRel (by omega) hLoc1 hRd
          (fun s0 => by simp [locs1, wasmStepInst.wasmEvalInsts, wasmStepInst, popI32]) with ⟨m', hB, hR, hF⟩
      exact hFinish (hSkipRet (hNeBv 0 (by decide) (by decide) (by omega)) (hSkipRet (hNeBv 2 (by decide) (by decide) (by omega)) (hSkipRet (hNeBv 3 (by decide) (by decide) (by omega)) (hHit (hEqBv 4 h4) hB)))) (by decide) (by simpa [stepR32Spec, h4] using hR) hF
    · -- op = 7 (i32Add)
      rcases hRun32 [.localGet 5, .localGet 6, .i32Add] (va + vb) 8 (fun s0 => by simp [locs1, wasmStepInst.wasmEvalInsts, wasmStepInst, popI32]) with ⟨m', hB, hR, hF⟩
      exact hFinish (by repeat (first | exact hHit (hEqBv 7 h7) hB | (apply hSkipRet; focus (apply hNeBv; decide; decide; omega)))) (by decide) (by simpa [stepR32Spec, h7] using hR) hF
    · -- op = 8 (i32Sub)
      rcases hRun32 [.localGet 5, .localGet 6, .i32Sub] (va - vb) 8 (fun s0 => by simp [locs1, wasmStepInst.wasmEvalInsts, wasmStepInst, popI32]) with ⟨m', hB, hR, hF⟩
      exact hFinish (by repeat (first | exact hHit (hEqBv 8 h8) hB | (apply hSkipRet; focus (apply hNeBv; decide; decide; omega)))) (by decide) (by simpa [stepR32Spec, h8] using hR) hF
    · -- op = 9 (i32Mul)
      rcases hRun32 [.localGet 5, .localGet 6, .i32Mul] (va * vb) 8 (fun s0 => by simp [locs1, wasmStepInst.wasmEvalInsts, wasmStepInst, popI32]) with ⟨m', hB, hR, hF⟩
      exact hFinish (by repeat (first | exact hHit (hEqBv 9 h9) hB | (apply hSkipRet; focus (apply hNeBv; decide; decide; omega)))) (by decide) (by simpa [stepR32Spec, h9] using hR) hF
    · -- op = 10 (i32DivS)
      rcases hRun32 [.localGet 5, .localGet 6, .call fnIdxPhaseDivS32] (trapFreeDivS32 va vb) 40 (fun s0 => by
        have h1 : wasmStepInst.wasmEvalInsts deckWasmAst defaultF32Oracle r32Tys 6 [.localGet 5, .localGet 6] s0 locs1 mem =
            .ok (.vI32 vb :: .vI32 va :: s0) locs1 mem := by simp [locs1, wasmStepInst.wasmEvalInsts, wasmStepInst]
        have h2 : wasmStepInst.wasmEvalInsts deckWasmAst defaultF32Oracle r32Tys 31 [.call fnIdxPhaseDivS32] (.vI32 vb :: .vI32 va :: s0) locs1 mem =
            .ok (.vI32 (trapFreeDivS32 va vb) :: s0) locs1 mem := by
          rw [wasmStepInst.wasmEvalInsts.eq_def]; dsimp only
          rw [call_phase_div_s32 va vb r32Tys s0 locs1 mem]; rfl
        exact wasmEvalInsts_mono (wasmEvalInsts_append_ok h1 h2 (by intro hc; cases hc)) (by intro hc; cases hc) (by decide)) with ⟨m', hB, hR, hF⟩
      exact hFinish (by repeat (first | exact hHit (hEqBv 10 h10) hB | (apply hSkipRet; focus (apply hNeBv; decide; decide; omega)))) (by decide) (by simpa [stepR32Spec, h10] using hR) hF
    · -- op = 11 (i32DivU)
      rcases hRun32 [.localGet 6, .i32Eqz, .ifElse (.val .i32) [.i32Const 0] [.localGet 5, .localGet 6, .i32DivU]] (trapFreeDivU32 va vb) 16 (fun s0 => by
        unfold trapFreeDivU32
        cases hZ : (vb == 0#32) with
        | true => simp [locs1, wasmStepInst.wasmEvalInsts, wasmStepInst, popI32, hZ, checkBlockExitExact, WasmVal.valType, wasmValType_beq_self]
        | false =>
          simp [locs1, wasmStepInst.wasmEvalInsts, wasmStepInst, popI32, hZ, checkBlockExitExact, WasmVal.valType, wasmValType_beq_self]) with ⟨m', hB, hR, hF⟩
      exact hFinish (by repeat (first | exact hHit (hEqBv 11 h11) hB | (apply hSkipRet; focus (apply hNeBv; decide; decide; omega)))) (by decide) (by simpa [stepR32Spec, h11] using hR) hF
    · -- op = 12 (i32RemS)
      rcases hRun32 [.localGet 5, .localGet 6, .call fnIdxPhaseRemS32] (trapFreeRemS32 va vb) 40 (fun s0 => by
        have h1 : wasmStepInst.wasmEvalInsts deckWasmAst defaultF32Oracle r32Tys 6 [.localGet 5, .localGet 6] s0 locs1 mem =
            .ok (.vI32 vb :: .vI32 va :: s0) locs1 mem := by simp [locs1, wasmStepInst.wasmEvalInsts, wasmStepInst]
        have h2 : wasmStepInst.wasmEvalInsts deckWasmAst defaultF32Oracle r32Tys 31 [.call fnIdxPhaseRemS32] (.vI32 vb :: .vI32 va :: s0) locs1 mem =
            .ok (.vI32 (trapFreeRemS32 va vb) :: s0) locs1 mem := by
          rw [wasmStepInst.wasmEvalInsts.eq_def]; dsimp only
          rw [call_phase_rem_s32 va vb r32Tys s0 locs1 mem]; rfl
        exact wasmEvalInsts_mono (wasmEvalInsts_append_ok h1 h2 (by intro hc; cases hc)) (by intro hc; cases hc) (by decide)) with ⟨m', hB, hR, hF⟩
      exact hFinish (by repeat (first | exact hHit (hEqBv 12 h12) hB | (apply hSkipRet; focus (apply hNeBv; decide; decide; omega)))) (by decide) (by simpa [stepR32Spec, h12] using hR) hF
    · -- op = 13 (i32RemU)
      rcases hRun32 [.localGet 6, .i32Eqz, .ifElse (.val .i32) [.i32Const 0] [.localGet 5, .localGet 6, .i32RemU]] (trapFreeRemU32 va vb) 16 (fun s0 => by
        unfold trapFreeRemU32
        cases hZ : (vb == 0#32) with
        | true => simp [locs1, wasmStepInst.wasmEvalInsts, wasmStepInst, popI32, hZ, checkBlockExitExact, WasmVal.valType, wasmValType_beq_self]
        | false =>
          simp [locs1, wasmStepInst.wasmEvalInsts, wasmStepInst, popI32, hZ, checkBlockExitExact, WasmVal.valType, wasmValType_beq_self]) with ⟨m', hB, hR, hF⟩
      exact hFinish (by repeat (first | exact hHit (hEqBv 13 h13) hB | (apply hSkipRet; focus (apply hNeBv; decide; decide; omega)))) (by decide) (by simpa [stepR32Spec, h13] using hR) hF
    · -- op = 14 (i32And)
      rcases hRun32 [.localGet 5, .localGet 6, .i32And] (va &&& vb) 8 (fun s0 => by simp [locs1, wasmStepInst.wasmEvalInsts, wasmStepInst, popI32]) with ⟨m', hB, hR, hF⟩
      exact hFinish (by repeat (first | exact hHit (hEqBv 14 h14) hB | (apply hSkipRet; focus (apply hNeBv; decide; decide; omega)))) (by decide) (by simpa [stepR32Spec, h14] using hR) hF
    · -- op = 15 (i32Or)
      rcases hRun32 [.localGet 5, .localGet 6, .i32Or] (va ||| vb) 8 (fun s0 => by simp [locs1, wasmStepInst.wasmEvalInsts, wasmStepInst, popI32]) with ⟨m', hB, hR, hF⟩
      exact hFinish (by repeat (first | exact hHit (hEqBv 15 h15) hB | (apply hSkipRet; focus (apply hNeBv; decide; decide; omega)))) (by decide) (by simpa [stepR32Spec, h15] using hR) hF
    · -- op = 16 (i32Xor)
      rcases hRun32 [.localGet 5, .localGet 6, .i32Xor] (va ^^^ vb) 8 (fun s0 => by simp [locs1, wasmStepInst.wasmEvalInsts, wasmStepInst, popI32]) with ⟨m', hB, hR, hF⟩
      exact hFinish (by repeat (first | exact hHit (hEqBv 16 h16) hB | (apply hSkipRet; focus (apply hNeBv; decide; decide; omega)))) (by decide) (by simpa [stepR32Spec, h16] using hR) hF
    · -- op = 17 (i32Shl)
      rcases hRun32 [.localGet 5, .localGet 6, .i32Shl] (va <<< (vb.toNat % 32)) 8 (fun s0 => by simp [locs1, wasmStepInst.wasmEvalInsts, wasmStepInst, popI32]) with ⟨m', hB, hR, hF⟩
      exact hFinish (by repeat (first | exact hHit (hEqBv 17 h17) hB | (apply hSkipRet; focus (apply hNeBv; decide; decide; omega)))) (by decide) (by simpa [stepR32Spec, h17] using hR) hF
    · -- op = 18 (i32ShrS)
      rcases hRun32 [.localGet 5, .localGet 6, .i32ShrS] (BitVec.sshiftRight va (vb.toNat % 32)) 8 (fun s0 => by simp [locs1, wasmStepInst.wasmEvalInsts, wasmStepInst, popI32]) with ⟨m', hB, hR, hF⟩
      exact hFinish (by repeat (first | exact hHit (hEqBv 18 h18) hB | (apply hSkipRet; focus (apply hNeBv; decide; decide; omega)))) (by decide) (by simpa [stepR32Spec, h18] using hR) hF
    · -- op = 19 (i32ShrU)
      rcases hRun32 [.localGet 5, .localGet 6, .i32ShrU] (va >>> (vb.toNat % 32)) 8 (fun s0 => by simp [locs1, wasmStepInst.wasmEvalInsts, wasmStepInst, popI32]) with ⟨m', hB, hR, hF⟩
      exact hFinish (by repeat (first | exact hHit (hEqBv 19 h19) hB | (apply hSkipRet; focus (apply hNeBv; decide; decide; omega)))) (by decide) (by simpa [stepR32Spec, h19] using hR) hF
    · -- op = 20 (i32Unary = ~~~va)
      have hNot : va ^^^ 4294967295#32 = ~~~va := BitVec.xor_allOnes
      rcases hRun32 [.localGet 5, .i32Const (-1), .i32Xor] (~~~va) 8 (fun s0 => by simp [locs1, wasmStepInst.wasmEvalInsts, wasmStepInst, popI32, hNot]) with ⟨m', hB, hR, hF⟩
      exact hFinish (by repeat (first | exact hHit (hEqBv 20 h20) hB | (apply hSkipRet; focus (apply hNeBv; decide; decide; omega)))) (by decide) (by simpa [stepR32Spec, h20] using hR) hF
    · -- op = 21 (i32Cmp = slt)
      rcases hRun32 [.localGet 5, .localGet 6, .i32LtS] (if BitVec.slt va vb then 1#32 else 0#32) 8 (fun s0 => by simp [locs1, wasmStepInst.wasmEvalInsts, wasmStepInst, popI32]) with ⟨m', hB, hR, hF⟩
      exact hFinish (by repeat (first | exact hHit (hEqBv 21 h21) hB | (apply hSkipRet; focus (apply hNeBv; decide; decide; omega)))) (by decide) (by simpa [stepR32Spec, h21] using hR) hF
    · -- op ∈ {1, 5, 6}: fallthrough trap!
      rcases eval_emitPhaseSetTrap r32Tys locs1 words st mem hRel with ⟨m', hTr, hR, hF⟩
      have hEnd : wasmStepInst.wasmEvalInsts deckWasmAst defaultF32Oracle r32Tys 24 (emitPhaseSetTrap ++ [.i32Const 0]) [] locs1 mem =
          .ok [.vI32 0#32] locs1 m' := by
        have hZ : wasmStepInst.wasmEvalInsts deckWasmAst defaultF32Oracle r32Tys 4 [.i32Const 0] [] locs1 m' =
            .ok [.vI32 0#32] locs1 m' := by simp [wasmStepInst.wasmEvalInsts, wasmStepInst]
        exact wasmEvalInsts_mono (wasmEvalInsts_append_ok hTr hZ (by intro hc; cases hc)) (by intro hc; cases hc) (by unfold emitPhaseSetTrap; decide)
      have hSpecEq : stepR32Spec op.toNat rd.toNat ra.toNat rb.toNat rc.toNat st = { st with halted := true, trapped := true } := by
        rcases hTrap with h | h | h <;> simp [stepR32Spec, h]
      rw [hSpecEq]
      exact ⟨m', .ok [.vI32 0#32] locs1 m', wasmEvalInsts_mono (
        hSkipOk (hNeBv 0 (by decide) (by decide) (by omega)) (
        hSkipOk (hNeBv 2 (by decide) (by decide) (by omega)) (
        hSkipOk (hNeBv 3 (by decide) (by decide) (by omega)) (
        hSkipOk (hNeBv 4 (by decide) (by decide) (by omega)) (
        hSkipOk (hNeBv 7 (by decide) (by decide) (by omega)) (
        hSkipOk (hNeBv 8 (by decide) (by decide) (by omega)) (
        hSkipOk (hNeBv 9 (by decide) (by decide) (by omega)) (
        hSkipOk (hNeBv 10 (by decide) (by decide) (by omega)) (
        hSkipOk (hNeBv 11 (by decide) (by decide) (by omega)) (
        hSkipOk (hNeBv 12 (by decide) (by decide) (by omega)) (
        hSkipOk (hNeBv 13 (by decide) (by decide) (by omega)) (
        hSkipOk (hNeBv 14 (by decide) (by decide) (by omega)) (
        hSkipOk (hNeBv 15 (by decide) (by decide) (by omega)) (
        hSkipOk (hNeBv 16 (by decide) (by decide) (by omega)) (
        hSkipOk (hNeBv 17 (by decide) (by decide) (by omega)) (
        hSkipOk (hNeBv 18 (by decide) (by decide) (by omega)) (
        hSkipOk (hNeBv 19 (by decide) (by decide) (by omega)) (
        hSkipOk (hNeBv 20 (by decide) (by decide) (by omega)) (
        hSkipOk (hNeBv 21 (by decide) (by decide) (by omega)) hEnd)))))))))))))))))))
        (by intro hc; cases hc) (by decide), Or.inr rfl, hR, hF⟩
  rcases hCases with ⟨m', res, hBody2, hResShape, hR', hF'⟩
  have hSplit : phaseStepR32Func.body =
      (emitLoadReg32 2 ++ [.localSet 5] ++ emitLoadReg32 3 ++ [.localSet 6] ++ emitLoadReg32 4 ++ [.localSet 7]) ++
      phaseStepR32Func.body.drop 15 := rfl
  have hNoFuel : res ≠ .outOfFuel := by rcases hResShape with rfl | rfl <;> (intro hc; cases hc)
  have hFull := wasmEvalInsts_mono (f' := 479) (wasmEvalInsts_append_ok hPre hBody2 hNoFuel) hNoFuel (by decide)
  refine ⟨m', ?_, hR', hF'⟩
  rw [wasmStepInst.eq_def]; dsimp only [fnIdxPhaseStepR32]
  have hFn : deckWasmAst.funcs[18]? = some phaseStepR32Func := rfl
  have hFt : deckWasmAst.types[9]? = some { params := [.i32, .i32, .i32, .i32, .i32], results := [.i32] } := rfl
  have hTi : phaseStepR32Func.typeIdx = 9 := rfl
  have hLoc : phaseStepR32Func.locals = [.i32, .i32, .i32] := rfl
  simp only [hFn, hTi, hFt, popArgs, List.length_cons, List.length_nil, List.nil_append, List.cons_append,
    checkValTypes, WasmVal.valType, wasmValType_beq_self, Bool.and_true, Bool.not_true,
    Bool.false_eq_true, ↓reduceIte, hLoc, List.map_cons, List.map_nil, WasmValType.zeroVal]
  rw [hSplit]
  dsimp only [r32Tys, locs0] at hFull
  rw [hFull]
  rcases hResShape with rfl | rfl <;> rfl

private theorem eval_call_phaseStepR64 (op rd ra rb : BitVec 32)
    (locTys : List WasmValType) (stk locs : List WasmVal)
    (words : List (BitVec 32)) (st : PhaseExecState) (mem : WasmMem)
    (hRel : PhaseMemRel mem words st) (hPcLt : st.pc < 4096)
    (hOpLo : 22 ≤ op.toNat) (hOpHi : op.toNat < 36)
    (hRd : rd.toNat < 64) (hRa : ra.toNat < 64) (hRb : rb.toNat < 64) :
    ∃ m',
      wasmStepInst deckWasmAst defaultF32Oracle locTys 360 (.call fnIdxPhaseStepR64)
        (.vI32 rb :: .vI32 ra :: .vI32 rd :: .vI32 op :: stk) locs mem =
        .ok (.vI32 0#32 :: stk) locs m' ∧
      PhaseMemRel m' words (stepR64Spec op.toNat rd.toNat ra.toNat rb.toNat st) ∧
      PhaseFrame m' mem := by
  let va := reg64Get st.regs64 ra.toNat
  let vb := reg64Get st.regs64 rb.toNat
  let r64Tys : List WasmValType := [.i32, .i32, .i32, .i32, .i64, .i64]
  let locs0 : List WasmVal := [.vI32 op, .vI32 rd, .vI32 ra, .vI32 rb, .vI64 0#64, .vI64 0#64]
  let locs1 : List WasmVal := [.vI32 op, .vI32 rd, .vI32 ra, .vI32 rb, .vI64 va, .vI64 vb]
  have hPre : wasmStepInst.wasmEvalInsts deckWasmAst defaultF32Oracle r64Tys 24
      (emitLoadReg64 2 ++ [.localSet 4] ++ emitLoadReg64 3 ++ [.localSet 5])
      [] locs0 mem = .ok [] locs1 mem := by
    have hA : (ra * 8#32).toNat + wasmMemPhaseReg64Base = wasmMemPhaseReg64Base + ra.toNat * 8 := by
      rw [BitVec.toNat_mul]; have : (8#32).toNat = 8 := rfl; rw [this, Nat.mod_eq_of_lt (by omega)]; omega
    have hB : (rb * 8#32).toNat + wasmMemPhaseReg64Base = wasmMemPhaseReg64Base + rb.toNat * 8 := by
      rw [BitVec.toNat_mul]; have : (8#32).toNat = 8 := rfl; rw [this, Nat.mod_eq_of_lt (by omega)]; omega
    have hRaR : wasmReadU64LE mem ((ra * 8#32).toNat + wasmMemPhaseReg64Base) = some va := by
      rw [hA]; exact hRel.2.2.2.2.2.2.2.1 ra.toNat hRa
    have hRbR : wasmReadU64LE mem ((rb * 8#32).toNat + wasmMemPhaseReg64Base) = some vb := by
      rw [hB]; exact hRel.2.2.2.2.2.2.2.1 rb.toNat hRb
    simp at hRaR hRbR
    unfold emitLoadReg64
    simp [locs0, locs1, r64Tys, wasmStepInst.wasmEvalInsts, wasmStepInst, popI32,
      hRaR, hRbR, WasmVal.valType, wasmValType_beq_self, List.set]
  have hCases : ∃ m',
      wasmStepInst.wasmEvalInsts deckWasmAst defaultF32Oracle r64Tys 320
        (phaseStepR64Func.body.drop 10) [] locs1 mem = .ret [.vI32 0#32] m' ∧
      PhaseMemRel m' words (stepR64Spec op.toNat rd.toNat ra.toNat rb.toNat st) ∧
      PhaseFrame m' mem := by
    have hEqBv : ∀ n : Nat, op.toNat = n → op = BitVec.ofInt 32 (Int.ofNat n) := fun n hn => by
      apply BitVec.eq_of_toNat_eq; rw [bv32_ofInt_ofNat, BitVec.toNat_ofNat, hn, Nat.mod_eq_of_lt (by omega)]
    have hNeBv : ∀ k : Int, 0 ≤ k → k < 128 → (op.toNat : Int) ≠ k → op ≠ BitVec.ofInt 32 k := fun k hk0 hk1 hn hEq => by
      cases k with
      | ofNat n =>
        simp only [Int.ofNat_eq_natCast] at hk1 hn
        have := congrArg BitVec.toNat hEq
        rw [bv32_ofInt_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this
        omega
      | negSucc _ => omega
    have hLoc0 : locs1[0]? = some (.vI32 op) := rfl
    have hLoc1 : locs1[1]? = some (.vI32 rd) := rfl
    have hRun64 : ∀ (expr : List WasmInst) (v : BitVec 64) (fE : Nat),
        (∀ s0, wasmStepInst.wasmEvalInsts deckWasmAst defaultF32Oracle r64Tys fE expr s0 locs1 mem = .ok (.vI64 v :: s0) locs1 mem) →
        ∃ m', wasmStepInst.wasmEvalInsts deckWasmAst defaultF32Oracle r64Tys (fE + 2 * expr.length + 40)
            (emitStoreReg64 1 expr ++ emitPhaseAdvPc) [] locs1 mem = .ok [] locs1 m' ∧
          PhaseMemRel m' words { st with pc := st.pc + 1, regs64 := reg64Set st.regs64 rd.toNat v } ∧
          PhaseFrame m' mem := fun expr v fE hE =>
      eval_emitStoreReg64_advPc r64Tys locs1 1 rd expr v fE words st mem hRel (by omega) hLoc1 hRd hE
    have hDrop : phaseStepR64Func.body.drop 10 =
        emitOpCase 0 22 (emitStoreReg64 1 [.localGet 4, .localGet 5, .i64Add] ++ emitPhaseAdvPc) ++
        (emitOpCase 0 23 (emitStoreReg64 1 [.localGet 4, .localGet 5, .i64Sub] ++ emitPhaseAdvPc) ++
        (emitOpCase 0 24 (emitStoreReg64 1 [.localGet 4, .localGet 5, .i64Mul] ++ emitPhaseAdvPc) ++
        (emitOpCase 0 25 (emitStoreReg64 1 [.localGet 4, .localGet 5, .call fnIdxPhaseDivS64] ++ emitPhaseAdvPc) ++
        (emitOpCase 0 26 (emitStoreReg64 1 [.localGet 5, .i64Eqz, .ifElse (.val .i64) [.i64Const 0] [.localGet 4, .localGet 5, .i64DivU]] ++ emitPhaseAdvPc) ++
        (emitOpCase 0 27 (emitStoreReg64 1 [.localGet 4, .localGet 5, .call fnIdxPhaseRemS64] ++ emitPhaseAdvPc) ++
        (emitOpCase 0 28 (emitStoreReg64 1 [.localGet 5, .i64Eqz, .ifElse (.val .i64) [.i64Const 0] [.localGet 4, .localGet 5, .i64RemU]] ++ emitPhaseAdvPc) ++
        (emitOpCase 0 29 (emitStoreReg64 1 [.localGet 4, .localGet 5, .i64And] ++ emitPhaseAdvPc) ++
        (emitOpCase 0 30 (emitStoreReg64 1 [.localGet 4, .localGet 5, .i64Or] ++ emitPhaseAdvPc) ++
        (emitOpCase 0 31 (emitStoreReg64 1 [.localGet 4, .localGet 5, .i64Xor] ++ emitPhaseAdvPc) ++
        (emitOpCase 0 32 (emitStoreReg64 1 [.localGet 4, .localGet 5, .i64Shl] ++ emitPhaseAdvPc) ++
        (emitOpCase 0 33 (emitStoreReg64 1 [.localGet 4, .localGet 5, .i64ShrS] ++ emitPhaseAdvPc) ++
        (emitOpCase 0 34 (emitStoreReg64 1 [.localGet 4, .localGet 5, .i64ShrU] ++ emitPhaseAdvPc) ++
        (emitOpCase 0 35 (emitStoreReg32 1 [.localGet 4, .localGet 5, .i64LtS] ++ emitPhaseAdvPc) ++
        (emitPhaseSetTrap ++ [.i32Const 0])))))))))))))) := rfl
    rw [hDrop]
    have hSkipRet := fun {code : Int} {body rest : List WasmInst} {f : Nat} {m' : WasmMem}
        (hNe : op ≠ BitVec.ofInt 32 code)
        (hR : wasmStepInst.wasmEvalInsts deckWasmAst defaultF32Oracle r64Tys f rest [] locs1 mem = .ret [.vI32 0#32] m') =>
      eval_emitOpCase_ne r64Tys locs1 0 op code body rest mem f (.ret [.vI32 0#32] m') hLoc0 hNe hR (by intro hc; cases hc)
    have hHit := fun {code : Int} {body rest : List WasmInst} {m' : WasmMem} {f : Nat}
        (hEq : op = BitVec.ofInt 32 code) (hB : wasmStepInst.wasmEvalInsts deckWasmAst defaultF32Oracle r64Tys f body [] locs1 mem = .ok [] locs1 m') =>
      eval_emitOpCase_eq r64Tys locs1 locs1 0 op code body rest mem m' f hLoc0 hEq hB
    have hFinish : ∀ {m' : WasmMem} {f : Nat} {body : List WasmInst},
        wasmStepInst.wasmEvalInsts deckWasmAst defaultF32Oracle r64Tys f body [] locs1 mem = .ret [.vI32 0#32] m' →
        f ≤ 320 →
        PhaseMemRel m' words (stepR64Spec op.toNat rd.toNat ra.toNat rb.toNat st) →
        PhaseFrame m' mem →
        ∃ m', wasmStepInst.wasmEvalInsts deckWasmAst defaultF32Oracle r64Tys 320 body [] locs1 mem = .ret [.vI32 0#32] m' ∧
          PhaseMemRel m' words (stepR64Spec op.toNat rd.toNat ra.toNat rb.toNat st) ∧
          PhaseFrame m' mem := fun {m' _ _} hE hf hR hF =>
      ⟨m', wasmEvalInsts_mono hE (by intro hc; cases hc) hf, hR, hF⟩
    have hCasesNat : op.toNat = 22 ∨ op.toNat = 23 ∨ op.toNat = 24 ∨ op.toNat = 25 ∨ op.toNat = 26 ∨
        op.toNat = 27 ∨ op.toNat = 28 ∨ op.toNat = 29 ∨ op.toNat = 30 ∨ op.toNat = 31 ∨
        op.toNat = 32 ∨ op.toNat = 33 ∨ op.toNat = 34 ∨ op.toNat = 35 := by omega
    rcases hCasesNat with h22 | h23 | h24 | h25 | h26 | h27 | h28 | h29 | h30 | h31 | h32 | h33 | h34 | h35
    · rcases hRun64 [.localGet 4, .localGet 5, .i64Add] (va + vb) 8 (fun s0 => by simp [locs1, wasmStepInst.wasmEvalInsts, wasmStepInst, popI64]) with ⟨m', hB, hR, hF⟩
      exact hFinish (hHit (hEqBv 22 h22) hB) (by decide) (by simpa [stepR64Spec, h22] using hR) hF
    · rcases hRun64 [.localGet 4, .localGet 5, .i64Sub] (va - vb) 8 (fun s0 => by simp [locs1, wasmStepInst.wasmEvalInsts, wasmStepInst, popI64]) with ⟨m', hB, hR, hF⟩
      exact hFinish (by repeat (first | exact hHit (hEqBv 23 h23) hB | (apply hSkipRet; focus (apply hNeBv; decide; decide; omega)))) (by decide) (by simpa [stepR64Spec, h23] using hR) hF
    · rcases hRun64 [.localGet 4, .localGet 5, .i64Mul] (va * vb) 8 (fun s0 => by simp [locs1, wasmStepInst.wasmEvalInsts, wasmStepInst, popI64]) with ⟨m', hB, hR, hF⟩
      exact hFinish (by repeat (first | exact hHit (hEqBv 24 h24) hB | (apply hSkipRet; focus (apply hNeBv; decide; decide; omega)))) (by decide) (by simpa [stepR64Spec, h24] using hR) hF
    · rcases hRun64 [.localGet 4, .localGet 5, .call fnIdxPhaseDivS64] (trapFreeDivS64 va vb) 40 (fun s0 => by
        have h1 : wasmStepInst.wasmEvalInsts deckWasmAst defaultF32Oracle r64Tys 6 [.localGet 4, .localGet 5] s0 locs1 mem =
            .ok (.vI64 vb :: .vI64 va :: s0) locs1 mem := by simp [locs1, wasmStepInst.wasmEvalInsts, wasmStepInst]
        have h2 : wasmStepInst.wasmEvalInsts deckWasmAst defaultF32Oracle r64Tys 31 [.call fnIdxPhaseDivS64] (.vI64 vb :: .vI64 va :: s0) locs1 mem =
            .ok (.vI64 (trapFreeDivS64 va vb) :: s0) locs1 mem := by
          rw [wasmStepInst.wasmEvalInsts.eq_def]; dsimp only
          rw [call_phase_div_s64 va vb r64Tys s0 locs1 mem]; rfl
        exact wasmEvalInsts_mono (wasmEvalInsts_append_ok h1 h2 (by intro hc; cases hc)) (by intro hc; cases hc) (by decide)) with ⟨m', hB, hR, hF⟩
      exact hFinish (by repeat (first | exact hHit (hEqBv 25 h25) hB | (apply hSkipRet; focus (apply hNeBv; decide; decide; omega)))) (by decide) (by simpa [stepR64Spec, h25] using hR) hF
    · rcases hRun64 [.localGet 5, .i64Eqz, .ifElse (.val .i64) [.i64Const 0] [.localGet 4, .localGet 5, .i64DivU]] (trapFreeDivU64 va vb) 16 (fun s0 => by
        unfold trapFreeDivU64
        cases hZ : (vb == 0#64) with
        | true => simp [locs1, wasmStepInst.wasmEvalInsts, wasmStepInst, popI32, popI64, hZ, checkBlockExitExact, WasmVal.valType, wasmValType_beq_self]
        | false =>
          simp [locs1, wasmStepInst.wasmEvalInsts, wasmStepInst, popI32, popI64, hZ, checkBlockExitExact, WasmVal.valType, wasmValType_beq_self]) with ⟨m', hB, hR, hF⟩
      exact hFinish (by repeat (first | exact hHit (hEqBv 26 h26) hB | (apply hSkipRet; focus (apply hNeBv; decide; decide; omega)))) (by decide) (by simpa [stepR64Spec, h26] using hR) hF
    · rcases hRun64 [.localGet 4, .localGet 5, .call fnIdxPhaseRemS64] (trapFreeRemS64 va vb) 40 (fun s0 => by
        have h1 : wasmStepInst.wasmEvalInsts deckWasmAst defaultF32Oracle r64Tys 6 [.localGet 4, .localGet 5] s0 locs1 mem =
            .ok (.vI64 vb :: .vI64 va :: s0) locs1 mem := by simp [locs1, wasmStepInst.wasmEvalInsts, wasmStepInst]
        have h2 : wasmStepInst.wasmEvalInsts deckWasmAst defaultF32Oracle r64Tys 31 [.call fnIdxPhaseRemS64] (.vI64 vb :: .vI64 va :: s0) locs1 mem =
            .ok (.vI64 (trapFreeRemS64 va vb) :: s0) locs1 mem := by
          rw [wasmStepInst.wasmEvalInsts.eq_def]; dsimp only
          rw [call_phase_rem_s64 va vb r64Tys s0 locs1 mem]; rfl
        exact wasmEvalInsts_mono (wasmEvalInsts_append_ok h1 h2 (by intro hc; cases hc)) (by intro hc; cases hc) (by decide)) with ⟨m', hB, hR, hF⟩
      exact hFinish (by repeat (first | exact hHit (hEqBv 27 h27) hB | (apply hSkipRet; focus (apply hNeBv; decide; decide; omega)))) (by decide) (by simpa [stepR64Spec, h27] using hR) hF
    · rcases hRun64 [.localGet 5, .i64Eqz, .ifElse (.val .i64) [.i64Const 0] [.localGet 4, .localGet 5, .i64RemU]] (trapFreeRemU64 va vb) 16 (fun s0 => by
        unfold trapFreeRemU64
        cases hZ : (vb == 0#64) with
        | true => simp [locs1, wasmStepInst.wasmEvalInsts, wasmStepInst, popI32, popI64, hZ, checkBlockExitExact, WasmVal.valType, wasmValType_beq_self]
        | false =>
          simp [locs1, wasmStepInst.wasmEvalInsts, wasmStepInst, popI32, popI64, hZ, checkBlockExitExact, WasmVal.valType, wasmValType_beq_self]) with ⟨m', hB, hR, hF⟩
      exact hFinish (by repeat (first | exact hHit (hEqBv 28 h28) hB | (apply hSkipRet; focus (apply hNeBv; decide; decide; omega)))) (by decide) (by simpa [stepR64Spec, h28] using hR) hF
    · rcases hRun64 [.localGet 4, .localGet 5, .i64And] (va &&& vb) 8 (fun s0 => by simp [locs1, wasmStepInst.wasmEvalInsts, wasmStepInst, popI64]) with ⟨m', hB, hR, hF⟩
      exact hFinish (by repeat (first | exact hHit (hEqBv 29 h29) hB | (apply hSkipRet; focus (apply hNeBv; decide; decide; omega)))) (by decide) (by simpa [stepR64Spec, h29] using hR) hF
    · rcases hRun64 [.localGet 4, .localGet 5, .i64Or] (va ||| vb) 8 (fun s0 => by simp [locs1, wasmStepInst.wasmEvalInsts, wasmStepInst, popI64]) with ⟨m', hB, hR, hF⟩
      exact hFinish (by repeat (first | exact hHit (hEqBv 30 h30) hB | (apply hSkipRet; focus (apply hNeBv; decide; decide; omega)))) (by decide) (by simpa [stepR64Spec, h30] using hR) hF
    · rcases hRun64 [.localGet 4, .localGet 5, .i64Xor] (va ^^^ vb) 8 (fun s0 => by simp [locs1, wasmStepInst.wasmEvalInsts, wasmStepInst, popI64]) with ⟨m', hB, hR, hF⟩
      exact hFinish (by repeat (first | exact hHit (hEqBv 31 h31) hB | (apply hSkipRet; focus (apply hNeBv; decide; decide; omega)))) (by decide) (by simpa [stepR64Spec, h31] using hR) hF
    · rcases hRun64 [.localGet 4, .localGet 5, .i64Shl] (va <<< (vb.toNat % 64)) 8 (fun s0 => by simp [locs1, wasmStepInst.wasmEvalInsts, wasmStepInst, popI64]) with ⟨m', hB, hR, hF⟩
      exact hFinish (by repeat (first | exact hHit (hEqBv 32 h32) hB | (apply hSkipRet; focus (apply hNeBv; decide; decide; omega)))) (by decide) (by simpa [stepR64Spec, h32] using hR) hF
    · rcases hRun64 [.localGet 4, .localGet 5, .i64ShrS] (BitVec.sshiftRight va (vb.toNat % 64)) 8 (fun s0 => by simp [locs1, wasmStepInst.wasmEvalInsts, wasmStepInst, popI64]) with ⟨m', hB, hR, hF⟩
      exact hFinish (by repeat (first | exact hHit (hEqBv 33 h33) hB | (apply hSkipRet; focus (apply hNeBv; decide; decide; omega)))) (by decide) (by simpa [stepR64Spec, h33] using hR) hF
    · rcases hRun64 [.localGet 4, .localGet 5, .i64ShrU] (va >>> (vb.toNat % 64)) 8 (fun s0 => by simp [locs1, wasmStepInst.wasmEvalInsts, wasmStepInst, popI64]) with ⟨m', hB, hR, hF⟩
      exact hFinish (by repeat (first | exact hHit (hEqBv 34 h34) hB | (apply hSkipRet; focus (apply hNeBv; decide; decide; omega)))) (by decide) (by simpa [stepR64Spec, h34] using hR) hF
    · rcases eval_emitStoreReg32_advPc r64Tys locs1 1 rd [.localGet 4, .localGet 5, .i64LtS]
          (if BitVec.slt va vb then 1#32 else 0#32) 8 words st mem hRel (by omega) hLoc1 hRd
          (fun s0 => by simp [locs1, wasmStepInst.wasmEvalInsts, wasmStepInst, popI64]) with ⟨m', hB, hR, hF⟩
      exact hFinish (by repeat (first | exact hHit (hEqBv 35 h35) hB | (apply hSkipRet; focus (apply hNeBv; decide; decide; omega)))) (by decide) (by simpa [stepR64Spec, h35] using hR) hF
  rcases hCases with ⟨m', hBody2, hR', hF'⟩
  have hSplit : phaseStepR64Func.body =
      (emitLoadReg64 2 ++ [.localSet 4] ++ emitLoadReg64 3 ++ [.localSet 5]) ++ phaseStepR64Func.body.drop 10 := rfl
  have hFull := wasmEvalInsts_mono (f' := 359) (wasmEvalInsts_append_ok hPre hBody2 (by intro hc; cases hc)) (by intro hc; cases hc) (by decide)
  refine ⟨m', ?_, hR', hF'⟩
  rw [wasmStepInst.eq_def]; dsimp only [fnIdxPhaseStepR64]
  have hFn : deckWasmAst.funcs[19]? = some phaseStepR64Func := rfl
  have hFt : deckWasmAst.types[8]? = some { params := [.i32, .i32, .i32, .i32], results := [.i32] } := rfl
  have hTi : phaseStepR64Func.typeIdx = 8 := rfl
  have hLoc : phaseStepR64Func.locals = [.i64, .i64] := rfl
  simp only [hFn, hTi, hFt, popArgs, List.length_cons, List.length_nil, List.nil_append, List.cons_append,
    checkValTypes, WasmVal.valType, wasmValType_beq_self, Bool.and_true, Bool.not_true,
    Bool.false_eq_true, ↓reduceIte, hLoc, List.map_cons, List.map_nil, WasmValType.zeroVal]
  rw [hSplit]
  dsimp only [r64Tys, locs0] at hFull
  rw [hFull]; rfl

private theorem eval_call_phaseStepImm (w op rd ra : BitVec 32)
    (locTys : List WasmValType) (stk locs : List WasmVal)
    (words : List (BitVec 32)) (st : PhaseExecState) (mem : WasmMem)
    (hRel : PhaseMemRel mem words st) (hPcLt : st.pc < 4096)
    (hOpLo : 64 ≤ op.toNat) (hOpHi : op.toNat < 76)
    (hRd : rd.toNat < 64) (hRa : ra.toNat < 64) :
    ∃ m',
      wasmStepInst deckWasmAst defaultF32Oracle locTys 320 (.call fnIdxPhaseStepImm)
        (.vI32 ra :: .vI32 rd :: .vI32 op :: .vI32 w :: stk) locs mem =
        .ok (.vI32 0#32 :: stk) locs m' ∧
      PhaseMemRel m' words (stepImmSpec w op.toNat rd.toNat ra.toNat st) ∧
      PhaseFrame m' mem := by
  let va := reg32Get st.regs32 ra.toNat
  let imm13 := (w >>> 19).truncate 13
  let simm13 := BitVec.signExtend 32 imm13
  let uimm13 := imm13.zeroExtend 32
  let immTys : List WasmValType := [.i32, .i32, .i32, .i32, .i32, .i32, .i32]
  let locs0 : List WasmVal := [.vI32 w, .vI32 op, .vI32 rd, .vI32 ra, .vI32 0#32, .vI32 0#32, .vI32 0#32]
  let locs1 : List WasmVal := [.vI32 w, .vI32 op, .vI32 rd, .vI32 ra, .vI32 va, .vI32 simm13, .vI32 uimm13]
  have hPre : wasmStepInst.wasmEvalInsts deckWasmAst defaultF32Oracle immTys 24
      (emitLoadReg32 3 ++ [.localSet 4, .localGet 0, .i32Const 19, .i32ShrS, .localSet 5,
                           .localGet 0, .i32Const 19, .i32ShrU, .localSet 6])
      [] locs0 mem = .ok [] locs1 mem := by
    have hA : (ra * 4#32).toNat + wasmMemPhaseReg32Base = wasmMemPhaseReg32Base + ra.toNat * 4 := by
      rw [BitVec.toNat_mul]; have : (4#32).toNat = 4 := rfl; rw [this, Nat.mod_eq_of_lt (by omega)]; omega
    have hRaR : wasmReadU32LE mem ((ra * 4#32).toNat + wasmMemPhaseReg32Base) = some va := by
      rw [hA]; exact hRel.2.2.2.2.2.2.1 ra.toNat hRa
    simp at hRaR
    have hS19 : BitVec.sshiftRight w 19 = simm13 := bv_sshiftRight19_eq_signExtend13 w
    have hU19 : w >>> 19 = uimm13 := bv_ushiftRight19_eq_zext13 w
    unfold emitLoadReg32
    simp [locs0, locs1, immTys, wasmStepInst.wasmEvalInsts, wasmStepInst, popI32,
      hRaR, hS19, hU19, WasmVal.valType, wasmValType_beq_self, List.set]
  have hUimmToNat : uimm13.toNat % 32 = (w.toNat >>> 19) % 32 := by
    simp only [uimm13, imm13, BitVec.toNat_setWidth]
    rw [BitVec.toNat_ushiftRight]
    omega
  have hCases : ∃ m' res,
      wasmStepInst.wasmEvalInsts deckWasmAst defaultF32Oracle immTys 280
        (phaseStepImmFunc.body.drop 13) [] locs1 mem = res ∧
      (res = .ret [.vI32 0#32] m' ∨ res = .ok [.vI32 0#32] locs1 m') ∧
      PhaseMemRel m' words (stepImmSpec w op.toNat rd.toNat ra.toNat st) ∧
      PhaseFrame m' mem := by
    have hEqBv : ∀ n : Nat, op.toNat = n → op = BitVec.ofInt 32 (Int.ofNat n) := fun n hn => by
      apply BitVec.eq_of_toNat_eq; rw [bv32_ofInt_ofNat, BitVec.toNat_ofNat, hn, Nat.mod_eq_of_lt (by omega)]
    have hNeBv : ∀ k : Int, 0 ≤ k → k < 128 → (op.toNat : Int) ≠ k → op ≠ BitVec.ofInt 32 k := fun k hk0 hk1 hn hEq => by
      cases k with
      | ofNat n =>
        simp only [Int.ofNat_eq_natCast] at hk1 hn
        have := congrArg BitVec.toNat hEq
        rw [bv32_ofInt_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this
        omega
      | negSucc _ => omega
    have hLoc1 : locs1[1]? = some (.vI32 op) := rfl
    have hLoc2 : locs1[2]? = some (.vI32 rd) := rfl
    have hRun32 : ∀ (expr : List WasmInst) (v : BitVec 32) (fE : Nat),
        (∀ s0, wasmStepInst.wasmEvalInsts deckWasmAst defaultF32Oracle immTys fE expr s0 locs1 mem = .ok (.vI32 v :: s0) locs1 mem) →
        ∃ m', wasmStepInst.wasmEvalInsts deckWasmAst defaultF32Oracle immTys (fE + 2 * expr.length + 40)
            (emitStoreReg32 2 expr ++ emitPhaseAdvPc) [] locs1 mem = .ok [] locs1 m' ∧
          PhaseMemRel m' words { st with pc := st.pc + 1, regs32 := reg32Set st.regs32 rd.toNat v } ∧
          PhaseFrame m' mem := fun expr v fE hE =>
      eval_emitStoreReg32_advPc immTys locs1 2 rd expr v fE words st mem hRel (by omega) hLoc2 hRd hE
    have hDrop : phaseStepImmFunc.body.drop 13 =
        emitOpCase 1 64 (emitStoreReg32 2 [.localGet 5] ++ emitPhaseAdvPc) ++
        (emitOpCase 1 66 (emitStoreReg32 2 [.localGet 4, .localGet 5, .i32Add] ++ emitPhaseAdvPc) ++
        (emitOpCase 1 67 (emitStoreReg32 2 [.localGet 4, .localGet 5, .i32And] ++ emitPhaseAdvPc) ++
        (emitOpCase 1 68 (emitStoreReg32 2 [.localGet 4, .localGet 5, .i32Or] ++ emitPhaseAdvPc) ++
        (emitOpCase 1 69 (emitStoreReg32 2 [.localGet 4, .localGet 5, .i32Xor] ++ emitPhaseAdvPc) ++
        (emitOpCase 1 70 (emitStoreReg32 2 [.localGet 4, .localGet 6, .i32Shl] ++ emitPhaseAdvPc) ++
        (emitOpCase 1 71 (emitStoreReg32 2 [.localGet 4, .localGet 6, .i32ShrS] ++ emitPhaseAdvPc) ++
        (emitOpCase 1 72 (emitStoreReg32 2 [.localGet 4, .localGet 6, .i32ShrU] ++ emitPhaseAdvPc) ++
        (emitOpCase 1 73 (emitStoreReg32 2 [.localGet 4, .localGet 5, .i32Eq] ++ emitPhaseAdvPc) ++
        (emitOpCase 1 74 (emitStoreReg32 2 [.localGet 4, .localGet 5, .i32LtS] ++ emitPhaseAdvPc) ++
        (emitOpCase 1 75 (emitStoreReg32 2 [.localGet 4, .localGet 6, .i32LtU] ++ emitPhaseAdvPc) ++
        (emitPhaseSetTrap ++ [.i32Const 0]))))))))))) := rfl
    rw [hDrop]
    have hSkipRet := fun {code : Int} {body rest : List WasmInst} {f : Nat} {m' : WasmMem}
        (hNe : op ≠ BitVec.ofInt 32 code)
        (hR : wasmStepInst.wasmEvalInsts deckWasmAst defaultF32Oracle immTys f rest [] locs1 mem = .ret [.vI32 0#32] m') =>
      eval_emitOpCase_ne immTys locs1 1 op code body rest mem f (.ret [.vI32 0#32] m') hLoc1 hNe hR (by intro hc; cases hc)
    have hSkipOk := fun {code : Int} {body rest : List WasmInst} {f : Nat} {m' : WasmMem}
        (hNe : op ≠ BitVec.ofInt 32 code)
        (hR : wasmStepInst.wasmEvalInsts deckWasmAst defaultF32Oracle immTys f rest [] locs1 mem = .ok [.vI32 0#32] locs1 m') =>
      eval_emitOpCase_ne immTys locs1 1 op code body rest mem f (.ok [.vI32 0#32] locs1 m') hLoc1 hNe hR (by intro hc; cases hc)
    have hHit := fun {code : Int} {body rest : List WasmInst} {m' : WasmMem} {f : Nat}
        (hEq : op = BitVec.ofInt 32 code) (hB : wasmStepInst.wasmEvalInsts deckWasmAst defaultF32Oracle immTys f body [] locs1 mem = .ok [] locs1 m') =>
      eval_emitOpCase_eq immTys locs1 locs1 1 op code body rest mem m' f hLoc1 hEq hB
    have hFinish : ∀ {m' : WasmMem} {f : Nat} {body : List WasmInst},
        wasmStepInst.wasmEvalInsts deckWasmAst defaultF32Oracle immTys f body [] locs1 mem = .ret [.vI32 0#32] m' →
        f ≤ 280 →
        PhaseMemRel m' words (stepImmSpec w op.toNat rd.toNat ra.toNat st) →
        PhaseFrame m' mem →
        ∃ m' res, wasmStepInst.wasmEvalInsts deckWasmAst defaultF32Oracle immTys 280 body [] locs1 mem = res ∧
          (res = .ret [.vI32 0#32] m' ∨ res = .ok [.vI32 0#32] locs1 m') ∧
          PhaseMemRel m' words (stepImmSpec w op.toNat rd.toNat ra.toNat st) ∧
          PhaseFrame m' mem := fun {m' _ _} hE hf hR hF =>
      ⟨m', .ret [.vI32 0#32] m', wasmEvalInsts_mono hE (by intro hc; cases hc) hf, Or.inl rfl, hR, hF⟩
    have hCasesNat : op.toNat = 64 ∨ op.toNat = 65 ∨ op.toNat = 66 ∨ op.toNat = 67 ∨ op.toNat = 68 ∨
        op.toNat = 69 ∨ op.toNat = 70 ∨ op.toNat = 71 ∨ op.toNat = 72 ∨ op.toNat = 73 ∨ op.toNat = 74 ∨ op.toNat = 75 := by omega
    rcases hCasesNat with h64 | h65 | h66 | h67 | h68 | h69 | h70 | h71 | h72 | h73 | h74 | h75
    · rcases hRun32 [.localGet 5] simm13 4 (fun s0 => by simp [locs1, wasmStepInst.wasmEvalInsts, wasmStepInst]) with ⟨m', hB, hR, hF⟩
      exact hFinish (hHit (hEqBv 64 h64) hB) (by decide) (by simpa [stepImmSpec, h64] using hR) hF
    · -- op = 65 (.constPool): trap!
      rcases eval_emitPhaseSetTrap immTys locs1 words st mem hRel with ⟨m', hTr, hR, hF⟩
      have hEnd : wasmStepInst.wasmEvalInsts deckWasmAst defaultF32Oracle immTys 24 (emitPhaseSetTrap ++ [.i32Const 0]) [] locs1 mem =
          .ok [.vI32 0#32] locs1 m' := by
        have hZ : wasmStepInst.wasmEvalInsts deckWasmAst defaultF32Oracle immTys 4 [.i32Const 0] [] locs1 m' =
            .ok [.vI32 0#32] locs1 m' := by simp [wasmStepInst.wasmEvalInsts, wasmStepInst]
        exact wasmEvalInsts_mono (wasmEvalInsts_append_ok hTr hZ (by intro hc; cases hc)) (by intro hc; cases hc) (by unfold emitPhaseSetTrap; decide)
      exact ⟨m', .ok [.vI32 0#32] locs1 m', wasmEvalInsts_mono (
        hSkipOk (hNeBv 64 (by decide) (by decide) (by omega)) (
        hSkipOk (hNeBv 66 (by decide) (by decide) (by omega)) (
        hSkipOk (hNeBv 67 (by decide) (by decide) (by omega)) (
        hSkipOk (hNeBv 68 (by decide) (by decide) (by omega)) (
        hSkipOk (hNeBv 69 (by decide) (by decide) (by omega)) (
        hSkipOk (hNeBv 70 (by decide) (by decide) (by omega)) (
        hSkipOk (hNeBv 71 (by decide) (by decide) (by omega)) (
        hSkipOk (hNeBv 72 (by decide) (by decide) (by omega)) (
        hSkipOk (hNeBv 73 (by decide) (by decide) (by omega)) (
        hSkipOk (hNeBv 74 (by decide) (by decide) (by omega)) (
        hSkipOk (hNeBv 75 (by decide) (by decide) (by omega)) hEnd)))))))))))
        (by intro hc; cases hc) (by decide), Or.inr rfl, by simpa [stepImmSpec, h65] using hR, hF⟩
    · rcases hRun32 [.localGet 4, .localGet 5, .i32Add] (va + simm13) 8 (fun s0 => by simp [locs1, wasmStepInst.wasmEvalInsts, wasmStepInst, popI32]) with ⟨m', hB, hR, hF⟩
      exact hFinish (by repeat (first | exact hHit (hEqBv 66 h66) hB | (apply hSkipRet; focus (apply hNeBv; decide; decide; omega)))) (by decide) (by simpa [stepImmSpec, h66] using hR) hF
    · rcases hRun32 [.localGet 4, .localGet 5, .i32And] (va &&& simm13) 8 (fun s0 => by simp [locs1, wasmStepInst.wasmEvalInsts, wasmStepInst, popI32]) with ⟨m', hB, hR, hF⟩
      exact hFinish (by repeat (first | exact hHit (hEqBv 67 h67) hB | (apply hSkipRet; focus (apply hNeBv; decide; decide; omega)))) (by decide) (by simpa [stepImmSpec, h67] using hR) hF
    · rcases hRun32 [.localGet 4, .localGet 5, .i32Or] (va ||| simm13) 8 (fun s0 => by simp [locs1, wasmStepInst.wasmEvalInsts, wasmStepInst, popI32]) with ⟨m', hB, hR, hF⟩
      exact hFinish (by repeat (first | exact hHit (hEqBv 68 h68) hB | (apply hSkipRet; focus (apply hNeBv; decide; decide; omega)))) (by decide) (by simpa [stepImmSpec, h68] using hR) hF
    · rcases hRun32 [.localGet 4, .localGet 5, .i32Xor] (va ^^^ simm13) 8 (fun s0 => by simp [locs1, wasmStepInst.wasmEvalInsts, wasmStepInst, popI32]) with ⟨m', hB, hR, hF⟩
      exact hFinish (by repeat (first | exact hHit (hEqBv 69 h69) hB | (apply hSkipRet; focus (apply hNeBv; decide; decide; omega)))) (by decide) (by simpa [stepImmSpec, h69] using hR) hF
    · rcases hRun32 [.localGet 4, .localGet 6, .i32Shl] (va <<< ((w.toNat >>> 19) % 32)) 8 (fun s0 => by simp [locs1, wasmStepInst.wasmEvalInsts, wasmStepInst, popI32, hUimmToNat]) with ⟨m', hB, hR, hF⟩
      exact hFinish (by repeat (first | exact hHit (hEqBv 70 h70) hB | (apply hSkipRet; focus (apply hNeBv; decide; decide; omega)))) (by decide) (by simpa [stepImmSpec, h70] using hR) hF
    · rcases hRun32 [.localGet 4, .localGet 6, .i32ShrS] (BitVec.sshiftRight va ((w.toNat >>> 19) % 32)) 8 (fun s0 => by simp [locs1, wasmStepInst.wasmEvalInsts, wasmStepInst, popI32, hUimmToNat]) with ⟨m', hB, hR, hF⟩
      exact hFinish (by repeat (first | exact hHit (hEqBv 71 h71) hB | (apply hSkipRet; focus (apply hNeBv; decide; decide; omega)))) (by decide) (by simpa [stepImmSpec, h71] using hR) hF
    · rcases hRun32 [.localGet 4, .localGet 6, .i32ShrU] (va >>> ((w.toNat >>> 19) % 32)) 8 (fun s0 => by simp [locs1, wasmStepInst.wasmEvalInsts, wasmStepInst, popI32, hUimmToNat]) with ⟨m', hB, hR, hF⟩
      exact hFinish (by repeat (first | exact hHit (hEqBv 72 h72) hB | (apply hSkipRet; focus (apply hNeBv; decide; decide; omega)))) (by decide) (by simpa [stepImmSpec, h72] using hR) hF
    · rcases hRun32 [.localGet 4, .localGet 5, .i32Eq] (if va == simm13 then 1#32 else 0#32) 8 (fun s0 => by simp [locs1, wasmStepInst.wasmEvalInsts, wasmStepInst, popI32]) with ⟨m', hB, hR, hF⟩
      exact hFinish (by repeat (first | exact hHit (hEqBv 73 h73) hB | (apply hSkipRet; focus (apply hNeBv; decide; decide; omega)))) (by decide) (by simpa [stepImmSpec, h73] using hR) hF
    · rcases hRun32 [.localGet 4, .localGet 5, .i32LtS] (if BitVec.slt va simm13 then 1#32 else 0#32) 8 (fun s0 => by simp [locs1, wasmStepInst.wasmEvalInsts, wasmStepInst, popI32]) with ⟨m', hB, hR, hF⟩
      exact hFinish (by repeat (first | exact hHit (hEqBv 74 h74) hB | (apply hSkipRet; focus (apply hNeBv; decide; decide; omega)))) (by decide) (by simpa [stepImmSpec, h74] using hR) hF
    · rcases hRun32 [.localGet 4, .localGet 6, .i32LtU] (if va < uimm13 then 1#32 else 0#32) 8 (fun s0 => by simp [locs1, wasmStepInst.wasmEvalInsts, wasmStepInst, popI32]) with ⟨m', hB, hR, hF⟩
      exact hFinish (by repeat (first | exact hHit (hEqBv 75 h75) hB | (apply hSkipRet; focus (apply hNeBv; decide; decide; omega)))) (by decide) (by simpa [stepImmSpec, h75] using hR) hF
  rcases hCases with ⟨m', res, hBody2, hResShape, hR', hF'⟩
  have hSplit : phaseStepImmFunc.body =
      (emitLoadReg32 3 ++ [.localSet 4, .localGet 0, .i32Const 19, .i32ShrS, .localSet 5,
                           .localGet 0, .i32Const 19, .i32ShrU, .localSet 6]) ++ phaseStepImmFunc.body.drop 13 := rfl
  have hNoFuel : res ≠ .outOfFuel := by rcases hResShape with rfl | rfl <;> (intro hc; cases hc)
  have hFull := wasmEvalInsts_mono (f' := 319) (wasmEvalInsts_append_ok hPre hBody2 hNoFuel) hNoFuel (by decide)
  refine ⟨m', ?_, hR', hF'⟩
  rw [wasmStepInst.eq_def]; dsimp only [fnIdxPhaseStepImm]
  have hFn : deckWasmAst.funcs[20]? = some phaseStepImmFunc := rfl
  have hFt : deckWasmAst.types[8]? = some { params := [.i32, .i32, .i32, .i32], results := [.i32] } := rfl
  have hTi : phaseStepImmFunc.typeIdx = 8 := rfl
  have hLoc : phaseStepImmFunc.locals = [.i32, .i32, .i32] := rfl
  simp only [hFn, hTi, hFt, popArgs, List.length_cons, List.length_nil, List.nil_append, List.cons_append,
    checkValTypes, WasmVal.valType, wasmValType_beq_self, Bool.and_true, Bool.not_true,
    Bool.false_eq_true, ↓reduceIte, hLoc, List.map_cons, List.map_nil, WasmValType.zeroVal]
  rw [hSplit]
  dsimp only [immTys, locs0] at hFull
  rw [hFull]
  rcases hResShape with rfl | rfl <;> rfl

private theorem relBranch_arith (pc : Nat) (hPc : pc < 4096) (imm13 : BitVec 13) :
    let simm13 : BitVec 32 := BitVec.signExtend 32 imm13
    let tgt64 : BitVec 64 := (BitVec.ofNat 32 pc).zeroExtend 64 + BitVec.signExtend 64 simm13
    let tgtInt : Int := (pc : Int) + simm13.toInt
    (BitVec.slt tgt64 0#64 = decide (tgtInt < 0)) ∧
    (0 ≤ tgtInt → tgtInt.toNat < 4294967296 ∧ tgt64.truncate 32 = BitVec.ofNat 32 tgtInt.toNat) := by
  dsimp only
  have hSimmRange : -4096 ≤ (BitVec.signExtend 32 imm13).toInt ∧ (BitVec.signExtend 32 imm13).toInt < 4096 := by
    rw [BitVec.toInt_signExtend]; simp only [show min 32 13 = 13 by decide]
    have hL : -(2 ^ 12 : Int) ≤ imm13.toInt := @BitVec.le_toInt 13 imm13
    have hU : imm13.toInt < (2 ^ 12 : Int) := @BitVec.toInt_lt 13 imm13
    have hB : (2 ^ 12 : Int) = 4096 := by decide
    rw [hB] at hL hU
    rw [Int.bmod_eq_of_le (by omega) (by omega)]
    omega
  have hPcInt : ((BitVec.ofNat 32 pc).zeroExtend 64).toInt = (pc : Int) := by
    rw [BitVec.toInt_eq_toNat_cond]
    simp [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega
  have hSextInt : (BitVec.signExtend 64 (BitVec.signExtend 32 imm13)).toInt = (BitVec.signExtend 32 imm13).toInt := by
    rw [BitVec.toInt_signExtend]; simp only [show min 64 32 = 32 by decide]
    rw [Int.bmod_eq_of_le (by omega) (by omega)]
  have hSumInt : ((BitVec.ofNat 32 pc).zeroExtend 64 + BitVec.signExtend 64 (BitVec.signExtend 32 imm13)).toInt =
      (pc : Int) + (BitVec.signExtend 32 imm13).toInt := by
    rw [BitVec.toInt_add, hPcInt, hSextInt]
    have hB : -(2 ^ 63 : Int) ≤ (pc : Int) + (BitVec.signExtend 32 imm13).toInt ∧
              (pc : Int) + (BitVec.signExtend 32 imm13).toInt < (2 ^ 63 : Int) := by omega
    rw [Int.bmod_eq_of_le (by omega) (by omega)]
  constructor
  · simp [BitVec.slt, hSumInt]
  · intro hGe
    refine ⟨by omega, ?_⟩
    apply BitVec.eq_of_toNat_eq
    have hToN : ((BitVec.ofNat 32 pc).zeroExtend 64 + BitVec.signExtend 64 (BitVec.signExtend 32 imm13)).toNat =
        ((pc : Int) + (BitVec.signExtend 32 imm13).toInt).toNat := by
      have hI := hSumInt
      rw [BitVec.toInt_eq_toNat_cond] at hI
      split at hI <;> omega
    rw [BitVec.toNat_setWidth, hToN, BitVec.toNat_ofNat]

private theorem eval_call_phaseStepCtrl (w op rd : BitVec 32)
    (locTys : List WasmValType) (stk locs : List WasmVal)
    (words : List (BitVec 32)) (st : PhaseExecState) (mem : WasmMem)
    (hRel : PhaseMemRel mem words st) (hPcLt : st.pc < 4096)
    (hOpLo : 96 ≤ op.toNat) (hOpHi : op.toNat < 105) (hRd : rd.toNat < 64) :
    ∃ m',
      wasmStepInst deckWasmAst defaultF32Oracle locTys 340 (.call fnIdxPhaseStepCtl)
        (.vI32 rd :: .vI32 op :: .vI32 w :: stk) locs mem =
        .ok (.vI32 0#32 :: stk) locs m' ∧
      PhaseMemRel m' words (stepCtrlSpec w op.toNat rd.toNat st) ∧
      PhaseFrame m' mem := by
  let pcBv := BitVec.ofNat 32 st.pc
  let cond := reg32Get st.regs32 rd.toNat
  let imm13 := (w >>> 19).truncate 13
  let simm13 := BitVec.signExtend 32 imm13
  let ctrlTys : List WasmValType := [.i32, .i32, .i32, .i32, .i32, .i32, .i64]
  let locs0 : List WasmVal := [.vI32 w, .vI32 op, .vI32 rd, .vI32 0#32, .vI32 0#32, .vI32 0#32, .vI64 0#64]
  let locs1 : List WasmVal := [.vI32 w, .vI32 op, .vI32 rd, .vI32 pcBv, .vI32 cond, .vI32 simm13, .vI64 0#64]
  have hPre : wasmStepInst.wasmEvalInsts deckWasmAst defaultF32Oracle ctrlTys 24
      ([.i32Const 0, .i32Load 2 wasmMemPhaseStateBase, .localSet 3] ++ emitLoadReg32 2 ++
       [.localSet 4, .localGet 0, .i32Const 19, .i32ShrS, .localSet 5])
      [] locs0 mem = .ok [] locs1 mem := by
    have hD : (rd * 4#32).toNat + wasmMemPhaseReg32Base = wasmMemPhaseReg32Base + rd.toNat * 4 := by
      rw [BitVec.toNat_mul]; have : (4#32).toNat = 4 := rfl; rw [this, Nat.mod_eq_of_lt (by omega)]; omega
    have hRdR : wasmReadU32LE mem ((rd * 4#32).toNat + wasmMemPhaseReg32Base) = some cond := by
      rw [hD]; exact hRel.2.2.2.2.2.2.1 rd.toNat hRd
    simp at hRdR
    have hPcR := hRel.2.2.2.2.2.2.2.2.1
    have hS19 : BitVec.sshiftRight w 19 = simm13 := bv_sshiftRight19_eq_signExtend13 w
    unfold emitLoadReg32
    simp [locs0, locs1, ctrlTys, wasmStepInst.wasmEvalInsts, wasmStepInst, popI32,
      hPcR, hRdR, hS19, pcBv, WasmVal.valType, wasmValType_beq_self, List.set]
  have hSz : wasmMemByteSize mem = 1048576 := by unfold wasmMemByteSize; rw [hRel.1]
  have hStorePcAdv : ∃ m',
      wasmStepInst.wasmEvalInsts deckWasmAst defaultF32Oracle ctrlTys 12
        (emitPhaseStorePc [.localGet 3, .i32Const 1, .i32Add]) [] locs1 mem = .ok [] locs1 m' ∧
      PhaseMemRel m' words { st with pc := st.pc + 1 } ∧ PhaseFrame m' mem := by
    rcases wasmWriteU32LE_exists mem wasmMemPhaseStateBase (BitVec.ofNat 32 (st.pc + 1))
        (by rw [hSz]; unfold wasmMemPhaseStateBase; omega) with ⟨m1, hm1⟩
    rcases phaseMemRel_setPc hRel (by omega) hm1 with ⟨hR1, hF1⟩
    have hAdd : pcBv + 1#32 = BitVec.ofNat 32 (st.pc + 1) := by
      apply BitVec.eq_of_toNat_eq; simp [pcBv, BitVec.toNat_add, BitVec.toNat_ofNat]
    refine ⟨m1, ?_, hR1, hF1⟩
    unfold emitPhaseStorePc
    simp [locs1, wasmStepInst.wasmEvalInsts, wasmStepInst, popI32, hAdd, hm1]
  have hRelBr : ∃ locs' m',
      wasmStepInst.wasmEvalInsts deckWasmAst defaultF32Oracle ctrlTys 40
        [.localGet 3, .i64ExtendI32U, .localGet 5, .i64ExtendI32S, .i64Add, .localTee 6,
         .i64Const 0, .i64LtS,
         .ifElse .empty emitPhaseSetTrap (emitPhaseStorePc [.localGet 6, .i32WrapI64])] [] locs1 mem = .ok [] locs' m' ∧
      PhaseMemRel m' words (if (st.pc : Int) + simm13.toInt ≥ 0
        then { st with pc := ((st.pc : Int) + simm13.toInt).toNat }
        else { st with halted := true, trapped := true }) ∧
      PhaseFrame m' mem := by
    have hAr := relBranch_arith st.pc hPcLt imm13
    let tgt64 := pcBv.zeroExtend 64 + BitVec.signExtend 64 simm13
    let locs2 : List WasmVal := [.vI32 w, .vI32 op, .vI32 rd, .vI32 pcBv, .vI32 cond, .vI32 simm13, .vI64 tgt64]
    by_cases hGe : (st.pc : Int) + simm13.toInt ≥ 0
    · have hGe' : (st.pc : Int) + (BitVec.signExtend 32 imm13).toInt ≥ 0 := hGe
      have hSltF : BitVec.slt tgt64 0#64 = false := by
        rw [hAr.1]; exact decide_eq_false (by omega)
      have hTgt := hAr.2 hGe'
      rcases wasmWriteU32LE_exists mem wasmMemPhaseStateBase (BitVec.ofNat 32 ((st.pc : Int) + simm13.toInt).toNat)
          (by rw [hSz]; unfold wasmMemPhaseStateBase; omega) with ⟨m1, hm1⟩
      rcases phaseMemRel_setPc hRel hTgt.1 hm1 with ⟨hR1, hF1⟩
      refine ⟨locs2, m1, ?_, by simpa [hGe] using hR1, hF1⟩
      unfold emitPhaseStorePc
      have hTr : tgt64.truncate 32 = BitVec.ofNat 32 ((st.pc : Int) + simm13.toInt).toNat := hTgt.2
      simp [locs1, locs2, ctrlTys, wasmStepInst.wasmEvalInsts, wasmStepInst, popI32, popI64,
        hSltF, hTr, hm1, tgt64, WasmVal.valType, wasmValType_beq_self, List.set, checkBlockExitExact]
    · have hGe' : ¬((st.pc : Int) + (BitVec.signExtend 32 imm13).toInt ≥ 0) := hGe
      have hSltT : BitVec.slt tgt64 0#64 = true := by
        rw [hAr.1]; exact decide_eq_true (by omega)
      rcases eval_emitPhaseSetTrap ctrlTys locs2 words st mem hRel with ⟨m1, hTr, hR1, hF1⟩
      have hPreT : wasmStepInst.wasmEvalInsts deckWasmAst defaultF32Oracle ctrlTys 12
          [.localGet 3, .i64ExtendI32U, .localGet 5, .i64ExtendI32S, .i64Add, .localTee 6, .i64Const 0, .i64LtS]
          [] locs1 mem = .ok [.vI32 1#32] locs2 mem := by
        simp [locs1, locs2, ctrlTys, wasmStepInst.wasmEvalInsts, wasmStepInst, popI32, popI64,
          hSltT, tgt64, WasmVal.valType, wasmValType_beq_self, List.set]
      have hIfT : wasmStepInst.wasmEvalInsts deckWasmAst defaultF32Oracle ctrlTys 16
          [.ifElse .empty emitPhaseSetTrap (emitPhaseStorePc [.localGet 6, .i32WrapI64])] [.vI32 1#32] locs2 mem =
          .ok [] locs2 m1 := by
        rw [wasmStepInst.wasmEvalInsts.eq_def]; dsimp only
        rw [wasmStepInst.eq_def]; dsimp only
        simp only [popI32, show (1#32 != 0#32) = true from rfl, ↓reduceIte]
        rw [wasmEvalInsts_mono hTr (by intro hc; cases hc) (by decide)]; rfl
      refine ⟨locs2, m1, wasmEvalInsts_mono (wasmEvalInsts_append_ok hPreT hIfT (by intro hc; cases hc))
        (by intro hc; cases hc) (by decide), by simpa [hGe] using hR1, hF1⟩
  have hCases : ∃ m',
      wasmStepInst.wasmEvalInsts deckWasmAst defaultF32Oracle ctrlTys 300
        (phaseStepCtrlFunc.body.drop 12) [] locs1 mem = .ret [.vI32 0#32] m' ∧
      PhaseMemRel m' words (stepCtrlSpec w op.toNat rd.toNat st) ∧
      PhaseFrame m' mem := by
    have hEqBv : ∀ n : Nat, op.toNat = n → op = BitVec.ofInt 32 (Int.ofNat n) := fun n hn => by
      apply BitVec.eq_of_toNat_eq; rw [bv32_ofInt_ofNat, BitVec.toNat_ofNat, hn, Nat.mod_eq_of_lt (by omega)]
    have hNeBv : ∀ k : Int, 0 ≤ k → k < 128 → (op.toNat : Int) ≠ k → op ≠ BitVec.ofInt 32 k := fun k hk0 hk1 hn hEq => by
      cases k with
      | ofNat n =>
        simp only [Int.ofNat_eq_natCast] at hk1 hn
        have := congrArg BitVec.toNat hEq
        rw [bv32_ofInt_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this
        omega
      | negSucc _ => omega
    have hLoc1 : locs1[1]? = some (.vI32 op) := rfl
    have hSkipRet := fun {code : Int} {body rest : List WasmInst} {f : Nat} {m' : WasmMem}
        (hNe : op ≠ BitVec.ofInt 32 code)
        (hR : wasmStepInst.wasmEvalInsts deckWasmAst defaultF32Oracle ctrlTys f rest [] locs1 mem = .ret [.vI32 0#32] m') =>
      eval_emitOpCase_ne ctrlTys locs1 1 op code body rest mem f (.ret [.vI32 0#32] m') hLoc1 hNe hR (by intro hc; cases hc)
    have hHit := fun {code : Int} {body rest : List WasmInst} {locs' : List WasmVal} {m' : WasmMem} {f : Nat}
        (hEq : op = BitVec.ofInt 32 code) (hB : wasmStepInst.wasmEvalInsts deckWasmAst defaultF32Oracle ctrlTys f body [] locs1 mem = .ok [] locs' m') =>
      eval_emitOpCase_eq ctrlTys locs1 locs' 1 op code body rest mem m' f hLoc1 hEq hB
    have hFinish : ∀ {m' : WasmMem} {f : Nat} {body : List WasmInst},
        wasmStepInst.wasmEvalInsts deckWasmAst defaultF32Oracle ctrlTys f body [] locs1 mem = .ret [.vI32 0#32] m' →
        f ≤ 300 →
        PhaseMemRel m' words (stepCtrlSpec w op.toNat rd.toNat st) →
        PhaseFrame m' mem →
        ∃ m', wasmStepInst.wasmEvalInsts deckWasmAst defaultF32Oracle ctrlTys 300 body [] locs1 mem = .ret [.vI32 0#32] m' ∧
          PhaseMemRel m' words (stepCtrlSpec w op.toNat rd.toNat st) ∧
          PhaseFrame m' mem := fun {m' _ _} hE hf hR hF =>
      ⟨m', wasmEvalInsts_mono hE (by intro hc; cases hc) hf, hR, hF⟩
    have hDrop : phaseStepCtrlFunc.body.drop 12 =
        emitOpCase 1 96 (emitPhaseStorePc [.localGet 3, .i32Const 1, .i32Add]) ++
        (emitOpCase 1 97 (emitPhaseStorePc [.localGet 3, .i32Const 1, .i32Add]) ++
        (emitOpCase 1 98 (emitPhaseStorePc [.localGet 3, .localGet 0, .i32Const 7, .i32ShrU, .i32Add, .i32Const 1, .i32Add]) ++
        (emitOpCase 1 99 (emitPhaseStorePc [.localGet 3, .i32Const 1, .i32Add]) ++
        (emitOpCase 1 100 [.i32Const 0, .i32Const 1, .i32Store 2 (wasmMemPhaseStateBase + 4)] ++
        (emitOpCase 1 101 [.localGet 4, .ifElse .empty (emitPhaseStorePc [.localGet 3, .i32Const 1, .i32Add])
          (emitPhaseStorePc [.localGet 3, .localGet 0, .i32Const 13, .i32ShrU, .i32Add, .i32Const 1, .i32Add])] ++
        (emitOpCase 1 102 [.localGet 3, .i64ExtendI32U, .localGet 5, .i64ExtendI32S, .i64Add, .localTee 6,
          .i64Const 0, .i64LtS, .ifElse .empty emitPhaseSetTrap (emitPhaseStorePc [.localGet 6, .i32WrapI64])] ++
        (emitOpCase 1 103 [.localGet 4, .ifElse .empty
          [.localGet 3, .i64ExtendI32U, .localGet 5, .i64ExtendI32S, .i64Add, .localTee 6,
           .i64Const 0, .i64LtS, .ifElse .empty emitPhaseSetTrap (emitPhaseStorePc [.localGet 6, .i32WrapI64])]
          (emitPhaseStorePc [.localGet 3, .i32Const 1, .i32Add])] ++
        (emitOpCase 1 104 [.localGet 4, .i32Eqz, .ifElse .empty
          [.localGet 3, .i64ExtendI32U, .localGet 5, .i64ExtendI32S, .i64Add, .localTee 6,
           .i64Const 0, .i64LtS, .ifElse .empty emitPhaseSetTrap (emitPhaseStorePc [.localGet 6, .i32WrapI64])]
          (emitPhaseStorePc [.localGet 3, .i32Const 1, .i32Add])] ++
        (emitPhaseSetTrap ++ [.i32Const 0]))))))))) := rfl
    rw [hDrop]
    have hCasesNat : op.toNat = 96 ∨ op.toNat = 97 ∨ op.toNat = 98 ∨ op.toNat = 99 ∨
        op.toNat = 100 ∨ op.toNat = 101 ∨ op.toNat = 102 ∨ op.toNat = 103 ∨ op.toNat = 104 := by omega
    rcases hCasesNat with h96 | h97 | h98 | h99 | h100 | h101 | h102 | h103 | h104
    · rcases hStorePcAdv with ⟨m', hB, hR, hF⟩
      exact hFinish (hHit (hEqBv 96 h96) hB) (by decide) (by simpa [stepCtrlSpec, h96] using hR) hF
    · rcases hStorePcAdv with ⟨m', hB, hR, hF⟩
      exact hFinish (by repeat (first | exact hHit (hEqBv 97 h97) hB | (apply hSkipRet; focus (apply hNeBv; decide; decide; omega)))) (by decide) (by simpa [stepCtrlSpec, h97] using hR) hF
    · -- op = 98 (elseOp: pc + rel25 + 1)
      have hRel25Lt : ((w >>> 7).truncate 25).toNat < 33554432 := BitVec.isLt _
      let newPc := st.pc + ((w >>> 7).truncate 25).toNat + 1
      rcases wasmWriteU32LE_exists mem wasmMemPhaseStateBase (BitVec.ofNat 32 newPc)
          (by rw [hSz]; unfold wasmMemPhaseStateBase; omega) with ⟨m1, hm1⟩
      rcases phaseMemRel_setPc hRel (by omega) hm1 with ⟨hR1, hF1⟩
      have hAdd : pcBv + (w >>> 7) + 1#32 = BitVec.ofNat 32 newPc := by
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat, pcBv, bv_ushiftRight7_toNat, newPc]
        have : (1#32).toNat = 1 := rfl; omega
      have hB : wasmStepInst.wasmEvalInsts deckWasmAst defaultF32Oracle ctrlTys 16
          (emitPhaseStorePc [.localGet 3, .localGet 0, .i32Const 7, .i32ShrU, .i32Add, .i32Const 1, .i32Add])
          [] locs1 mem = .ok [] locs1 m1 := by
        unfold emitPhaseStorePc; simp [locs1, wasmStepInst.wasmEvalInsts, wasmStepInst, popI32, hAdd, hm1]
      exact hFinish (by repeat (first | exact hHit (hEqBv 98 h98) hB | (apply hSkipRet; focus (apply hNeBv; decide; decide; omega)))) (by decide) (by simpa [stepCtrlSpec, h98, newPc] using hR1) hF1
    · rcases hStorePcAdv with ⟨m', hB, hR, hF⟩
      exact hFinish (by repeat (first | exact hHit (hEqBv 99 h99) hB | (apply hSkipRet; focus (apply hNeBv; decide; decide; omega)))) (by decide) (by simpa [stepCtrlSpec, h99] using hR) hF
    · -- op = 100 (retOp: halted := true)
      rcases wasmWriteU32LE_exists mem (wasmMemPhaseStateBase + 4) 1#32
          (by rw [hSz]; unfold wasmMemPhaseStateBase; omega) with ⟨m1, hm1⟩
      rcases phaseMemRel_setHalted hRel hm1 with ⟨hR1, hF1⟩
      have hB : wasmStepInst.wasmEvalInsts deckWasmAst defaultF32Oracle ctrlTys 8
          [.i32Const 0, .i32Const 1, .i32Store 2 (wasmMemPhaseStateBase + 4)] [] locs1 mem = .ok [] locs1 m1 := by
        simp [wasmStepInst.wasmEvalInsts, wasmStepInst, popI32, hm1]
      exact hFinish (by repeat (first | exact hHit (hEqBv 100 h100) hB | (apply hSkipRet; focus (apply hNeBv; decide; decide; omega)))) (by decide) (by simpa [stepCtrlSpec, h100] using hR1) hF1
    · -- op = 101 (ifOp)
      cases hC : (cond != 0#32) with
      | true =>
        rcases hStorePcAdv with ⟨m', hS, hR, hF⟩
        have hB : wasmStepInst.wasmEvalInsts deckWasmAst defaultF32Oracle ctrlTys 24
            [.localGet 4, .ifElse .empty (emitPhaseStorePc [.localGet 3, .i32Const 1, .i32Add])
              (emitPhaseStorePc [.localGet 3, .localGet 0, .i32Const 13, .i32ShrU, .i32Add, .i32Const 1, .i32Add])]
            [] locs1 mem = .ok [] locs1 m' := by
          have hP1 : wasmStepInst.wasmEvalInsts deckWasmAst defaultF32Oracle ctrlTys 2 [.localGet 4] [] locs1 mem =
              .ok [.vI32 cond] locs1 mem := by simp [locs1, wasmStepInst.wasmEvalInsts, wasmStepInst]
          have hIf : wasmStepInst.wasmEvalInsts deckWasmAst defaultF32Oracle ctrlTys 14
              [.ifElse .empty (emitPhaseStorePc [.localGet 3, .i32Const 1, .i32Add])
                (emitPhaseStorePc [.localGet 3, .localGet 0, .i32Const 13, .i32ShrU, .i32Add, .i32Const 1, .i32Add])]
              [.vI32 cond] locs1 mem = .ok [] locs1 m' := by
            rw [wasmStepInst.wasmEvalInsts.eq_def]; dsimp only; rw [wasmStepInst.eq_def]; dsimp only
            simp only [popI32, hC, ↓reduceIte]
            rw [wasmEvalInsts_mono hS (by intro hc; cases hc) (by decide)]; rfl
          exact wasmEvalInsts_mono (wasmEvalInsts_append_ok hP1 hIf (by intro hc; cases hc)) (by intro hc; cases hc) (by decide)
        exact hFinish (by repeat (first | exact hHit (hEqBv 101 h101) hB | (apply hSkipRet; focus (apply hNeBv; decide; decide; omega)))) (by decide)
          (by have hR' : stepCtrlSpec w op.toNat rd.toNat st = { st with pc := st.pc + 1 } := by
                dsimp only [stepCtrlSpec]; rw [h101]; change { st with pc := if cond != 0#32 then st.pc + 1 else _ } = _; simp [hC]
              rw [hR']; exact hR) hF
      | false =>
        have hRel19Lt : ((w >>> 13).truncate 19).toNat < 524288 := BitVec.isLt _
        let newPc := st.pc + ((w >>> 13).truncate 19).toNat + 1
        rcases wasmWriteU32LE_exists mem wasmMemPhaseStateBase (BitVec.ofNat 32 newPc)
            (by rw [hSz]; unfold wasmMemPhaseStateBase; omega) with ⟨m1, hm1⟩
        rcases phaseMemRel_setPc hRel (by omega) hm1 with ⟨hR1, hF1⟩
        have hAdd : pcBv + (w >>> 13) + 1#32 = BitVec.ofNat 32 newPc := by
          apply BitVec.eq_of_toNat_eq
          simp only [BitVec.toNat_add, BitVec.toNat_ofNat, pcBv, bv_ushiftRight13_toNat, newPc]
          have : (1#32).toNat = 1 := rfl; omega
        have hB : wasmStepInst.wasmEvalInsts deckWasmAst defaultF32Oracle ctrlTys 24
            [.localGet 4, .ifElse .empty (emitPhaseStorePc [.localGet 3, .i32Const 1, .i32Add])
              (emitPhaseStorePc [.localGet 3, .localGet 0, .i32Const 13, .i32ShrU, .i32Add, .i32Const 1, .i32Add])]
            [] locs1 mem = .ok [] locs1 m1 := by
          unfold emitPhaseStorePc
          simp [locs1, wasmStepInst.wasmEvalInsts, wasmStepInst, popI32, hC, hAdd, hm1, checkBlockExitExact]
        exact hFinish (by repeat (first | exact hHit (hEqBv 101 h101) hB | (apply hSkipRet; focus (apply hNeBv; decide; decide; omega)))) (by decide)
          (by have hR' : stepCtrlSpec w op.toNat rd.toNat st = { st with pc := newPc } := by
                dsimp only [stepCtrlSpec]; rw [h101]; change { st with pc := if cond != 0#32 then _ else newPc } = _; simp [hC]
              rw [hR']; exact hR1) hF1
    · -- op = 102 (br)
      rcases hRelBr with ⟨locs', m', hB, hR, hF⟩
      exact hFinish (by repeat (first | exact hHit (hEqBv 102 h102) hB | (apply hSkipRet; focus (apply hNeBv; decide; decide; omega)))) (by decide) (by simpa [stepCtrlSpec, h102] using hR) hF
    · -- op = 103 (brIf)
      cases hC : (cond != 0#32) with
      | true =>
        rcases hRelBr with ⟨locs', m', hBr, hR, hF⟩
        have hB : wasmStepInst.wasmEvalInsts deckWasmAst defaultF32Oracle ctrlTys 48
            [.localGet 4, .ifElse .empty
              [.localGet 3, .i64ExtendI32U, .localGet 5, .i64ExtendI32S, .i64Add, .localTee 6,
               .i64Const 0, .i64LtS, .ifElse .empty emitPhaseSetTrap (emitPhaseStorePc [.localGet 6, .i32WrapI64])]
              (emitPhaseStorePc [.localGet 3, .i32Const 1, .i32Add])] [] locs1 mem = .ok [] locs' m' := by
          have hP1 : wasmStepInst.wasmEvalInsts deckWasmAst defaultF32Oracle ctrlTys 2 [.localGet 4] [] locs1 mem =
              .ok [.vI32 cond] locs1 mem := by simp [locs1, wasmStepInst.wasmEvalInsts, wasmStepInst]
          have hIf : wasmStepInst.wasmEvalInsts deckWasmAst defaultF32Oracle ctrlTys 42
              [.ifElse .empty
                [.localGet 3, .i64ExtendI32U, .localGet 5, .i64ExtendI32S, .i64Add, .localTee 6,
                 .i64Const 0, .i64LtS, .ifElse .empty emitPhaseSetTrap (emitPhaseStorePc [.localGet 6, .i32WrapI64])]
                (emitPhaseStorePc [.localGet 3, .i32Const 1, .i32Add])] [.vI32 cond] locs1 mem = .ok [] locs' m' := by
            rw [wasmStepInst.wasmEvalInsts.eq_def]; dsimp only; rw [wasmStepInst.eq_def]; dsimp only
            simp only [popI32, hC, ↓reduceIte]
            rw [wasmEvalInsts_mono hBr (by intro hc; cases hc) (by decide)]; rfl
          exact wasmEvalInsts_mono (wasmEvalInsts_append_ok hP1 hIf (by intro hc; cases hc)) (by intro hc; cases hc) (by decide)
        exact hFinish (by repeat (first | exact hHit (hEqBv 103 h103) hB | (apply hSkipRet; focus (apply hNeBv; decide; decide; omega)))) (by decide)
          (by have hR' : stepCtrlSpec w op.toNat rd.toNat st =
                (if (st.pc : Int) + simm13.toInt ≥ 0 then { st with pc := ((st.pc : Int) + simm13.toInt).toNat } else { st with halted := true, trapped := true }) := by
                dsimp only [stepCtrlSpec]; rw [h103]; change (if cond != 0#32 then _ else _) = _; simp [hC, simm13, imm13]
              rw [hR']; exact hR) hF
      | false =>
        rcases hStorePcAdv with ⟨m', hS, hR, hF⟩
        have hB : wasmStepInst.wasmEvalInsts deckWasmAst defaultF32Oracle ctrlTys 24
            [.localGet 4, .ifElse .empty
              [.localGet 3, .i64ExtendI32U, .localGet 5, .i64ExtendI32S, .i64Add, .localTee 6,
               .i64Const 0, .i64LtS, .ifElse .empty emitPhaseSetTrap (emitPhaseStorePc [.localGet 6, .i32WrapI64])]
              (emitPhaseStorePc [.localGet 3, .i32Const 1, .i32Add])] [] locs1 mem = .ok [] locs1 m' := by
          have hP1 : wasmStepInst.wasmEvalInsts deckWasmAst defaultF32Oracle ctrlTys 2 [.localGet 4] [] locs1 mem =
              .ok [.vI32 cond] locs1 mem := by simp [locs1, wasmStepInst.wasmEvalInsts, wasmStepInst]
          have hIf : wasmStepInst.wasmEvalInsts deckWasmAst defaultF32Oracle ctrlTys 14
              [.ifElse .empty
                [.localGet 3, .i64ExtendI32U, .localGet 5, .i64ExtendI32S, .i64Add, .localTee 6,
                 .i64Const 0, .i64LtS, .ifElse .empty emitPhaseSetTrap (emitPhaseStorePc [.localGet 6, .i32WrapI64])]
                (emitPhaseStorePc [.localGet 3, .i32Const 1, .i32Add])] [.vI32 cond] locs1 mem = .ok [] locs1 m' := by
            rw [wasmStepInst.wasmEvalInsts.eq_def]; dsimp only; rw [wasmStepInst.eq_def]; dsimp only
            simp only [popI32, hC, Bool.false_eq_true, ↓reduceIte]
            rw [wasmEvalInsts_mono hS (by intro hc; cases hc) (by decide)]; rfl
          exact wasmEvalInsts_mono (wasmEvalInsts_append_ok hP1 hIf (by intro hc; cases hc)) (by intro hc; cases hc) (by decide)
        exact hFinish (by repeat (first | exact hHit (hEqBv 103 h103) hB | (apply hSkipRet; focus (apply hNeBv; decide; decide; omega)))) (by decide)
          (by have hR' : stepCtrlSpec w op.toNat rd.toNat st = { st with pc := st.pc + 1 } := by
                dsimp only [stepCtrlSpec]; rw [h103]; change (if cond != 0#32 then _ else _) = _; simp [hC]
              rw [hR']; exact hR) hF
    · -- op = 104 (brIfZ)
      cases hC : (cond == 0#32) with
      | true =>
        rcases hRelBr with ⟨locs', m', hBr, hR, hF⟩
        have hB : wasmStepInst.wasmEvalInsts deckWasmAst defaultF32Oracle ctrlTys 50
            [.localGet 4, .i32Eqz, .ifElse .empty
              [.localGet 3, .i64ExtendI32U, .localGet 5, .i64ExtendI32S, .i64Add, .localTee 6,
               .i64Const 0, .i64LtS, .ifElse .empty emitPhaseSetTrap (emitPhaseStorePc [.localGet 6, .i32WrapI64])]
              (emitPhaseStorePc [.localGet 3, .i32Const 1, .i32Add])] [] locs1 mem = .ok [] locs' m' := by
          have hP1 : wasmStepInst.wasmEvalInsts deckWasmAst defaultF32Oracle ctrlTys 4 [.localGet 4, .i32Eqz] [] locs1 mem =
              .ok [.vI32 1#32] locs1 mem := by simp [locs1, wasmStepInst.wasmEvalInsts, wasmStepInst, popI32, hC]
          have hIf : wasmStepInst.wasmEvalInsts deckWasmAst defaultF32Oracle ctrlTys 42
              [.ifElse .empty
                [.localGet 3, .i64ExtendI32U, .localGet 5, .i64ExtendI32S, .i64Add, .localTee 6,
                 .i64Const 0, .i64LtS, .ifElse .empty emitPhaseSetTrap (emitPhaseStorePc [.localGet 6, .i32WrapI64])]
                (emitPhaseStorePc [.localGet 3, .i32Const 1, .i32Add])] [.vI32 1#32] locs1 mem = .ok [] locs' m' := by
            rw [wasmStepInst.wasmEvalInsts.eq_def]; dsimp only; rw [wasmStepInst.eq_def]; dsimp only
            simp only [popI32, show (1#32 != 0#32) = true from rfl, ↓reduceIte]
            rw [wasmEvalInsts_mono hBr (by intro hc; cases hc) (by decide)]; rfl
          exact wasmEvalInsts_mono (wasmEvalInsts_append_ok hP1 hIf (by intro hc; cases hc)) (by intro hc; cases hc) (by decide)
        exact hFinish (by repeat (first | exact hHit (hEqBv 104 h104) hB | (apply hSkipRet; focus (apply hNeBv; decide; decide; omega)))) (by decide)
          (by have hR' : stepCtrlSpec w op.toNat rd.toNat st =
                (if (st.pc : Int) + simm13.toInt ≥ 0 then { st with pc := ((st.pc : Int) + simm13.toInt).toNat } else { st with halted := true, trapped := true }) := by
                dsimp only [stepCtrlSpec]; rw [h104]; change (if cond == 0#32 then _ else _) = _; simp [hC, simm13, imm13]
              rw [hR']; exact hR) hF
      | false =>
        rcases hStorePcAdv with ⟨m', hS, hR, hF⟩
        have hB : wasmStepInst.wasmEvalInsts deckWasmAst defaultF32Oracle ctrlTys 24
            [.localGet 4, .i32Eqz, .ifElse .empty
              [.localGet 3, .i64ExtendI32U, .localGet 5, .i64ExtendI32S, .i64Add, .localTee 6,
               .i64Const 0, .i64LtS, .ifElse .empty emitPhaseSetTrap (emitPhaseStorePc [.localGet 6, .i32WrapI64])]
              (emitPhaseStorePc [.localGet 3, .i32Const 1, .i32Add])] [] locs1 mem = .ok [] locs1 m' := by
          have hP1 : wasmStepInst.wasmEvalInsts deckWasmAst defaultF32Oracle ctrlTys 4 [.localGet 4, .i32Eqz] [] locs1 mem =
              .ok [.vI32 0#32] locs1 mem := by simp [locs1, wasmStepInst.wasmEvalInsts, wasmStepInst, popI32, hC]
          have hIf : wasmStepInst.wasmEvalInsts deckWasmAst defaultF32Oracle ctrlTys 14
              [.ifElse .empty
                [.localGet 3, .i64ExtendI32U, .localGet 5, .i64ExtendI32S, .i64Add, .localTee 6,
                 .i64Const 0, .i64LtS, .ifElse .empty emitPhaseSetTrap (emitPhaseStorePc [.localGet 6, .i32WrapI64])]
                (emitPhaseStorePc [.localGet 3, .i32Const 1, .i32Add])] [.vI32 0#32] locs1 mem = .ok [] locs1 m' := by
            rw [wasmStepInst.wasmEvalInsts.eq_def]; dsimp only; rw [wasmStepInst.eq_def]; dsimp only
            simp only [popI32, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
            rw [wasmEvalInsts_mono hS (by intro hc; cases hc) (by decide)]; rfl
          exact wasmEvalInsts_mono (wasmEvalInsts_append_ok hP1 hIf (by intro hc; cases hc)) (by intro hc; cases hc) (by decide)
        exact hFinish (by repeat (first | exact hHit (hEqBv 104 h104) hB | (apply hSkipRet; focus (apply hNeBv; decide; decide; omega)))) (by decide)
          (by have hR' : stepCtrlSpec w op.toNat rd.toNat st = { st with pc := st.pc + 1 } := by
                dsimp only [stepCtrlSpec]; rw [h104]; change (if cond == 0#32 then _ else _) = _; simp [hC]
              rw [hR']; exact hR) hF
  rcases hCases with ⟨m', hBody2, hR', hF'⟩
  have hSplit : phaseStepCtrlFunc.body =
      ([.i32Const 0, .i32Load 2 wasmMemPhaseStateBase, .localSet 3] ++ emitLoadReg32 2 ++
       [.localSet 4, .localGet 0, .i32Const 19, .i32ShrS, .localSet 5]) ++ phaseStepCtrlFunc.body.drop 12 := rfl
  have hFull := wasmEvalInsts_mono (f' := 339) (wasmEvalInsts_append_ok hPre hBody2 (by intro hc; cases hc)) (by intro hc; cases hc) (by decide)
  refine ⟨m', ?_, hR', hF'⟩
  rw [wasmStepInst.eq_def]; dsimp only [fnIdxPhaseStepCtl]
  have hFn : deckWasmAst.funcs[21]? = some phaseStepCtrlFunc := rfl
  have hFt : deckWasmAst.types[3]? = some { params := [.i32, .i32, .i32], results := [.i32] } := rfl
  have hTi : phaseStepCtrlFunc.typeIdx = 3 := rfl
  have hLoc : phaseStepCtrlFunc.locals = [.i32, .i32, .i32, .i64] := rfl
  simp only [hFn, hTi, hFt, popArgs, List.length_cons, List.length_nil, List.nil_append, List.cons_append,
    checkValTypes, WasmVal.valType, wasmValType_beq_self, Bool.and_true, Bool.not_true,
    Bool.false_eq_true, ↓reduceIte, hLoc, List.map_cons, List.map_nil, WasmValType.zeroVal]
  rw [hSplit]
  dsimp only [ctrlTys, locs0] at hFull
  rw [hFull]; rfl

/-- Bridges the 4 band dispatchers to `LowerRefinement.stepPhaseWord` across ALL `128` 7-bit opcodes! -/
private theorem stepPhaseWord_eq_bands (w : BitVec 32) (st : PhaseExecState) :
    let op := (w.truncate 7).toNat
    let rd := ((w >>> 7).truncate 6).toNat
    let ra := ((w >>> 13).truncate 6).toNat
    let rb := ((w >>> 19).truncate 6).toNat
    let rc := ((w >>> 25).truncate 6).toNat
    stepPhaseWord w st =
      if op < 22 then stepR32Spec op rd ra rb rc st
      else if op < 36 then stepR64Spec op rd ra rb st
      else if 64 ≤ op ∧ op < 76 then stepImmSpec w op rd ra st
      else if 96 ≤ op ∧ op < 105 then stepCtrlSpec w op rd st
      else { st with halted := true, trapped := true } := by
  dsimp only
  unfold stepPhaseWord decodePhaseWord
  dsimp only
  cases hDec : PhaseOp.ofCode (w.truncate 7) with
  | none =>
    have hHit : ∀ (p : PhaseOp), p.code.toNat ≠ (w.truncate 7).toNat := fun p hEq => by
      have hBv : w.truncate 7 = p.code := BitVec.eq_of_toNat_eq hEq.symm
      rw [hBv, phaseOp_ofCode_code] at hDec
      cases hDec
    have h36 : ¬((w.truncate 7).toNat < 36) := fun hLt => by
      have hC : ∀ k : Fin 36, (allPhaseOps.getD k.val .nop).code.toNat = k.val := by decide
      exact hHit (allPhaseOps.getD (w.truncate 7).toNat .nop) (hC ⟨(w.truncate 7).toNat, hLt⟩)
    have h22 : ¬((w.truncate 7).toNat < 22) := fun h => h36 (by omega)
    have hImm : ¬(64 ≤ (w.truncate 7).toNat ∧ (w.truncate 7).toNat < 76) := fun ⟨h1, h2⟩ => by
      have hC : ∀ k : Fin 12, (allPhaseOps.getD (64 + k.val) .nop).code.toNat = 64 + k.val := by decide
      have hEq : (allPhaseOps.getD (64 + ((w.truncate 7).toNat - 64)) .nop).code.toNat = 64 + ((w.truncate 7).toNat - 64) :=
        hC ⟨(w.truncate 7).toNat - 64, by omega⟩
      exact hHit (allPhaseOps.getD (64 + ((w.truncate 7).toNat - 64)) .nop) (by omega)
    have hCtl : ¬(96 ≤ (w.truncate 7).toNat ∧ (w.truncate 7).toNat < 105) := fun ⟨h1, h2⟩ => by
      have hC : ∀ k : Fin 9, (allPhaseOps.getD (94 + k.val) .nop).code.toNat = 96 + k.val := by decide
      have hEq : (allPhaseOps.getD (94 + ((w.truncate 7).toNat - 96)) .nop).code.toNat = 96 + ((w.truncate 7).toNat - 96) :=
        hC ⟨(w.truncate 7).toNat - 96, by omega⟩
      exact hHit (allPhaseOps.getD (94 + ((w.truncate 7).toNat - 96)) .nop) (by omega)
    simp only [h22, h36, hImm, hCtl, ↓reduceIte]
  | some p =>
    have hCode : (w.truncate 7) = p.code := by
      have hInv : ∀ (c : BitVec 7) (p : PhaseOp), PhaseOp.ofCode c = some p → c = p.code := by
        intro c p hp
        have hF := List.find?_eq_some_iff_append.mp hp
        exact (beq_iff_eq.mp hF.1).symm
      exact hInv _ _ hDec
    dsimp only
    rw [hCode]
    cases p <;> first | rfl | (simp only [ite_self]; rfl)

private def phaseStepOneSTys : List WasmValType := [.i32, .i32, .i32, .i32, .i32, .i32]

private theorem phaseStepOne_pre (w : BitVec 32) (mem : WasmMem) :
    let op := w &&& 0x7F#32
    let rd := (w >>> 7) &&& 0x3F#32
    let ra := (w >>> 13) &&& 0x3F#32
    let rb := (w >>> 19) &&& 0x3F#32
    let rc := (w >>> 25) &&& 0x3F#32
    wasmStepInst.wasmEvalInsts deckWasmAst defaultF32Oracle phaseStepOneSTys 55
      (phaseStepOneFunc.body.take 28) []
      [.vI32 w, .vI32 0#32, .vI32 0#32, .vI32 0#32, .vI32 0#32, .vI32 0#32] mem =
      .ok [] [.vI32 w, .vI32 op, .vI32 rd, .vI32 ra, .vI32 rb, .vI32 rc] mem := by
  dsimp only
  let op := w &&& 0x7F#32
  let rd := (w >>> 7) &&& 0x3F#32
  let ra := (w >>> 13) &&& 0x3F#32
  let rb := (w >>> 19) &&& 0x3F#32
  let rc := (w >>> 25) &&& 0x3F#32
  let locs0 : List WasmVal := [.vI32 w, .vI32 0#32, .vI32 0#32, .vI32 0#32, .vI32 0#32, .vI32 0#32]
  let l1 : List WasmVal := [.vI32 w, .vI32 op, .vI32 0#32, .vI32 0#32, .vI32 0#32, .vI32 0#32]
  let l2 : List WasmVal := [.vI32 w, .vI32 op, .vI32 rd, .vI32 0#32, .vI32 0#32, .vI32 0#32]
  let l3 : List WasmVal := [.vI32 w, .vI32 op, .vI32 rd, .vI32 ra, .vI32 0#32, .vI32 0#32]
  let l4 : List WasmVal := [.vI32 w, .vI32 op, .vI32 rd, .vI32 ra, .vI32 rb, .vI32 0#32]
  let locs1 : List WasmVal := [.vI32 w, .vI32 op, .vI32 rd, .vI32 ra, .vI32 rb, .vI32 rc]
  have p1 : wasmStepInst.wasmEvalInsts deckWasmAst defaultF32Oracle phaseStepOneSTys 5
      [.localGet 0, .i32Const 0x7F, .i32And, .localSet 1] [] locs0 mem = .ok [] l1 mem := by
    simp [locs0, l1, phaseStepOneSTys, op, wasmStepInst.wasmEvalInsts, wasmStepInst, popI32, WasmVal.valType, wasmValType_beq_self, List.set]
  have p2 : wasmStepInst.wasmEvalInsts deckWasmAst defaultF32Oracle phaseStepOneSTys 7
      [.localGet 0, .i32Const 7, .i32ShrU, .i32Const 0x3F, .i32And, .localSet 2] [] l1 mem = .ok [] l2 mem := by
    simp [l1, l2, phaseStepOneSTys, rd, wasmStepInst.wasmEvalInsts, wasmStepInst, popI32, WasmVal.valType, wasmValType_beq_self, List.set]
  have p3 : wasmStepInst.wasmEvalInsts deckWasmAst defaultF32Oracle phaseStepOneSTys 7
      [.localGet 0, .i32Const 13, .i32ShrU, .i32Const 0x3F, .i32And, .localSet 3] [] l2 mem = .ok [] l3 mem := by
    simp [l2, l3, phaseStepOneSTys, ra, wasmStepInst.wasmEvalInsts, wasmStepInst, popI32, WasmVal.valType, wasmValType_beq_self, List.set]
  have p4 : wasmStepInst.wasmEvalInsts deckWasmAst defaultF32Oracle phaseStepOneSTys 7
      [.localGet 0, .i32Const 19, .i32ShrU, .i32Const 0x3F, .i32And, .localSet 4] [] l3 mem = .ok [] l4 mem := by
    simp [l3, l4, phaseStepOneSTys, rb, wasmStepInst.wasmEvalInsts, wasmStepInst, popI32, WasmVal.valType, wasmValType_beq_self, List.set]
  have p5 : wasmStepInst.wasmEvalInsts deckWasmAst defaultF32Oracle phaseStepOneSTys 7
      [.localGet 0, .i32Const 25, .i32ShrU, .i32Const 0x3F, .i32And, .localSet 5] [] l4 mem = .ok [] locs1 mem := by
    simp [l4, locs1, phaseStepOneSTys, rc, wasmStepInst.wasmEvalInsts, wasmStepInst, popI32, WasmVal.valType, wasmValType_beq_self, List.set]
  have h45 := wasmEvalInsts_append_ok p4 p5 (by intro hc; cases hc)
  have h35 := wasmEvalInsts_append_ok p3 h45 (by intro hc; cases hc)
  have h25 := wasmEvalInsts_append_ok p2 h35 (by intro hc; cases hc)
  have h15 := wasmEvalInsts_append_ok p1 h25 (by intro hc; cases hc)
  exact wasmEvalInsts_mono h15 (by intro hc; cases hc) (by decide)

private theorem phaseStepOne_skip1 (w op rd ra rb rc : BitVec 32) (mem : WasmMem)
    (hNot22 : ¬(op < 22#32)) :
    wasmStepInst.wasmEvalInsts deckWasmAst defaultF32Oracle phaseStepOneSTys 10
      (phaseStepOneFunc.body.drop 28 |>.take 4) []
      [.vI32 w, .vI32 op, .vI32 rd, .vI32 ra, .vI32 rb, .vI32 rc] mem =
      .ok [] [.vI32 w, .vI32 op, .vI32 rd, .vI32 ra, .vI32 rb, .vI32 rc] mem := by
  simp [phaseStepOneFunc, List.drop, List.take, wasmStepInst.wasmEvalInsts, wasmStepInst, popI32, checkBlockExitExact, hNot22]

private theorem phaseStepOne_skip2 (w op rd ra rb rc : BitVec 32) (mem : WasmMem)
    (hNot36 : ¬(op < 36#32)) :
    wasmStepInst.wasmEvalInsts deckWasmAst defaultF32Oracle phaseStepOneSTys 10
      (phaseStepOneFunc.body.drop 32 |>.take 4) []
      [.vI32 w, .vI32 op, .vI32 rd, .vI32 ra, .vI32 rb, .vI32 rc] mem =
      .ok [] [.vI32 w, .vI32 op, .vI32 rd, .vI32 ra, .vI32 rb, .vI32 rc] mem := by
  simp [phaseStepOneFunc, List.drop, List.take, wasmStepInst.wasmEvalInsts, wasmStepInst, popI32, checkBlockExitExact, hNot36]

private theorem phaseStepOne_skip3 (w op rd ra rb rc : BitVec 32) (mem : WasmMem)
    (hCond3 : ((if 64#32 ≤ op then 1#32 else 0#32) &&& (if op < 76#32 then 1#32 else 0#32)) = 0#32) :
    wasmStepInst.wasmEvalInsts deckWasmAst defaultF32Oracle phaseStepOneSTys 14
      (phaseStepOneFunc.body.drop 36 |>.take 8) []
      [.vI32 w, .vI32 op, .vI32 rd, .vI32 ra, .vI32 rb, .vI32 rc] mem =
      .ok [] [.vI32 w, .vI32 op, .vI32 rd, .vI32 ra, .vI32 rb, .vI32 rc] mem := by
  simp [phaseStepOneFunc, List.drop, List.take, wasmStepInst.wasmEvalInsts, wasmStepInst, popI32, checkBlockExitExact, hCond3]

private theorem phaseStepOne_skip4 (w op rd ra rb rc : BitVec 32) (mem : WasmMem)
    (hCond4 : ((if 96#32 ≤ op then 1#32 else 0#32) &&& (if op < 105#32 then 1#32 else 0#32)) = 0#32) :
    wasmStepInst.wasmEvalInsts deckWasmAst defaultF32Oracle phaseStepOneSTys 14
      (phaseStepOneFunc.body.drop 44 |>.take 8) []
      [.vI32 w, .vI32 op, .vI32 rd, .vI32 ra, .vI32 rb, .vI32 rc] mem =
      .ok [] [.vI32 w, .vI32 op, .vI32 rd, .vI32 ra, .vI32 rb, .vI32 rc] mem := by
  simp [phaseStepOneFunc, List.drop, List.take, wasmStepInst.wasmEvalInsts, wasmStepInst, popI32, checkBlockExitExact, hCond4]

private theorem phaseStepOne_take1 (w op rd ra rb rc : BitVec 32) (mem m' : WasmMem)
    (hLt22 : op < 22#32)
    (hCall : wasmStepInst deckWasmAst defaultF32Oracle phaseStepOneSTys 480 (.call fnIdxPhaseStepR32)
      [.vI32 rc, .vI32 rb, .vI32 ra, .vI32 rd, .vI32 op]
      [.vI32 w, .vI32 op, .vI32 rd, .vI32 ra, .vI32 rb, .vI32 rc] mem =
      .ok [.vI32 0#32] [.vI32 w, .vI32 op, .vI32 rd, .vI32 ra, .vI32 rb, .vI32 rc] m') :
    wasmStepInst.wasmEvalInsts deckWasmAst defaultF32Oracle phaseStepOneSTys 512
      (phaseStepOneFunc.body.drop 28 |>.take 4) []
      [.vI32 w, .vI32 op, .vI32 rd, .vI32 ra, .vI32 rb, .vI32 rc] mem = .ret [.vI32 0#32] m' := by
  let locs1 : List WasmVal := [.vI32 w, .vI32 op, .vI32 rd, .vI32 ra, .vI32 rb, .vI32 rc]
  have hP : wasmStepInst.wasmEvalInsts deckWasmAst defaultF32Oracle phaseStepOneSTys 8
      [.localGet 1, .localGet 2, .localGet 3, .localGet 4, .localGet 5] [] locs1 mem =
      .ok [.vI32 rc, .vI32 rb, .vI32 ra, .vI32 rd, .vI32 op] locs1 mem := by
    simp [locs1, wasmStepInst.wasmEvalInsts, wasmStepInst]
  have hRet : wasmStepInst.wasmEvalInsts deckWasmAst defaultF32Oracle phaseStepOneSTys 4 [.ret] [.vI32 0#32] locs1 m' =
      .ret [.vI32 0#32] m' := by simp [wasmStepInst.wasmEvalInsts, wasmStepInst]
  have hIn : wasmStepInst.wasmEvalInsts deckWasmAst defaultF32Oracle phaseStepOneSTys 498
      [.localGet 1, .localGet 2, .localGet 3, .localGet 4, .localGet 5, .call fnIdxPhaseStepR32, .ret]
      [] locs1 mem = .ret [.vI32 0#32] m' :=
    wasmEvalInsts_mono (wasmEvalInsts_append_ok hP (wasmEvalInsts_cons_ok hCall hRet (by intro hc; cases hc)) (by intro hc; cases hc)) (by intro hc; cases hc) (by decide)
  have hC : wasmStepInst.wasmEvalInsts deckWasmAst defaultF32Oracle phaseStepOneSTys 6
      [.localGet 1, .i32Const 22, .i32LtU] [] locs1 mem = .ok [.vI32 1#32] locs1 mem := by
    simp [locs1, wasmStepInst.wasmEvalInsts, wasmStepInst, popI32, hLt22]
  have hIf : wasmStepInst.wasmEvalInsts deckWasmAst defaultF32Oracle phaseStepOneSTys 500
      [.ifElse .empty [.localGet 1, .localGet 2, .localGet 3, .localGet 4, .localGet 5, .call fnIdxPhaseStepR32, .ret] []]
      [.vI32 1#32] locs1 mem = .ret [.vI32 0#32] m' := by
    rw [wasmStepInst.wasmEvalInsts.eq_def]; dsimp only; rw [wasmStepInst.eq_def]; dsimp only
    simp only [popI32, show (1#32 != 0#32) = true from rfl, ↓reduceIte]
    rw [wasmEvalInsts_mono hIn (by intro hc; cases hc) (by decide)]
  exact wasmEvalInsts_mono (wasmEvalInsts_append_ok hC hIf (by intro hc; cases hc)) (by intro hc; cases hc) (by decide)

private theorem phaseStepOne_take2 (w op rd ra rb rc : BitVec 32) (mem m' : WasmMem)
    (hLt36 : op < 36#32)
    (hCall : wasmStepInst deckWasmAst defaultF32Oracle phaseStepOneSTys 360 (.call fnIdxPhaseStepR64)
      [.vI32 rb, .vI32 ra, .vI32 rd, .vI32 op]
      [.vI32 w, .vI32 op, .vI32 rd, .vI32 ra, .vI32 rb, .vI32 rc] mem =
      .ok [.vI32 0#32] [.vI32 w, .vI32 op, .vI32 rd, .vI32 ra, .vI32 rb, .vI32 rc] m') :
    wasmStepInst.wasmEvalInsts deckWasmAst defaultF32Oracle phaseStepOneSTys 390
      (phaseStepOneFunc.body.drop 32 |>.take 4) []
      [.vI32 w, .vI32 op, .vI32 rd, .vI32 ra, .vI32 rb, .vI32 rc] mem = .ret [.vI32 0#32] m' := by
  let locs1 : List WasmVal := [.vI32 w, .vI32 op, .vI32 rd, .vI32 ra, .vI32 rb, .vI32 rc]
  have hP : wasmStepInst.wasmEvalInsts deckWasmAst defaultF32Oracle phaseStepOneSTys 8
      [.localGet 1, .localGet 2, .localGet 3, .localGet 4] [] locs1 mem =
      .ok [.vI32 rb, .vI32 ra, .vI32 rd, .vI32 op] locs1 mem := by
    simp [locs1, wasmStepInst.wasmEvalInsts, wasmStepInst]
  have hRet : wasmStepInst.wasmEvalInsts deckWasmAst defaultF32Oracle phaseStepOneSTys 4 [.ret] [.vI32 0#32] locs1 m' =
      .ret [.vI32 0#32] m' := by simp [wasmStepInst.wasmEvalInsts, wasmStepInst]
  have hIn : wasmStepInst.wasmEvalInsts deckWasmAst defaultF32Oracle phaseStepOneSTys 375
      [.localGet 1, .localGet 2, .localGet 3, .localGet 4, .call fnIdxPhaseStepR64, .ret] [] locs1 mem =
      .ret [.vI32 0#32] m' :=
    wasmEvalInsts_mono (wasmEvalInsts_append_ok hP (wasmEvalInsts_cons_ok hCall hRet (by intro hc; cases hc)) (by intro hc; cases hc)) (by intro hc; cases hc) (by decide)
  have hC : wasmStepInst.wasmEvalInsts deckWasmAst defaultF32Oracle phaseStepOneSTys 6
      [.localGet 1, .i32Const 36, .i32LtU] [] locs1 mem = .ok [.vI32 1#32] locs1 mem := by
    simp [locs1, wasmStepInst.wasmEvalInsts, wasmStepInst, popI32, hLt36]
  have hIf : wasmStepInst.wasmEvalInsts deckWasmAst defaultF32Oracle phaseStepOneSTys 380
      [.ifElse .empty [.localGet 1, .localGet 2, .localGet 3, .localGet 4, .call fnIdxPhaseStepR64, .ret] []]
      [.vI32 1#32] locs1 mem = .ret [.vI32 0#32] m' := by
    rw [wasmStepInst.wasmEvalInsts.eq_def]; dsimp only; rw [wasmStepInst.eq_def]; dsimp only
    simp only [popI32, show (1#32 != 0#32) = true from rfl, ↓reduceIte]
    rw [wasmEvalInsts_mono hIn (by intro hc; cases hc) (by decide)]
  exact wasmEvalInsts_mono (wasmEvalInsts_append_ok hC hIf (by intro hc; cases hc)) (by intro hc; cases hc) (by decide)

private theorem phaseStepOne_take3 (w op rd ra rb rc : BitVec 32) (mem m' : WasmMem)
    (hGe64 : 64#32 ≤ op) (hLt76 : op < 76#32)
    (hCall : wasmStepInst deckWasmAst defaultF32Oracle phaseStepOneSTys 320 (.call fnIdxPhaseStepImm)
      [.vI32 ra, .vI32 rd, .vI32 op, .vI32 w]
      [.vI32 w, .vI32 op, .vI32 rd, .vI32 ra, .vI32 rb, .vI32 rc] mem =
      .ok [.vI32 0#32] [.vI32 w, .vI32 op, .vI32 rd, .vI32 ra, .vI32 rb, .vI32 rc] m') :
    wasmStepInst.wasmEvalInsts deckWasmAst defaultF32Oracle phaseStepOneSTys 365
      (phaseStepOneFunc.body.drop 36 |>.take 8) []
      [.vI32 w, .vI32 op, .vI32 rd, .vI32 ra, .vI32 rb, .vI32 rc] mem = .ret [.vI32 0#32] m' := by
  let locs1 : List WasmVal := [.vI32 w, .vI32 op, .vI32 rd, .vI32 ra, .vI32 rb, .vI32 rc]
  have hP : wasmStepInst.wasmEvalInsts deckWasmAst defaultF32Oracle phaseStepOneSTys 8
      [.localGet 0, .localGet 1, .localGet 2, .localGet 3] [] locs1 mem =
      .ok [.vI32 ra, .vI32 rd, .vI32 op, .vI32 w] locs1 mem := by
    simp [locs1, wasmStepInst.wasmEvalInsts, wasmStepInst]
  have hRet : wasmStepInst.wasmEvalInsts deckWasmAst defaultF32Oracle phaseStepOneSTys 4 [.ret] [.vI32 0#32] locs1 m' =
      .ret [.vI32 0#32] m' := by simp [wasmStepInst.wasmEvalInsts, wasmStepInst]
  have hIn : wasmStepInst.wasmEvalInsts deckWasmAst defaultF32Oracle phaseStepOneSTys 335
      [.localGet 0, .localGet 1, .localGet 2, .localGet 3, .call fnIdxPhaseStepImm, .ret] [] locs1 mem =
      .ret [.vI32 0#32] m' :=
    wasmEvalInsts_mono (wasmEvalInsts_append_ok hP (wasmEvalInsts_cons_ok hCall hRet (by intro hc; cases hc)) (by intro hc; cases hc)) (by intro hc; cases hc) (by decide)
  have hC : wasmStepInst.wasmEvalInsts deckWasmAst defaultF32Oracle phaseStepOneSTys 12
      [.localGet 1, .i32Const 64, .i32GeU, .localGet 1, .i32Const 76, .i32LtU, .i32And] [] locs1 mem =
      .ok [.vI32 1#32] locs1 mem := by
    simp [locs1, wasmStepInst.wasmEvalInsts, wasmStepInst, popI32, hGe64, hLt76]
  have hIf : wasmStepInst.wasmEvalInsts deckWasmAst defaultF32Oracle phaseStepOneSTys 340
      [.ifElse .empty [.localGet 0, .localGet 1, .localGet 2, .localGet 3, .call fnIdxPhaseStepImm, .ret] []]
      [.vI32 1#32] locs1 mem = .ret [.vI32 0#32] m' := by
    rw [wasmStepInst.wasmEvalInsts.eq_def]; dsimp only; rw [wasmStepInst.eq_def]; dsimp only
    simp only [popI32, show (1#32 != 0#32) = true from rfl, ↓reduceIte]
    rw [wasmEvalInsts_mono hIn (by intro hc; cases hc) (by decide)]
  exact wasmEvalInsts_mono (wasmEvalInsts_append_ok hC hIf (by intro hc; cases hc)) (by intro hc; cases hc) (by decide)

private theorem phaseStepOne_take4 (w op rd ra rb rc : BitVec 32) (mem m' : WasmMem)
    (hGe96 : 96#32 ≤ op) (hLt105 : op < 105#32)
    (hCall : wasmStepInst deckWasmAst defaultF32Oracle phaseStepOneSTys 340 (.call fnIdxPhaseStepCtl)
      [.vI32 rd, .vI32 op, .vI32 w]
      [.vI32 w, .vI32 op, .vI32 rd, .vI32 ra, .vI32 rb, .vI32 rc] mem =
      .ok [.vI32 0#32] [.vI32 w, .vI32 op, .vI32 rd, .vI32 ra, .vI32 rb, .vI32 rc] m') :
    wasmStepInst.wasmEvalInsts deckWasmAst defaultF32Oracle phaseStepOneSTys 385
      (phaseStepOneFunc.body.drop 44 |>.take 8) []
      [.vI32 w, .vI32 op, .vI32 rd, .vI32 ra, .vI32 rb, .vI32 rc] mem = .ret [.vI32 0#32] m' := by
  let locs1 : List WasmVal := [.vI32 w, .vI32 op, .vI32 rd, .vI32 ra, .vI32 rb, .vI32 rc]
  have hP : wasmStepInst.wasmEvalInsts deckWasmAst defaultF32Oracle phaseStepOneSTys 8
      [.localGet 0, .localGet 1, .localGet 2] [] locs1 mem =
      .ok [.vI32 rd, .vI32 op, .vI32 w] locs1 mem := by
    simp [locs1, wasmStepInst.wasmEvalInsts, wasmStepInst]
  have hRet : wasmStepInst.wasmEvalInsts deckWasmAst defaultF32Oracle phaseStepOneSTys 4 [.ret] [.vI32 0#32] locs1 m' =
      .ret [.vI32 0#32] m' := by simp [wasmStepInst.wasmEvalInsts, wasmStepInst]
  have hIn : wasmStepInst.wasmEvalInsts deckWasmAst defaultF32Oracle phaseStepOneSTys 355
      [.localGet 0, .localGet 1, .localGet 2, .call fnIdxPhaseStepCtl, .ret] [] locs1 mem =
      .ret [.vI32 0#32] m' :=
    wasmEvalInsts_mono (wasmEvalInsts_append_ok hP (wasmEvalInsts_cons_ok hCall hRet (by intro hc; cases hc)) (by intro hc; cases hc)) (by intro hc; cases hc) (by decide)
  have hC : wasmStepInst.wasmEvalInsts deckWasmAst defaultF32Oracle phaseStepOneSTys 12
      [.localGet 1, .i32Const 96, .i32GeU, .localGet 1, .i32Const 105, .i32LtU, .i32And] [] locs1 mem =
      .ok [.vI32 1#32] locs1 mem := by
    simp [locs1, wasmStepInst.wasmEvalInsts, wasmStepInst, popI32, hGe96, hLt105]
  have hIf : wasmStepInst.wasmEvalInsts deckWasmAst defaultF32Oracle phaseStepOneSTys 360
      [.ifElse .empty [.localGet 0, .localGet 1, .localGet 2, .call fnIdxPhaseStepCtl, .ret] []]
      [.vI32 1#32] locs1 mem = .ret [.vI32 0#32] m' := by
    rw [wasmStepInst.wasmEvalInsts.eq_def]; dsimp only; rw [wasmStepInst.eq_def]; dsimp only
    simp only [popI32, show (1#32 != 0#32) = true from rfl, ↓reduceIte]
    rw [wasmEvalInsts_mono hIn (by intro hc; cases hc) (by decide)]
  exact wasmEvalInsts_mono (wasmEvalInsts_append_ok hC hIf (by intro hc; cases hc)) (by intro hc; cases hc) (by decide)

private theorem phaseStepOne_end (locs1 : List WasmVal) (mem m' : WasmMem)
    (hTr : wasmStepInst.wasmEvalInsts deckWasmAst defaultF32Oracle phaseStepOneSTys 12 emitPhaseSetTrap [] locs1 mem =
      .ok [] locs1 m') :
    wasmStepInst.wasmEvalInsts deckWasmAst defaultF32Oracle phaseStepOneSTys 24
      (phaseStepOneFunc.body.drop 52) [] locs1 mem = .ok [.vI32 0#32] locs1 m' := by
  have hDrop52 : phaseStepOneFunc.body.drop 52 = emitPhaseSetTrap ++ [.i32Const 0] := rfl
  rw [hDrop52]
  have hZ : wasmStepInst.wasmEvalInsts deckWasmAst defaultF32Oracle phaseStepOneSTys 4 [.i32Const 0] [] locs1 m' =
      .ok [.vI32 0#32] locs1 m' := by simp [wasmStepInst.wasmEvalInsts, wasmStepInst]
  exact wasmEvalInsts_mono (wasmEvalInsts_append_ok hTr hZ (by intro hc; cases hc)) (by intro hc; cases hc) (by unfold emitPhaseSetTrap; decide)

private theorem phaseStepOne_body2 (w : BitVec 32)
    (words : List (BitVec 32)) (st : PhaseExecState) (mem : WasmMem)
    (hRel : PhaseMemRel mem words st) (hPcLt : st.pc < 4096) :
    let op := w &&& 0x7F#32
    let rd := (w >>> 7) &&& 0x3F#32
    let ra := (w >>> 13) &&& 0x3F#32
    let rb := (w >>> 19) &&& 0x3F#32
    let rc := (w >>> 25) &&& 0x3F#32
    let locs1 : List WasmVal := [.vI32 w, .vI32 op, .vI32 rd, .vI32 ra, .vI32 rb, .vI32 rc]
    ∃ m' res,
      wasmStepInst.wasmEvalInsts deckWasmAst defaultF32Oracle phaseStepOneSTys 516
        (phaseStepOneFunc.body.drop 28) [] locs1 mem = res ∧
      (res = .ret [.vI32 0#32] m' ∨ res = .ok [.vI32 0#32] locs1 m') ∧
      PhaseMemRel m' words (stepPhaseWord w st) ∧
      PhaseFrame m' mem := by
  dsimp only
  let op := w &&& 0x7F#32
  let rd := (w >>> 7) &&& 0x3F#32
  let ra := (w >>> 13) &&& 0x3F#32
  let rb := (w >>> 19) &&& 0x3F#32
  let rc := (w >>> 25) &&& 0x3F#32
  let locs1 : List WasmVal := [.vI32 w, .vI32 op, .vI32 rd, .vI32 ra, .vI32 rb, .vI32 rc]
  have hOpNat : op.toNat = (w.truncate 7).toNat := bv_and_mask_toNat w 7 (by omega)
  have hRdNat : rd.toNat = ((w >>> 7).truncate 6).toNat := bv_and_mask_toNat (w >>> 7) 6 (by omega)
  have hRaNat : ra.toNat = ((w >>> 13).truncate 6).toNat := bv_and_mask_toNat (w >>> 13) 6 (by omega)
  have hRbNat : rb.toNat = ((w >>> 19).truncate 6).toNat := bv_and_mask_toNat (w >>> 19) 6 (by omega)
  have hRcNat : rc.toNat = ((w >>> 25).truncate 6).toNat := bv_and_mask_toNat (w >>> 25) 6 (by omega)
  have hRdLt : rd.toNat < 64 := by rw [hRdNat]; exact BitVec.isLt _
  have hRaLt : ra.toNat < 64 := by rw [hRaNat]; exact BitVec.isLt _
  have hRbLt : rb.toNat < 64 := by rw [hRbNat]; exact BitVec.isLt _
  have hRcLt : rc.toNat < 64 := by rw [hRcNat]; exact BitVec.isLt _
  have hStepEq := stepPhaseWord_eq_bands w st
  rw [← hOpNat, ← hRdNat, ← hRaNat, ← hRbNat, ← hRcNat] at hStepEq
  by_cases h22 : op.toNat < 22
  · rcases eval_call_phaseStepR32 op rd ra rb rc phaseStepOneSTys [] locs1 words st mem hRel hPcLt h22 hRdLt hRaLt hRbLt hRcLt with
      ⟨m', hCall, hR', hF'⟩
    have hLt22 : op < 22#32 := by rw [BitVec.lt_def]; change op.toNat < 22; omega
    have hTake := phaseStepOne_take1 w op rd ra rb rc mem m' hLt22 hCall
    have hSp : phaseStepOneFunc.body.drop 28 = (phaseStepOneFunc.body.drop 28 |>.take 4) ++ (phaseStepOneFunc.body.drop 32) := rfl
    rw [hSp]
    refine ⟨m', .ret [.vI32 0#32] m', wasmEvalInsts_mono (wasmEvalInsts_append_ret hTake) (by intro hc; cases hc) (by decide),
      Or.inl rfl, ?_, hF'⟩
    rw [hStepEq]; simpa [h22] using hR'
  · have hNot22 : ¬(op < 22#32) := by rw [BitVec.lt_def]; change ¬(op.toNat < 22); omega
    have hSkip1 := phaseStepOne_skip1 w op rd ra rb rc mem hNot22
    by_cases h36 : op.toNat < 36
    · rcases eval_call_phaseStepR64 op rd ra rb phaseStepOneSTys [] locs1 words st mem hRel hPcLt (by omega) h36 hRdLt hRaLt hRbLt with
        ⟨m', hCall, hR', hF'⟩
      have hLt36 : op < 36#32 := by rw [BitVec.lt_def]; change op.toNat < 36; omega
      have hTake2 := phaseStepOne_take2 w op rd ra rb rc mem m' hLt36 hCall
      have hSp : phaseStepOneFunc.body.drop 28 =
          (phaseStepOneFunc.body.drop 28 |>.take 4) ++ ((phaseStepOneFunc.body.drop 32 |>.take 4) ++ phaseStepOneFunc.body.drop 36) := rfl
      rw [hSp]
      have hA := wasmEvalInsts_append_ok hSkip1
        (wasmEvalInsts_append_ret (ys := phaseStepOneFunc.body.drop 36) hTake2) (by intro hc; cases hc)
      refine ⟨m', .ret [.vI32 0#32] m', wasmEvalInsts_mono hA (by intro hc; cases hc) (by decide),
        Or.inl rfl, ?_, hF'⟩
      rw [hStepEq]; simpa [h22, h36] using hR'
    · have hNot36 : ¬(op < 36#32) := by rw [BitVec.lt_def]; change ¬(op.toNat < 36); omega
      have hSkip2 := phaseStepOne_skip2 w op rd ra rb rc mem hNot36
      by_cases hImm : 64 ≤ op.toNat ∧ op.toNat < 76
      · rcases eval_call_phaseStepImm w op rd ra phaseStepOneSTys [] locs1 words st mem hRel hPcLt hImm.1 hImm.2 hRdLt hRaLt with
          ⟨m', hCall, hR', hF'⟩
        have hGe64 : 64#32 ≤ op := by rw [BitVec.le_def]; change 64 ≤ op.toNat; omega
        have hLt76 : op < 76#32 := by rw [BitVec.lt_def]; change op.toNat < 76; omega
        have hTake3 := phaseStepOne_take3 w op rd ra rb rc mem m' hGe64 hLt76 hCall
        have hSp : phaseStepOneFunc.body.drop 28 =
            (phaseStepOneFunc.body.drop 28 |>.take 4) ++ ((phaseStepOneFunc.body.drop 32 |>.take 4) ++
            ((phaseStepOneFunc.body.drop 36 |>.take 8) ++ phaseStepOneFunc.body.drop 44)) := rfl
        rw [hSp]
        have hA := wasmEvalInsts_append_ok hSkip1 (wasmEvalInsts_append_ok hSkip2
          (wasmEvalInsts_append_ret (ys := phaseStepOneFunc.body.drop 44) hTake3)
          (by intro hc; cases hc)) (by intro hc; cases hc)
        refine ⟨m', .ret [.vI32 0#32] m', wasmEvalInsts_mono hA (by intro hc; cases hc) (by decide),
          Or.inl rfl, ?_, hF'⟩
        rw [hStepEq]; simpa [h22, h36, hImm] using hR'
      · have hCond3 : ((if 64#32 ≤ op then 1#32 else 0#32) &&& (if op < 76#32 then 1#32 else 0#32)) = 0#32 := by
          by_cases h1 : 64 ≤ op.toNat
          · have h2 : ¬(op < 76#32) := by rw [BitVec.lt_def]; change ¬(op.toNat < 76); omega
            simp [h2]
          · have h2 : ¬(64#32 ≤ op) := by rw [BitVec.le_def]; change ¬(64 ≤ op.toNat); omega
            simp [h2]
        have hSkip3 := phaseStepOne_skip3 w op rd ra rb rc mem hCond3
        by_cases hCtl : 96 ≤ op.toNat ∧ op.toNat < 105
        · rcases eval_call_phaseStepCtrl w op rd phaseStepOneSTys [] locs1 words st mem hRel hPcLt hCtl.1 hCtl.2 hRdLt with
            ⟨m', hCall, hR', hF'⟩
          have hGe96 : 96#32 ≤ op := by rw [BitVec.le_def]; change 96 ≤ op.toNat; omega
          have hLt105 : op < 105#32 := by rw [BitVec.lt_def]; change op.toNat < 105; omega
          have hTake4 := phaseStepOne_take4 w op rd ra rb rc mem m' hGe96 hLt105 hCall
          have hSp : phaseStepOneFunc.body.drop 28 =
              (phaseStepOneFunc.body.drop 28 |>.take 4) ++ ((phaseStepOneFunc.body.drop 32 |>.take 4) ++
              ((phaseStepOneFunc.body.drop 36 |>.take 8) ++ ((phaseStepOneFunc.body.drop 44 |>.take 8) ++ phaseStepOneFunc.body.drop 52))) := rfl
          rw [hSp]
          have hA := wasmEvalInsts_append_ok hSkip1 (wasmEvalInsts_append_ok hSkip2
            (wasmEvalInsts_append_ok hSkip3 (wasmEvalInsts_append_ret (ys := phaseStepOneFunc.body.drop 52) hTake4) (by intro hc; cases hc))
            (by intro hc; cases hc)) (by intro hc; cases hc)
          refine ⟨m', .ret [.vI32 0#32] m', wasmEvalInsts_mono hA (by intro hc; cases hc) (by decide),
            Or.inl rfl, ?_, hF'⟩
          rw [hStepEq]; simpa [h22, h36, hImm, hCtl] using hR'
        · have hCond4 : ((if 96#32 ≤ op then 1#32 else 0#32) &&& (if op < 105#32 then 1#32 else 0#32)) = 0#32 := by
            by_cases h1 : 96 ≤ op.toNat
            · have h2 : ¬(op < 105#32) := by rw [BitVec.lt_def]; change ¬(op.toNat < 105); omega
              simp [h2]
            · have h2 : ¬(96#32 ≤ op) := by rw [BitVec.le_def]; change ¬(96 ≤ op.toNat); omega
              simp [h2]
          have hSkip4 := phaseStepOne_skip4 w op rd ra rb rc mem hCond4
          rcases eval_emitPhaseSetTrap phaseStepOneSTys locs1 words st mem hRel with ⟨m', hTr, hR', hF'⟩
          have hEnd := phaseStepOne_end locs1 mem m' hTr
          have hSp : phaseStepOneFunc.body.drop 28 =
              (phaseStepOneFunc.body.drop 28 |>.take 4) ++ ((phaseStepOneFunc.body.drop 32 |>.take 4) ++
              ((phaseStepOneFunc.body.drop 36 |>.take 8) ++ ((phaseStepOneFunc.body.drop 44 |>.take 8) ++ phaseStepOneFunc.body.drop 52))) := rfl
          rw [hSp]
          have hA := wasmEvalInsts_append_ok hSkip1 (wasmEvalInsts_append_ok hSkip2
            (wasmEvalInsts_append_ok hSkip3 (wasmEvalInsts_append_ok hSkip4 hEnd (by intro hc; cases hc))
            (by intro hc; cases hc)) (by intro hc; cases hc)) (by intro hc; cases hc)
          refine ⟨m', .ok [.vI32 0#32] locs1 m', wasmEvalInsts_mono hA (by intro hc; cases hc) (by decide),
            Or.inr rfl, ?_, hF'⟩
          rw [hStepEq]; simpa [h22, h36, hImm, hCtl] using hR'

private theorem eval_call_phaseStepOne (w : BitVec 32)
    (locTys : List WasmValType) (stk locs : List WasmVal)
    (words : List (BitVec 32)) (st : PhaseExecState) (mem : WasmMem)
    (hRel : PhaseMemRel mem words st) (hPcLt : st.pc < 4096) :
    ∃ m',
      wasmStepInst deckWasmAst defaultF32Oracle locTys 600 (.call fnIdxPhaseStepOne)
        (.vI32 w :: stk) locs mem = .ok (.vI32 0#32 :: stk) locs m' ∧
      PhaseMemRel m' words (stepPhaseWord w st) ∧
      PhaseFrame m' mem := by
  have hPre := phaseStepOne_pre w mem
  rcases phaseStepOne_body2 w words st mem hRel hPcLt with ⟨m', res, hB2, hResShape, hR', hF'⟩
  have hSplit : phaseStepOneFunc.body = phaseStepOneFunc.body.take 28 ++ phaseStepOneFunc.body.drop 28 := rfl
  have hNoFuel : res ≠ .outOfFuel := by rcases hResShape with rfl | rfl <;> (intro hc; cases hc)
  have hFull := wasmEvalInsts_mono (f' := 599) (wasmEvalInsts_append_ok hPre hB2 hNoFuel) hNoFuel (by decide)
  refine ⟨m', ?_, hR', hF'⟩
  rw [wasmStepInst.eq_def]; dsimp only [fnIdxPhaseStepOne]
  have hFn : deckWasmAst.funcs[22]? = some phaseStepOneFunc := rfl
  have hFt : deckWasmAst.types[1]? = some { params := [.i32], results := [.i32] } := rfl
  have hTi : phaseStepOneFunc.typeIdx = 1 := rfl
  have hLoc : phaseStepOneFunc.locals = [.i32, .i32, .i32, .i32, .i32] := rfl
  simp only [hFn, hTi, hFt, popArgs, List.length_cons, List.length_nil, List.nil_append, List.cons_append,
    checkValTypes, WasmVal.valType, wasmValType_beq_self, Bool.and_true, Bool.not_true,
    Bool.false_eq_true, ↓reduceIte, hLoc, List.map_cons, List.map_nil, WasmValType.zeroVal]
  rw [hSplit]
  dsimp only [phaseStepOneSTys] at hFull
  rw [hFull]
  rcases hResShape with rfl | rfl <;> rfl

-- ============================================================================
-- Section 5: `deck_phase_run` Main Loop Induction & Clause 4
-- ============================================================================

private def phaseRunLoopBody : List WasmInst := [
  .localGet 2, .i32Eqz, .brIf 1,
  .i32Const 0, .i32Load 2 (wasmMemPhaseStateBase + 4),
  .i32Const 0, .i32Load 2 (wasmMemPhaseStateBase + 8),
  .i32Or, .brIf 1,
  .localGet 2, .i32Const 1, .i32Sub, .localSet 2,
  .i32Const 0, .i32Load 2 wasmMemPhaseStateBase, .localTee 3,
  .localGet 0, .i32GeU,
  .ifElse .empty (emitPhaseSetTrap ++ [.br 2]) [],
  .localGet 3, .i32Const 4, .i32Mul, .i32Load 2 wasmMemPhaseProgBase, .localSet 4,
  .localGet 4, .call fnIdxPhaseStepOne, .drop,
  .br 0
]

private def phaseRunLoop : WasmInst := .loop .empty phaseRunLoopBody

private def runLTypes : List WasmValType := [.i32, .i32, .i32, .i32, .i32]

private theorem deck_phase_run_loop_eval (k : Nat) (hk : k < 4294967296)
    (words : List (BitVec 32)) (maxSteps l3 l4 : BitVec 32)
    (st : PhaseExecState) (mem : WasmMem) (hRel : PhaseMemRel mem words st) :
    let progLen := BitVec.ofNat 32 words.length
    ∃ r' l3' l4' m',
      wasmStepInst deckWasmAst defaultF32Oracle runLTypes (k * 700 + 90) phaseRunLoop []
        [.vI32 progLen, .vI32 maxSteps, .vI32 (BitVec.ofNat 32 k), .vI32 l3, .vI32 l4] mem =
        .br 0 [] [.vI32 progLen, .vI32 maxSteps, .vI32 r', .vI32 l3', .vI32 l4'] m' ∧
      PhaseMemRel m' words (evalPhaseStream words k st) ∧
      PhaseFrame m' mem := by
  induction k generalizing st mem l3 l4 with
  | zero =>
    refine ⟨0#32, l3, l4, mem, ?_, hRel, phaseFrame_refl mem⟩
    unfold phaseRunLoop phaseRunLoopBody; rw [wasmStepInst]
    simp [wasmStepInst.wasmEvalInsts, wasmStepInst, popI32]
  | succ k ih =>
    dsimp only
    let progLen := BitVec.ofNat 32 words.length
    let kBv := BitVec.ofNat 32 (k + 1)
    let kPrev := BitVec.ofNat 32 k
    have hKNe0 : (kBv == 0#32) = false := by
      apply beq_eq_false_iff_ne.mpr
      intro hEq; have := congrArg BitVec.toNat hEq
      simp [kBv, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk] at this
    have hKSub : kBv - 1#32 = kPrev := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_sub]; have : (1#32).toNat = 1 := rfl
      simp [kBv, kPrev, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk, Nat.mod_eq_of_lt (by omega : k < 4294967296)]; omega
    have hHaltR := hRel.2.2.2.2.2.2.2.2.2.1
    have hTrapR := hRel.2.2.2.2.2.2.2.2.2.2
    cases hStop : (st.halted || st.trapped) with
    | true =>
      have hOr1 : ((if st.halted then 1#32 else 0#32) ||| (if st.trapped then 1#32 else 0#32)) = 1#32 := by
        cases hH : st.halted <;> cases hT : st.trapped <;> simp_all
      refine ⟨kBv, l3, l4, mem, ?_, by simpa [evalPhaseStream, hStop] using hRel, phaseFrame_refl mem⟩
      have hBase : wasmStepInst deckWasmAst defaultF32Oracle runLTypes 20 phaseRunLoop []
          [.vI32 progLen, .vI32 maxSteps, .vI32 kBv, .vI32 l3, .vI32 l4] mem =
          .br 0 [] [.vI32 progLen, .vI32 maxSteps, .vI32 kBv, .vI32 l3, .vI32 l4] mem := by
        unfold phaseRunLoop phaseRunLoopBody; rw [wasmStepInst]
        simp [wasmStepInst.wasmEvalInsts, wasmStepInst, popI32, hKNe0, hHaltR, hTrapR, hOr1]
      exact wasmStepInst_mono hBase (by intro hc; cases hc) (by omega)
    | false =>
      have hH0 : st.halted = false := by cases hH : st.halted <;> simp_all
      have hT0 : st.trapped = false := by cases hT : st.trapped <;> simp_all
      have hOr0 : ((if st.halted then 1#32 else 0#32) ||| (if st.trapped then 1#32 else 0#32)) = 0#32 := by
        simp [hH0, hT0]
      have hPcR := hRel.2.2.2.2.2.2.2.2.1
      have hPcToN : (BitVec.ofNat 32 st.pc).toNat = st.pc := Nat.mod_eq_of_lt hRel.2.2.1
      have hLenToN : progLen.toNat = words.length := Nat.mod_eq_of_lt (by have := hRel.2.1; omega)
      by_cases hOob : st.pc ≥ words.length
      · have hGeU : progLen ≤ BitVec.ofNat 32 st.pc := by rw [BitVec.le_def, hPcToN, hLenToN]; exact hOob
        let locs1 : List WasmVal := [.vI32 progLen, .vI32 maxSteps, .vI32 kPrev, .vI32 (BitVec.ofNat 32 st.pc), .vI32 l4]
        rcases eval_emitPhaseSetTrap runLTypes locs1 words st mem hRel with ⟨mTr, hTrEv, hRTr, hFTr⟩
        have hPre1 : wasmStepInst.wasmEvalInsts deckWasmAst defaultF32Oracle runLTypes 30
            [.localGet 2, .i32Eqz, .brIf 1,
             .i32Const 0, .i32Load 2 (wasmMemPhaseStateBase + 4),
             .i32Const 0, .i32Load 2 (wasmMemPhaseStateBase + 8),
             .i32Or, .brIf 1,
             .localGet 2, .i32Const 1, .i32Sub, .localSet 2,
             .i32Const 0, .i32Load 2 wasmMemPhaseStateBase, .localTee 3,
             .localGet 0, .i32GeU]
            [] [.vI32 progLen, .vI32 maxSteps, .vI32 kBv, .vI32 l3, .vI32 l4] mem =
            .ok [.vI32 1#32] locs1 mem := by
          have pa : wasmStepInst.wasmEvalInsts deckWasmAst defaultF32Oracle runLTypes 10
              [.localGet 2, .i32Eqz, .brIf 1,
               .i32Const 0, .i32Load 2 (wasmMemPhaseStateBase + 4),
               .i32Const 0, .i32Load 2 (wasmMemPhaseStateBase + 8),
               .i32Or, .brIf 1]
              [] [.vI32 progLen, .vI32 maxSteps, .vI32 kBv, .vI32 l3, .vI32 l4] mem =
              .ok [] [.vI32 progLen, .vI32 maxSteps, .vI32 kBv, .vI32 l3, .vI32 l4] mem := by
            simp [wasmStepInst.wasmEvalInsts, wasmStepInst, popI32, hKNe0, hHaltR, hTrapR, hOr0]
          have pb : wasmStepInst.wasmEvalInsts deckWasmAst defaultF32Oracle runLTypes 10
              [.localGet 2, .i32Const 1, .i32Sub, .localSet 2,
               .i32Const 0, .i32Load 2 wasmMemPhaseStateBase, .localTee 3,
               .localGet 0, .i32GeU]
              [] [.vI32 progLen, .vI32 maxSteps, .vI32 kBv, .vI32 l3, .vI32 l4] mem =
              .ok [.vI32 1#32] locs1 mem := by
            simp [locs1, runLTypes, wasmStepInst.wasmEvalInsts, wasmStepInst, popI32,
              hKSub, hPcR, hGeU, WasmVal.valType, wasmValType_beq_self, List.set]
          exact wasmEvalInsts_mono (wasmEvalInsts_append_ok pa pb (by intro hc; cases hc)) (by intro hc; cases hc) (by decide)
        have hIfBr : wasmStepInst.wasmEvalInsts deckWasmAst defaultF32Oracle runLTypes 24
            [.ifElse .empty (emitPhaseSetTrap ++ [.br 2]) []] [.vI32 1#32] locs1 mem = .br 1 [] locs1 mTr := by
          have hBr2 : wasmStepInst.wasmEvalInsts deckWasmAst defaultF32Oracle runLTypes 2 [.br 2] [] locs1 mTr =
              .br 2 [] locs1 mTr := by simp [wasmStepInst.wasmEvalInsts, wasmStepInst]
          have hIn := wasmEvalInsts_append_ok hTrEv hBr2 (by intro hc; cases hc)
          rw [wasmStepInst.wasmEvalInsts.eq_def]; dsimp only; rw [wasmStepInst.eq_def]; dsimp only
          simp only [popI32, show (1#32 != 0#32) = true from rfl, ↓reduceIte]
          rw [wasmEvalInsts_mono hIn (by intro hc; cases hc) (by unfold emitPhaseSetTrap; decide)]
        have hBodyBr : wasmStepInst.wasmEvalInsts deckWasmAst defaultF32Oracle runLTypes 80
            phaseRunLoopBody []
            [.vI32 progLen, .vI32 maxSteps, .vI32 kBv, .vI32 l3, .vI32 l4] mem = .br 1 [] locs1 mTr := by
          have hApp := wasmEvalInsts_append_ok hPre1 hIfBr (by intro hc; cases hc)
          have hSp : phaseRunLoopBody =
              ([.localGet 2, .i32Eqz, .brIf 1,
                .i32Const 0, .i32Load 2 (wasmMemPhaseStateBase + 4),
                .i32Const 0, .i32Load 2 (wasmMemPhaseStateBase + 8),
                .i32Or, .brIf 1,
                .localGet 2, .i32Const 1, .i32Sub, .localSet 2,
                .i32Const 0, .i32Load 2 wasmMemPhaseStateBase, .localTee 3,
                .localGet 0, .i32GeU] ++ [.ifElse .empty (emitPhaseSetTrap ++ [.br 2]) []]) ++
              [.localGet 3, .i32Const 4, .i32Mul, .i32Load 2 wasmMemPhaseProgBase, .localSet 4,
               .localGet 4, .call fnIdxPhaseStepOne, .drop, .br 0] := rfl
          rw [hSp]
          exact wasmEvalInsts_mono (wasmEvalInsts_append_br hApp) (by intro hc; cases hc) (by decide)
        refine ⟨kPrev, BitVec.ofNat 32 st.pc, l4, mTr, ?_, by simpa [evalPhaseStream, hStop, hOob] using hRTr, hFTr⟩
        have hBase : wasmStepInst deckWasmAst defaultF32Oracle runLTypes 84 phaseRunLoop []
            [.vI32 progLen, .vI32 maxSteps, .vI32 kBv, .vI32 l3, .vI32 l4] mem =
            .br 0 [] locs1 mTr := by
          conv => lhs; unfold phaseRunLoop; rw [wasmStepInst]
          rw [wasmEvalInsts_mono (f' := 83) hBodyBr (by intro hc; cases hc) (by decide)]
        exact wasmStepInst_mono hBase (by intro hc; cases hc) (by omega)
      · -- In-bounds step: fetch w = PROG[pc], call phase_step_one(w), recurse on k!
        have hInB : st.pc < words.length := by omega
        have hPcLt4k : st.pc < 4096 := by have := hRel.2.1; omega
        have hNotGe : ¬(progLen ≤ BitVec.ofNat 32 st.pc) := by rw [BitVec.le_def, hPcToN, hLenToN]; omega
        let w := words.getD st.pc 0#32
        let locs2 : List WasmVal := [.vI32 progLen, .vI32 maxSteps, .vI32 kPrev, .vI32 (BitVec.ofNat 32 st.pc), .vI32 w]
        have hFetch : wasmStepInst.wasmEvalInsts deckWasmAst defaultF32Oracle runLTypes 50
            [.localGet 2, .i32Eqz, .brIf 1,
             .i32Const 0, .i32Load 2 (wasmMemPhaseStateBase + 4),
             .i32Const 0, .i32Load 2 (wasmMemPhaseStateBase + 8),
             .i32Or, .brIf 1,
             .localGet 2, .i32Const 1, .i32Sub, .localSet 2,
             .i32Const 0, .i32Load 2 wasmMemPhaseStateBase, .localTee 3,
             .localGet 0, .i32GeU,
             .ifElse .empty (emitPhaseSetTrap ++ [.br 2]) [],
             .localGet 3, .i32Const 4, .i32Mul, .i32Load 2 wasmMemPhaseProgBase, .localSet 4,
             .localGet 4]
            [] [.vI32 progLen, .vI32 maxSteps, .vI32 kBv, .vI32 l3, .vI32 l4] mem =
            .ok [.vI32 w] locs2 mem := by
          let locs1 : List WasmVal := [.vI32 progLen, .vI32 maxSteps, .vI32 kPrev, .vI32 (BitVec.ofNat 32 st.pc), .vI32 l4]
          have hP4 : (BitVec.ofNat 32 st.pc * 4#32).toNat + wasmMemPhaseProgBase = wasmMemPhaseProgBase + st.pc * 4 := by
            rw [BitVec.toNat_mul, hPcToN]; have : (4#32).toNat = 4 := rfl; rw [this, Nat.mod_eq_of_lt (by omega)]; omega
          have hWR : wasmReadU32LE mem ((BitVec.ofNat 32 st.pc * 4#32).toNat + wasmMemPhaseProgBase) = some w := by
            rw [hP4]; exact hRel.2.2.2.2.2.1 st.pc hInB
          simp at hWR
          have fa : wasmStepInst.wasmEvalInsts deckWasmAst defaultF32Oracle runLTypes 10
              [.localGet 2, .i32Eqz, .brIf 1,
               .i32Const 0, .i32Load 2 (wasmMemPhaseStateBase + 4),
               .i32Const 0, .i32Load 2 (wasmMemPhaseStateBase + 8),
               .i32Or, .brIf 1]
              [] [.vI32 progLen, .vI32 maxSteps, .vI32 kBv, .vI32 l3, .vI32 l4] mem =
              .ok [] [.vI32 progLen, .vI32 maxSteps, .vI32 kBv, .vI32 l3, .vI32 l4] mem := by
            simp [wasmStepInst.wasmEvalInsts, wasmStepInst, popI32, hKNe0, hHaltR, hTrapR, hOr0]
          have fb : wasmStepInst.wasmEvalInsts deckWasmAst defaultF32Oracle runLTypes 13
              [.localGet 2, .i32Const 1, .i32Sub, .localSet 2,
               .i32Const 0, .i32Load 2 wasmMemPhaseStateBase, .localTee 3,
               .localGet 0, .i32GeU,
               .ifElse .empty (emitPhaseSetTrap ++ [.br 2]) []]
              [] [.vI32 progLen, .vI32 maxSteps, .vI32 kBv, .vI32 l3, .vI32 l4] mem =
              .ok [] locs1 mem := by
            simp [locs1, runLTypes, wasmStepInst.wasmEvalInsts, wasmStepInst, popI32, checkBlockExitExact,
              hKSub, hPcR, hNotGe, WasmVal.valType, wasmValType_beq_self, List.set]
          have fc : wasmStepInst.wasmEvalInsts deckWasmAst defaultF32Oracle runLTypes 7
              [.localGet 3, .i32Const 4, .i32Mul, .i32Load 2 wasmMemPhaseProgBase, .localSet 4, .localGet 4]
              [] locs1 mem = .ok [.vI32 w] locs2 mem := by
            simp [locs1, locs2, runLTypes, wasmStepInst.wasmEvalInsts, wasmStepInst, popI32,
              hWR, WasmVal.valType, wasmValType_beq_self, List.set]
          have fbc := wasmEvalInsts_append_ok fb fc (by intro hc; cases hc)
          exact wasmEvalInsts_mono (wasmEvalInsts_append_ok fa fbc (by intro hc; cases hc)) (by intro hc; cases hc) (by decide)
        rcases eval_call_phaseStepOne w runLTypes [] locs2 words st mem hRel hPcLt4k with ⟨m1, hStepCall, hRel1, hFr1⟩
        have hPostStep : wasmStepInst.wasmEvalInsts deckWasmAst defaultF32Oracle runLTypes 4
            [.drop, .br 0] [.vI32 0#32] locs2 m1 = .br 0 [] locs2 m1 := by
          simp [wasmStepInst.wasmEvalInsts, wasmStepInst]
        have hIter : wasmStepInst.wasmEvalInsts deckWasmAst defaultF32Oracle runLTypes 680
            phaseRunLoopBody []
            [.vI32 progLen, .vI32 maxSteps, .vI32 kBv, .vI32 l3, .vI32 l4] mem = .br 0 [] locs2 m1 := by
          have hC := wasmEvalInsts_cons_ok hStepCall hPostStep (by intro hc; cases hc)
          have hA := wasmEvalInsts_append_ok hFetch hC (by intro hc; cases hc)
          exact wasmEvalInsts_mono hA (by intro hc; cases hc) (by decide)
        rcases ih (by omega) (BitVec.ofNat 32 st.pc) w (stepPhaseWord w st) m1 hRel1 with
          ⟨r', l3', l4', m', hNext, hRel', hFr'⟩
        refine ⟨r', l3', l4', m', ?_, ?_, phaseFrame_trans hFr' hFr1⟩
        · have hF : (k + 1) * 700 + 90 = (k * 700 + 789) + 1 := by omega
          rw [hF]
          conv => lhs; unfold phaseRunLoop; rw [wasmStepInst]
          rw [wasmEvalInsts_mono (f' := k * 700 + 789) hIter (by intro hc; cases hc) (by omega)]
          exact wasmStepInst_mono hNext (by intro hc; cases hc) (by omega)
        · simpa [evalPhaseStream, hStop, hOob, w] using hRel'

theorem clause4_phaseRunRefines :
    ∀ (words : List (BitVec 32)) (st : PhaseExecState) (mem : WasmMem) (steps : BitVec 32),
      PhaseMemRel mem words st →
      ∃ fuel mem',
        evalWasmBytesCall runtimeWasmEmitterImpl.deckWasmBytes "deck_phase_run"
          [.vI32 (BitVec.ofNat 32 words.length), .vI32 steps] mem fuel =
          .ok [.vI32 (if (evalPhaseStream words steps.toNat st).halted && !(evalPhaseStream words steps.toNat st).trapped then 1#32 else 0#32)] mem' ∧
        PhaseMemRel mem' words (evalPhaseStream words steps.toNat st) ∧
        (∀ addr, addr < wasmMemPhaseReg32Base ∨ addr ≥ wasmMemPhaseStateBase + 12 →
          mem'.bytes addr = mem.bytes addr) := by
  intro words st mem steps hRel
  let progLen := BitVec.ofNat 32 words.length
  let stEnd := evalPhaseStream words steps.toNat st
  rcases deck_phase_run_loop_eval steps.toNat (BitVec.isLt steps) words steps 0#32 0#32 st mem hRel with
    ⟨r', l3', l4', m', hLoop, hRel', hFr'⟩
  have hOfToN : BitVec.ofNat 32 steps.toNat = steps :=
    BitVec.eq_of_toNat_eq (by simp)
  rw [hOfToN] at hLoop
  have hPre : wasmStepInst.wasmEvalInsts deckWasmAst defaultF32Oracle runLTypes 6
      [.localGet 1, .localSet 2] []
      [.vI32 progLen, .vI32 steps, .vI32 0#32, .vI32 0#32, .vI32 0#32] mem =
      .ok [] [.vI32 progLen, .vI32 steps, .vI32 steps, .vI32 0#32, .vI32 0#32] mem := by
    simp [runLTypes, wasmStepInst.wasmEvalInsts, wasmStepInst, WasmVal.valType, wasmValType_beq_self, List.set]
  have hBlk : wasmStepInst.wasmEvalInsts deckWasmAst defaultF32Oracle runLTypes (steps.toNat * 700 + 94)
      [.block .empty [phaseRunLoop]] []
      [.vI32 progLen, .vI32 steps, .vI32 steps, .vI32 0#32, .vI32 0#32] mem =
      .ok [] [.vI32 progLen, .vI32 steps, .vI32 r', .vI32 l3', .vI32 l4'] m' := by
    have hF : steps.toNat * 700 + 94 = (steps.toNat * 700 + 93) + 1 := rfl
    have hF2 : steps.toNat * 700 + 93 = (steps.toNat * 700 + 92) + 1 := rfl
    have hF3 : steps.toNat * 700 + 92 = (steps.toNat * 700 + 91) + 1 := rfl
    have hLoop' := wasmStepInst_mono (f' := steps.toNat * 700 + 91) hLoop (by intro hc; cases hc) (by omega)
    rw [hF, wasmStepInst.wasmEvalInsts.eq_def]; dsimp only
    rw [hF2, wasmStepInst.eq_def]; dsimp only
    rw [hF3, wasmStepInst.wasmEvalInsts.eq_def]; dsimp only
    rw [hLoop']; rfl
  let retVal : BitVec 32 := if stEnd.halted && !stEnd.trapped then 1#32 else 0#32
  have hPost : wasmStepInst.wasmEvalInsts deckWasmAst defaultF32Oracle runLTypes 20
      [.i32Const 0, .i32Load 2 (wasmMemPhaseStateBase + 4), .i32Const 0, .i32Ne,
       .i32Const 0, .i32Load 2 (wasmMemPhaseStateBase + 8), .i32Eqz, .i32And] []
      [.vI32 progLen, .vI32 steps, .vI32 r', .vI32 l3', .vI32 l4'] m' =
      .ok [.vI32 retVal] [.vI32 progLen, .vI32 steps, .vI32 r', .vI32 l3', .vI32 l4'] m' := by
    have hH : wasmReadU32LE m' (wasmMemPhaseStateBase + 4) = some (if stEnd.halted then 1#32 else 0#32) :=
      hRel'.2.2.2.2.2.2.2.2.2.1
    have hT : wasmReadU32LE m' (wasmMemPhaseStateBase + 8) = some (if stEnd.trapped then 1#32 else 0#32) :=
      hRel'.2.2.2.2.2.2.2.2.2.2
    dsimp only [retVal]
    cases h1 : stEnd.halted <;> cases h2 : stEnd.trapped <;>
      simp [h1, h2, wasmStepInst.wasmEvalInsts, wasmStepInst, popI32, hH, hT]
  have h23 := wasmEvalInsts_append_ok hBlk hPost (by intro hc; cases hc)
  have h123 := wasmEvalInsts_append_ok hPre h23 (by intro hc; cases hc)
  have hBodyEq : phaseRunFunc.body =
      [.localGet 1, .localSet 2] ++ ([.block .empty [phaseRunLoop]] ++
      [.i32Const 0, .i32Load 2 (wasmMemPhaseStateBase + 4), .i32Const 0, .i32Ne,
       .i32Const 0, .i32Load 2 (wasmMemPhaseStateBase + 8), .i32Eqz, .i32And]) := rfl
  refine ⟨steps.toNat * 700 + 130, m', ?_, hRel', hFr'⟩
  change evalWasmBytesCall emitDeckWasmBytes "deck_phase_run" [.vI32 progLen, .vI32 steps] mem _ = _
  rw [evalWasmBytesCall_deck]
  unfold evalWasmCall
  have hE : findExportFunc deckWasmAst "deck_phase_run" = some 23 := by decide
  rw [hE]
  have hFn : deckWasmAst.funcs[23]? = some phaseRunFunc := rfl
  have hFt : deckWasmAst.types[2]? = some { params := [.i32, .i32], results := [.i32] } := rfl
  have hTi : phaseRunFunc.typeIdx = 2 := rfl
  have hLoc : phaseRunFunc.locals = [.i32, .i32, .i32] := rfl
  simp only [hFn, hTi, hFt, checkValTypes, WasmVal.valType, wasmValType_beq_self, Bool.and_true,
    Bool.not_true, Bool.false_eq_true, ↓reduceIte, hLoc, List.cons_append, List.nil_append,
    List.map_cons, List.map_nil, WasmValType.zeroVal]
  have hAll := wasmEvalInsts_mono (f' := steps.toNat * 700 + 130) h123 (by intro hc; cases hc) (by simp; omega)
  unfold runLTypes at hAll
  rw [hBodyEq, hAll]; rfl

end Wrela.Proof.WasmSemanticsPhase
