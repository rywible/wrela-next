/-
Stage D WASM Runtime Proofs for Transactional Rollback (`deck_sim_write32` logged & overflow,
`deck_sim_mark`, `deck_sim_rewind`) and Clean Re-Initialization (`deck_init` after dirty ops)
— Clauses 3, 7, & 7b of `VerifiedWasmSemantics` (`Wrela.Proof.WasmSemanticsRollback`).

Zero `sorry`, zero custom axioms, zero `Lean.*`/`Mathlib.*` imports, zero wildcards.
-/

import Wrela.Spec.WasmSemantics
import Wrela.Impl.Deck.EmitWasm
import Wrela.Proof.WasmSemanticsCodec
import Wrela.Proof.WasmSemanticsCore
import Wrela.Proof.WasmSemanticsSim
import Wrela.Proof.WasmSemanticsTick

namespace Wrela.Proof.WasmSemanticsRollback

open Wrela.Spec.WasmSemantics
open Wrela.Impl.Deck.EmitWasm
open Wrela.Proof.WasmSemanticsCodec
open Wrela.Proof.WasmSemanticsCore
open Wrela.Proof.WasmSemanticsSim
open Wrela.Proof.WasmSemanticsTick

private theorem wasmReadU32LE_exists (m : WasmMem) (addr : Nat) (h : addr + 4 ≤ wasmMemByteSize m) :
    ∃ v, wasmReadU32LE m addr = some v := by
  unfold wasmReadU32LE; simp [h]

private theorem wasmReadU64LE_exists (m : WasmMem) (addr : Nat) (h : addr + 8 ≤ wasmMemByteSize m) :
    ∃ v, wasmReadU64LE m addr = some v := by
  unfold wasmReadU64LE
  rcases wasmReadU32LE_exists m addr (by omega) with ⟨lo, hlo⟩
  rcases wasmReadU32LE_exists m (addr + 4) (by omega) with ⟨hi, hhi⟩
  exact ⟨BitVec.setWidth 64 lo ||| BitVec.setWidth 64 hi <<< 32, by simp [h, hlo, hhi]⟩

private def rewindOuterIf : WasmInst :=
  match deckSimRewindFunc.body[4]? with | some i => i | none => .nop

private def rewindElseBody : List WasmInst :=
  match rewindOuterIf with | .ifElse _ _ eb => eb | _ => []

private def rewindInnerIf : WasmInst :=
  match rewindElseBody[26]? with | some i => i | none => .nop

private def rewindOvThenBody : List WasmInst :=
  match rewindInnerIf with | .ifElse _ tb _ => tb | _ => []

-- ============================================================================
-- Section 1: `deck_sim_write32` at `markDepth > 0` (Logged & Overflow Paths)
-- ============================================================================

/-- `deck_sim_write32` body evaluation when `depth ≠ 0` and `uTop < 14336`:
    appends `(mOff, oldVal)` at `UNDO_RING[uTop]`, increments `undoTop`, and runs `write32TailInsts`. -/
theorem deck_sim_write32_logged_body (off val oldVal uTop depth : BitVec 32)
    (hLo hHi : BitVec 64) (mem : WasmMem)
    (hP : mem.pages = 16)
    (hOld : wasmReadU32LE mem ((off &&& 0xFFFC#32).toNat + memSimBase) = some oldVal)
    (hD : wasmReadU32LE mem 4 = some depth) (hDNe : depth ≠ 0#32)
    (hUT : wasmReadU32LE mem 0 = some uTop) (hUTLt : uTop.toNat < memUndoRingCap)
    (hRlo : wasmReadU64LE mem 8 = some hLo)
    (hRhi : wasmReadU64LE mem 16 = some hHi) :
    let mOff := off &&& 0xFFFC#32
    let uAddr := uTop.toNat * 8 + memUndoRingBase
    let newLo := hLo ^^^ (phiLoSpec mOff oldVal ^^^ phiLoSpec mOff val)
    let newHi := hHi ^^^ (phiHiSpec mOff oldVal ^^^ phiHiSpec mOff val)
    ∃ mOut,
      wasmStepInst.wasmEvalInsts deckWasmAst defaultF32Oracle
        [.i32, .i32, .i32, .i32, .i32, .i32] 320 deckSimWrite32Func.body []
        [.vI32 off, .vI32 val, .vI32 0#32, .vI32 0#32, .vI32 0#32, .vI32 0#32] mem =
        .ok [.vI32 mOff] [.vI32 off, .vI32 val, .vI32 mOff, .vI32 oldVal, .vI32 uTop, .vI32 depth] mOut ∧
      mOut.pages = 16 ∧
      wasmReadU32LE mOut 0 = some (uTop + 1#32) ∧
      wasmReadU32LE mOut uAddr = some mOff ∧
      wasmReadU32LE mOut (uAddr + 4) = some oldVal ∧
      wasmReadU32LE mOut (mOff.toNat + memSimBase) = some val ∧
      wasmReadU64LE mOut 8 = some newLo ∧
      wasmReadU64LE mOut 16 = some newHi ∧
      (∀ addr,
        (4 ≤ addr) →
        (addr < 8 ∨ 24 ≤ addr) →
        (addr < memGateBmBase ∨ memGateBmBase + 4096 ≤ addr) →
        (addr < uAddr ∨ uAddr + 8 ≤ addr) →
        (addr < mOff.toNat + memSimBase ∨ mOff.toNat + memSimBase + 4 ≤ addr) →
        mOut.bytes addr = mem.bytes addr) := by
  dsimp only
  let mOff := off &&& 0xFFFC#32
  let uAddr := uTop.toNat * 8 + memUndoRingBase
  have hBnd := masked_off_bounds off
  have hBndM : mOff.toNat ≤ 65532 ∧ mOff.toNat % 4 = 0 ∧ ((mOff >>> 6) * 4#32).toNat + 4 ≤ 4096 := hBnd
  have hSz : ∀ m : WasmMem, m.pages = 16 → wasmMemByteSize m = 1048576 := fun m hm => by
    unfold wasmMemByteSize; rw [hm]
  have hU8 : (uTop * 8#32).toNat = uTop.toNat * 8 := by
    rw [BitVec.toNat_mul]; have h8 : (8#32).toNat = 8 := rfl
    unfold memUndoRingCap at hUTLt; rw [h8, Nat.mod_eq_of_lt (by omega)]
  have hCapLt : uTop < BitVec.ofNat 32 memUndoRingCap := by
    rw [BitVec.lt_def, BitVec.toNat_ofNat]
    unfold memUndoRingCap at hUTLt ⊢; omega
  rcases wasmWriteU32LE_exists mem uAddr mOff
      (by rw [hSz mem hP]; unfold memUndoRingCap at hUTLt; unfold uAddr memUndoRingBase; omega) with ⟨mu1, hmu1⟩
  have hpu1 : mu1.pages = 16 := (wasmWriteU32LE_pages hmu1).trans hP
  rcases wasmWriteU32LE_exists mu1 (uAddr + 4) oldVal
      (by rw [hSz mu1 hpu1]; unfold memUndoRingCap at hUTLt; unfold uAddr memUndoRingBase; omega) with ⟨mu2, hmu2⟩
  have hpu2 : mu2.pages = 16 := (wasmWriteU32LE_pages hmu2).trans hpu1
  rcases wasmWriteU32LE_exists mu2 0 (uTop + 1#32) (by rw [hSz mu2 hpu2]; omega) with ⟨mu3, hmu3⟩
  have hpu3 : mu3.pages = 16 := (wasmWriteU32LE_pages hmu3).trans hpu2
  have hRlo3 : wasmReadU64LE mu3 8 = some hLo := by
    rw [wasmReadU64LE_writeU32LE_disjoint hmu3 (Or.inr (by omega)),
        wasmReadU64LE_writeU32LE_disjoint hmu2 (Or.inl (by unfold uAddr memUndoRingBase; omega)),
        wasmReadU64LE_writeU32LE_disjoint hmu1 (Or.inl (by unfold uAddr memUndoRingBase; omega)), hRlo]
  have hRhi3 : wasmReadU64LE mu3 16 = some hHi := by
    rw [wasmReadU64LE_writeU32LE_disjoint hmu3 (Or.inr (by omega)),
        wasmReadU64LE_writeU32LE_disjoint hmu2 (Or.inl (by unfold uAddr memUndoRingBase; omega)),
        wasmReadU64LE_writeU32LE_disjoint hmu1 (Or.inl (by unfold uAddr memUndoRingBase; omega)), hRhi]
  have hPre : wasmStepInst.wasmEvalInsts deckWasmAst defaultF32Oracle
      [.i32, .i32, .i32, .i32, .i32, .i32] 40 (deckSimWrite32Func.body.take 10) []
      [.vI32 off, .vI32 val, .vI32 0#32, .vI32 0#32, .vI32 0#32, .vI32 0#32] mem =
      .ok [] [.vI32 off, .vI32 val, .vI32 mOff, .vI32 oldVal, .vI32 uTop, .vI32 depth] mu3 := by
    have hOld' := hOld; simp at hOld'
    have hmu1' : wasmWriteU32LE mem ((uTop * 8#32).toNat + memUndoRingBase) mOff = some mu1 := by
      rw [hU8]; exact hmu1
    have hmu2' : wasmWriteU32LE mu1 ((uTop * 8#32).toNat + (memUndoRingBase + 4)) oldVal = some mu2 := by
      rw [hU8, ← Nat.add_assoc]; exact hmu2
    simp at hmu1' hmu2'
    have hDNeB : (depth != 0#32) = true := bne_iff_ne.mpr hDNe
    simp [deckSimWrite32Func, List.take, wasmStepInst.wasmEvalInsts, wasmStepInst,
      popI32, hOld', hD, hDNeB, hUT, hCapLt, hmu1', hmu2', hmu3, mOff,
      WasmVal.valType, wasmValType_beq_self, List.set, checkBlockExitExact]
  rcases write32_tail_eval off val oldVal uTop depth hLo hHi mu3 hpu3 hRlo3 hRhi3 with
    ⟨m1, m2, m3, m4, hm1, hm2, hm3, hm4, hTail⟩
  have hSplit : deckSimWrite32Func.body = deckSimWrite32Func.body.take 10 ++ write32TailInsts := rfl
  have hAll := wasmEvalInsts_append_ok hPre hTail (by intro hc; cases hc)
  have hMon : wasmStepInst.wasmEvalInsts deckWasmAst defaultF32Oracle
      [.i32, .i32, .i32, .i32, .i32, .i32] 320 deckSimWrite32Func.body []
      [.vI32 off, .vI32 val, .vI32 0#32, .vI32 0#32, .vI32 0#32, .vI32 0#32] mem =
      .ok [.vI32 mOff] [.vI32 off, .vI32 val, .vI32 mOff, .vI32 oldVal, .vI32 uTop, .vI32 depth] m4 := by
    rw [hSplit]
    exact wasmEvalInsts_mono hAll (by intro hc; cases hc) (by decide)
  have hP4 : m4.pages = 16 :=
    (wasmWriteU64LE_pages hm4).trans ((wasmWriteU64LE_pages hm3).trans
      ((wasmWriteU32LE_pages hm2).trans ((wasmWriteU32LE_pages hm1).trans hpu3)))
  refine ⟨m4, hMon, hP4, ?_, ?_, ?_, ?_, ?_, wasmReadU64LE_writeU64LE_same hm4, ?_⟩
  · rw [wasmReadU32LE_writeU64LE_disjoint hm4 (Or.inl (by omega)),
        wasmReadU32LE_writeU64LE_disjoint hm3 (Or.inl (by omega)),
        wasmReadU32LE_writeU32LE_disjoint hm2 (Or.inl (by unfold memSimBase; omega)),
        wasmReadU32LE_writeU32LE_disjoint hm1 (Or.inl (by unfold memGateBmBase; omega))]
    exact wasmReadU32LE_writeU32LE_same hmu3
  · rw [wasmReadU32LE_writeU64LE_disjoint hm4 (Or.inr (by unfold memUndoRingBase; omega)),
        wasmReadU32LE_writeU64LE_disjoint hm3 (Or.inr (by unfold memUndoRingBase; omega)),
        wasmReadU32LE_writeU32LE_disjoint hm2 (Or.inl (by unfold memUndoRingCap at hUTLt; unfold memUndoRingBase memSimBase; omega)),
        wasmReadU32LE_writeU32LE_disjoint hm1 (Or.inr (by unfold memUndoRingBase memGateBmBase; omega)),
        wasmReadU32LE_writeU32LE_disjoint hmu3 (Or.inr (by unfold memUndoRingBase; omega)),
        wasmReadU32LE_writeU32LE_disjoint hmu2 (Or.inl (by omega))]
    exact wasmReadU32LE_writeU32LE_same hmu1
  · rw [wasmReadU32LE_writeU64LE_disjoint hm4 (Or.inr (by unfold memUndoRingBase; omega)),
        wasmReadU32LE_writeU64LE_disjoint hm3 (Or.inr (by unfold memUndoRingBase; omega)),
        wasmReadU32LE_writeU32LE_disjoint hm2 (Or.inl (by unfold memUndoRingCap at hUTLt; unfold memUndoRingBase memSimBase; omega)),
        wasmReadU32LE_writeU32LE_disjoint hm1 (Or.inr (by unfold memUndoRingBase memGateBmBase; omega)),
        wasmReadU32LE_writeU32LE_disjoint hmu3 (Or.inr (by unfold memUndoRingBase; omega))]
    exact wasmReadU32LE_writeU32LE_same hmu2
  · rw [wasmReadU32LE_writeU64LE_disjoint hm4 (Or.inr (by unfold memSimBase; omega)),
        wasmReadU32LE_writeU64LE_disjoint hm3 (Or.inr (by unfold memSimBase; omega))]
    exact wasmReadU32LE_writeU32LE_same hm2
  · rw [wasmReadU64LE_writeU64LE_disjoint hm4 (Or.inl (by omega))]
    exact wasmReadU64LE_writeU64LE_same hm3
  · intro addr h0 hH hG hU hS
    rw [wasmWriteU64LE_bytes_ne hm4 (by omega),
        wasmWriteU64LE_bytes_ne hm3 (by omega),
        wasmWriteU32LE_bytes_ne hm2 hS,
        wasmWriteU32LE_bytes_ne hm1 (Or.imp (fun h => by omega) (fun h => by omega) hG),
        wasmWriteU32LE_bytes_ne hmu3 (Or.inr h0),
        wasmWriteU32LE_bytes_ne hmu2 (by omega),
        wasmWriteU32LE_bytes_ne hmu1 (by omega)]

theorem deck_sim_write32_logged (off val oldVal uTop depth : BitVec 32)
    (hLo hHi : BitVec 64) (mem : WasmMem)
    (hP : mem.pages = 16)
    (hOld : wasmReadU32LE mem ((off &&& 0xFFFC#32).toNat + memSimBase) = some oldVal)
    (hD : wasmReadU32LE mem 4 = some depth) (hDNe : depth ≠ 0#32)
    (hUT : wasmReadU32LE mem 0 = some uTop) (hUTLt : uTop.toNat < memUndoRingCap)
    (hRlo : wasmReadU64LE mem 8 = some hLo)
    (hRhi : wasmReadU64LE mem 16 = some hHi) :
    let mOff := off &&& 0xFFFC#32
    let uAddr := uTop.toNat * 8 + memUndoRingBase
    let newLo := hLo ^^^ (phiLoSpec mOff oldVal ^^^ phiLoSpec mOff val)
    let newHi := hHi ^^^ (phiHiSpec mOff oldVal ^^^ phiHiSpec mOff val)
    ∃ mOut,
      evalWasmBytesCall emitDeckWasmBytes "deck_sim_write32" [.vI32 off, .vI32 val] mem 320 =
        .ok [.vI32 mOff] mOut ∧
      mOut.pages = 16 ∧
      wasmReadU32LE mOut 0 = some (uTop + 1#32) ∧
      wasmReadU32LE mOut uAddr = some mOff ∧
      wasmReadU32LE mOut (uAddr + 4) = some oldVal ∧
      wasmReadU32LE mOut (mOff.toNat + memSimBase) = some val ∧
      wasmReadU64LE mOut 8 = some newLo ∧
      wasmReadU64LE mOut 16 = some newHi ∧
      (∀ addr,
        (4 ≤ addr) →
        (addr < 8 ∨ 24 ≤ addr) →
        (addr < memGateBmBase ∨ memGateBmBase + 4096 ≤ addr) →
        (addr < uAddr ∨ uAddr + 8 ≤ addr) →
        (addr < mOff.toNat + memSimBase ∨ mOff.toNat + memSimBase + 4 ≤ addr) →
        mOut.bytes addr = mem.bytes addr) := by
  dsimp only
  rcases deck_sim_write32_logged_body off val oldVal uTop depth hLo hHi mem hP hOld hD hDNe hUT hUTLt hRlo hRhi with
    ⟨mOut, hBody, hPOut, h0, hU0, hU4, hSim, hLo', hHi', hFr⟩
  refine ⟨mOut, ?_, hPOut, h0, hU0, hU4, hSim, hLo', hHi', hFr⟩
  rw [evalWasmBytesCall_deck]
  unfold evalWasmCall
  have hE : findExportFunc deckWasmAst "deck_sim_write32" = some 2 := by decide
  rw [hE]
  have hFn : deckWasmAst.funcs[2]? = some deckSimWrite32Func := rfl
  have hFt : deckWasmAst.types[2]? = some { params := [.i32, .i32], results := [.i32] } := rfl
  have hTi : deckSimWrite32Func.typeIdx = 2 := rfl
  have hLoc : deckSimWrite32Func.locals = [.i32, .i32, .i32, .i32] := rfl
  simp only [hFn, hTi, hFt, checkValTypes, WasmVal.valType, wasmValType_beq_self, Bool.and_true,
    Bool.not_true, Bool.false_eq_true, ↓reduceIte, hLoc, List.cons_append, List.nil_append,
    List.map_cons, List.map_nil, WasmValType.zeroVal]
  rw [hBody]; rfl

/-- `deck_sim_write32` when `depth ≠ 0`, `uTop ≥ memUndoRingCap`, and `snapSaved == 0`:
    records `snapSaved := depth`, does NOT touch `UNDO_RING`, and executes `write32TailInsts`. -/
theorem deck_sim_write32_overflow (off val oldVal uTop depth : BitVec 32)
    (hLo hHi : BitVec 64) (mem : WasmMem)
    (hP : mem.pages = 16)
    (hOld : wasmReadU32LE mem ((off &&& 0xFFFC#32).toNat + memSimBase) = some oldVal)
    (hD : wasmReadU32LE mem 4 = some depth) (hDNe : depth ≠ 0#32)
    (hUT : wasmReadU32LE mem 0 = some uTop) (hUTGe : memUndoRingCap ≤ uTop.toNat)
    (hSnap0 : wasmReadU32LE mem 36 = some 0#32)
    (hRlo : wasmReadU64LE mem 8 = some hLo)
    (hRhi : wasmReadU64LE mem 16 = some hHi) :
    let mOff := off &&& 0xFFFC#32
    let newLo := hLo ^^^ (phiLoSpec mOff oldVal ^^^ phiLoSpec mOff val)
    let newHi := hHi ^^^ (phiHiSpec mOff oldVal ^^^ phiHiSpec mOff val)
    ∃ mOut,
      evalWasmBytesCall emitDeckWasmBytes "deck_sim_write32" [.vI32 off, .vI32 val] mem 320 =
        .ok [.vI32 mOff] mOut ∧
      mOut.pages = 16 ∧
      wasmReadU32LE mOut 36 = some depth ∧
      wasmReadU32LE mOut (mOff.toNat + memSimBase) = some val ∧
      wasmReadU64LE mOut 8 = some newLo ∧
      wasmReadU64LE mOut 16 = some newHi ∧
      (∀ addr,
        (addr < 8 ∨ 24 ≤ addr) →
        (addr < 36 ∨ 40 ≤ addr) →
        (addr < memGateBmBase ∨ memGateBmBase + 4096 ≤ addr) →
        (addr < mOff.toNat + memSimBase ∨ mOff.toNat + memSimBase + 4 ≤ addr) →
        mOut.bytes addr = mem.bytes addr) := by
  dsimp only
  let mOff := off &&& 0xFFFC#32
  have hBnd := masked_off_bounds off
  have hBndM : mOff.toNat ≤ 65532 ∧ mOff.toNat % 4 = 0 ∧ ((mOff >>> 6) * 4#32).toNat + 4 ≤ 4096 := hBnd
  have hSz : ∀ m : WasmMem, m.pages = 16 → wasmMemByteSize m = 1048576 := fun m hm => by
    unfold wasmMemByteSize; rw [hm]
  have hCapNotLt : ¬(uTop < BitVec.ofNat 32 memUndoRingCap) := by
    rw [BitVec.lt_def, BitVec.toNat_ofNat]
    unfold memUndoRingCap at hUTGe ⊢; omega
  rcases wasmWriteU32LE_exists mem 36 depth (by rw [hSz mem hP]; omega) with ⟨ms, hms⟩
  have hps : ms.pages = 16 := (wasmWriteU32LE_pages hms).trans hP
  have hRloS : wasmReadU64LE ms 8 = some hLo := by
    rw [wasmReadU64LE_writeU32LE_disjoint hms (Or.inl (by omega)), hRlo]
  have hRhiS : wasmReadU64LE ms 16 = some hHi := by
    rw [wasmReadU64LE_writeU32LE_disjoint hms (Or.inl (by omega)), hRhi]
  have hPre : wasmStepInst.wasmEvalInsts deckWasmAst defaultF32Oracle
      [.i32, .i32, .i32, .i32, .i32, .i32] 40 (deckSimWrite32Func.body.take 10) []
      [.vI32 off, .vI32 val, .vI32 0#32, .vI32 0#32, .vI32 0#32, .vI32 0#32] mem =
      .ok [] [.vI32 off, .vI32 val, .vI32 mOff, .vI32 oldVal, .vI32 uTop, .vI32 depth] ms := by
    have hOld' := hOld; simp at hOld'
    have hDNeB : (depth != 0#32) = true := bne_iff_ne.mpr hDNe
    simp [deckSimWrite32Func, List.take, wasmStepInst.wasmEvalInsts, wasmStepInst,
      popI32, hOld', hD, hDNeB, hUT, hCapNotLt, hSnap0, hms, mOff,
      WasmVal.valType, wasmValType_beq_self, List.set, checkBlockExitExact]
  rcases write32_tail_eval off val oldVal uTop depth hLo hHi ms hps hRloS hRhiS with
    ⟨m1, m2, m3, m4, hm1, hm2, hm3, hm4, hTail⟩
  have hSplit : deckSimWrite32Func.body = deckSimWrite32Func.body.take 10 ++ write32TailInsts := rfl
  have hAll := wasmEvalInsts_append_ok hPre hTail (by intro hc; cases hc)
  have hMon : wasmStepInst.wasmEvalInsts deckWasmAst defaultF32Oracle
      [.i32, .i32, .i32, .i32, .i32, .i32] 320 deckSimWrite32Func.body []
      [.vI32 off, .vI32 val, .vI32 0#32, .vI32 0#32, .vI32 0#32, .vI32 0#32] mem =
      .ok [.vI32 mOff] [.vI32 off, .vI32 val, .vI32 mOff, .vI32 oldVal, .vI32 uTop, .vI32 depth] m4 := by
    rw [hSplit]; exact wasmEvalInsts_mono hAll (by intro hc; cases hc) (by decide)
  have hP4 : m4.pages = 16 :=
    (wasmWriteU64LE_pages hm4).trans ((wasmWriteU64LE_pages hm3).trans
      ((wasmWriteU32LE_pages hm2).trans ((wasmWriteU32LE_pages hm1).trans hps)))
  refine ⟨m4, ?_, hP4, ?_, ?_, ?_, wasmReadU64LE_writeU64LE_same hm4, ?_⟩
  · rw [evalWasmBytesCall_deck]
    unfold evalWasmCall
    have hE : findExportFunc deckWasmAst "deck_sim_write32" = some 2 := by decide
    rw [hE]
    have hFn : deckWasmAst.funcs[2]? = some deckSimWrite32Func := rfl
    have hFt : deckWasmAst.types[2]? = some { params := [.i32, .i32], results := [.i32] } := rfl
    have hTi : deckSimWrite32Func.typeIdx = 2 := rfl
    have hLoc : deckSimWrite32Func.locals = [.i32, .i32, .i32, .i32] := rfl
    simp only [hFn, hTi, hFt, checkValTypes, WasmVal.valType, wasmValType_beq_self, Bool.and_true,
      Bool.not_true, Bool.false_eq_true, ↓reduceIte, hLoc, List.cons_append, List.nil_append,
      List.map_cons, List.map_nil, WasmValType.zeroVal]
    rw [hMon]; rfl
  · rw [wasmReadU32LE_writeU64LE_disjoint hm4 (Or.inr (by omega)),
        wasmReadU32LE_writeU64LE_disjoint hm3 (Or.inr (by omega)),
        wasmReadU32LE_writeU32LE_disjoint hm2 (Or.inl (by unfold memSimBase; omega)),
        wasmReadU32LE_writeU32LE_disjoint hm1 (Or.inl (by unfold memGateBmBase; omega))]
    exact wasmReadU32LE_writeU32LE_same hms
  · rw [wasmReadU32LE_writeU64LE_disjoint hm4 (Or.inr (by unfold memSimBase; omega)),
        wasmReadU32LE_writeU64LE_disjoint hm3 (Or.inr (by unfold memSimBase; omega))]
    exact wasmReadU32LE_writeU32LE_same hm2
  · rw [wasmReadU64LE_writeU64LE_disjoint hm4 (Or.inl (by omega))]
    exact wasmReadU64LE_writeU64LE_same hm3
  · intro addr hH h36 hG hS
    rw [wasmWriteU64LE_bytes_ne hm4 (by omega),
        wasmWriteU64LE_bytes_ne hm3 (by omega),
        wasmWriteU32LE_bytes_ne hm2 hS,
        wasmWriteU32LE_bytes_ne hm1 (Or.imp (fun h => by omega) (fun h => by omega) hG),
        wasmWriteU32LE_bytes_ne hms h36]

-- ============================================================================
-- Section 2: `deck_sim_mark` (Bitmap Clear + 64 KiB Snapshot Copy + Depth Cap)
-- ============================================================================

private def markClearLoop : WasmInst :=
  .loop .empty [
    .localGet 1, .i32Const 4096, .i32GeU, .brIf 1,
    .localGet 1, .i32Const 0, .i32Store 2 memGateBmBase,
    .localGet 1, .i32Const 4, .i32Add, .localSet 1,
    .br 0
  ]

private theorem mark_clear_loop_eval (rem : Nat) (hRem : rem ≤ 1024)
    (l0 l2 : BitVec 32) (mem : WasmMem) (hP : mem.pages = 16) :
    let i0 := BitVec.ofNat 32 ((1024 - rem) * 4)
    ∃ m',
      wasmStepInst deckWasmAst defaultF32Oracle [.i32, .i32, .i32] (rem * 20 + 16)
        markClearLoop [] [.vI32 l0, .vI32 i0, .vI32 l2] mem =
        .br 0 [] [.vI32 l0, .vI32 4096#32, .vI32 l2] m' ∧
      m'.pages = 16 ∧
      (∀ addr, (addr < memGateBmBase + (1024 - rem) * 4 ∨ memGateBmBase + 4096 ≤ addr) →
        m'.bytes addr = mem.bytes addr) := by
  induction rem generalizing mem with
  | zero =>
    refine ⟨mem, ?_, hP, fun _ _ => rfl⟩
    unfold markClearLoop; rw [wasmStepInst]
    simp [wasmStepInst.wasmEvalInsts, wasmStepInst, popI32]
  | succ k ih =>
    let idx := (1024 - (k + 1)) * 4
    have hIdxLt : idx < 4096 := by omega
    have hSz : wasmMemByteSize mem = 1048576 := by unfold wasmMemByteSize; rw [hP]
    rcases wasmWriteU32LE_exists mem (idx + memGateBmBase) 0#32
        (by rw [hSz]; unfold memGateBmBase; omega) with ⟨m1, hm1⟩
    have hp1 : m1.pages = 16 := (wasmWriteU32LE_pages hm1).trans hP
    rcases ih (by omega) m1 hp1 with ⟨m', hNext, hPm', hFrame⟩
    have hGeF : ¬(4096 ≤ idx % 4294967296) := by omega
    have hAddrEq : (BitVec.ofNat 32 idx).toNat + memGateBmBase = idx + memGateBmBase := by
      simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : idx < 4294967296)]
    have hNextIdx : BitVec.ofNat 32 idx + 4#32 = BitVec.ofNat 32 ((1024 - k) * 4) := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_add]; change ((BitVec.ofNat 32 idx).toNat + 4) % 4294967296 = (BitVec.ofNat 32 ((1024 - k) * 4)).toNat
      simp [BitVec.toNat_ofNat]; omega
    have hm1' : wasmWriteU32LE mem (idx % 4294967296 + memGateBmBase) 0#32 = some m1 := by
      rw [Nat.mod_eq_of_lt (by omega)]; exact hm1
    have hStep : wasmStepInst.wasmEvalInsts deckWasmAst defaultF32Oracle [.i32, .i32, .i32] ((k + 1) * 20 + 15)
        [.localGet 1, .i32Const 4096, .i32GeU, .brIf 1,
         .localGet 1, .i32Const 0, .i32Store 2 memGateBmBase,
         .localGet 1, .i32Const 4, .i32Add, .localSet 1, .br 0]
        [] [.vI32 l0, .vI32 (BitVec.ofNat 32 idx), .vI32 l2] mem =
        .br 0 [] [.vI32 l0, .vI32 (BitVec.ofNat 32 ((1024 - k) * 4)), .vI32 l2] m1 := by
      have hFuel : (k + 1) * 20 + 15 = ((k * 20 + 23) + 12) := by omega
      rw [hFuel]
      simp [wasmStepInst.wasmEvalInsts, wasmStepInst, popI32, hGeF, hm1', hNextIdx,
        WasmVal.valType, wasmValType_beq_self, List.set]
    have hLoop : wasmStepInst deckWasmAst defaultF32Oracle [.i32, .i32, .i32] ((k + 1) * 20 + 16)
        markClearLoop [] [.vI32 l0, .vI32 (BitVec.ofNat 32 idx), .vI32 l2] mem =
        .br 0 [] [.vI32 l0, .vI32 4096#32, .vI32 l2] m' := by
      conv => lhs; unfold markClearLoop; rw [wasmStepInst]
      rw [hStep]
      exact wasmStepInst_mono hNext (by intro hc; cases hc) (by omega)
    refine ⟨m', hLoop, hPm', ?_⟩
    intro addr hOut
    rw [hFrame addr (by omega)]
    exact wasmWriteU32LE_bytes_ne hm1 (by omega)

private def markSnapCopyLoop : WasmInst :=
  .loop .empty [
    .localGet 1, .i32Const 65536, .i32GeU, .brIf 1,
    .localGet 2, .localGet 1, .i32Add,
    .localGet 1, .i32Load 2 memSimBase, .i32Store 2 0,
    .localGet 1, .i32Const 4, .i32Add, .localSet 1,
    .br 0
  ]

private theorem mark_snap_copy_loop_eval (rem : Nat) (hRem : rem ≤ 16384)
    (l0 : BitVec 32) (snapBase : Nat)
    (hSnapLo : memSimBase + 65536 ≤ snapBase) (hSnapHi : snapBase + 65536 ≤ 1048576)
    (mem : WasmMem) (hP : mem.pages = 16) :
    let i0 := BitVec.ofNat 32 ((16384 - rem) * 4)
    let sb := BitVec.ofNat 32 snapBase
    ∃ m',
      wasmStepInst deckWasmAst defaultF32Oracle [.i32, .i32, .i32] (rem * 20 + 16)
        markSnapCopyLoop [] [.vI32 l0, .vI32 i0, .vI32 sb] mem =
        .br 0 [] [.vI32 l0, .vI32 65536#32, .vI32 sb] m' ∧
      m'.pages = 16 ∧
      (∀ addr, (addr < snapBase + (16384 - rem) * 4 ∨ snapBase + 65536 ≤ addr) →
        m'.bytes addr = mem.bytes addr) ∧
      (∀ k, 16384 - rem ≤ k → k < 16384 →
        wasmReadU32LE m' (snapBase + k * 4) = wasmReadU32LE mem (memSimBase + k * 4)) := by
  induction rem generalizing mem with
  | zero =>
    refine ⟨mem, ?_, hP, fun _ _ => rfl, fun k h1 h2 => by omega⟩
    unfold markSnapCopyLoop; rw [wasmStepInst]
    simp [wasmStepInst.wasmEvalInsts, wasmStepInst, popI32]
  | succ k ih =>
    let idx := (16384 - (k + 1)) * 4
    have hIdxLt : idx < 65536 := by omega
    have hSz : wasmMemByteSize mem = 1048576 := by unfold wasmMemByteSize; rw [hP]
    rcases wasmReadU32LE_exists mem (idx + memSimBase) (by rw [hSz]; unfold memSimBase; omega) with ⟨v, hv⟩
    rcases wasmWriteU32LE_exists mem (snapBase + idx) v (by rw [hSz]; omega) with ⟨m1, hm1⟩
    have hp1 : m1.pages = 16 := (wasmWriteU32LE_pages hm1).trans hP
    rcases ih (by omega) m1 hp1 with ⟨m', hNext, hPm', hFrame, hCopied⟩
    have hGeF : ¬(65536 ≤ idx % 4294967296) := by omega
    have hAddDst : (BitVec.ofNat 32 snapBase + BitVec.ofNat 32 idx).toNat = snapBase + idx := by
      rw [BitVec.toNat_add]; simp [BitVec.toNat_ofNat]; omega
    have hIdxNat : (BitVec.ofNat 32 idx).toNat = idx := by
      simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : idx < 4294967296)]
    have hNextIdx : BitVec.ofNat 32 idx + 4#32 = BitVec.ofNat 32 ((16384 - k) * 4) := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_add]; change ((BitVec.ofNat 32 idx).toNat + 4) % 4294967296 = (BitVec.ofNat 32 ((16384 - k) * 4)).toNat
      simp [BitVec.toNat_ofNat]; omega
    have hv' : wasmReadU32LE mem (idx % 4294967296 + memSimBase) = some v := by
      rw [Nat.mod_eq_of_lt (by omega)]; exact hv
    have hm1' : wasmWriteU32LE mem ((snapBase + idx) % 4294967296) v = some m1 := by
      rw [Nat.mod_eq_of_lt (by omega)]; exact hm1
    have hStep : wasmStepInst.wasmEvalInsts deckWasmAst defaultF32Oracle [.i32, .i32, .i32] ((k + 1) * 20 + 15)
        [.localGet 1, .i32Const 65536, .i32GeU, .brIf 1,
         .localGet 2, .localGet 1, .i32Add,
         .localGet 1, .i32Load 2 memSimBase, .i32Store 2 0,
         .localGet 1, .i32Const 4, .i32Add, .localSet 1, .br 0]
        [] [.vI32 l0, .vI32 (BitVec.ofNat 32 idx), .vI32 (BitVec.ofNat 32 snapBase)] mem =
        .br 0 [] [.vI32 l0, .vI32 (BitVec.ofNat 32 ((16384 - k) * 4)), .vI32 (BitVec.ofNat 32 snapBase)] m1 := by
      have hFuel : (k + 1) * 20 + 15 = ((k * 20 + 21) + 14) := by omega
      rw [hFuel]
      simp [wasmStepInst.wasmEvalInsts, wasmStepInst, popI32, hGeF, hv', hm1', hNextIdx,
        WasmVal.valType, wasmValType_beq_self, List.set]
    have hLoop : wasmStepInst deckWasmAst defaultF32Oracle [.i32, .i32, .i32] ((k + 1) * 20 + 16)
        markSnapCopyLoop [] [.vI32 l0, .vI32 (BitVec.ofNat 32 idx), .vI32 (BitVec.ofNat 32 snapBase)] mem =
        .br 0 [] [.vI32 l0, .vI32 65536#32, .vI32 (BitVec.ofNat 32 snapBase)] m' := by
      conv => lhs; unfold markSnapCopyLoop; rw [wasmStepInst]
      rw [hStep]
      exact wasmStepInst_mono hNext (by intro hc; cases hc) (by omega)
    refine ⟨m', hLoop, hPm', ?_, ?_⟩
    · intro addr hOut
      rw [hFrame addr (by omega)]
      exact wasmWriteU32LE_bytes_ne hm1 (by omega)
    · intro j hj1 hj2
      by_cases hEq : j = 16384 - (k + 1)
      · subst hEq
        have hRead1 : wasmReadU32LE m1 (snapBase + (16384 - (k + 1)) * 4) = some v :=
          wasmReadU32LE_writeU32LE_same hm1
        rw [wasmReadU32LE_congr (hPm'.trans hp1.symm) (fun b hb => hFrame _ (by omega)), hRead1, Nat.add_comm]
        exact hv.symm
      · have hjGe : 16384 - k ≤ j := by omega
        rw [hCopied j hjGe hj2]
        exact wasmReadU32LE_writeU32LE_disjoint hm1 (Or.inl (by omega))

/-- `deck_sim_mark` at `depth < 4` (for `depth = 0, 1, 2, 3`): clears `gate_bitmap`, snapshots
    `64 KiB` `SIM` into `snapBase(depth)`, pushes `undoTop` to `markStack[depth]`, sets `markDepth := depth + 1`. -/
theorem deck_sim_mark_eval (depth uTop : BitVec 32) (mem : WasmMem)
    (hP : mem.pages = 16)
    (hD : wasmReadU32LE mem 4 = some depth)
    (hDLt : depth.toNat < 4)
    (hUT : wasmReadU32LE mem 0 = some uTop) :
    let snapBase := if depth == 0#32 then memSnapBase else memSnap1Base + (depth.toNat - 1) * 65536
    ∃ mOut,
      evalWasmBytesCall emitDeckWasmBytes "deck_sim_mark" [] mem 360000 = .ok [.vI32 (depth + 1#32)] mOut ∧
      mOut.pages = 16 ∧
      wasmReadU32LE mOut 4 = some (depth + 1#32) ∧
      wasmReadU32LE mOut (depth.toNat * 4 + 256) = some uTop ∧
      (∀ k < 16384, wasmReadU32LE mOut (snapBase + k * 4) = wasmReadU32LE mem (memSimBase + k * 4)) ∧
      (∀ addr,
        (addr < 4 ∨ 8 ≤ addr) →
        (addr < 256 + depth.toNat * 4 ∨ 256 + depth.toNat * 4 + 4 ≤ addr) →
        (addr < memGateBmBase ∨ memGateBmBase + 4096 ≤ addr) →
        (addr < snapBase ∨ snapBase + 65536 ≤ addr) →
        mOut.bytes addr = mem.bytes addr) := by
  dsimp only
  let snapBase := if depth == 0#32 then memSnapBase else memSnap1Base + (depth.toNat - 1) * 65536
  have hSnapBounds : memSimBase + 65536 ≤ snapBase ∧ snapBase + 65536 ≤ 1048576 := by
    cases hZ : (depth == 0#32) with
    | true => simp [snapBase, hZ, memSimBase, memSnapBase]
    | false =>
      have hNe : depth ≠ 0#32 := beq_eq_false_iff_ne.mp hZ
      have hPos : 1 ≤ depth.toNat := by
        cases h0 : depth.toNat with
        | zero => exfalso; exact hNe (BitVec.eq_of_toNat_eq h0)
        | succ _ => omega
      simp [snapBase, hZ, memSimBase, memSnap1Base]; omega
  rcases mark_clear_loop_eval 1024 (Nat.le_refl _) 0#32 0#32 mem hP with ⟨mClr, hClrLoop, hPClr, hFrClr⟩
  have hClrD : wasmReadU32LE mClr 4 = some depth := by
    rw [wasmReadU32LE_congr (hPClr.trans hP.symm) (fun k hk => hFrClr (4 + k) (Or.inl (by unfold memGateBmBase; omega))), hD]
  have hClrUT : wasmReadU32LE mClr 0 = some uTop := by
    rw [wasmReadU32LE_congr (hPClr.trans hP.symm) (fun k hk => hFrClr (0 + k) (Or.inl (by unfold memGateBmBase; omega))), hUT]
  rcases mark_snap_copy_loop_eval 16384 (Nat.le_refl _) depth snapBase hSnapBounds.1 hSnapBounds.2 mClr hPClr with
    ⟨mSnap, hSnapLoop, hPSnap, hFrSnap, hSnapCopied⟩
  have hSnapUT : wasmReadU32LE mSnap 0 = some uTop := by
    rw [wasmReadU32LE_congr (hPSnap.trans hPClr.symm) (fun k hk => hFrSnap (0 + k) (Or.inl (by unfold memSimBase at hSnapBounds; omega))), hClrUT]
  have hSz : ∀ m : WasmMem, m.pages = 16 → wasmMemByteSize m = 1048576 := fun m hm => by
    unfold wasmMemByteSize; rw [hm]
  rcases wasmWriteU32LE_exists mSnap (depth.toNat * 4 + 256) uTop (by rw [hSz mSnap hPSnap]; omega) with ⟨mSt, hmSt⟩
  have hPSt : mSt.pages = 16 := (wasmWriteU32LE_pages hmSt).trans hPSnap
  rcases wasmWriteU32LE_exists mSt 4 (depth + 1#32) (by rw [hSz mSt hPSt]; omega) with ⟨mOut, hmOut⟩
  have hPOut : mOut.pages = 16 := (wasmWriteU32LE_pages hmOut).trans hPSt
  -- Assemble the `deckSimMarkFunc` body step by step
  have hBlk1 : wasmStepInst.wasmEvalInsts deckWasmAst defaultF32Oracle [.i32, .i32, .i32] 21000
      [.i32Const 0, .localSet 1, .block .empty [markClearLoop]]
      [] [.vI32 0#32, .vI32 0#32, .vI32 0#32] mem =
      .ok [] [.vI32 0#32, .vI32 4096#32, .vI32 0#32] mClr := by
    have hInit : wasmStepInst.wasmEvalInsts deckWasmAst defaultF32Oracle [.i32, .i32, .i32] 6
        [.i32Const 0, .localSet 1] [] [.vI32 0#32, .vI32 0#32, .vI32 0#32] mem =
        .ok [] [.vI32 0#32, .vI32 0#32, .vI32 0#32] mem := by
      simp [wasmStepInst.wasmEvalInsts, wasmStepInst, WasmVal.valType, wasmValType_beq_self, List.set]
    have hB : wasmStepInst.wasmEvalInsts deckWasmAst defaultF32Oracle [.i32, .i32, .i32] 20600
        [.block .empty [markClearLoop]] [] [.vI32 0#32, .vI32 0#32, .vI32 0#32] mem =
        .ok [] [.vI32 0#32, .vI32 4096#32, .vI32 0#32] mClr := by
      rw [wasmStepInst.wasmEvalInsts.eq_def]; dsimp only
      rw [wasmStepInst.eq_def]; dsimp only
      rw [wasmStepInst.wasmEvalInsts.eq_def]; dsimp only
      have h0 : BitVec.ofNat 32 ((1024 - 1024) * 4) = 0#32 := rfl
      rw [h0] at hClrLoop
      rw [wasmStepInst_mono hClrLoop (by intro hc; cases hc) (by decide)]
      rfl
    exact wasmEvalInsts_mono (wasmEvalInsts_append_ok hInit hB (by intro hc; cases hc))
      (by intro hc; cases hc) (by decide)
  have hSnapAddrBv :
      (if (depth == 0#32) then BitVec.ofInt 32 (Int.ofNat memSnapBase)
       else BitVec.ofInt 32 (Int.ofNat memSnap1Base) + (depth - 1#32) * 65536#32) =
      BitVec.ofNat 32 snapBase := by
    cases hZ : (depth == 0#32) with
    | true => simp [snapBase, hZ]
    | false =>
      have hNe : depth ≠ 0#32 := beq_eq_false_iff_ne.mp hZ
      have hPos : 1 ≤ depth.toNat := by
        cases h0 : depth.toNat with
        | zero => exfalso; exact hNe (BitVec.eq_of_toNat_eq h0)
        | succ _ => omega
      apply BitVec.eq_of_toNat_eq
      simp only [snapBase, hZ, Bool.false_eq_true, ↓reduceIte, bv32_ofInt_ofNat,
        BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_sub, BitVec.toNat_ofNat]
      unfold memSnap1Base; omega
  have hSnapIf : wasmStepInst.wasmEvalInsts deckWasmAst defaultF32Oracle [.i32, .i32, .i32] 330000
      [.localGet 0, .i32Const 4, .i32LtU,
       .ifElse .empty [
         .localGet 0, .i32Eqz,
         .ifElse (.val .i32) [.i32Const (Int.ofNat memSnapBase)] [
           .i32Const (Int.ofNat memSnap1Base),
           .localGet 0, .i32Const 1, .i32Sub, .i32Const 65536, .i32Mul, .i32Add
         ],
         .localSet 2,
         .i32Const 0, .localSet 1,
         .block .empty [markSnapCopyLoop]
       ] []]
      [] [.vI32 depth, .vI32 4096#32, .vI32 0#32] mClr =
      .ok [] [.vI32 depth, .vI32 65536#32, .vI32 (BitVec.ofNat 32 snapBase)] mSnap := by
    have hLt4 : depth < 4#32 := by
      rw [BitVec.lt_def]; change depth.toNat < 4; omega
    have hPrep : wasmStepInst.wasmEvalInsts deckWasmAst defaultF32Oracle [.i32, .i32, .i32] 30
        [.localGet 0, .i32Eqz,
         .ifElse (.val .i32) [.i32Const (Int.ofNat memSnapBase)] [
           .i32Const (Int.ofNat memSnap1Base),
           .localGet 0, .i32Const 1, .i32Sub, .i32Const 65536, .i32Mul, .i32Add
         ],
         .localSet 2, .i32Const 0, .localSet 1]
        [] [.vI32 depth, .vI32 4096#32, .vI32 0#32] mClr =
        .ok [] [.vI32 depth, .vI32 0#32, .vI32 (BitVec.ofNat 32 snapBase)] mClr := by
      cases hZ : (depth == 0#32) with
      | true =>
        simp [wasmStepInst.wasmEvalInsts, wasmStepInst, popI32, hZ, snapBase,
          WasmVal.valType, wasmValType_beq_self, List.set, checkBlockExitExact]
      | false =>
        simp only [hZ, Bool.false_eq_true, ↓reduceIte] at hSnapAddrBv
        simp [wasmStepInst.wasmEvalInsts, wasmStepInst, popI32, hZ, ← hSnapAddrBv,
          WasmVal.valType, wasmValType_beq_self, List.set, checkBlockExitExact]
    have hBlk2 : wasmStepInst.wasmEvalInsts deckWasmAst defaultF32Oracle [.i32, .i32, .i32] 328000
        [.block .empty [markSnapCopyLoop]]
        [] [.vI32 depth, .vI32 0#32, .vI32 (BitVec.ofNat 32 snapBase)] mClr =
        .ok [] [.vI32 depth, .vI32 65536#32, .vI32 (BitVec.ofNat 32 snapBase)] mSnap := by
      rw [wasmStepInst.wasmEvalInsts.eq_def]; dsimp only
      rw [wasmStepInst.eq_def]; dsimp only
      rw [wasmStepInst.wasmEvalInsts.eq_def]; dsimp only
      have h0 : BitVec.ofNat 32 ((16384 - 16384) * 4) = 0#32 := rfl
      rw [h0] at hSnapLoop
      rw [wasmStepInst_mono hSnapLoop (by intro hc; cases hc) (by decide)]
      rfl
    have hIn := wasmEvalInsts_append_ok hPrep hBlk2 (by intro hc; cases hc)
    have hInM : wasmStepInst.wasmEvalInsts deckWasmAst defaultF32Oracle [.i32, .i32, .i32] 329900
        [.localGet 0, .i32Eqz,
         .ifElse (.val .i32) [.i32Const (Int.ofNat memSnapBase)] [
           .i32Const (Int.ofNat memSnap1Base),
           .localGet 0, .i32Const 1, .i32Sub, .i32Const 65536, .i32Mul, .i32Add
         ],
         .localSet 2, .i32Const 0, .localSet 1, .block .empty [markSnapCopyLoop]]
        [] [.vI32 depth, .vI32 4096#32, .vI32 0#32] mClr =
        .ok [] [.vI32 depth, .vI32 65536#32, .vI32 (BitVec.ofNat 32 snapBase)] mSnap :=
      wasmEvalInsts_mono hIn (by intro hc; cases hc) (by decide)
    have hPreCond : wasmStepInst.wasmEvalInsts deckWasmAst defaultF32Oracle [.i32, .i32, .i32] 5
        [.localGet 0, .i32Const 4, .i32LtU] [] [.vI32 depth, .vI32 4096#32, .vI32 0#32] mClr =
        .ok [.vI32 1#32] [.vI32 depth, .vI32 4096#32, .vI32 0#32] mClr := by
      simp [wasmStepInst.wasmEvalInsts, wasmStepInst, popI32, hLt4]
    have hStepIf : wasmStepInst.wasmEvalInsts deckWasmAst defaultF32Oracle [.i32, .i32, .i32] 329902
        [.ifElse .empty [
         .localGet 0, .i32Eqz,
         .ifElse (.val .i32) [.i32Const (Int.ofNat memSnapBase)] [
           .i32Const (Int.ofNat memSnap1Base),
           .localGet 0, .i32Const 1, .i32Sub, .i32Const 65536, .i32Mul, .i32Add
         ],
         .localSet 2, .i32Const 0, .localSet 1, .block .empty [markSnapCopyLoop]
        ] []] [.vI32 1#32] [.vI32 depth, .vI32 4096#32, .vI32 0#32] mClr =
        .ok [] [.vI32 depth, .vI32 65536#32, .vI32 (BitVec.ofNat 32 snapBase)] mSnap := by
      rw [wasmStepInst.wasmEvalInsts.eq_def]; dsimp only
      rw [wasmStepInst.eq_def]; dsimp only
      simp only [popI32, show (1#32 != 0#32) = true from rfl, ↓reduceIte]
      rw [hInM]; rfl
    exact wasmEvalInsts_mono (wasmEvalInsts_append_ok hPreCond hStepIf (by intro hc; cases hc))
      (by intro hc; cases hc) (by decide)
  have hPost : wasmStepInst.wasmEvalInsts deckWasmAst defaultF32Oracle [.i32, .i32, .i32] 24
      [.localGet 0, .i32Const 4, .i32Mul,
       .i32Const 0, .i32Load 2 0, .i32Store 2 256,
       .i32Const 0, .localGet 0, .i32Const 1, .i32Add, .localTee 0, .i32Store 2 4,
       .localGet 0]
      [] [.vI32 depth, .vI32 65536#32, .vI32 (BitVec.ofNat 32 snapBase)] mSnap =
      .ok [.vI32 (depth + 1#32)] [.vI32 (depth + 1#32), .vI32 65536#32, .vI32 (BitVec.ofNat 32 snapBase)] mOut := by
    have hD4 : (depth * 4#32).toNat = depth.toNat * 4 := by
      rw [BitVec.toNat_mul]; have h4 : (4#32).toNat = 4 := rfl; rw [h4, Nat.mod_eq_of_lt (by omega)]
    have hmSt' : wasmWriteU32LE mSnap ((depth * 4#32).toNat + 256) uTop = some mSt := by
      rw [hD4]; exact hmSt
    simp at hmSt'
    simp [wasmStepInst.wasmEvalInsts, wasmStepInst, popI32, hSnapUT, hmSt', hmOut,
      WasmVal.valType, wasmValType_beq_self, List.set]
  have hOuterThen := wasmEvalInsts_append_ok hSnapIf hPost (by intro hc; cases hc)
  have hRest : wasmStepInst.wasmEvalInsts deckWasmAst defaultF32Oracle [.i32, .i32, .i32] 335000
      (deckSimMarkFunc.body.drop 3) [] [.vI32 0#32, .vI32 4096#32, .vI32 0#32] mClr =
      .ok [.vI32 (depth + 1#32)] [.vI32 (depth + 1#32), .vI32 65536#32, .vI32 (BitVec.ofNat 32 snapBase)] mOut := by
    have hLtCap : depth < BitVec.ofNat 32 memMarkStackCap := by
      rw [BitVec.lt_def, BitVec.toNat_ofNat]; unfold memMarkStackCap; omega
    have hCond : wasmStepInst.wasmEvalInsts deckWasmAst defaultF32Oracle [.i32, .i32, .i32] 10
        [.i32Const 0, .i32Load 2 4, .localTee 0, .i32Const (Int.ofNat memMarkStackCap), .i32LtU]
        [] [.vI32 0#32, .vI32 4096#32, .vI32 0#32] mClr =
        .ok [.vI32 1#32] [.vI32 depth, .vI32 4096#32, .vI32 0#32] mClr := by
      simp [wasmStepInst.wasmEvalInsts, wasmStepInst, popI32, hClrD, hLtCap,
        WasmVal.valType, wasmValType_beq_self, List.set]
    have hIf : wasmStepInst.wasmEvalInsts deckWasmAst defaultF32Oracle [.i32, .i32, .i32] 334000
        (deckSimMarkFunc.body.drop 8) [.vI32 1#32] [.vI32 depth, .vI32 4096#32, .vI32 0#32] mClr =
        .ok [.vI32 (depth + 1#32)] [.vI32 (depth + 1#32), .vI32 65536#32, .vI32 (BitVec.ofNat 32 snapBase)] mOut := by
      rw [wasmStepInst.wasmEvalInsts.eq_def]; dsimp only [deckSimMarkFunc, List.drop]
      rw [wasmStepInst.eq_def]; dsimp only
      simp only [popI32, show (1#32 != 0#32) = true from rfl, ↓reduceIte]
      have hM := wasmEvalInsts_mono (f' := 333998) hOuterThen (by intro hc; cases hc) (by decide)
      dsimp only [List.cons_append, List.nil_append] at hM
      unfold markSnapCopyLoop at hM
      rw [hM]; simp [checkBlockExitExact, WasmVal.valType, wasmValType_beq_self]; rfl
    have hEqDrop : deckSimMarkFunc.body.drop 3 =
        [.i32Const 0, .i32Load 2 4, .localTee 0, .i32Const (Int.ofNat memMarkStackCap), .i32LtU] ++
        deckSimMarkFunc.body.drop 8 := rfl
    rw [hEqDrop]
    exact wasmEvalInsts_mono (wasmEvalInsts_append_ok hCond hIf (by intro hc; cases hc))
      (by intro hc; cases hc) (by decide)
  have hBodyEq : deckSimMarkFunc.body =
      [.i32Const 0, .localSet 1, .block .empty [markClearLoop]] ++ deckSimMarkFunc.body.drop 3 := rfl
  have hAll := wasmEvalInsts_mono (f' := 360000) (wasmEvalInsts_append_ok hBlk1 hRest (by intro hc; cases hc))
    (by intro hc; cases hc) (by decide)
  refine ⟨mOut, ?_, hPOut, wasmReadU32LE_writeU32LE_same hmOut, ?_, ?_, ?_⟩
  · rw [evalWasmBytesCall_deck]
    unfold evalWasmCall
    have hE : findExportFunc deckWasmAst "deck_sim_mark" = some 4 := by decide
    rw [hE]
    have hFn : deckWasmAst.funcs[4]? = some deckSimMarkFunc := rfl
    have hFt : deckWasmAst.types[0]? = some { params := [], results := [.i32] } := rfl
    have hTi : deckSimMarkFunc.typeIdx = 0 := rfl
    have hLoc : deckSimMarkFunc.locals = [.i32, .i32, .i32] := rfl
    simp only [hFn, hTi, hFt, checkValTypes, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
      hLoc, List.nil_append, List.map_cons, List.map_nil, WasmValType.zeroVal]
    rw [hBodyEq, hAll]; rfl
  · rw [wasmReadU32LE_writeU32LE_disjoint hmOut (Or.inr (by omega))]
    exact wasmReadU32LE_writeU32LE_same hmSt
  · intro k hk
    rw [wasmReadU32LE_writeU32LE_disjoint hmOut (Or.inr (by unfold memSimBase at hSnapBounds; omega)),
        wasmReadU32LE_writeU32LE_disjoint hmSt (Or.inr (by unfold memSimBase at hSnapBounds; omega)),
        hSnapCopied k (by omega) hk]
    exact wasmReadU32LE_congr (hPClr.trans hP.symm) (fun b hb =>
      hFrClr _ (Or.inr (by unfold memGateBmBase memSimBase; omega)))
  · intro addr h4 hSt hG hSn
    have hSn' : addr < snapBase ∨ snapBase + 65536 ≤ addr := by
      dsimp only [snapBase]; by_cases hZ : depth = 0#32 <;> simp [hZ] at hSn ⊢ <;> exact hSn
    rw [wasmWriteU32LE_bytes_ne hmOut h4,
        wasmWriteU32LE_bytes_ne hmSt (by omega),
        hFrSnap addr hSn',
        hFrClr addr (by simpa using hG)]

/-- `deck_sim_mark` when `depth ≥ 4`: clears `gate_bitmap` and returns `0xFFFFFFFF#32` (`-1`) without trapping or modifying `SIM`. -/
theorem deck_sim_mark_cap (depth : BitVec 32) (mem : WasmMem)
    (hP : mem.pages = 16)
    (hD : wasmReadU32LE mem 4 = some depth)
    (hDGe : 4 ≤ depth.toNat) :
    ∃ mOut,
      evalWasmBytesCall emitDeckWasmBytes "deck_sim_mark" [] mem 360000 = .ok [.vI32 0xFFFFFFFF#32] mOut ∧
      mOut.pages = 16 ∧
      (∀ addr, (addr < memGateBmBase ∨ memGateBmBase + 4096 ≤ addr) → mOut.bytes addr = mem.bytes addr) := by
  rcases mark_clear_loop_eval 1024 (Nat.le_refl _) 0#32 0#32 mem hP with ⟨mClr, hClrLoop, hPClr, hFrClr⟩
  have hClrD : wasmReadU32LE mClr 4 = some depth := by
    rw [wasmReadU32LE_congr (hPClr.trans hP.symm) (fun k hk => hFrClr (4 + k) (Or.inl (by unfold memGateBmBase; omega))), hD]
  have hNotLt : ¬(depth < BitVec.ofNat 32 memMarkStackCap) := by
    rw [BitVec.lt_def, BitVec.toNat_ofNat]; unfold memMarkStackCap; omega
  have hBlk1 : wasmStepInst.wasmEvalInsts deckWasmAst defaultF32Oracle [.i32, .i32, .i32] 21000
      [.i32Const 0, .localSet 1, .block .empty [markClearLoop]]
      [] [.vI32 0#32, .vI32 0#32, .vI32 0#32] mem =
      .ok [] [.vI32 0#32, .vI32 4096#32, .vI32 0#32] mClr := by
    have hInit : wasmStepInst.wasmEvalInsts deckWasmAst defaultF32Oracle [.i32, .i32, .i32] 6
        [.i32Const 0, .localSet 1] [] [.vI32 0#32, .vI32 0#32, .vI32 0#32] mem =
        .ok [] [.vI32 0#32, .vI32 0#32, .vI32 0#32] mem := by
      simp [wasmStepInst.wasmEvalInsts, wasmStepInst, WasmVal.valType, wasmValType_beq_self, List.set]
    have hB : wasmStepInst.wasmEvalInsts deckWasmAst defaultF32Oracle [.i32, .i32, .i32] 20600
        [.block .empty [markClearLoop]] [] [.vI32 0#32, .vI32 0#32, .vI32 0#32] mem =
        .ok [] [.vI32 0#32, .vI32 4096#32, .vI32 0#32] mClr := by
      rw [wasmStepInst.wasmEvalInsts.eq_def]; dsimp only
      rw [wasmStepInst.eq_def]; dsimp only
      rw [wasmStepInst.wasmEvalInsts.eq_def]; dsimp only
      have h0 : BitVec.ofNat 32 ((1024 - 1024) * 4) = 0#32 := rfl
      rw [h0] at hClrLoop
      rw [wasmStepInst_mono hClrLoop (by intro hc; cases hc) (by decide)]
      rfl
    exact wasmEvalInsts_mono (wasmEvalInsts_append_ok hInit hB (by intro hc; cases hc))
      (by intro hc; cases hc) (by decide)
  have hRest : wasmStepInst.wasmEvalInsts deckWasmAst defaultF32Oracle [.i32, .i32, .i32] 20
      (deckSimMarkFunc.body.drop 3) [] [.vI32 0#32, .vI32 4096#32, .vI32 0#32] mClr =
      .ok [.vI32 0xFFFFFFFF#32] [.vI32 depth, .vI32 4096#32, .vI32 0#32] mClr := by
    have hNeg1 : BitVec.ofInt 32 (-1) = 0xFFFFFFFF#32 := rfl
    simp [deckSimMarkFunc, List.drop, wasmStepInst.wasmEvalInsts, wasmStepInst, popI32,
      hClrD, hNotLt, hNeg1, WasmVal.valType, wasmValType_beq_self, List.set, checkBlockExitExact]
  have hBodyEq : deckSimMarkFunc.body =
      [.i32Const 0, .localSet 1, .block .empty [markClearLoop]] ++ deckSimMarkFunc.body.drop 3 := rfl
  have hAll := wasmEvalInsts_mono (f' := 360000) (wasmEvalInsts_append_ok hBlk1 hRest (by intro hc; cases hc))
    (by intro hc; cases hc) (by decide)
  refine ⟨mClr, ?_, hPClr, fun addr h => hFrClr addr (by simpa using h)⟩
  rw [evalWasmBytesCall_deck]
  unfold evalWasmCall
  have hE : findExportFunc deckWasmAst "deck_sim_mark" = some 4 := by decide
  rw [hE]
  have hFn : deckWasmAst.funcs[4]? = some deckSimMarkFunc := rfl
  have hFt : deckWasmAst.types[0]? = some { params := [], results := [.i32] } := rfl
  have hTi : deckSimMarkFunc.typeIdx = 0 := rfl
  have hLoc : deckSimMarkFunc.locals = [.i32, .i32, .i32] := rfl
  simp only [hFn, hTi, hFt, checkValTypes, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
    hLoc, List.nil_append, List.map_cons, List.map_nil, WasmValType.zeroVal]
  rw [hBodyEq, hAll]; rfl

-- ============================================================================
-- Section 3: `deck_sim_rewind` (Underflow, Normal `UNDO_RING`, & Snapshot Restore)
-- ============================================================================

/-- `deck_sim_rewind` when `markDepth == 0`: safe no-op returning `0#32`, memory unchanged. -/
theorem deck_sim_rewind_underflow (mem : WasmMem) (hD0 : wasmReadU32LE mem 4 = some 0#32) :
    evalWasmBytesCall emitDeckWasmBytes "deck_sim_rewind" [] mem 30 = .ok [.vI32 0#32] mem := by
  rw [evalWasmBytesCall_deck]
  unfold evalWasmCall
  have hE : findExportFunc deckWasmAst "deck_sim_rewind" = some 5 := by decide
  rw [hE]
  have hFn : deckWasmAst.funcs[5]? = some deckSimRewindFunc := rfl
  have hFt : deckWasmAst.types[0]? = some { params := [], results := [.i32] } := rfl
  have hTi : deckSimRewindFunc.typeIdx = 0 := rfl
  have hLoc : deckSimRewindFunc.locals = [.i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32] := rfl
  simp only [hFn, hTi, hFt, checkValTypes, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
    hLoc, List.nil_append, List.map_cons, List.map_nil, WasmValType.zeroVal]
  have hBody : wasmStepInst.wasmEvalInsts deckWasmAst defaultF32Oracle
      [.i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32] 30 deckSimRewindFunc.body []
      [.vI32 0#32, .vI32 0#32, .vI32 0#32, .vI32 0#32, .vI32 0#32, .vI32 0#32, .vI32 0#32, .vI32 0#32] mem =
      .ok [.vI32 0#32] [.vI32 0#32, .vI32 0#32, .vI32 0#32, .vI32 0#32, .vI32 0#32, .vI32 0#32, .vI32 0#32, .vI32 0#32] mem := by
    unfold deckSimRewindFunc
    simp [wasmStepInst.wasmEvalInsts, wasmStepInst, popI32, hD0,
      WasmVal.valType, wasmValType_beq_self, List.set, checkBlockExitExact]
  rw [hBody]; rfl

private def rewindUndoLoop : WasmInst :=
  .loop .empty [
    .localGet 2, .localGet 1, .i32LeU, .brIf 1,
    .localGet 2, .i32Const 1, .i32Sub, .localTee 2,
    .i32Const 8, .i32Mul, .i32Load 2 memUndoRingBase, .localSet 3,
    .localGet 2, .i32Const 8, .i32Mul, .i32Load 2 (memUndoRingBase + 4), .localSet 4,
    .localGet 3, .i32Load 2 memSimBase, .localSet 5,
    .localGet 3, .localGet 4, .i32Store 2 memSimBase,
    .i32Const 0, .i32Const 0, .i64Load 3 8,
      .localGet 3, .localGet 5, .call 14,
      .localGet 3, .localGet 4, .call 14, .i64Xor, .i64Xor,
    .i64Store 3 8,
    .i32Const 0, .i32Const 0, .i64Load 3 16,
      .localGet 3, .localGet 5, .call 15,
      .localGet 3, .localGet 4, .call 15, .i64Xor, .i64Xor,
    .i64Store 3 16,
    .localGet 6, .i32Const 1, .i32Add, .localSet 6,
    .br 0
  ]

private def rewindLTypes : List WasmValType := [.i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32]

private theorem rewind_undo_loop_exit (d base top o p c rest s : BitVec 32) (mem : WasmMem)
    (hLe : top ≤ base) :
    wasmStepInst deckWasmAst defaultF32Oracle rewindLTypes 16 rewindUndoLoop []
      [.vI32 d, .vI32 base, .vI32 top, .vI32 o, .vI32 p, .vI32 c, .vI32 rest, .vI32 s] mem =
      .br 0 [] [.vI32 d, .vI32 base, .vI32 top, .vI32 o, .vI32 p, .vI32 c, .vI32 rest, .vI32 s] mem := by
  unfold rewindUndoLoop; rw [wasmStepInst]
  simp [wasmStepInst.wasmEvalInsts, wasmStepInst, popI32, hLe]

/-- Single iteration of `rewindUndoLoop` when `base < top`: pops `(off, pre)` from `UNDO_RING[top-1]`,
    restores `SIM[off] := pre`, updates `hashLo`/`hashHi`, and increments `restored`. -/
private theorem rewind_undo_loop_one_iter (d base top o p c rest s off pre cur : BitVec 32)
    (hLo hHi : BitVec 64) (mem : WasmMem) (hP : mem.pages = 16)
    (hGt : base < top) (hTopLt : top.toNat ≤ memUndoRingCap)
    (hOffB : off.toNat ≤ 65532)
    (hUOff : wasmReadU32LE mem ((top - 1#32).toNat * 8 + memUndoRingBase) = some off)
    (hUPre : wasmReadU32LE mem ((top - 1#32).toNat * 8 + memUndoRingBase + 4) = some pre)
    (hCur : wasmReadU32LE mem (off.toNat + memSimBase) = some cur)
    (hRlo : wasmReadU64LE mem 8 = some hLo)
    (hRhi : wasmReadU64LE mem 16 = some hHi) :
    let top' := top - 1#32
    let newLo := hLo ^^^ (phiLoSpec off cur ^^^ phiLoSpec off pre)
    let newHi := hHi ^^^ (phiHiSpec off cur ^^^ phiHiSpec off pre)
    ∃ mOut,
      wasmStepInst.wasmEvalInsts deckWasmAst defaultF32Oracle rewindLTypes 280
        [.localGet 2, .localGet 1, .i32LeU, .brIf 1,
         .localGet 2, .i32Const 1, .i32Sub, .localTee 2,
         .i32Const 8, .i32Mul, .i32Load 2 memUndoRingBase, .localSet 3,
         .localGet 2, .i32Const 8, .i32Mul, .i32Load 2 (memUndoRingBase + 4), .localSet 4,
         .localGet 3, .i32Load 2 memSimBase, .localSet 5,
         .localGet 3, .localGet 4, .i32Store 2 memSimBase,
         .i32Const 0, .i32Const 0, .i64Load 3 8,
           .localGet 3, .localGet 5, .call 14,
           .localGet 3, .localGet 4, .call 14, .i64Xor, .i64Xor,
         .i64Store 3 8,
         .i32Const 0, .i32Const 0, .i64Load 3 16,
           .localGet 3, .localGet 5, .call 15,
           .localGet 3, .localGet 4, .call 15, .i64Xor, .i64Xor,
         .i64Store 3 16,
         .localGet 6, .i32Const 1, .i32Add, .localSet 6,
         .br 0]
        [] [.vI32 d, .vI32 base, .vI32 top, .vI32 o, .vI32 p, .vI32 c, .vI32 rest, .vI32 s] mem =
        .br 0 [] [.vI32 d, .vI32 base, .vI32 top', .vI32 off, .vI32 pre, .vI32 cur, .vI32 (rest + 1#32), .vI32 s] mOut ∧
      mOut.pages = 16 ∧
      wasmReadU32LE mOut (off.toNat + memSimBase) = some pre ∧
      wasmReadU64LE mOut 8 = some newLo ∧
      wasmReadU64LE mOut 16 = some newHi ∧
      (∀ addr,
        (addr < 8 ∨ 24 ≤ addr) →
        (addr < off.toNat + memSimBase ∨ off.toNat + memSimBase + 4 ≤ addr) →
        mOut.bytes addr = mem.bytes addr) := by
  dsimp only
  let top' := top - 1#32
  let newLo := hLo ^^^ (phiLoSpec off cur ^^^ phiLoSpec off pre)
  let newHi := hHi ^^^ (phiHiSpec off cur ^^^ phiHiSpec off pre)
  have hNotLe : ¬(top ≤ base) := fun h => by
    rw [BitVec.lt_def] at hGt; rw [BitVec.le_def] at h; omega
  have hTopPos : 1 ≤ top.toNat := by rw [BitVec.lt_def] at hGt; omega
  have hTop'Nat : top'.toNat = top.toNat - 1 := by
    show (top - 1#32).toNat = top.toNat - 1
    rw [BitVec.toNat_sub]; have : (1#32).toNat = 1 := rfl; omega
  have hT8 : (top' * 8#32).toNat = top'.toNat * 8 := by
    rw [BitVec.toNat_mul]; have h8 : (8#32).toNat = 8 := rfl
    unfold memUndoRingCap at hTopLt; rw [h8, Nat.mod_eq_of_lt (by omega)]
  have hSz : ∀ m : WasmMem, m.pages = 16 → wasmMemByteSize m = 1048576 := fun m hm => by
    unfold wasmMemByteSize; rw [hm]
  rcases wasmWriteU32LE_exists mem (off.toNat + memSimBase) pre
      (by rw [hSz mem hP]; unfold memSimBase; omega) with ⟨m1, hm1⟩
  have hp1 : m1.pages = 16 := (wasmWriteU32LE_pages hm1).trans hP
  rcases wasmWriteU64LE_exists m1 8 newLo (by rw [hSz m1 hp1]; omega) with ⟨m2, hm2⟩
  have hp2 : m2.pages = 16 := (wasmWriteU64LE_pages hm2).trans hp1
  rcases wasmWriteU64LE_exists m2 16 newHi (by rw [hSz m2 hp2]; omega) with ⟨m3, hm3⟩
  have hp3 : m3.pages = 16 := (wasmWriteU64LE_pages hm3).trans hp2
  have hRlo1 : wasmReadU64LE m1 8 = some hLo := by
    rw [wasmReadU64LE_writeU32LE_disjoint hm1 (Or.inl (by unfold memSimBase; omega)), hRlo]
  have hRhi2 : wasmReadU64LE m2 16 = some hHi := by
    rw [wasmReadU64LE_writeU64LE_disjoint hm2 (Or.inr (by omega)),
        wasmReadU64LE_writeU32LE_disjoint hm1 (Or.inl (by unfold memSimBase; omega)), hRhi]
  let locs1 : List WasmVal := [.vI32 d, .vI32 base, .vI32 top', .vI32 off, .vI32 pre, .vI32 cur, .vI32 rest, .vI32 s]
  have hA : wasmStepInst.wasmEvalInsts deckWasmAst defaultF32Oracle rewindLTypes 40
      [.localGet 2, .localGet 1, .i32LeU, .brIf 1,
       .localGet 2, .i32Const 1, .i32Sub, .localTee 2,
       .i32Const 8, .i32Mul, .i32Load 2 memUndoRingBase, .localSet 3,
       .localGet 2, .i32Const 8, .i32Mul, .i32Load 2 (memUndoRingBase + 4), .localSet 4,
       .localGet 3, .i32Load 2 memSimBase, .localSet 5,
       .localGet 3, .localGet 4, .i32Store 2 memSimBase,
       .i32Const 0, .i32Const 0, .i64Load 3 8, .localGet 3, .localGet 5]
      [] [.vI32 d, .vI32 base, .vI32 top, .vI32 o, .vI32 p, .vI32 c, .vI32 rest, .vI32 s] mem =
      .ok [.vI32 cur, .vI32 off, .vI64 hLo, .vI32 0#32] locs1 m1 := by
    have hUOff' : wasmReadU32LE mem ((4294967295 + top.toNat) * 8 % 4294967296 + memUndoRingBase) = some off := by
      have hEq : (4294967295 + top.toNat) * 8 % 4294967296 = (top - 1#32).toNat * 8 := by
        rw [hTop'Nat]; unfold memUndoRingCap at hTopLt; omega
      rw [hEq]; exact hUOff
    have hUPre' : wasmReadU32LE mem ((4294967295 + top.toNat) * 8 % 4294967296 + (memUndoRingBase + 4)) = some pre := by
      have hEq : (4294967295 + top.toNat) * 8 % 4294967296 = (top - 1#32).toNat * 8 := by
        rw [hTop'Nat]; unfold memUndoRingCap at hTopLt; omega
      rw [hEq, ← Nat.add_assoc]; exact hUPre
    simp [locs1, rewindLTypes, wasmStepInst.wasmEvalInsts, wasmStepInst, popI32,
      hNotLe, hUOff', hUPre', hCur, hm1, hRlo1, top', WasmVal.valType, wasmValType_beq_self, List.set]
  have hB : wasmStepInst.wasmEvalInsts deckWasmAst defaultF32Oracle rewindLTypes 40
      [.call 14, .localGet 3, .localGet 4] [.vI32 cur, .vI32 off, .vI64 hLo, .vI32 0#32] locs1 m1 =
      .ok [.vI32 pre, .vI32 off, .vI64 (phiLoSpec off cur), .vI64 hLo, .vI32 0#32] locs1 m1 := by
    have hS := call_phi_lo_step off cur rewindLTypes [.vI64 hLo, .vI32 0#32] locs1 m1
    have hR : wasmStepInst.wasmEvalInsts deckWasmAst defaultF32Oracle rewindLTypes 10
        [.localGet 3, .localGet 4] [.vI64 (phiLoSpec off cur), .vI64 hLo, .vI32 0#32] locs1 m1 =
        .ok [.vI32 pre, .vI32 off, .vI64 (phiLoSpec off cur), .vI64 hLo, .vI32 0#32] locs1 m1 := by
      simp [locs1, wasmStepInst.wasmEvalInsts, wasmStepInst]
    exact wasmEvalInsts_mono (wasmEvalInsts_cons_ok hS hR (by intro hc; cases hc)) (by intro hc; cases hc) (by omega)
  have hC : wasmStepInst.wasmEvalInsts deckWasmAst defaultF32Oracle rewindLTypes 40
      [.call 14, .i64Xor, .i64Xor, .i64Store 3 8,
       .i32Const 0, .i32Const 0, .i64Load 3 16, .localGet 3, .localGet 5]
      [.vI32 pre, .vI32 off, .vI64 (phiLoSpec off cur), .vI64 hLo, .vI32 0#32] locs1 m1 =
      .ok [.vI32 cur, .vI32 off, .vI64 hHi, .vI32 0#32] locs1 m2 := by
    have hS := call_phi_lo_step off pre rewindLTypes [.vI64 (phiLoSpec off cur), .vI64 hLo, .vI32 0#32] locs1 m1
    have hR : wasmStepInst.wasmEvalInsts deckWasmAst defaultF32Oracle rewindLTypes 20
        [.i64Xor, .i64Xor, .i64Store 3 8, .i32Const 0, .i32Const 0, .i64Load 3 16, .localGet 3, .localGet 5]
        [.vI64 (phiLoSpec off pre), .vI64 (phiLoSpec off cur), .vI64 hLo, .vI32 0#32] locs1 m1 =
        .ok [.vI32 cur, .vI32 off, .vI64 hHi, .vI32 0#32] locs1 m2 := by
      simp [locs1, wasmStepInst.wasmEvalInsts, wasmStepInst, popI32, popI64, hm2, hRhi2, newLo]
    exact wasmEvalInsts_mono (wasmEvalInsts_cons_ok hS hR (by intro hc; cases hc)) (by intro hc; cases hc) (by omega)
  have hD : wasmStepInst.wasmEvalInsts deckWasmAst defaultF32Oracle rewindLTypes 40
      [.call 15, .localGet 3, .localGet 4] [.vI32 cur, .vI32 off, .vI64 hHi, .vI32 0#32] locs1 m2 =
      .ok [.vI32 pre, .vI32 off, .vI64 (phiHiSpec off cur), .vI64 hHi, .vI32 0#32] locs1 m2 := by
    have hS := call_phi_hi_step off cur rewindLTypes [.vI64 hHi, .vI32 0#32] locs1 m2
    have hR : wasmStepInst.wasmEvalInsts deckWasmAst defaultF32Oracle rewindLTypes 10
        [.localGet 3, .localGet 4] [.vI64 (phiHiSpec off cur), .vI64 hHi, .vI32 0#32] locs1 m2 =
        .ok [.vI32 pre, .vI32 off, .vI64 (phiHiSpec off cur), .vI64 hHi, .vI32 0#32] locs1 m2 := by
      simp [locs1, wasmStepInst.wasmEvalInsts, wasmStepInst]
    exact wasmEvalInsts_mono (wasmEvalInsts_cons_ok hS hR (by intro hc; cases hc)) (by intro hc; cases hc) (by omega)
  have hE : wasmStepInst.wasmEvalInsts deckWasmAst defaultF32Oracle rewindLTypes 40
      [.call 15, .i64Xor, .i64Xor, .i64Store 3 16,
       .localGet 6, .i32Const 1, .i32Add, .localSet 6, .br 0]
      [.vI32 pre, .vI32 off, .vI64 (phiHiSpec off cur), .vI64 hHi, .vI32 0#32] locs1 m2 =
      .br 0 [] [.vI32 d, .vI32 base, .vI32 top', .vI32 off, .vI32 pre, .vI32 cur, .vI32 (rest + 1#32), .vI32 s] m3 := by
    have hS := call_phi_hi_step off pre rewindLTypes [.vI64 (phiHiSpec off cur), .vI64 hHi, .vI32 0#32] locs1 m2
    have hR : wasmStepInst.wasmEvalInsts deckWasmAst defaultF32Oracle rewindLTypes 20
        [.i64Xor, .i64Xor, .i64Store 3 16, .localGet 6, .i32Const 1, .i32Add, .localSet 6, .br 0]
        [.vI64 (phiHiSpec off pre), .vI64 (phiHiSpec off cur), .vI64 hHi, .vI32 0#32] locs1 m2 =
        .br 0 [] [.vI32 d, .vI32 base, .vI32 top', .vI32 off, .vI32 pre, .vI32 cur, .vI32 (rest + 1#32), .vI32 s] m3 := by
      simp [locs1, rewindLTypes, wasmStepInst.wasmEvalInsts, wasmStepInst, popI32, popI64,
        hm3, newHi, WasmVal.valType, wasmValType_beq_self, List.set]
    exact wasmEvalInsts_mono (wasmEvalInsts_cons_ok hS hR (by intro hc; cases hc)) (by intro hc; cases hc) (by omega)
  have hDE := wasmEvalInsts_append_ok hD hE (by intro hc; cases hc)
  have hCDE := wasmEvalInsts_append_ok hC hDE (by intro hc; cases hc)
  have hBCDE := wasmEvalInsts_append_ok hB hCDE (by intro hc; cases hc)
  have hABCDE := wasmEvalInsts_append_ok hA hBCDE (by intro hc; cases hc)
  refine ⟨m3, wasmEvalInsts_mono hABCDE (by intro hc; cases hc) (by decide), hp3, ?_, ?_,
    wasmReadU64LE_writeU64LE_same hm3, ?_⟩
  · rw [wasmReadU32LE_writeU64LE_disjoint hm3 (Or.inr (by unfold memSimBase; omega)),
        wasmReadU32LE_writeU64LE_disjoint hm2 (Or.inr (by unfold memSimBase; omega))]
    exact wasmReadU32LE_writeU32LE_same hm1
  · rw [wasmReadU64LE_writeU64LE_disjoint hm3 (Or.inl (by omega))]
    exact wasmReadU64LE_writeU64LE_same hm2
  · intro addr hH hS
    rw [wasmWriteU64LE_bytes_ne hm3 (by omega),
        wasmWriteU64LE_bytes_ne hm2 (by omega),
        wasmWriteU32LE_bytes_ne hm1 hS]

/-- Composes a proven `rewindUndoLoop` evaluation into the full normal-path `deck_sim_rewind` call
    when `snapSaved == 0` and `depth > 0`. -/
private theorem deck_sim_rewind_normal_compose (depth base uTop restored : BitVec 32)
    (l3 l4 l5 : BitVec 32) (mem mD mLoop : WasmMem)
    (_hP : mem.pages = 16)
    (hD : wasmReadU32LE mem 4 = some depth) (hDNe : depth ≠ 0#32)
    (hDLt : depth.toNat ≤ 4)
    (hWriteD : wasmWriteU32LE mem 4 (depth - 1#32) = some mD)
    (hBase : wasmReadU32LE mD ((depth - 1#32).toNat * 4 + 256) = some base)
    (hSnap0 : wasmReadU32LE mD 36 = some 0#32)
    (hTop : wasmReadU32LE mD 0 = some uTop)
    (hLoop : wasmStepInst deckWasmAst defaultF32Oracle rewindLTypes 2000 rewindUndoLoop []
      [.vI32 (depth - 1#32), .vI32 base, .vI32 uTop, .vI32 0#32, .vI32 0#32, .vI32 0#32, .vI32 0#32, .vI32 0#32] mD =
      .br 0 [] [.vI32 (depth - 1#32), .vI32 base, .vI32 base, .vI32 l3, .vI32 l4, .vI32 l5, .vI32 restored, .vI32 0#32] mLoop)
    (hPLoop : mLoop.pages = 16)
    (hLoop36 : wasmReadU32LE mLoop 36 = some 0#32) :
    ∃ mOut,
      evalWasmBytesCall emitDeckWasmBytes "deck_sim_rewind" [] mem 2200 = .ok [.vI32 restored] mOut ∧
      mOut.pages = 16 ∧
      wasmReadU32LE mOut 0 = some base ∧
      wasmReadU32LE mOut 36 = some 0#32 ∧
      (∀ addr, (4 ≤ addr) → (addr < 36 ∨ 40 ≤ addr) → mOut.bytes addr = mLoop.bytes addr) := by
  have hSz : ∀ m : WasmMem, m.pages = 16 → wasmMemByteSize m = 1048576 := fun m hm => by
    unfold wasmMemByteSize; rw [hm]
  rcases wasmWriteU32LE_exists mLoop 0 base (by rw [hSz mLoop hPLoop]; omega) with ⟨mT, hmT⟩
  have hPT : mT.pages = 16 := (wasmWriteU32LE_pages hmT).trans hPLoop
  have hD'4 : ((depth - 1#32) * 4#32).toNat = (depth - 1#32).toNat * 4 := by
    have hDPos : 1 ≤ depth.toNat := by
      cases h0 : depth.toNat with
      | zero => exfalso; exact hDNe (BitVec.eq_of_toNat_eq h0)
      | succ _ => omega
    have hSub : (depth - 1#32).toNat = depth.toNat - 1 := by
      rw [BitVec.toNat_sub]; have : (1#32).toNat = 1 := rfl; omega
    rw [BitVec.toNat_mul]; have h4 : (4#32).toNat = 4 := rfl; rw [h4, Nat.mod_eq_of_lt (by omega)]
  have hBase' : wasmReadU32LE mD (((depth - 1#32) * 4#32).toNat + 256) = some base := by
    rw [hD'4]; exact hBase
  simp at hBase'
  have hNormalBranch : wasmStepInst.wasmEvalInsts deckWasmAst defaultF32Oracle rewindLTypes 2050
      [.i32Const 0, .i32Load 2 0, .localSet 2,
       .i32Const 0, .localSet 6,
       .block .empty [rewindUndoLoop],
       .i32Const 0, .localGet 1, .i32Store 2 0,
       .localGet 6]
      [] [.vI32 (depth - 1#32), .vI32 base, .vI32 0#32, .vI32 0#32, .vI32 0#32, .vI32 0#32, .vI32 0#32, .vI32 0#32] mD =
      .ok [.vI32 restored] [.vI32 (depth - 1#32), .vI32 base, .vI32 base, .vI32 l3, .vI32 l4, .vI32 l5, .vI32 restored, .vI32 0#32] mT := by
    have hP1 : wasmStepInst.wasmEvalInsts deckWasmAst defaultF32Oracle rewindLTypes 10
        [.i32Const 0, .i32Load 2 0, .localSet 2, .i32Const 0, .localSet 6]
        [] [.vI32 (depth - 1#32), .vI32 base, .vI32 0#32, .vI32 0#32, .vI32 0#32, .vI32 0#32, .vI32 0#32, .vI32 0#32] mD =
        .ok [] [.vI32 (depth - 1#32), .vI32 base, .vI32 uTop, .vI32 0#32, .vI32 0#32, .vI32 0#32, .vI32 0#32, .vI32 0#32] mD := by
      simp [rewindLTypes, wasmStepInst.wasmEvalInsts, wasmStepInst, popI32, hTop,
        WasmVal.valType, wasmValType_beq_self, List.set]
    have hB : wasmStepInst.wasmEvalInsts deckWasmAst defaultF32Oracle rewindLTypes 2010
        [.block .empty [rewindUndoLoop]]
        [] [.vI32 (depth - 1#32), .vI32 base, .vI32 uTop, .vI32 0#32, .vI32 0#32, .vI32 0#32, .vI32 0#32, .vI32 0#32] mD =
        .ok [] [.vI32 (depth - 1#32), .vI32 base, .vI32 base, .vI32 l3, .vI32 l4, .vI32 l5, .vI32 restored, .vI32 0#32] mLoop := by
      rw [wasmStepInst.wasmEvalInsts.eq_def]; dsimp only
      rw [wasmStepInst.eq_def]; dsimp only
      rw [wasmStepInst.wasmEvalInsts.eq_def]; dsimp only
      rw [wasmStepInst_mono hLoop (by intro hc; cases hc) (by decide)]; rfl
    have hP2 : wasmStepInst.wasmEvalInsts deckWasmAst defaultF32Oracle rewindLTypes 10
        [.i32Const 0, .localGet 1, .i32Store 2 0, .localGet 6]
        [] [.vI32 (depth - 1#32), .vI32 base, .vI32 base, .vI32 l3, .vI32 l4, .vI32 l5, .vI32 restored, .vI32 0#32] mLoop =
        .ok [.vI32 restored] [.vI32 (depth - 1#32), .vI32 base, .vI32 base, .vI32 l3, .vI32 l4, .vI32 l5, .vI32 restored, .vI32 0#32] mT := by
      simp [wasmStepInst.wasmEvalInsts, wasmStepInst, popI32, hmT]
    have h23 := wasmEvalInsts_append_ok hB hP2 (by intro hc; cases hc)
    have h123 := wasmEvalInsts_append_ok hP1 h23 (by intro hc; cases hc)
    exact wasmEvalInsts_mono h123 (by intro hc; cases hc) (by decide)
  -- Finalize depending on whether `depth - 1 == 0` (which zeroes `mem[36]`)
  cases hZ : ((depth - 1#32) == 0#32) with
  | true =>
    rcases wasmWriteU32LE_exists mT 36 0#32 (by rw [hSz mT hPT]; omega) with ⟨mOut, hmOut⟩
    have hPOut : mOut.pages = 16 := (wasmWriteU32LE_pages hmOut).trans hPT
    have hThen : wasmStepInst.wasmEvalInsts deckWasmAst defaultF32Oracle rewindLTypes 2150
        rewindElseBody []
        [.vI32 depth, .vI32 0#32, .vI32 0#32, .vI32 0#32, .vI32 0#32, .vI32 0#32, .vI32 0#32, .vI32 0#32] mem =
        .ok [.vI32 restored] [.vI32 (depth - 1#32), .vI32 base, .vI32 base, .vI32 l3, .vI32 l4, .vI32 l5, .vI32 restored, .vI32 0#32] mOut := by
      have hStep1 : wasmStepInst.wasmEvalInsts deckWasmAst defaultF32Oracle rewindLTypes 30
          [.i32Const 0, .localGet 0, .i32Const 1, .i32Sub, .localTee 0, .i32Store 2 4,
           .localGet 0, .i32Const 4, .i32Mul, .i32Load 2 256, .localSet 1,
           .i32Const 0, .i32Load 2 36, .localTee 7, .i32Eqz, .i32Eqz,
           .localGet 7, .localGet 0, .i32Const 1, .i32Add, .i32LeU, .i32And,
           .localGet 0, .i32Const 4, .i32LtU, .i32And]
          [] [.vI32 depth, .vI32 0#32, .vI32 0#32, .vI32 0#32, .vI32 0#32, .vI32 0#32, .vI32 0#32, .vI32 0#32] mem =
          .ok [.vI32 0#32] [.vI32 (depth - 1#32), .vI32 base, .vI32 0#32, .vI32 0#32, .vI32 0#32, .vI32 0#32, .vI32 0#32, .vI32 0#32] mD := by
        simp [rewindLTypes, wasmStepInst.wasmEvalInsts, wasmStepInst, popI32, hWriteD, hBase', hSnap0,
          WasmVal.valType, wasmValType_beq_self, List.set]
      have hIf2 : wasmStepInst deckWasmAst defaultF32Oracle rewindLTypes 2060
          rewindInnerIf
          [.vI32 0#32] [.vI32 (depth - 1#32), .vI32 base, .vI32 0#32, .vI32 0#32, .vI32 0#32, .vI32 0#32, .vI32 0#32, .vI32 0#32] mD =
          .ok [.vI32 restored] [.vI32 (depth - 1#32), .vI32 base, .vI32 base, .vI32 l3, .vI32 l4, .vI32 l5, .vI32 restored, .vI32 0#32] mT := by
        have hIfEq : rewindInnerIf = .ifElse (.val .i32) rewindOvThenBody
            [.i32Const 0, .i32Load 2 0, .localSet 2, .i32Const 0, .localSet 6,
             .block .empty [rewindUndoLoop], .i32Const 0, .localGet 1, .i32Store 2 0, .localGet 6] := rfl
        rw [hIfEq, wasmStepInst.eq_def]; dsimp only
        simp only [popI32, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
        rw [wasmEvalInsts_mono (f' := 2059) hNormalBranch (by intro hc; cases hc) (by decide)]
        simp [checkBlockExitExact, WasmVal.valType, wasmValType_beq_self]
      have hTail : wasmStepInst.wasmEvalInsts deckWasmAst defaultF32Oracle rewindLTypes 20
          [.localSet 6, .localGet 0, .i32Eqz,
           .ifElse .empty [.i32Const 0, .i32Const 0, .i32Store 2 36] [], .localGet 6]
          [.vI32 restored] [.vI32 (depth - 1#32), .vI32 base, .vI32 base, .vI32 l3, .vI32 l4, .vI32 l5, .vI32 restored, .vI32 0#32] mT =
          .ok [.vI32 restored] [.vI32 (depth - 1#32), .vI32 base, .vI32 base, .vI32 l3, .vI32 l4, .vI32 l5, .vI32 restored, .vI32 0#32] mOut := by
        simp [rewindLTypes, wasmStepInst.wasmEvalInsts, wasmStepInst, popI32, hZ, hmOut,
          WasmVal.valType, wasmValType_beq_self, List.set, checkBlockExitExact]
      have h23 := wasmEvalInsts_cons_ok hIf2 hTail (by intro hc; cases hc)
      have h123 := wasmEvalInsts_append_ok hStep1 h23 (by intro hc; cases hc)
      exact wasmEvalInsts_mono h123 (by intro hc; cases hc) (by decide)
    refine ⟨mOut, ?_, hPOut, ?_, wasmReadU32LE_writeU32LE_same hmOut, ?_⟩
    · rw [evalWasmBytesCall_deck]
      unfold evalWasmCall
      have hE : findExportFunc deckWasmAst "deck_sim_rewind" = some 5 := by decide
      rw [hE]
      have hFn : deckWasmAst.funcs[5]? = some deckSimRewindFunc := rfl
      have hFt : deckWasmAst.types[0]? = some { params := [], results := [.i32] } := rfl
      have hTi : deckSimRewindFunc.typeIdx = 0 := rfl
      have hLoc : deckSimRewindFunc.locals = rewindLTypes := rfl
      simp only [hFn, hTi, hFt, checkValTypes, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
        hLoc, List.nil_append, rewindLTypes, List.map_cons, List.map_nil, WasmValType.zeroVal]
      have hDNeB : (depth == 0#32) = false := beq_eq_false_iff_ne.mpr hDNe
      have hPre0 : wasmStepInst.wasmEvalInsts deckWasmAst defaultF32Oracle rewindLTypes 10
          [.i32Const 0, .i32Load 2 4, .localTee 0, .i32Eqz] []
          [.vI32 0#32, .vI32 0#32, .vI32 0#32, .vI32 0#32, .vI32 0#32, .vI32 0#32, .vI32 0#32, .vI32 0#32] mem =
          .ok [.vI32 0#32] [.vI32 depth, .vI32 0#32, .vI32 0#32, .vI32 0#32, .vI32 0#32, .vI32 0#32, .vI32 0#32, .vI32 0#32] mem := by
        simp [rewindLTypes, wasmStepInst.wasmEvalInsts, wasmStepInst, popI32, hD, hDNeB,
          WasmVal.valType, wasmValType_beq_self, List.set]
      have hIfOut : wasmStepInst.wasmEvalInsts deckWasmAst defaultF32Oracle rewindLTypes 2160
          [rewindOuterIf] [.vI32 0#32]
          [.vI32 depth, .vI32 0#32, .vI32 0#32, .vI32 0#32, .vI32 0#32, .vI32 0#32, .vI32 0#32, .vI32 0#32] mem =
          .ok [.vI32 restored] [.vI32 (depth - 1#32), .vI32 base, .vI32 base, .vI32 l3, .vI32 l4, .vI32 l5, .vI32 restored, .vI32 0#32] mOut := by
        have hOutEq : rewindOuterIf = .ifElse (.val .i32) [.i32Const 0] rewindElseBody := rfl
        rw [hOutEq, wasmStepInst.wasmEvalInsts.eq_def]; dsimp only
        rw [wasmStepInst.eq_def]; dsimp only
        simp only [popI32, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
        rw [wasmEvalInsts_mono (f' := 2158) hThen (by intro hc; cases hc) (by decide)]
        simp [checkBlockExitExact, WasmVal.valType, wasmValType_beq_self]; rfl
      have hSp : deckSimRewindFunc.body =
          [.i32Const 0, .i32Load 2 4, .localTee 0, .i32Eqz] ++ [rewindOuterIf] := rfl
      have hAll := wasmEvalInsts_mono (f' := 2200) (wasmEvalInsts_append_ok hPre0 hIfOut (by intro hc; cases hc))
        (by intro hc; cases hc) (by decide)
      unfold rewindLTypes at hAll
      rw [hSp, hAll]
      rfl
    · rw [wasmReadU32LE_writeU32LE_disjoint hmOut (Or.inl (by omega))]
      exact wasmReadU32LE_writeU32LE_same hmT
    · intro addr h4 h36
      rw [wasmWriteU32LE_bytes_ne hmOut h36, wasmWriteU32LE_bytes_ne hmT (Or.inr h4)]
  | false =>
    have hThen : wasmStepInst.wasmEvalInsts deckWasmAst defaultF32Oracle rewindLTypes 2150
        rewindElseBody []
        [.vI32 depth, .vI32 0#32, .vI32 0#32, .vI32 0#32, .vI32 0#32, .vI32 0#32, .vI32 0#32, .vI32 0#32] mem =
        .ok [.vI32 restored] [.vI32 (depth - 1#32), .vI32 base, .vI32 base, .vI32 l3, .vI32 l4, .vI32 l5, .vI32 restored, .vI32 0#32] mT := by
      have hStep1 : wasmStepInst.wasmEvalInsts deckWasmAst defaultF32Oracle rewindLTypes 30
          [.i32Const 0, .localGet 0, .i32Const 1, .i32Sub, .localTee 0, .i32Store 2 4,
           .localGet 0, .i32Const 4, .i32Mul, .i32Load 2 256, .localSet 1,
           .i32Const 0, .i32Load 2 36, .localTee 7, .i32Eqz, .i32Eqz,
           .localGet 7, .localGet 0, .i32Const 1, .i32Add, .i32LeU, .i32And,
           .localGet 0, .i32Const 4, .i32LtU, .i32And]
          [] [.vI32 depth, .vI32 0#32, .vI32 0#32, .vI32 0#32, .vI32 0#32, .vI32 0#32, .vI32 0#32, .vI32 0#32] mem =
          .ok [.vI32 0#32] [.vI32 (depth - 1#32), .vI32 base, .vI32 0#32, .vI32 0#32, .vI32 0#32, .vI32 0#32, .vI32 0#32, .vI32 0#32] mD := by
        simp [rewindLTypes, wasmStepInst.wasmEvalInsts, wasmStepInst, popI32, hWriteD, hBase', hSnap0,
          WasmVal.valType, wasmValType_beq_self, List.set]
      have hIf2 : wasmStepInst deckWasmAst defaultF32Oracle rewindLTypes 2060
          rewindInnerIf
          [.vI32 0#32] [.vI32 (depth - 1#32), .vI32 base, .vI32 0#32, .vI32 0#32, .vI32 0#32, .vI32 0#32, .vI32 0#32, .vI32 0#32] mD =
          .ok [.vI32 restored] [.vI32 (depth - 1#32), .vI32 base, .vI32 base, .vI32 l3, .vI32 l4, .vI32 l5, .vI32 restored, .vI32 0#32] mT := by
        have hIfEq : rewindInnerIf = .ifElse (.val .i32) rewindOvThenBody
            [.i32Const 0, .i32Load 2 0, .localSet 2, .i32Const 0, .localSet 6,
             .block .empty [rewindUndoLoop], .i32Const 0, .localGet 1, .i32Store 2 0, .localGet 6] := rfl
        rw [hIfEq, wasmStepInst.eq_def]; dsimp only
        simp only [popI32, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
        rw [wasmEvalInsts_mono (f' := 2059) hNormalBranch (by intro hc; cases hc) (by decide)]
        simp [checkBlockExitExact, WasmVal.valType, wasmValType_beq_self]
      have hTail : wasmStepInst.wasmEvalInsts deckWasmAst defaultF32Oracle rewindLTypes 20
          [.localSet 6, .localGet 0, .i32Eqz,
           .ifElse .empty [.i32Const 0, .i32Const 0, .i32Store 2 36] [], .localGet 6]
          [.vI32 restored] [.vI32 (depth - 1#32), .vI32 base, .vI32 base, .vI32 l3, .vI32 l4, .vI32 l5, .vI32 restored, .vI32 0#32] mT =
          .ok [.vI32 restored] [.vI32 (depth - 1#32), .vI32 base, .vI32 base, .vI32 l3, .vI32 l4, .vI32 l5, .vI32 restored, .vI32 0#32] mT := by
        simp [rewindLTypes, wasmStepInst.wasmEvalInsts, wasmStepInst, popI32, hZ,
          WasmVal.valType, wasmValType_beq_self, List.set, checkBlockExitExact]
      have h23 := wasmEvalInsts_cons_ok hIf2 hTail (by intro hc; cases hc)
      have h123 := wasmEvalInsts_append_ok hStep1 h23 (by intro hc; cases hc)
      exact wasmEvalInsts_mono h123 (by intro hc; cases hc) (by decide)
    refine ⟨mT, ?_, hPT, wasmReadU32LE_writeU32LE_same hmT,
      by rw [wasmReadU32LE_writeU32LE_disjoint hmT (Or.inr (by omega)), hLoop36],
      fun addr h4 _ => wasmWriteU32LE_bytes_ne hmT (Or.inr h4)⟩
    rw [evalWasmBytesCall_deck]
    unfold evalWasmCall
    have hE : findExportFunc deckWasmAst "deck_sim_rewind" = some 5 := by decide
    rw [hE]
    have hFn : deckWasmAst.funcs[5]? = some deckSimRewindFunc := rfl
    have hFt : deckWasmAst.types[0]? = some { params := [], results := [.i32] } := rfl
    have hTi : deckSimRewindFunc.typeIdx = 0 := rfl
    have hLoc : deckSimRewindFunc.locals = rewindLTypes := rfl
    simp only [hFn, hTi, hFt, checkValTypes, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
      hLoc, List.nil_append, rewindLTypes, List.map_cons, List.map_nil, WasmValType.zeroVal]
    have hDNeB : (depth == 0#32) = false := beq_eq_false_iff_ne.mpr hDNe
    have hPre0 : wasmStepInst.wasmEvalInsts deckWasmAst defaultF32Oracle rewindLTypes 10
        [.i32Const 0, .i32Load 2 4, .localTee 0, .i32Eqz] []
        [.vI32 0#32, .vI32 0#32, .vI32 0#32, .vI32 0#32, .vI32 0#32, .vI32 0#32, .vI32 0#32, .vI32 0#32] mem =
        .ok [.vI32 0#32] [.vI32 depth, .vI32 0#32, .vI32 0#32, .vI32 0#32, .vI32 0#32, .vI32 0#32, .vI32 0#32, .vI32 0#32] mem := by
      simp [rewindLTypes, wasmStepInst.wasmEvalInsts, wasmStepInst, popI32, hD, hDNeB,
        WasmVal.valType, wasmValType_beq_self, List.set]
    have hIfOut : wasmStepInst.wasmEvalInsts deckWasmAst defaultF32Oracle rewindLTypes 2160
        [rewindOuterIf] [.vI32 0#32]
        [.vI32 depth, .vI32 0#32, .vI32 0#32, .vI32 0#32, .vI32 0#32, .vI32 0#32, .vI32 0#32, .vI32 0#32] mem =
        .ok [.vI32 restored] [.vI32 (depth - 1#32), .vI32 base, .vI32 base, .vI32 l3, .vI32 l4, .vI32 l5, .vI32 restored, .vI32 0#32] mT := by
      have hOutEq : rewindOuterIf = .ifElse (.val .i32) [.i32Const 0] rewindElseBody := rfl
      rw [hOutEq, wasmStepInst.wasmEvalInsts.eq_def]; dsimp only
      rw [wasmStepInst.eq_def]; dsimp only
      simp only [popI32, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
      rw [wasmEvalInsts_mono (f' := 2158) hThen (by intro hc; cases hc) (by decide)]
      simp [checkBlockExitExact, WasmVal.valType, wasmValType_beq_self]; rfl
    have hSp : deckSimRewindFunc.body =
        [.i32Const 0, .i32Load 2 4, .localTee 0, .i32Eqz] ++ [rewindOuterIf] := rfl
    have hAll := wasmEvalInsts_mono (f' := 2200) (wasmEvalInsts_append_ok hPre0 hIfOut (by intro hc; cases hc))
      (by intro hc; cases hc) (by decide)
    unfold rewindLTypes at hAll
    rw [hSp, hAll]
    rfl

-- ============================================================================
-- Section 4: Clause 7 (`simNestedRollbackRestores`)
-- ============================================================================

theorem clause7_simNestedRollbackRestores :
    ∀ (off1 off2 pre1 pre2 a1 a2 a1b b1 b2 : BitVec 32),
      (off1 &&& 0xFFFC#32) ≠ (off2 &&& 0xFFFC#32) →
      ∃ fuel m0a m0 mUnder m1 m2a m2b m2 m3 m4a m4 m5 m6 hLo0 hHi0 hLo1 hHi1,
        evalWasmBytesCall runtimeWasmEmitterImpl.deckWasmBytes "deck_sim_write32" [.vI32 off1, .vI32 pre1] (emptyWasmMem 16) fuel =
          .ok [.vI32 (off1 &&& 0xFFFC#32)] m0a ∧
        evalWasmBytesCall runtimeWasmEmitterImpl.deckWasmBytes "deck_sim_write32" [.vI32 off2, .vI32 pre2] m0a fuel =
          .ok [.vI32 (off2 &&& 0xFFFC#32)] m0 ∧
        evalWasmBytesCall runtimeWasmEmitterImpl.deckWasmBytes "deck_sim_hash_lo" [] m0 fuel = .ok [.vI64 hLo0] m0 ∧
        evalWasmBytesCall runtimeWasmEmitterImpl.deckWasmBytes "deck_sim_hash_hi" [] m0 fuel = .ok [.vI64 hHi0] m0 ∧
        evalWasmBytesCall runtimeWasmEmitterImpl.deckWasmBytes "deck_sim_rewind" [] m0 fuel = .ok [.vI32 0#32] mUnder ∧
        evalWasmBytesCall runtimeWasmEmitterImpl.deckWasmBytes "deck_sim_read32" [.vI32 off1] mUnder fuel = .ok [.vI32 pre1] mUnder ∧
        evalWasmBytesCall runtimeWasmEmitterImpl.deckWasmBytes "deck_sim_read32" [.vI32 off2] mUnder fuel = .ok [.vI32 pre2] mUnder ∧
        evalWasmBytesCall runtimeWasmEmitterImpl.deckWasmBytes "deck_sim_mark" [] mUnder fuel = .ok [.vI32 1#32] m1 ∧
        evalWasmBytesCall runtimeWasmEmitterImpl.deckWasmBytes "deck_sim_write32" [.vI32 off1, .vI32 a1] m1 fuel =
          .ok [.vI32 (off1 &&& 0xFFFC#32)] m2a ∧
        evalWasmBytesCall runtimeWasmEmitterImpl.deckWasmBytes "deck_sim_write32" [.vI32 off2, .vI32 a2] m2a fuel =
          .ok [.vI32 (off2 &&& 0xFFFC#32)] m2b ∧
        evalWasmBytesCall runtimeWasmEmitterImpl.deckWasmBytes "deck_sim_write32" [.vI32 off1, .vI32 a1b] m2b fuel =
          .ok [.vI32 (off1 &&& 0xFFFC#32)] m2 ∧
        evalWasmBytesCall runtimeWasmEmitterImpl.deckWasmBytes "deck_sim_hash_lo" [] m2 fuel = .ok [.vI64 hLo1] m2 ∧
        evalWasmBytesCall runtimeWasmEmitterImpl.deckWasmBytes "deck_sim_hash_hi" [] m2 fuel = .ok [.vI64 hHi1] m2 ∧
        evalWasmBytesCall runtimeWasmEmitterImpl.deckWasmBytes "deck_sim_mark" [] m2 fuel = .ok [.vI32 2#32] m3 ∧
        evalWasmBytesCall runtimeWasmEmitterImpl.deckWasmBytes "deck_sim_write32" [.vI32 off1, .vI32 b1] m3 fuel =
          .ok [.vI32 (off1 &&& 0xFFFC#32)] m4a ∧
        evalWasmBytesCall runtimeWasmEmitterImpl.deckWasmBytes "deck_sim_write32" [.vI32 off2, .vI32 b2] m4a fuel =
          .ok [.vI32 (off2 &&& 0xFFFC#32)] m4 ∧
        evalWasmBytesCall runtimeWasmEmitterImpl.deckWasmBytes "deck_sim_rewind" [] m4 fuel = .ok [.vI32 2#32] m5 ∧
        evalWasmBytesCall runtimeWasmEmitterImpl.deckWasmBytes "deck_sim_read32" [.vI32 off1] m5 fuel = .ok [.vI32 a1b] m5 ∧
        evalWasmBytesCall runtimeWasmEmitterImpl.deckWasmBytes "deck_sim_read32" [.vI32 off2] m5 fuel = .ok [.vI32 a2] m5 ∧
        evalWasmBytesCall runtimeWasmEmitterImpl.deckWasmBytes "deck_sim_hash_lo" [] m5 fuel = .ok [.vI64 hLo1] m5 ∧
        evalWasmBytesCall runtimeWasmEmitterImpl.deckWasmBytes "deck_sim_hash_hi" [] m5 fuel = .ok [.vI64 hHi1] m5 ∧
        evalWasmBytesCall runtimeWasmEmitterImpl.deckWasmBytes "deck_sim_rewind" [] m5 fuel = .ok [.vI32 3#32] m6 ∧
        evalWasmBytesCall runtimeWasmEmitterImpl.deckWasmBytes "deck_sim_read32" [.vI32 off1] m6 fuel = .ok [.vI32 pre1] m6 ∧
        evalWasmBytesCall runtimeWasmEmitterImpl.deckWasmBytes "deck_sim_read32" [.vI32 off2] m6 fuel = .ok [.vI32 pre2] m6 ∧
        evalWasmBytesCall runtimeWasmEmitterImpl.deckWasmBytes "deck_sim_hash_lo" [] m6 fuel = .ok [.vI64 hLo0] m6 ∧
        evalWasmBytesCall runtimeWasmEmitterImpl.deckWasmBytes "deck_sim_hash_hi" [] m6 fuel = .ok [.vI64 hHi0] m6 := by
  intro off1 off2 pre1 pre2 a1 a2 a1b b1 b2 hNe
  let m1Off := off1 &&& 0xFFFC#32
  let m2Off := off2 &&& 0xFFFC#32
  have hB1 := masked_off_bounds off1
  have hB2 := masked_off_bounds off2
  have hB1M : m1Off.toNat ≤ 65532 ∧ m1Off.toNat % 4 = 0 ∧ ((m1Off >>> 6) * 4#32).toNat + 4 ≤ 4096 := hB1
  have hB2M : m2Off.toNat ≤ 65532 ∧ m2Off.toNat % 4 = 0 ∧ ((m2Off >>> 6) * 4#32).toNat + 4 ≤ 4096 := hB2
  have hDisj : m1Off.toNat + 4 ≤ m2Off.toNat ∨ m2Off.toNat + 4 ≤ m1Off.toNat := by
    have : m1Off.toNat ≠ m2Off.toNat := fun h => hNe (BitVec.eq_of_toNat_eq h)
    omega
  have hE0 := wasmReadU32LE_empty 16
  have hE64 := wasmReadU64LE_empty 16
  -- Step 1: pre-mark writes (off1, pre1) and (off2, pre2)
  rcases deck_sim_write32_depth0 off1 pre1 0#32 0#64 0#64 (emptyWasmMem 16) rfl
      (hE0 _ (by unfold memSimBase; omega)) (hE0 4 (by omega)) (hE64 8 (by omega)) (hE64 16 (by omega)) with
    ⟨m0a, h0aCall, hP0a, h0aS1, h0aLo, h0aHi, h0aFr⟩
  have h0aR : ∀ a, a + 4 ≤ 40 → (a + 4 ≤ 8 ∨ 24 ≤ a) → wasmReadU32LE m0a a = some 0#32 := fun a ha hH => by
    rw [wasmReadU32LE_congr hP0a (fun k hk => h0aFr (a + k) (by omega)
      (Or.inl (by unfold memGateBmBase; omega)) (Or.inl (by unfold memSimBase; omega)))]
    exact hE0 a (by omega)
  have h0aS2 : wasmReadU32LE m0a (m2Off.toNat + memSimBase) = some 0#32 := by
    rw [wasmReadU32LE_congr hP0a (fun k hk => h0aFr (m2Off.toNat + memSimBase + k)
      (Or.inr (by unfold memSimBase; omega)) (Or.inr (by unfold memGateBmBase memSimBase; omega))
      (by dsimp only [m1Off, m2Off] at hDisj ⊢; omega))]
    exact hE0 _ (by unfold memSimBase; omega)
  rcases deck_sim_write32_depth0 off2 pre2 0#32 _ _ m0a hP0a h0aS2 (h0aR 4 (by omega) (by omega)) h0aLo h0aHi with
    ⟨m0, h0Call, hP0, h0S2, h0Lo, h0Hi, h0Fr⟩
  have h0R : ∀ a, a + 4 ≤ 40 → (a + 4 ≤ 8 ∨ 24 ≤ a) → wasmReadU32LE m0 a = some 0#32 := fun a ha hH => by
    rw [wasmReadU32LE_congr (hP0.trans hP0a.symm) (fun k hk => h0Fr (a + k) (by omega)
      (Or.inl (by unfold memGateBmBase; omega)) (Or.inl (by unfold memSimBase; omega)))]
    exact h0aR a ha hH
  have h0S1 : wasmReadU32LE m0 (m1Off.toNat + memSimBase) = some pre1 := by
    rw [wasmReadU32LE_congr (hP0.trans hP0a.symm) (fun k hk => h0Fr (m1Off.toNat + memSimBase + k)
      (Or.inr (by unfold memSimBase; omega)) (Or.inr (by unfold memGateBmBase memSimBase; omega))
      (by dsimp only [m1Off, m2Off] at hDisj ⊢; omega))]
    exact h0aS1
  have hUnder := deck_sim_rewind_underflow m0 (h0R 4 (by omega) (by omega))
  -- Step 2: mark depth 1 (base[0] = 0, depth = 1)
  rcases deck_sim_mark_eval 0#32 0#32 m0 hP0 (h0R 4 (by omega) (by omega)) (by decide) (h0R 0 (by omega) (by omega)) with
    ⟨m1, h1Call, hP1, h1D, h1B0, _, h1Fr⟩
  have h1S1 : wasmReadU32LE m1 (m1Off.toNat + memSimBase) = some pre1 := by
    rw [wasmReadU32LE_congr (hP1.trans hP0.symm) (fun k hk => h1Fr _ (Or.inr (by unfold memSimBase; omega))
      (Or.inr (by simp [memSimBase]; omega)) (Or.inr (by unfold memGateBmBase memSimBase; omega))
      (Or.inl (by simp [memSimBase, memSnapBase]; omega))), h0S1]
  have h1S2 : wasmReadU32LE m1 (m2Off.toNat + memSimBase) = some pre2 := by
    rw [wasmReadU32LE_congr (hP1.trans hP0.symm) (fun k hk => h1Fr _ (Or.inr (by unfold memSimBase; omega))
      (Or.inr (by simp [memSimBase]; omega)) (Or.inr (by unfold memGateBmBase memSimBase; omega))
      (Or.inl (by simp [memSimBase, memSnapBase]; omega))), h0S2]
  have h1Lo := (wasmReadU64LE_congr (hP1.trans hP0.symm) (fun k hk => h1Fr (8 + k) (Or.inr (by omega))
      (Or.inl (by omega)) (Or.inl (by unfold memGateBmBase; omega))
      (Or.inl (by simp [memSnapBase]; omega)))).trans h0Lo
  have h1Hi := (wasmReadU64LE_congr (hP1.trans hP0.symm) (fun k hk => h1Fr (16 + k) (Or.inr (by omega))
      (Or.inl (by omega)) (Or.inl (by unfold memGateBmBase; omega))
      (Or.inl (by simp [memSnapBase]; omega)))).trans h0Hi
  have h1UT : wasmReadU32LE m1 0 = some 0#32 := by
    rw [wasmReadU32LE_congr (hP1.trans hP0.symm) (fun k hk => h1Fr (0 + k) (Or.inl (by omega))
      (Or.inl (by omega)) (Or.inl (by unfold memGateBmBase; omega))
      (Or.inl (by simp [memSnapBase]; omega)))]
    exact h0R 0 (by omega) (by omega)
  have h1Sn : wasmReadU32LE m1 36 = some 0#32 := by
    rw [wasmReadU32LE_congr (hP1.trans hP0.symm) (fun k hk => h1Fr (36 + k) (Or.inr (by omega))
      (Or.inl (by omega)) (Or.inl (by unfold memGateBmBase; omega))
      (Or.inl (by simp [memSnapBase]; omega)))]
    exact h0R 36 (by omega) (by omega)
  -- Step 3: 3 logged writes at depth 1: (off1, a1), (off2, a2), (off1, a1b)
  rcases deck_sim_write32_logged off1 a1 pre1 0#32 1#32 _ _ m1 hP1 h1S1 h1D (by decide) h1UT (by unfold memUndoRingCap; decide) h1Lo h1Hi with
    ⟨m2a, h2aCall, hP2a, h2aUT, h2aU0O, h2aU0P, h2aS1, h2aLo, h2aHi, h2aFr⟩
  have h2aD : wasmReadU32LE m2a 4 = some 1#32 := by
    rw [wasmReadU32LE_congr (hP2a.trans hP1.symm) (fun k hk => h2aFr (4 + k) (by omega) (Or.inl (by omega))
      (Or.inl (by unfold memGateBmBase; omega)) (Or.inl (by unfold memUndoRingBase; omega)) (Or.inl (by unfold memSimBase; omega))), h1D]; rfl
  have h2aS2 : wasmReadU32LE m2a (m2Off.toNat + memSimBase) = some pre2 := by
    rw [wasmReadU32LE_congr (hP2a.trans hP1.symm) (fun k hk => h2aFr _ (by unfold memSimBase; omega) (Or.inr (by unfold memSimBase; omega))
      (Or.inr (by unfold memGateBmBase memSimBase; omega)) (Or.inr (by simp [memUndoRingBase, memSimBase]; omega))
      (by dsimp only [m1Off, m2Off] at hDisj ⊢; omega)), h1S2]
  rcases deck_sim_write32_logged off2 a2 pre2 1#32 1#32 _ _ m2a hP2a h2aS2 h2aD (by decide) h2aUT (by unfold memUndoRingCap; decide) h2aLo h2aHi with
    ⟨m2b, h2bCall, hP2b, h2bUT, h2bU1O, h2bU1P, h2bS2, h2bLo, h2bHi, h2bFr⟩
  have h2bD : wasmReadU32LE m2b 4 = some 1#32 := by
    rw [wasmReadU32LE_congr (hP2b.trans hP2a.symm) (fun k hk => h2bFr (4 + k) (by omega) (Or.inl (by omega))
      (Or.inl (by unfold memGateBmBase; omega)) (Or.inl (by unfold memUndoRingBase; omega)) (Or.inl (by unfold memSimBase; omega))), h2aD]
  have h2bS1 : wasmReadU32LE m2b (m1Off.toNat + memSimBase) = some a1 := by
    rw [wasmReadU32LE_congr (hP2b.trans hP2a.symm) (fun k hk => h2bFr _ (by unfold memSimBase; omega) (Or.inr (by unfold memSimBase; omega))
      (Or.inr (by unfold memGateBmBase memSimBase; omega)) (Or.inr (by simp [memUndoRingBase, memSimBase]; omega))
      (by dsimp only [m1Off, m2Off] at hDisj ⊢; omega)), h2aS1]
  rcases deck_sim_write32_logged off1 a1b a1 2#32 1#32 _ _ m2b hP2b h2bS1 h2bD (by decide) h2bUT (by unfold memUndoRingCap; decide) h2bLo h2bHi with
    ⟨m2, h2Call, hP2, h2UT, h2U2O, h2U2P, h2S1, h2Lo, h2Hi, h2Fr⟩
  have h2D : wasmReadU32LE m2 4 = some 1#32 := by
    rw [wasmReadU32LE_congr (hP2.trans hP2b.symm) (fun k hk => h2Fr (4 + k) (by omega) (Or.inl (by omega))
      (Or.inl (by unfold memGateBmBase; omega)) (Or.inl (by unfold memUndoRingBase; omega)) (Or.inl (by unfold memSimBase; omega))), h2bD]
  have h2S2 : wasmReadU32LE m2 (m2Off.toNat + memSimBase) = some a2 := by
    rw [wasmReadU32LE_congr (hP2.trans hP2b.symm) (fun k hk => h2Fr _ (by unfold memSimBase; omega) (Or.inr (by unfold memSimBase; omega))
      (Or.inr (by unfold memGateBmBase memSimBase; omega)) (Or.inr (by simp [memUndoRingBase, memSimBase]; omega))
      (by dsimp only [m1Off, m2Off] at hDisj ⊢; omega)), h2bS2]
  -- Preserve markStack[0], snapSaved, and UNDO_RING[0..1] through m1 -> m2
  have h2B0 : wasmReadU32LE m2 256 = some 0#32 := by
    have hP : ∀ a, 256 ≤ a ∧ a < 260 → m2.bytes a = m1.bytes a := fun a ha => by
      rw [h2Fr a (by omega) (Or.inr (by omega)) (Or.inl (by unfold memGateBmBase; omega)) (Or.inl (by unfold memUndoRingBase; omega)) (Or.inl (by unfold memSimBase; omega)),
          h2bFr a (by omega) (Or.inr (by omega)) (Or.inl (by unfold memGateBmBase; omega)) (Or.inl (by unfold memUndoRingBase; omega)) (Or.inl (by unfold memSimBase; omega)),
          h2aFr a (by omega) (Or.inr (by omega)) (Or.inl (by unfold memGateBmBase; omega)) (Or.inl (by unfold memUndoRingBase; omega)) (Or.inl (by unfold memSimBase; omega))]
    rw [wasmReadU32LE_congr (hP2.trans hP1.symm) (fun k hk => hP (256 + k) (by omega))]; simpa using h1B0
  have h2Sn : wasmReadU32LE m2 36 = some 0#32 := by
    have hP : ∀ a, 36 ≤ a ∧ a < 40 → m2.bytes a = m1.bytes a := fun a ha => by
      rw [h2Fr a (by omega) (Or.inr (by omega)) (Or.inl (by unfold memGateBmBase; omega)) (Or.inl (by unfold memUndoRingBase; omega)) (Or.inl (by unfold memSimBase; omega)),
          h2bFr a (by omega) (Or.inr (by omega)) (Or.inl (by unfold memGateBmBase; omega)) (Or.inl (by unfold memUndoRingBase; omega)) (Or.inl (by unfold memSimBase; omega)),
          h2aFr a (by omega) (Or.inr (by omega)) (Or.inl (by unfold memGateBmBase; omega)) (Or.inl (by unfold memUndoRingBase; omega)) (Or.inl (by unfold memSimBase; omega))]
    rw [wasmReadU32LE_congr (hP2.trans hP1.symm) (fun k hk => hP (36 + k) (by omega))]; exact h1Sn
  have h2U0O : wasmReadU32LE m2 (0 * 8 + memUndoRingBase) = some m1Off := by
    rw [wasmReadU32LE_congr (hP2.trans hP2b.symm) (fun k hk => h2Fr _ (by unfold memUndoRingBase; omega) (Or.inr (by unfold memUndoRingBase; omega))
          (Or.inr (by unfold memGateBmBase memUndoRingBase; omega)) (Or.inl (by simp [memUndoRingBase]; omega)) (Or.inl (by unfold memUndoRingBase memSimBase; omega))),
        wasmReadU32LE_congr (hP2b.trans hP2a.symm) (fun k hk => h2bFr _ (by unfold memUndoRingBase; omega) (Or.inr (by unfold memUndoRingBase; omega))
          (Or.inr (by unfold memGateBmBase memUndoRingBase; omega)) (Or.inl (by simp [memUndoRingBase]; omega)) (Or.inl (by unfold memUndoRingBase memSimBase; omega)))]
    simpa using h2aU0O
  have h2U0P : wasmReadU32LE m2 (0 * 8 + memUndoRingBase + 4) = some pre1 := by
    rw [wasmReadU32LE_congr (hP2.trans hP2b.symm) (fun k hk => h2Fr _ (by unfold memUndoRingBase; omega) (Or.inr (by unfold memUndoRingBase; omega))
          (Or.inr (by unfold memGateBmBase memUndoRingBase; omega)) (Or.inl (by simp [memUndoRingBase]; omega)) (Or.inl (by unfold memUndoRingBase memSimBase; omega))),
        wasmReadU32LE_congr (hP2b.trans hP2a.symm) (fun k hk => h2bFr _ (by unfold memUndoRingBase; omega) (Or.inr (by unfold memUndoRingBase; omega))
          (Or.inr (by unfold memGateBmBase memUndoRingBase; omega)) (Or.inl (by simp [memUndoRingBase]; omega)) (Or.inl (by unfold memUndoRingBase memSimBase; omega)))]
    simpa using h2aU0P
  have h2U1O : wasmReadU32LE m2 (1 * 8 + memUndoRingBase) = some m2Off := by
    rw [wasmReadU32LE_congr (hP2.trans hP2b.symm) (fun k hk => h2Fr _ (by unfold memUndoRingBase; omega) (Or.inr (by unfold memUndoRingBase; omega))
          (Or.inr (by unfold memGateBmBase memUndoRingBase; omega)) (Or.inl (by simp [memUndoRingBase]; omega)) (Or.inl (by unfold memUndoRingBase memSimBase; omega)))]
    simpa using h2bU1O
  have h2U1P : wasmReadU32LE m2 (1 * 8 + memUndoRingBase + 4) = some pre2 := by
    rw [wasmReadU32LE_congr (hP2.trans hP2b.symm) (fun k hk => h2Fr _ (by unfold memUndoRingBase; omega) (Or.inr (by unfold memUndoRingBase; omega))
          (Or.inr (by unfold memGateBmBase memUndoRingBase; omega)) (Or.inl (by simp [memUndoRingBase]; omega)) (Or.inl (by unfold memUndoRingBase memSimBase; omega)))]
    simpa using h2bU1P
  -- Step 4: mark depth 2 (base[1] = 3, depth = 2)
  rcases deck_sim_mark_eval 1#32 3#32 m2 hP2 h2D (by decide) h2UT with
    ⟨m3, h3Call, hP3, h3D, h3B1, _, h3Fr⟩
  have h3PresLow : ∀ a, a + 4 ≤ memGateBmBase → (a + 4 ≤ 4 ∨ 8 ≤ a) → (a + 4 ≤ 260 ∨ 264 ≤ a) →
      wasmReadU32LE m3 a = wasmReadU32LE m2 a := fun a ha h4 h260 =>
    wasmReadU32LE_congr (hP3.trans hP2.symm) (fun k hk => h3Fr (a + k) (by omega) (by simp; omega)
      (Or.inl (by omega)) (Or.inl (by simp [memGateBmBase, memSnap1Base] at ha ⊢; omega)))
  have h3PresUR : ∀ a, memUndoRingBase ≤ a → a + 4 ≤ memSimBase + 65536 →
      wasmReadU32LE m3 a = wasmReadU32LE m2 a := fun a h1 h2 =>
    wasmReadU32LE_congr (hP3.trans hP2.symm) (fun k hk => h3Fr (a + k) (Or.inr (by unfold memUndoRingBase at h1; omega))
      (Or.inr (by simp [memUndoRingBase] at h1 ⊢; omega)) (Or.inr (by simp [memGateBmBase, memUndoRingBase] at h1 ⊢; omega))
      (Or.inl (by simp [memSimBase, memSnap1Base] at h2 ⊢; omega)))
  have h3PresH : ∀ a, a = 8 ∨ a = 16 → wasmReadU64LE m3 a = wasmReadU64LE m2 a := fun a ha =>
    wasmReadU64LE_congr (hP3.trans hP2.symm) (fun k hk => h3Fr (a + k) (Or.inr (by omega))
      (Or.inl (by simp; omega)) (Or.inl (by unfold memGateBmBase; omega)) (Or.inl (by simp [memSnap1Base]; omega)))
  have h3UT : wasmReadU32LE m3 0 = some 3#32 := by rw [h3PresLow 0 (by unfold memGateBmBase; omega) (by omega) (by omega), h2UT]; rfl
  have h3S1 : wasmReadU32LE m3 (m1Off.toNat + memSimBase) = some a1b := by
    rw [h3PresUR _ (by unfold memUndoRingBase memSimBase; omega) (by omega), h2S1]
  have h3S2 : wasmReadU32LE m3 (m2Off.toNat + memSimBase) = some a2 := by
    rw [h3PresUR _ (by unfold memUndoRingBase memSimBase; omega) (by omega), h2S2]
  have h3Lo := (h3PresH 8 (Or.inl rfl)).trans h2Lo
  have h3Hi := (h3PresH 16 (Or.inr rfl)).trans h2Hi
  -- Step 5: 2 logged writes at depth 2: (off1, b1), (off2, b2)
  rcases deck_sim_write32_logged off1 b1 a1b 3#32 2#32 _ _ m3 hP3 h3S1 h3D (by decide) h3UT (by unfold memUndoRingCap; decide) h3Lo h3Hi with
    ⟨m4a, h4aCall, hP4a, h4aUT, h4aU3O, h4aU3P, h4aS1, h4aLo, h4aHi, h4aFr⟩
  have h4aD : wasmReadU32LE m4a 4 = some 2#32 := by
    rw [wasmReadU32LE_congr (hP4a.trans hP3.symm) (fun k hk => h4aFr (4 + k) (by omega) (Or.inl (by omega))
      (Or.inl (by unfold memGateBmBase; omega)) (Or.inl (by unfold memUndoRingBase; omega)) (Or.inl (by unfold memSimBase; omega))), h3D]; rfl
  have h4aS2 : wasmReadU32LE m4a (m2Off.toNat + memSimBase) = some a2 := by
    rw [wasmReadU32LE_congr (hP4a.trans hP3.symm) (fun k hk => h4aFr _ (by unfold memSimBase; omega) (Or.inr (by unfold memSimBase; omega))
      (Or.inr (by unfold memGateBmBase memSimBase; omega)) (Or.inr (by simp [memUndoRingBase, memSimBase]; omega))
      (by dsimp only [m1Off, m2Off] at hDisj ⊢; omega)), h3S2]
  rcases deck_sim_write32_logged off2 b2 a2 4#32 2#32 _ _ m4a hP4a h4aS2 h4aD (by decide) h4aUT (by unfold memUndoRingCap; decide) h4aLo h4aHi with
    ⟨m4, h4Call, hP4, h4UT, h4U4O, h4U4P, h4S2, h4Lo, h4Hi, h4Fr⟩
  have h4Pres : ∀ a, ((24 ≤ a ∧ a + 4 ≤ memGateBmBase) ∨ (memUndoRingBase ≤ a ∧ a + 4 ≤ memUndoRingBase + 24)) →
      wasmReadU32LE m4 a = wasmReadU32LE m3 a := fun a ha =>
    wasmReadU32LE_congr (hP4.trans hP3.symm) (fun k hk => by
      rw [h4Fr (a + k) (by simp [memGateBmBase, memUndoRingBase] at ha ⊢; omega) (by simp [memGateBmBase, memUndoRingBase] at ha ⊢; omega)
            (by simp [memGateBmBase, memUndoRingBase] at ha ⊢; omega) (by simp [memGateBmBase, memUndoRingBase] at ha ⊢; omega)
            (by simp [memGateBmBase, memUndoRingBase, memSimBase] at ha ⊢; omega),
          h4aFr (a + k) (by simp [memGateBmBase, memUndoRingBase] at ha ⊢; omega) (by simp [memGateBmBase, memUndoRingBase] at ha ⊢; omega)
            (by simp [memGateBmBase, memUndoRingBase] at ha ⊢; omega) (by simp [memGateBmBase, memUndoRingBase] at ha ⊢; omega)
            (by simp [memGateBmBase, memUndoRingBase, memSimBase] at ha ⊢; omega)])
  have h4D : wasmReadU32LE m4 4 = some 2#32 := by
    rw [wasmReadU32LE_congr (hP4.trans hP4a.symm) (fun k hk => h4Fr (4 + k) (by omega) (Or.inl (by omega))
      (Or.inl (by unfold memGateBmBase; omega)) (Or.inl (by unfold memUndoRingBase; omega)) (Or.inl (by unfold memSimBase; omega))), h4aD]
  have h4S1 : wasmReadU32LE m4 (m1Off.toNat + memSimBase) = some b1 := by
    rw [wasmReadU32LE_congr (hP4.trans hP4a.symm) (fun k hk => h4Fr _ (by unfold memSimBase; omega) (Or.inr (by unfold memSimBase; omega))
      (Or.inr (by unfold memGateBmBase memSimBase; omega)) (Or.inr (by simp [memUndoRingBase, memSimBase]; omega))
      (by dsimp only [m1Off, m2Off] at hDisj ⊢; omega)), h4aS1]
  have h4U3O : wasmReadU32LE m4 (3 * 8 + memUndoRingBase) = some m1Off := by
    rw [wasmReadU32LE_congr (hP4.trans hP4a.symm) (fun k hk => h4Fr _ (by unfold memUndoRingBase; omega) (Or.inr (by unfold memUndoRingBase; omega))
      (Or.inr (by unfold memGateBmBase memUndoRingBase; omega)) (Or.inl (by simp [memUndoRingBase]; omega)) (Or.inl (by unfold memUndoRingBase memSimBase; omega)))]
    simpa using h4aU3O
  have h4U3P : wasmReadU32LE m4 (3 * 8 + memUndoRingBase + 4) = some a1b := by
    rw [wasmReadU32LE_congr (hP4.trans hP4a.symm) (fun k hk => h4Fr _ (by unfold memUndoRingBase; omega) (Or.inr (by unfold memUndoRingBase; omega))
      (Or.inr (by unfold memGateBmBase memUndoRingBase; omega)) (Or.inl (by simp [memUndoRingBase]; omega)) (Or.inl (by unfold memUndoRingBase memSimBase; omega)))]
    simpa using h4aU3P
  -- Step 6: Inner rewind (`m4 -> m5`, pops UNDO_RING[4] and [3], restores a1b, a2, hLo1, hHi1)
  have hSz4 : wasmMemByteSize m4 = 1048576 := by unfold wasmMemByteSize; rw [hP4]
  rcases wasmWriteU32LE_exists m4 4 1#32 (by rw [hSz4]; omega) with ⟨m4D, hm4D⟩
  have hP4D : m4D.pages = 16 := (wasmWriteU32LE_pages hm4D).trans hP4
  have h4DB1 : wasmReadU32LE m4D (1 * 4 + 256) = some 3#32 := by
    rw [wasmReadU32LE_writeU32LE_disjoint hm4D (Or.inr (by omega)),
        h4Pres 260 (Or.inl (by unfold memGateBmBase; omega))]; simpa using h3B1
  have h4DSn : wasmReadU32LE m4D 36 = some 0#32 := by
    rw [wasmReadU32LE_writeU32LE_disjoint hm4D (Or.inr (by omega)),
        h4Pres 36 (Or.inl (by unfold memGateBmBase; omega)),
        h3PresLow 36 (by unfold memGateBmBase; omega) (by omega) (by omega), h2Sn]
  have h4DUT : wasmReadU32LE m4D 0 = some 5#32 := by
    rw [wasmReadU32LE_writeU32LE_disjoint hm4D (Or.inl (by omega)), h4UT]; rfl
  rcases rewind_undo_loop_one_iter 1#32 3#32 5#32 0#32 0#32 0#32 0#32 0#32 m2Off a2 b2 _ _ m4D hP4D
      (by decide) (by unfold memUndoRingCap; decide) hB2M.1
      (by rw [wasmReadU32LE_writeU32LE_disjoint hm4D (Or.inr (by unfold memUndoRingBase; omega))]; simpa using h4U4O)
      (by rw [wasmReadU32LE_writeU32LE_disjoint hm4D (Or.inr (by unfold memUndoRingBase; omega))]; simpa using h4U4P)
      (by rw [wasmReadU32LE_writeU32LE_disjoint hm4D (Or.inr (by unfold memSimBase; omega))]; exact h4S2)
      (by rw [wasmReadU64LE_writeU32LE_disjoint hm4D (Or.inr (by omega))]; exact h4Lo)
      (by rw [wasmReadU64LE_writeU32LE_disjoint hm4D (Or.inr (by omega))]; exact h4Hi) with
    ⟨mr1, hIter1, hPr1, hr1S2, hr1Lo, hr1Hi, hr1Fr⟩
  rcases rewind_undo_loop_one_iter 1#32 3#32 4#32 m2Off a2 b2 1#32 0#32 m1Off a1b b1 _ _ mr1 hPr1
      (by decide) (by unfold memUndoRingCap; decide) hB1M.1
      (by rw [wasmReadU32LE_congr (hPr1.trans hP4D.symm) (fun k hk => hr1Fr _ (Or.inr (by unfold memUndoRingBase; omega)) (Or.inl (by simp [memUndoRingBase, memSimBase]; omega))),
              wasmReadU32LE_writeU32LE_disjoint hm4D (Or.inr (by unfold memUndoRingBase; omega))]; simpa using h4U3O)
      (by rw [wasmReadU32LE_congr (hPr1.trans hP4D.symm) (fun k hk => hr1Fr _ (Or.inr (by unfold memUndoRingBase; omega)) (Or.inl (by simp [memUndoRingBase, memSimBase]; omega))),
              wasmReadU32LE_writeU32LE_disjoint hm4D (Or.inr (by unfold memUndoRingBase; omega))]; simpa using h4U3P)
      (by rw [wasmReadU32LE_congr (hPr1.trans hP4D.symm) (fun k hk => hr1Fr _ (Or.inr (by unfold memSimBase; omega)) (by omega)),
              wasmReadU32LE_writeU32LE_disjoint hm4D (Or.inr (by unfold memSimBase; omega))]; exact h4S1)
      hr1Lo hr1Hi with
    ⟨mr2, hIter2, hPr2, hr2S1, hr2Lo, hr2Hi, hr2Fr⟩
  have hLoopIn : wasmStepInst deckWasmAst defaultF32Oracle rewindLTypes 2000 rewindUndoLoop []
      [.vI32 1#32, .vI32 3#32, .vI32 5#32, .vI32 0#32, .vI32 0#32, .vI32 0#32, .vI32 0#32, .vI32 0#32] m4D =
      .br 0 [] [.vI32 1#32, .vI32 3#32, .vI32 3#32, .vI32 m1Off, .vI32 a1b, .vI32 b1, .vI32 2#32, .vI32 0#32] mr2 := by
    have hExit := rewind_undo_loop_exit 1#32 3#32 3#32 m1Off a1b b1 2#32 0#32 mr2 (by decide)
    have hL2 : wasmStepInst deckWasmAst defaultF32Oracle rewindLTypes 1000 rewindUndoLoop []
        [.vI32 1#32, .vI32 3#32, .vI32 4#32, .vI32 m2Off, .vI32 a2, .vI32 b2, .vI32 1#32, .vI32 0#32] mr1 =
        .br 0 [] [.vI32 1#32, .vI32 3#32, .vI32 3#32, .vI32 m1Off, .vI32 a1b, .vI32 b1, .vI32 2#32, .vI32 0#32] mr2 := by
      conv => lhs; unfold rewindUndoLoop; rw [wasmStepInst]
      dsimp only; rw [wasmEvalInsts_mono hIter2 (by intro hc; cases hc) (by decide)]
      exact wasmStepInst_mono hExit (by intro hc; cases hc) (by decide)
    conv => lhs; unfold rewindUndoLoop; rw [wasmStepInst]
    dsimp only; rw [wasmEvalInsts_mono hIter1 (by intro hc; cases hc) (by decide)]
    exact wasmStepInst_mono hL2 (by intro hc; cases hc) (by decide)
  have hmr2Sn : wasmReadU32LE mr2 36 = some 0#32 := by
    rw [wasmReadU32LE_congr (hPr2.trans hPr1.symm) (fun k hk => hr2Fr (36 + k) (Or.inr (by omega)) (Or.inl (by unfold memSimBase; omega))),
        wasmReadU32LE_congr (hPr1.trans hP4D.symm) (fun k hk => hr1Fr (36 + k) (Or.inr (by omega)) (Or.inl (by unfold memSimBase; omega))), h4DSn]
  rcases deck_sim_rewind_normal_compose 2#32 3#32 5#32 2#32 m1Off a1b b1 m4 m4D mr2 hP4 h4D (by decide) (by decide)
      hm4D h4DB1 h4DSn h4DUT hLoopIn hPr2 hmr2Sn with ⟨m5, h5Call, hP5, h5UT, h5Sn, h5Fr⟩
  -- XOR cancellation proves `m5` hash == `m2` hash!
  have hXorCancel : ∀ (base x y : BitVec 64), (base ^^^ (x ^^^ y)) ^^^ (y ^^^ x) = base := fun base x y => by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_xor]
    cases base.getLsbD i <;> cases x.getLsbD i <;> cases y.getLsbD i <;> rfl
  have h5LoEq : wasmReadU64LE m5 8 = wasmReadU64LE m2 8 := by
    rw [wasmReadU64LE_congr (hP5.trans hPr2.symm) (fun k hk => h5Fr (8 + k) (by omega) (Or.inl (by omega))),
        hr2Lo, h2Lo]
    apply congrArg some
    dsimp only [m1Off, m2Off]
    rw [hXorCancel, hXorCancel]
  have h5HiEq : wasmReadU64LE m5 16 = wasmReadU64LE m2 16 := by
    rw [wasmReadU64LE_congr (hP5.trans hPr2.symm) (fun k hk => h5Fr (16 + k) (by omega) (Or.inl (by omega))),
        hr2Hi, h2Hi]
    apply congrArg some
    dsimp only [m1Off, m2Off]
    rw [hXorCancel, hXorCancel]
  have h5S1 : wasmReadU32LE m5 (m1Off.toNat + memSimBase) = some a1b := by
    rw [wasmReadU32LE_congr (hP5.trans hPr2.symm) (fun k hk => h5Fr _ (by unfold memSimBase; omega) (Or.inr (by unfold memSimBase; omega))), hr2S1]
  have h5S2 : wasmReadU32LE m5 (m2Off.toNat + memSimBase) = some a2 := by
    rw [wasmReadU32LE_congr (hP5.trans hPr2.symm) (fun k hk => h5Fr _ (by unfold memSimBase; omega) (Or.inr (by unfold memSimBase; omega))),
        wasmReadU32LE_congr (hPr2.trans hPr1.symm) (fun k hk => hr2Fr _ (Or.inr (by unfold memSimBase; omega)) (by omega)), hr1S2]
  -- Preserve state/undo entries into `m5`
  have h5PresM4D : ∀ a, ((4 ≤ a ∧ a + 4 ≤ 8) ∨ (24 ≤ a ∧ a + 4 ≤ 36) ∨ (40 ≤ a ∧ a + 4 ≤ memSimBase)) →
      wasmReadU32LE m5 a = wasmReadU32LE m4D a := fun a ha =>
    wasmReadU32LE_congr (hP5.trans hP4D.symm) (fun k hk => by
      rw [h5Fr (a + k) (by omega) (by omega),
          hr2Fr (a + k) (by omega) (Or.inl (by unfold memSimBase at ha ⊢; omega)),
          hr1Fr (a + k) (by omega) (Or.inl (by unfold memSimBase at ha ⊢; omega))])
  have h5D : wasmReadU32LE m5 4 = some 1#32 := by
    rw [h5PresM4D 4 (Or.inl (by omega))]; exact wasmReadU32LE_writeU32LE_same hm4D
  -- Step 7: Outer rewind (`m5 -> m6`, pops UNDO_RING[2], [1], [0], restores pre1, pre2, hLo0, hHi0)
  have hSz5 : wasmMemByteSize m5 = 1048576 := by unfold wasmMemByteSize; rw [hP5]
  rcases wasmWriteU32LE_exists m5 4 0#32 (by rw [hSz5]; omega) with ⟨m5D, hm5D⟩
  have hP5D : m5D.pages = 16 := (wasmWriteU32LE_pages hm5D).trans hP5
  have h5PresM2 : ∀ a, (a = 256 ∨ (memUndoRingBase ≤ a ∧ a + 4 ≤ memUndoRingBase + 24)) →
      wasmReadU32LE m5D a = wasmReadU32LE m2 a := fun a ha => by
    rw [wasmReadU32LE_writeU32LE_disjoint hm5D (Or.inr (by simp [memUndoRingBase] at ha; omega)),
        h5PresM4D a (Or.inr (Or.inr (by simp [memUndoRingBase, memSimBase] at ha ⊢; omega))),
        wasmReadU32LE_writeU32LE_disjoint hm4D (Or.inr (by simp [memUndoRingBase] at ha; omega)),
        h4Pres a (Or.imp (fun h => by subst h; unfold memGateBmBase; omega) id ha)]
    rcases ha with rfl | h
    · exact h3PresLow 256 (by unfold memGateBmBase; omega) (by omega) (by omega)
    · exact h3PresUR a h.1 (by simp [memUndoRingBase, memSimBase] at h ⊢; omega)
  have h5DB0 : wasmReadU32LE m5D (0 * 4 + 256) = some 0#32 := by
    simpa using (h5PresM2 256 (Or.inl rfl)).trans h2B0
  have h5DSn : wasmReadU32LE m5D 36 = some 0#32 := by
    rw [wasmReadU32LE_writeU32LE_disjoint hm5D (Or.inr (by omega)), h5Sn]
  have h5DUT : wasmReadU32LE m5D 0 = some 3#32 := by
    rw [wasmReadU32LE_writeU32LE_disjoint hm5D (Or.inl (by omega)), h5UT]
  have h5DLo := ((wasmReadU64LE_writeU32LE_disjoint hm5D (Or.inr (by omega))).trans h5LoEq).trans h2Lo
  have h5DHi := ((wasmReadU64LE_writeU32LE_disjoint hm5D (Or.inr (by omega))).trans h5HiEq).trans h2Hi
  rcases rewind_undo_loop_one_iter 0#32 0#32 3#32 0#32 0#32 0#32 0#32 0#32 m1Off a1 a1b _ _ m5D hP5D
      (by decide) (by unfold memUndoRingCap; decide) hB1M.1
      (by rw [show (3#32 - 1#32).toNat * 8 + memUndoRingBase = 2 * 8 + memUndoRingBase by decide];
          rw [h5PresM2 _ (Or.inr (by omega))]; simpa using h2U2O)
      (by rw [show (3#32 - 1#32).toNat * 8 + memUndoRingBase + 4 = 2 * 8 + memUndoRingBase + 4 by decide];
          rw [h5PresM2 _ (Or.inr (by omega))]; simpa using h2U2P)
      (by rw [wasmReadU32LE_writeU32LE_disjoint hm5D (Or.inr (by unfold memSimBase; omega))]; exact h5S1)
      h5DLo h5DHi with
    ⟨mo1, hOIter1, hPo1, ho1S1, ho1Lo, ho1Hi, ho1Fr⟩
  rcases rewind_undo_loop_one_iter 0#32 0#32 2#32 m1Off a1 a1b 1#32 0#32 m2Off pre2 a2 _ _ mo1 hPo1
      (by decide) (by unfold memUndoRingCap; decide) hB2M.1
      (by rw [wasmReadU32LE_congr (hPo1.trans hP5D.symm) (fun k hk => ho1Fr _ (Or.inr (by unfold memUndoRingBase; omega)) (Or.inl (by simp [memUndoRingBase, memSimBase]; omega))),
              show (2#32 - 1#32).toNat * 8 + memUndoRingBase = 1 * 8 + memUndoRingBase by decide,
              h5PresM2 _ (Or.inr (by omega))]; exact h2U1O)
      (by rw [wasmReadU32LE_congr (hPo1.trans hP5D.symm) (fun k hk => ho1Fr _ (Or.inr (by unfold memUndoRingBase; omega)) (Or.inl (by simp [memUndoRingBase, memSimBase]; omega))),
              show (2#32 - 1#32).toNat * 8 + memUndoRingBase + 4 = 1 * 8 + memUndoRingBase + 4 by decide,
              h5PresM2 _ (Or.inr (by omega))]; exact h2U1P)
      (by rw [wasmReadU32LE_congr (hPo1.trans hP5D.symm) (fun k hk => ho1Fr _ (Or.inr (by unfold memSimBase; omega)) (by omega)),
              wasmReadU32LE_writeU32LE_disjoint hm5D (Or.inr (by unfold memSimBase; omega))]; exact h5S2)
      ho1Lo ho1Hi with
    ⟨mo2, hOIter2, hPo2, ho2S2, ho2Lo, ho2Hi, ho2Fr⟩
  rcases rewind_undo_loop_one_iter 0#32 0#32 1#32 m2Off pre2 a2 2#32 0#32 m1Off pre1 a1 _ _ mo2 hPo2
      (by decide) (by unfold memUndoRingCap; decide) hB1M.1
      (by rw [wasmReadU32LE_congr (hPo2.trans hPo1.symm) (fun k hk => ho2Fr _ (Or.inr (by unfold memUndoRingBase; omega)) (Or.inl (by simp [memUndoRingBase, memSimBase]; omega))),
              wasmReadU32LE_congr (hPo1.trans hP5D.symm) (fun k hk => ho1Fr _ (Or.inr (by unfold memUndoRingBase; omega)) (Or.inl (by simp [memUndoRingBase, memSimBase]; omega))),
              show (1#32 - 1#32).toNat * 8 + memUndoRingBase = 0 * 8 + memUndoRingBase by decide,
              h5PresM2 _ (Or.inr (by omega))]; exact h2U0O)
      (by rw [wasmReadU32LE_congr (hPo2.trans hPo1.symm) (fun k hk => ho2Fr _ (Or.inr (by unfold memUndoRingBase; omega)) (Or.inl (by simp [memUndoRingBase, memSimBase]; omega))),
              wasmReadU32LE_congr (hPo1.trans hP5D.symm) (fun k hk => ho1Fr _ (Or.inr (by unfold memUndoRingBase; omega)) (Or.inl (by simp [memUndoRingBase, memSimBase]; omega))),
              show (1#32 - 1#32).toNat * 8 + memUndoRingBase + 4 = 0 * 8 + memUndoRingBase + 4 by decide,
              h5PresM2 _ (Or.inr (by omega))]; exact h2U0P)
      (by rw [wasmReadU32LE_congr (hPo2.trans hPo1.symm) (fun k hk => ho2Fr _ (Or.inr (by unfold memSimBase; omega)) (by omega))]; exact ho1S1)
      ho2Lo ho2Hi with
    ⟨mo3, hOIter3, hPo3, ho3S1, ho3Lo, ho3Hi, ho3Fr⟩
  have hLoopOut : wasmStepInst deckWasmAst defaultF32Oracle rewindLTypes 2000 rewindUndoLoop []
      [.vI32 0#32, .vI32 0#32, .vI32 3#32, .vI32 0#32, .vI32 0#32, .vI32 0#32, .vI32 0#32, .vI32 0#32] m5D =
      .br 0 [] [.vI32 0#32, .vI32 0#32, .vI32 0#32, .vI32 m1Off, .vI32 pre1, .vI32 a1, .vI32 3#32, .vI32 0#32] mo3 := by
    have hExit := rewind_undo_loop_exit 0#32 0#32 0#32 m1Off pre1 a1 3#32 0#32 mo3 (by decide)
    have hL3 : wasmStepInst deckWasmAst defaultF32Oracle rewindLTypes 600 rewindUndoLoop []
        [.vI32 0#32, .vI32 0#32, .vI32 1#32, .vI32 m2Off, .vI32 pre2, .vI32 a2, .vI32 2#32, .vI32 0#32] mo2 =
        .br 0 [] [.vI32 0#32, .vI32 0#32, .vI32 0#32, .vI32 m1Off, .vI32 pre1, .vI32 a1, .vI32 3#32, .vI32 0#32] mo3 := by
      conv => lhs; unfold rewindUndoLoop; rw [wasmStepInst]
      dsimp only; rw [wasmEvalInsts_mono hOIter3 (by intro hc; cases hc) (by decide)]
      exact wasmStepInst_mono hExit (by intro hc; cases hc) (by decide)
    have hL2 : wasmStepInst deckWasmAst defaultF32Oracle rewindLTypes 1200 rewindUndoLoop []
        [.vI32 0#32, .vI32 0#32, .vI32 2#32, .vI32 m1Off, .vI32 a1, .vI32 a1b, .vI32 1#32, .vI32 0#32] mo1 =
        .br 0 [] [.vI32 0#32, .vI32 0#32, .vI32 0#32, .vI32 m1Off, .vI32 pre1, .vI32 a1, .vI32 3#32, .vI32 0#32] mo3 := by
      conv => lhs; unfold rewindUndoLoop; rw [wasmStepInst]
      dsimp only; rw [wasmEvalInsts_mono hOIter2 (by intro hc; cases hc) (by decide)]
      exact wasmStepInst_mono hL3 (by intro hc; cases hc) (by decide)
    conv => lhs; unfold rewindUndoLoop; rw [wasmStepInst]
    dsimp only; rw [wasmEvalInsts_mono hOIter1 (by intro hc; cases hc) (by decide)]
    exact wasmStepInst_mono hL2 (by intro hc; cases hc) (by decide)
  have hmo3Sn : wasmReadU32LE mo3 36 = some 0#32 := by
    rw [wasmReadU32LE_congr (hPo3.trans hPo2.symm) (fun k hk => ho3Fr (36 + k) (Or.inr (by omega)) (Or.inl (by unfold memSimBase; omega))),
        wasmReadU32LE_congr (hPo2.trans hPo1.symm) (fun k hk => ho2Fr (36 + k) (Or.inr (by omega)) (Or.inl (by unfold memSimBase; omega))),
        wasmReadU32LE_congr (hPo1.trans hP5D.symm) (fun k hk => ho1Fr (36 + k) (Or.inr (by omega)) (Or.inl (by unfold memSimBase; omega))), h5DSn]
  rcases deck_sim_rewind_normal_compose 1#32 0#32 3#32 3#32 m1Off pre1 a1 m5 m5D mo3 hP5 h5D (by decide) (by decide)
      hm5D h5DB0 h5DSn h5DUT hLoopOut hPo3 hmo3Sn with ⟨m6, h6Call, hP6, _, _, h6Fr⟩
  have h6LoEq : wasmReadU64LE m6 8 = wasmReadU64LE m0 8 := by
    rw [wasmReadU64LE_congr (hP6.trans hPo3.symm) (fun k hk => h6Fr (8 + k) (by omega) (Or.inl (by omega))),
        ho3Lo, h0Lo]
    apply congrArg some
    dsimp only [m1Off, m2Off]
    rw [hXorCancel, hXorCancel, hXorCancel]
  have h6HiEq : wasmReadU64LE m6 16 = wasmReadU64LE m0 16 := by
    rw [wasmReadU64LE_congr (hP6.trans hPo3.symm) (fun k hk => h6Fr (16 + k) (by omega) (Or.inl (by omega))),
        ho3Hi, h0Hi]
    apply congrArg some
    dsimp only [m1Off, m2Off]
    rw [hXorCancel, hXorCancel, hXorCancel]
  have h6S1 : wasmReadU32LE m6 (m1Off.toNat + memSimBase) = some pre1 := by
    rw [wasmReadU32LE_congr (hP6.trans hPo3.symm) (fun k hk => h6Fr _ (by unfold memSimBase; omega) (Or.inr (by unfold memSimBase; omega))), ho3S1]
  have h6S2 : wasmReadU32LE m6 (m2Off.toNat + memSimBase) = some pre2 := by
    rw [wasmReadU32LE_congr (hP6.trans hPo3.symm) (fun k hk => h6Fr _ (by unfold memSimBase; omega) (Or.inr (by unfold memSimBase; omega))),
        wasmReadU32LE_congr (hPo3.trans hPo2.symm) (fun k hk => ho3Fr _ (Or.inr (by unfold memSimBase; omega)) (by omega)), ho2S2]
  refine ⟨360000, m0a, m0, m0, m1, m2a, m2b, m2, m3, m4a, m4, m5, m6, _, _, _, _,
    evalWasmBytesCall_mono h0aCall (by intro hc; cases hc) (by decide),
    evalWasmBytesCall_mono h0Call (by intro hc; cases hc) (by decide),
    deck_sim_hash_lo_eval _ m0 360000 (by omega) h0Lo,
    deck_sim_hash_hi_eval _ m0 360000 (by omega) h0Hi,
    evalWasmBytesCall_mono hUnder (by intro hc; cases hc) (by decide),
    deck_sim_read32_eval off1 pre1 m0 360000 (by omega) h0S1,
    deck_sim_read32_eval off2 pre2 m0 360000 (by omega) h0S2,
    h1Call,
    evalWasmBytesCall_mono h2aCall (by intro hc; cases hc) (by decide),
    evalWasmBytesCall_mono h2bCall (by intro hc; cases hc) (by decide),
    evalWasmBytesCall_mono h2Call (by intro hc; cases hc) (by decide),
    deck_sim_hash_lo_eval _ m2 360000 (by omega) h2Lo,
    deck_sim_hash_hi_eval _ m2 360000 (by omega) h2Hi,
    h3Call,
    evalWasmBytesCall_mono h4aCall (by intro hc; cases hc) (by decide),
    evalWasmBytesCall_mono h4Call (by intro hc; cases hc) (by decide),
    evalWasmBytesCall_mono h5Call (by intro hc; cases hc) (by decide),
    deck_sim_read32_eval off1 a1b m5 360000 (by omega) h5S1,
    deck_sim_read32_eval off2 a2 m5 360000 (by omega) h5S2,
    deck_sim_hash_lo_eval _ m5 360000 (by omega) (h5LoEq.trans h2Lo),
    deck_sim_hash_hi_eval _ m5 360000 (by omega) (h5HiEq.trans h2Hi),
    evalWasmBytesCall_mono h6Call (by intro hc; cases hc) (by decide),
    deck_sim_read32_eval off1 pre1 m6 360000 (by omega) h6S1,
    deck_sim_read32_eval off2 pre2 m6 360000 (by omega) h6S2,
    deck_sim_hash_lo_eval _ m6 360000 (by omega) (h6LoEq.trans h0Lo),
    deck_sim_hash_hi_eval _ m6 360000 (by omega) (h6HiEq.trans h0Hi)⟩

-- ============================================================================
-- Section 5: Snapshot Overflow Restore & Clause 7b (`simOverflowAndMarkCapSafe`)
-- ============================================================================

private def rewindSnapLoop : WasmInst :=
  .loop .empty [
    .localGet 3, .i32Const 65536, .i32GeU, .brIf 1,
    .localGet 7, .localGet 3, .i32Add, .i32Load 2 0, .localSet 4,
    .localGet 3, .localGet 4, .i32Store 2 memSimBase,
    .i32Const 0, .i32Const 0, .i64Load 3 8,
      .localGet 3, .localGet 4, .call 14, .i64Xor, .i64Store 3 8,
    .i32Const 0, .i32Const 0, .i64Load 3 16,
      .localGet 3, .localGet 4, .call 15, .i64Xor, .i64Store 3 16,
    .localGet 3, .i32Const 4, .i32Add, .localSet 3,
    .br 0
  ]

/-- Single iteration of `rewindSnapLoop` body at word offset `idx < 65536`. -/
private theorem rewind_snap_loop_one_iter (base l2 l4 l5 l6 : BitVec 32)
    (idx : Nat) (hIdx : idx < 65536) (v : BitVec 32) (hLo hHi : BitVec 64)
    (mem : WasmMem) (hP : mem.pages = 16)
    (hSnap : wasmReadU32LE mem (memSnapBase + idx) = some v)
    (hRlo : wasmReadU64LE mem 8 = some hLo)
    (hRhi : wasmReadU64LE mem 16 = some hHi) :
    let iBv := BitVec.ofNat 32 idx
    let newLo := hLo ^^^ phiLoSpec iBv v
    let newHi := hHi ^^^ phiHiSpec iBv v
    ∃ mOut,
      wasmStepInst.wasmEvalInsts deckWasmAst defaultF32Oracle rewindLTypes 160
        [.localGet 3, .i32Const 65536, .i32GeU, .brIf 1,
         .localGet 7, .localGet 3, .i32Add, .i32Load 2 0, .localSet 4,
         .localGet 3, .localGet 4, .i32Store 2 memSimBase,
         .i32Const 0, .i32Const 0, .i64Load 3 8,
           .localGet 3, .localGet 4, .call 14, .i64Xor, .i64Store 3 8,
         .i32Const 0, .i32Const 0, .i64Load 3 16,
           .localGet 3, .localGet 4, .call 15, .i64Xor, .i64Store 3 16,
         .localGet 3, .i32Const 4, .i32Add, .localSet 3,
         .br 0]
        [] [.vI32 0#32, .vI32 base, .vI32 l2, .vI32 iBv, .vI32 l4, .vI32 l5, .vI32 l6, .vI32 (BitVec.ofNat 32 memSnapBase)] mem =
        .br 0 [] [.vI32 0#32, .vI32 base, .vI32 l2, .vI32 (iBv + 4#32), .vI32 v, .vI32 l5, .vI32 l6, .vI32 (BitVec.ofNat 32 memSnapBase)] mOut ∧
      mOut.pages = 16 ∧
      wasmReadU32LE mOut (memSimBase + idx) = some v ∧
      wasmReadU64LE mOut 8 = some newLo ∧
      wasmReadU64LE mOut 16 = some newHi ∧
      (∀ addr,
        (addr < 8 ∨ 24 ≤ addr) →
        (addr < memSimBase + idx ∨ memSimBase + idx + 4 ≤ addr) →
        mOut.bytes addr = mem.bytes addr) := by
  dsimp only
  let iBv := BitVec.ofNat 32 idx
  let newLo := hLo ^^^ phiLoSpec iBv v
  let newHi := hHi ^^^ phiHiSpec iBv v
  have hGeF : ¬(65536#32 ≤ iBv) := by
    rw [BitVec.le_def]; have : iBv.toNat = idx := Nat.mod_eq_of_lt (by omega)
    have h64 : (65536#32).toNat = 65536 := rfl; omega
  have hINat : iBv.toNat = idx := Nat.mod_eq_of_lt (by omega)
  have hAddSnap : (BitVec.ofNat 32 memSnapBase + iBv).toNat = memSnapBase + idx := by
    rw [BitVec.toNat_add, hINat]; unfold memSnapBase; simp [BitVec.toNat_ofNat]; omega
  have hSz : ∀ m : WasmMem, m.pages = 16 → wasmMemByteSize m = 1048576 := fun m hm => by
    unfold wasmMemByteSize; rw [hm]
  rcases wasmWriteU32LE_exists mem (memSimBase + idx) v (by rw [hSz mem hP]; unfold memSimBase; omega) with ⟨m1, hm1⟩
  have hp1 : m1.pages = 16 := (wasmWriteU32LE_pages hm1).trans hP
  rcases wasmWriteU64LE_exists m1 8 newLo (by rw [hSz m1 hp1]; omega) with ⟨m2, hm2⟩
  have hp2 : m2.pages = 16 := (wasmWriteU64LE_pages hm2).trans hp1
  rcases wasmWriteU64LE_exists m2 16 newHi (by rw [hSz m2 hp2]; omega) with ⟨m3, hm3⟩
  have hp3 : m3.pages = 16 := (wasmWriteU64LE_pages hm3).trans hp2
  have hRlo1 : wasmReadU64LE m1 8 = some hLo := by
    rw [wasmReadU64LE_writeU32LE_disjoint hm1 (Or.inl (by unfold memSimBase; omega)), hRlo]
  have hRhi2 : wasmReadU64LE m2 16 = some hHi := by
    rw [wasmReadU64LE_writeU64LE_disjoint hm2 (Or.inr (by omega)),
        wasmReadU64LE_writeU32LE_disjoint hm1 (Or.inl (by unfold memSimBase; omega)), hRhi]
  let locs1 : List WasmVal :=
    [.vI32 0#32, .vI32 base, .vI32 l2, .vI32 iBv, .vI32 v, .vI32 l5, .vI32 l6, .vI32 (BitVec.ofNat 32 memSnapBase)]
  have hA : wasmStepInst.wasmEvalInsts deckWasmAst defaultF32Oracle rewindLTypes 30
      [.localGet 3, .i32Const 65536, .i32GeU, .brIf 1,
       .localGet 7, .localGet 3, .i32Add, .i32Load 2 0, .localSet 4,
       .localGet 3, .localGet 4, .i32Store 2 memSimBase,
       .i32Const 0, .i32Const 0, .i64Load 3 8, .localGet 3, .localGet 4]
      [] [.vI32 0#32, .vI32 base, .vI32 l2, .vI32 iBv, .vI32 l4, .vI32 l5, .vI32 l6, .vI32 (BitVec.ofNat 32 memSnapBase)] mem =
      .ok [.vI32 v, .vI32 iBv, .vI64 hLo, .vI32 0#32] locs1 m1 := by
    have hGeF' : ¬(65536 ≤ idx % 4294967296) := by omega
    have hSnap' : wasmReadU32LE mem ((memSnapBase + idx) % 4294967296) = some v := by
      rw [Nat.mod_eq_of_lt (by unfold memSnapBase; omega)]; exact hSnap
    have hm1' : wasmWriteU32LE mem (idx % 4294967296 + memSimBase) v = some m1 := by
      rw [Nat.mod_eq_of_lt (by omega), Nat.add_comm]; exact hm1
    simp [locs1, rewindLTypes, wasmStepInst.wasmEvalInsts, wasmStepInst, popI32,
      hGeF', hSnap', hm1', hRlo1, iBv, WasmVal.valType, wasmValType_beq_self, List.set]
  have hB : wasmStepInst.wasmEvalInsts deckWasmAst defaultF32Oracle rewindLTypes 50
      [.call 14, .i64Xor, .i64Store 3 8,
       .i32Const 0, .i32Const 0, .i64Load 3 16, .localGet 3, .localGet 4]
      [.vI32 v, .vI32 iBv, .vI64 hLo, .vI32 0#32] locs1 m1 =
      .ok [.vI32 v, .vI32 iBv, .vI64 hHi, .vI32 0#32] locs1 m2 := by
    have hS := call_phi_lo_step iBv v rewindLTypes [.vI64 hLo, .vI32 0#32] locs1 m1
    have hR : wasmStepInst.wasmEvalInsts deckWasmAst defaultF32Oracle rewindLTypes 20
        [.i64Xor, .i64Store 3 8, .i32Const 0, .i32Const 0, .i64Load 3 16, .localGet 3, .localGet 4]
        [.vI64 (phiLoSpec iBv v), .vI64 hLo, .vI32 0#32] locs1 m1 =
        .ok [.vI32 v, .vI32 iBv, .vI64 hHi, .vI32 0#32] locs1 m2 := by
      simp [locs1, wasmStepInst.wasmEvalInsts, wasmStepInst, popI32, popI64, hm2, hRhi2, newLo]
    exact wasmEvalInsts_mono (wasmEvalInsts_cons_ok hS hR (by intro hc; cases hc)) (by intro hc; cases hc) (by omega)
  have hC : wasmStepInst.wasmEvalInsts deckWasmAst defaultF32Oracle rewindLTypes 50
      [.call 15, .i64Xor, .i64Store 3 16,
       .localGet 3, .i32Const 4, .i32Add, .localSet 3, .br 0]
      [.vI32 v, .vI32 iBv, .vI64 hHi, .vI32 0#32] locs1 m2 =
      .br 0 [] [.vI32 0#32, .vI32 base, .vI32 l2, .vI32 (iBv + 4#32), .vI32 v, .vI32 l5, .vI32 l6, .vI32 (BitVec.ofNat 32 memSnapBase)] m3 := by
    have hS := call_phi_hi_step iBv v rewindLTypes [.vI64 hHi, .vI32 0#32] locs1 m2
    have hR : wasmStepInst.wasmEvalInsts deckWasmAst defaultF32Oracle rewindLTypes 20
        [.i64Xor, .i64Store 3 16, .localGet 3, .i32Const 4, .i32Add, .localSet 3, .br 0]
        [.vI64 (phiHiSpec iBv v), .vI64 hHi, .vI32 0#32] locs1 m2 =
        .br 0 [] [.vI32 0#32, .vI32 base, .vI32 l2, .vI32 (iBv + 4#32), .vI32 v, .vI32 l5, .vI32 l6, .vI32 (BitVec.ofNat 32 memSnapBase)] m3 := by
      simp [locs1, rewindLTypes, wasmStepInst.wasmEvalInsts, wasmStepInst, popI32, popI64,
        hm3, newHi, WasmVal.valType, wasmValType_beq_self, List.set]
    exact wasmEvalInsts_mono (wasmEvalInsts_cons_ok hS hR (by intro hc; cases hc)) (by intro hc; cases hc) (by omega)
  have hBC := wasmEvalInsts_append_ok hB hC (by intro hc; cases hc)
  have hABC := wasmEvalInsts_append_ok hA hBC (by intro hc; cases hc)
  refine ⟨m3, wasmEvalInsts_mono hABC (by intro hc; cases hc) (by decide), hp3, ?_, ?_,
    wasmReadU64LE_writeU64LE_same hm3, ?_⟩
  · rw [wasmReadU32LE_writeU64LE_disjoint hm3 (Or.inr (by unfold memSimBase; omega)),
        wasmReadU32LE_writeU64LE_disjoint hm2 (Or.inr (by unfold memSimBase; omega))]
    exact wasmReadU32LE_writeU32LE_same hm1
  · rw [wasmReadU64LE_writeU64LE_disjoint hm3 (Or.inl (by omega))]
    exact wasmReadU64LE_writeU64LE_same hm2
  · intro addr hH hS
    rw [wasmWriteU64LE_bytes_ne hm3 (by omega),
        wasmWriteU64LE_bytes_ne hm2 (by omega),
        wasmWriteU32LE_bytes_ne hm1 hS]

/-- Inductive tail of `rewindSnapLoop` when every remaining snapshot slot `k ∈ [16384 - rem, 16384)` is `0#32`:
    zeroes `SIM[k*4]` and preserves `hashLo`/`hashHi` unchanged. -/
private theorem rewind_snap_loop_zero_tail (rem : Nat) (hRem : rem ≤ 16383)
    (base l2 l4 l5 l6 : BitVec 32) (hLo hHi : BitVec 64)
    (mem : WasmMem) (hP : mem.pages = 16)
    (hAllZero : ∀ j, 16384 - rem ≤ j → j < 16384 → wasmReadU32LE mem (memSnapBase + j * 4) = some 0#32)
    (hRlo : wasmReadU64LE mem 8 = some hLo)
    (hRhi : wasmReadU64LE mem 16 = some hHi) :
    let i0 := BitVec.ofNat 32 ((16384 - rem) * 4)
    ∃ l4' m',
      wasmStepInst deckWasmAst defaultF32Oracle rewindLTypes (rem * 170 + 16)
        rewindSnapLoop [] [.vI32 0#32, .vI32 base, .vI32 l2, .vI32 i0, .vI32 l4, .vI32 l5, .vI32 l6, .vI32 (BitVec.ofNat 32 memSnapBase)] mem =
        .br 0 [] [.vI32 0#32, .vI32 base, .vI32 l2, .vI32 65536#32, .vI32 l4', .vI32 l5, .vI32 l6, .vI32 (BitVec.ofNat 32 memSnapBase)] m' ∧
      m'.pages = 16 ∧
      wasmReadU64LE m' 8 = some hLo ∧
      wasmReadU64LE m' 16 = some hHi ∧
      (∀ j, 16384 - rem ≤ j → j < 16384 → wasmReadU32LE m' (memSimBase + j * 4) = some 0#32) ∧
      (∀ addr, (addr < 8 ∨ 24 ≤ addr) →
        (addr < memSimBase + (16384 - rem) * 4 ∨ memSimBase + 65536 ≤ addr) →
        m'.bytes addr = mem.bytes addr) := by
  induction rem generalizing mem l4 with
  | zero =>
    refine ⟨l4, mem, ?_, hP, hRlo, hRhi, fun j h1 h2 => by omega, fun _ _ _ => rfl⟩
    unfold rewindSnapLoop; rw [wasmStepInst]
    simp [wasmStepInst.wasmEvalInsts, wasmStepInst, popI32]
  | succ k ih =>
    let j0 := 16384 - (k + 1)
    have hIdx : j0 * 4 < 65536 := by omega
    rcases rewind_snap_loop_one_iter base l2 l4 l5 l6 (j0 * 4) hIdx 0#32 hLo hHi mem hP
        (hAllZero j0 (by omega) (by omega)) hRlo hRhi with
      ⟨m1, hIter, hp1, hSim1, hLo1, hHi1, hFr1⟩
    have hPhi0Lo : phiLoSpec (BitVec.ofNat 32 (j0 * 4)) 0#32 = 0#64 := rfl
    have hPhi0Hi : phiHiSpec (BitVec.ofNat 32 (j0 * 4)) 0#32 = 0#64 := rfl
    rw [hPhi0Lo, BitVec.xor_zero] at hLo1
    rw [hPhi0Hi, BitVec.xor_zero] at hHi1
    have hAllZero1 : ∀ j, 16384 - k ≤ j → j < 16384 → wasmReadU32LE m1 (memSnapBase + j * 4) = some 0#32 := by
      intro j hj1 hj2
      rw [wasmReadU32LE_congr (hp1.trans hP.symm) (fun b hb => hFr1 _ (Or.inr (by unfold memSnapBase; omega))
        (Or.inr (by unfold memSimBase memSnapBase; omega)))]
      exact hAllZero j (by omega) hj2
    rcases ih (by omega) 0#32 m1 hp1 hAllZero1 hLo1 hHi1 with
      ⟨l4', m', hNext, hPm', hLo', hHi', hZero', hFr'⟩
    have hNextIdx : BitVec.ofNat 32 (j0 * 4) + 4#32 = BitVec.ofNat 32 ((16384 - k) * 4) := by
      apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    rw [hNextIdx] at hIter
    refine ⟨l4', m', ?_, hPm', hLo', hHi', ?_, ?_⟩
    · conv => lhs; unfold rewindSnapLoop; rw [wasmStepInst]
      dsimp only
      rw [wasmEvalInsts_mono hIter (by intro hc; cases hc) (by omega)]
      exact wasmStepInst_mono hNext (by intro hc; cases hc) (by omega)
    · intro j hj1 hj2
      by_cases hEq : j = j0
      · subst hEq
        rw [wasmReadU32LE_congr (hPm'.trans hp1.symm) (fun b hb => hFr' _ (Or.inr (by unfold memSimBase; omega)) (Or.inl (by omega))), hSim1]
      · exact hZero' j (by omega) hj2
    · intro addr hH hS
      rw [hFr' addr hH (by omega), hFr1 addr hH (by omega)]

theorem clause7b_simOverflowAndMarkCapSafe :
    ∃ fuel mPre mMk mFull mWr mRew hLo0 hHi0 mCap0 mCap1 mCapRes,
      evalWasmBytesCall runtimeWasmEmitterImpl.deckWasmBytes "deck_sim_write32" [.vI32 0#32, .vI32 0x11223344#32] (emptyWasmMem 16) fuel =
        .ok [.vI32 0#32] mPre ∧
      evalWasmBytesCall runtimeWasmEmitterImpl.deckWasmBytes "deck_sim_hash_lo" [] mPre fuel = .ok [.vI64 hLo0] mPre ∧
      evalWasmBytesCall runtimeWasmEmitterImpl.deckWasmBytes "deck_sim_hash_hi" [] mPre fuel = .ok [.vI64 hHi0] mPre ∧
      evalWasmBytesCall runtimeWasmEmitterImpl.deckWasmBytes "deck_sim_mark" [] mPre fuel = .ok [.vI32 1#32] mMk ∧
      wasmWriteU32LE mMk 0 (BitVec.ofNat 32 wasmMemUndoRingCap) = some mFull ∧
      evalWasmBytesCall runtimeWasmEmitterImpl.deckWasmBytes "deck_sim_write32" [.vI32 4#32, .vI32 0x55667788#32] mFull fuel =
        .ok [.vI32 4#32] mWr ∧
      evalWasmBytesCall runtimeWasmEmitterImpl.deckWasmBytes "deck_sim_read32" [.vI32 0#32] mWr fuel = .ok [.vI32 0x11223344#32] mWr ∧
      evalWasmBytesCall runtimeWasmEmitterImpl.deckWasmBytes "deck_sim_rewind" [] mWr fuel = .ok [.vI32 16384#32] mRew ∧
      evalWasmBytesCall runtimeWasmEmitterImpl.deckWasmBytes "deck_sim_read32" [.vI32 0#32] mRew fuel = .ok [.vI32 0x11223344#32] mRew ∧
      evalWasmBytesCall runtimeWasmEmitterImpl.deckWasmBytes "deck_sim_read32" [.vI32 4#32] mRew fuel = .ok [.vI32 0#32] mRew ∧
      evalWasmBytesCall runtimeWasmEmitterImpl.deckWasmBytes "deck_sim_hash_lo" [] mRew fuel = .ok [.vI64 hLo0] mRew ∧
      evalWasmBytesCall runtimeWasmEmitterImpl.deckWasmBytes "deck_sim_hash_hi" [] mRew fuel = .ok [.vI64 hHi0] mRew ∧
      evalWasmBytesCall runtimeWasmEmitterImpl.deckWasmBytes "deck_sim_write32" [.vI32 0#32, .vI32 0xCAFEBABE#32] (emptyWasmMem 16) fuel =
        .ok [.vI32 0#32] mCap0 ∧
      wasmWriteU32LE mCap0 4 (BitVec.ofNat 32 wasmMemMarkStackCap) = some mCap1 ∧
      evalWasmBytesCall runtimeWasmEmitterImpl.deckWasmBytes "deck_sim_mark" [] mCap1 fuel = .ok [.vI32 0xFFFFFFFF#32] mCapRes ∧
      evalWasmBytesCall runtimeWasmEmitterImpl.deckWasmBytes "deck_sim_read32" [.vI32 0#32] mCapRes fuel = .ok [.vI32 0xCAFEBABE#32] mCapRes := by
  have hE0 := wasmReadU32LE_empty 16
  have hE64 := wasmReadU64LE_empty 16
  have hSz : ∀ m : WasmMem, m.pages = 16 → wasmMemByteSize m = 1048576 := fun m hm => by
    unfold wasmMemByteSize; rw [hm]
  -- Part A: UNDO_RING overflow snapshot fallback
  rcases deck_sim_write32_depth0 0#32 0x11223344#32 0#32 0#64 0#64 (emptyWasmMem 16) rfl
      (hE0 _ (by simp [memSimBase])) (hE0 4 (by omega)) (hE64 8 (by omega)) (hE64 16 (by omega)) with
    ⟨mPre, hPreCall, hPPre, hPreS0, hPreLo, hPreHi, hPreFr⟩
  have hPreR : ∀ a, a + 4 ≤ 40 → (a + 4 ≤ 8 ∨ 24 ≤ a) → wasmReadU32LE mPre a = some 0#32 := fun a ha hH => by
    rw [wasmReadU32LE_congr hPPre (fun k hk => hPreFr (a + k) (by omega)
      (Or.inl (by unfold memGateBmBase; omega)) (Or.inl (by unfold memSimBase; omega)))]
    exact hE0 a (by omega)
  rcases deck_sim_mark_eval 0#32 0#32 mPre hPPre (hPreR 4 (by omega) (by omega)) (by decide) (hPreR 0 (by omega) (by omega)) with
    ⟨mMk, hMkCall, hPMk, hMkD, hMkB0, hMkSnap, hMkFr⟩
  rcases wasmWriteU32LE_exists mMk 0 (BitVec.ofNat 32 wasmMemUndoRingCap) (by rw [hSz mMk hPMk]; omega) with ⟨mFull, hmFull⟩
  have hPFull : mFull.pages = 16 := (wasmWriteU32LE_pages hmFull).trans hPMk
  have hFullS0 : wasmReadU32LE mFull memSimBase = some 0x11223344#32 := by
    rw [wasmReadU32LE_writeU32LE_disjoint hmFull (Or.inr (by unfold memSimBase; omega)),
        wasmReadU32LE_congr (hPMk.trans hPPre.symm) (fun k hk => hMkFr (memSimBase + k)
          (Or.inr (by unfold memSimBase; omega)) (Or.inr (by simp [memSimBase]; omega))
          (Or.inr (by unfold memGateBmBase memSimBase; omega)) (Or.inl (by simp [memSimBase, memSnapBase]; omega)))]
    simpa using hPreS0
  have hFullS4 : wasmReadU32LE mFull (4 + memSimBase) = some 0#32 := by
    rw [wasmReadU32LE_writeU32LE_disjoint hmFull (Or.inr (by unfold memSimBase; omega)),
        wasmReadU32LE_congr (hPMk.trans hPPre.symm) (fun k hk => hMkFr (4 + memSimBase + k)
          (Or.inr (by unfold memSimBase; omega)) (Or.inr (by simp [memSimBase]; omega))
          (Or.inr (by unfold memGateBmBase memSimBase; omega)) (Or.inl (by simp [memSimBase, memSnapBase]; omega))),
        wasmReadU32LE_congr hPPre (fun k hk => hPreFr (4 + memSimBase + k)
          (Or.inr (by unfold memSimBase; omega)) (Or.inr (by unfold memGateBmBase memSimBase; omega)) (Or.inr (by simp [memSimBase])))]
    exact hE0 _ (by unfold memSimBase; omega)
  have hFullD : wasmReadU32LE mFull 4 = some 1#32 := by
    rw [wasmReadU32LE_writeU32LE_disjoint hmFull (Or.inr (by omega)), hMkD]; rfl
  have hFullSn0 : wasmReadU32LE mFull 36 = some 0#32 := by
    rw [wasmReadU32LE_writeU32LE_disjoint hmFull (Or.inr (by omega)),
        wasmReadU32LE_congr (hPMk.trans hPPre.symm) (fun k hk => hMkFr (36 + k) (Or.inr (by omega))
          (Or.inl (by omega)) (Or.inl (by unfold memGateBmBase; omega)) (Or.inl (by simp [memSnapBase]; omega)))]
    exact hPreR 36 (by omega) (by omega)
  have hFullLo := ((wasmReadU64LE_writeU32LE_disjoint hmFull (Or.inr (by omega))).trans
      (wasmReadU64LE_congr (hPMk.trans hPPre.symm) (fun k hk => hMkFr (8 + k) (Or.inr (by omega))
        (Or.inl (by omega)) (Or.inl (by unfold memGateBmBase; omega)) (Or.inl (by simp [memSnapBase]; omega))))).trans hPreLo
  have hFullHi := ((wasmReadU64LE_writeU32LE_disjoint hmFull (Or.inr (by omega))).trans
      (wasmReadU64LE_congr (hPMk.trans hPPre.symm) (fun k hk => hMkFr (16 + k) (Or.inr (by omega))
        (Or.inl (by omega)) (Or.inl (by unfold memGateBmBase; omega)) (Or.inl (by simp [memSnapBase]; omega))))).trans hPreHi
  rcases deck_sim_write32_overflow 4#32 0x55667788#32 0#32 (BitVec.ofNat 32 wasmMemUndoRingCap) 1#32 _ _ mFull hPFull
      (by simpa using hFullS4) hFullD (by decide) (wasmReadU32LE_writeU32LE_same hmFull)
      (by unfold memUndoRingCap wasmMemUndoRingCap; decide) hFullSn0 hFullLo hFullHi with
    ⟨mWr, hWrCall, hPWr, hWrSn, _, _, _, hWrFr⟩
  have hWrS0 : wasmReadU32LE mWr memSimBase = some 0x11223344#32 := by
    rw [wasmReadU32LE_congr (hPWr.trans hPFull.symm) (fun k hk => hWrFr (memSimBase + k)
      (Or.inr (by unfold memSimBase; omega)) (Or.inr (by unfold memSimBase; omega))
      (Or.inr (by unfold memGateBmBase memSimBase; omega)) (Or.inl (by simp; omega))), hFullS0]
  -- Overflow rewind on `mWr`: depth=1, base=0, snapSaved=1 -> runs 16384-word restore loop!
  rcases wasmWriteU32LE_exists mWr 4 0#32 (by rw [hSz mWr hPWr]; omega) with ⟨mrD, hmrD⟩
  have hPrD : mrD.pages = 16 := (wasmWriteU32LE_pages hmrD).trans hPWr
  rcases wasmWriteU64LE_exists mrD 8 0#64 (by rw [hSz mrD hPrD]; omega) with ⟨mrZ1, hmrZ1⟩
  have hPrZ1 : mrZ1.pages = 16 := (wasmWriteU64LE_pages hmrZ1).trans hPrD
  rcases wasmWriteU64LE_exists mrZ1 16 0#64 (by rw [hSz mrZ1 hPrZ1]; omega) with ⟨mrZ2, hmrZ2⟩
  have hPrZ2 : mrZ2.pages = 16 := (wasmWriteU64LE_pages hmrZ2).trans hPrZ1
  have hSnapAtZ2 : ∀ k < 16384, wasmReadU32LE mrZ2 (memSnapBase + k * 4) = wasmReadU32LE mPre (memSimBase + k * 4) := by
    intro k hk
    rw [wasmReadU32LE_writeU64LE_disjoint hmrZ2 (Or.inr (by unfold memSnapBase; omega)),
        wasmReadU32LE_writeU64LE_disjoint hmrZ1 (Or.inr (by unfold memSnapBase; omega)),
        wasmReadU32LE_writeU32LE_disjoint hmrD (Or.inr (by unfold memSnapBase; omega)),
        wasmReadU32LE_congr (hPWr.trans hPFull.symm) (fun b hb => hWrFr (memSnapBase + k * 4 + b)
          (Or.inr (by unfold memSnapBase; omega)) (Or.inr (by unfold memSnapBase; omega))
          (Or.inr (by unfold memGateBmBase memSnapBase; omega)) (Or.inr (by simp [memSimBase, memSnapBase]; omega))),
        wasmReadU32LE_writeU32LE_disjoint hmFull (Or.inr (by unfold memSnapBase; omega))]
    simpa using hMkSnap k hk
  have hZ2Snap0 : wasmReadU32LE mrZ2 (memSnapBase + 0) = some 0x11223344#32 := by
    rw [show memSnapBase + 0 = memSnapBase + 0 * 4 by omega, hSnapAtZ2 0 (by omega)]; simpa using hPreS0
  have hZ2SnapPos : ∀ j, 1 ≤ j → j < 16384 → wasmReadU32LE mrZ2 (memSnapBase + j * 4) = some 0#32 := by
    intro j hj1 hj2
    rw [hSnapAtZ2 j hj2, wasmReadU32LE_congr hPPre (fun b hb => hPreFr (memSimBase + j * 4 + b)
      (Or.inr (by unfold memSimBase; omega)) (Or.inr (by unfold memGateBmBase memSimBase; omega)) (Or.inr (by simp; omega)))]
    exact hE0 _ (by unfold memSimBase; omega)
  have hZ2Lo : wasmReadU64LE mrZ2 8 = some 0#64 := by
    rw [wasmReadU64LE_writeU64LE_disjoint hmrZ2 (Or.inl (by omega))]; exact wasmReadU64LE_writeU64LE_same hmrZ1
  rcases rewind_snap_loop_one_iter 0#32 0#32 0#32 0#32 0#32 0 (by omega) 0x11223344#32 0#64 0#64 mrZ2 hPrZ2
      hZ2Snap0 hZ2Lo (wasmReadU64LE_writeU64LE_same hmrZ2) with
    ⟨ms0, hIter0, hPs0, hs0S0, hs0Lo, hs0Hi, hs0Fr⟩
  have hs0SnapPos : ∀ j, 16384 - 16383 ≤ j → j < 16384 → wasmReadU32LE ms0 (memSnapBase + j * 4) = some 0#32 := by
    intro j hj1 hj2
    rw [wasmReadU32LE_congr (hPs0.trans hPrZ2.symm) (fun b hb => hs0Fr _ (Or.inr (by unfold memSnapBase; omega))
      (Or.inr (by unfold memSimBase memSnapBase; omega)))]
    exact hZ2SnapPos j (by omega) hj2
  rcases rewind_snap_loop_zero_tail 16383 (Nat.le_refl _) 0#32 0#32 0x11223344#32 0#32 0#32 _ _ ms0 hPs0
      hs0SnapPos hs0Lo hs0Hi with ⟨l4', msEnd, hTailLoop, hPsEnd, hsEndLo, hsEndHi, hsEndZ, hsEndFr⟩
  rcases wasmWriteU32LE_exists msEnd 0 0#32 (by rw [hSz msEnd hPsEnd]; omega) with ⟨mRew1, hmRew1⟩
  have hPRew1 : mRew1.pages = 16 := (wasmWriteU32LE_pages hmRew1).trans hPsEnd
  rcases wasmWriteU32LE_exists mRew1 36 0#32 (by rw [hSz mRew1 hPRew1]; omega) with ⟨mRew, hmRew⟩
  have hPRew : mRew.pages = 16 := (wasmWriteU32LE_pages hmRew).trans hPRew1
  have hWrD : wasmReadU32LE mWr 4 = some 1#32 := by
    rw [wasmReadU32LE_congr (hPWr.trans hPFull.symm) (fun b hb => hWrFr (4 + b) (Or.inl (by omega))
      (Or.inl (by omega)) (Or.inl (by unfold memGateBmBase; omega)) (Or.inl (by unfold memSimBase; omega))), hFullD]
  have hRD_B0 : wasmReadU32LE mrD 256 = some 0#32 := by
    rw [wasmReadU32LE_writeU32LE_disjoint hmrD (Or.inr (by omega)),
        wasmReadU32LE_congr (hPWr.trans hPFull.symm) (fun b hb => hWrFr (256 + b) (Or.inr (by omega))
          (Or.inr (by omega)) (Or.inl (by unfold memGateBmBase; omega)) (Or.inl (by unfold memSimBase; omega))),
        wasmReadU32LE_writeU32LE_disjoint hmFull (Or.inr (by omega))]
    simpa using hMkB0
  have hRD_Sn : wasmReadU32LE mrD 36 = some 1#32 := by
    rw [wasmReadU32LE_writeU32LE_disjoint hmrD (Or.inr (by omega)), hWrSn]
  have hRewCall : evalWasmBytesCall emitDeckWasmBytes "deck_sim_rewind" [] mWr 3000000 = .ok [.vI32 16384#32] mRew := by
    have hSnapFullLoop : wasmStepInst deckWasmAst defaultF32Oracle rewindLTypes 2800000 rewindSnapLoop []
        [.vI32 0#32, .vI32 0#32, .vI32 0#32, .vI32 0#32, .vI32 0#32, .vI32 0#32, .vI32 0#32, .vI32 (BitVec.ofNat 32 memSnapBase)] mrZ2 =
        .br 0 [] [.vI32 0#32, .vI32 0#32, .vI32 0#32, .vI32 65536#32, .vI32 l4', .vI32 0#32, .vI32 0#32, .vI32 (BitVec.ofNat 32 memSnapBase)] msEnd := by
      conv => lhs; unfold rewindSnapLoop; rw [wasmStepInst]
      dsimp only
      have hIt0 := wasmEvalInsts_mono (f' := 2799999) hIter0 (by intro hc; cases hc) (by decide)
      have h0Eq : BitVec.ofNat 32 0 = 0#32 := rfl
      have h4Eq : 0#32 + 4#32 = BitVec.ofNat 32 ((16384 - 16383) * 4) := rfl
      rw [h0Eq, h4Eq] at hIt0
      rw [hIt0]
      exact wasmStepInst_mono hTailLoop (by intro hc; cases hc) (by decide)
    have hOvBranch : wasmStepInst.wasmEvalInsts deckWasmAst defaultF32Oracle rewindLTypes 2900000
        rewindOvThenBody []
        [.vI32 0#32, .vI32 0#32, .vI32 0#32, .vI32 0#32, .vI32 0#32, .vI32 0#32, .vI32 0#32, .vI32 1#32] mrD =
        .ok [.vI32 16384#32] [.vI32 0#32, .vI32 0#32, .vI32 0#32, .vI32 65536#32, .vI32 l4', .vI32 0#32, .vI32 0#32, .vI32 (BitVec.ofNat 32 memSnapBase)] mRew1 := by
      have hSetup : wasmStepInst.wasmEvalInsts deckWasmAst defaultF32Oracle rewindLTypes 30
          [.localGet 0, .i32Eqz,
           .ifElse (.val .i32) [.i32Const (Int.ofNat memSnapBase)] [
             .i32Const (Int.ofNat memSnap1Base),
             .localGet 0, .i32Const 1, .i32Sub, .i32Const 65536, .i32Mul, .i32Add
           ],
           .localSet 7,
           .i32Const 0, .i64Const 0, .i64Store 3 8,
           .i32Const 0, .i64Const 0, .i64Store 3 16,
           .i32Const 0, .localSet 3]
          [] [.vI32 0#32, .vI32 0#32, .vI32 0#32, .vI32 0#32, .vI32 0#32, .vI32 0#32, .vI32 0#32, .vI32 1#32] mrD =
          .ok [] [.vI32 0#32, .vI32 0#32, .vI32 0#32, .vI32 0#32, .vI32 0#32, .vI32 0#32, .vI32 0#32, .vI32 (BitVec.ofNat 32 memSnapBase)] mrZ2 := by
        simp [rewindLTypes, wasmStepInst.wasmEvalInsts, wasmStepInst, popI32, popI64,
          hmrZ1, hmrZ2, WasmVal.valType, wasmValType_beq_self, List.set, checkBlockExitExact]
      have hBlk : wasmStepInst.wasmEvalInsts deckWasmAst defaultF32Oracle rewindLTypes 2850000
          [.block .empty [rewindSnapLoop]]
          [] [.vI32 0#32, .vI32 0#32, .vI32 0#32, .vI32 0#32, .vI32 0#32, .vI32 0#32, .vI32 0#32, .vI32 (BitVec.ofNat 32 memSnapBase)] mrZ2 =
          .ok [] [.vI32 0#32, .vI32 0#32, .vI32 0#32, .vI32 65536#32, .vI32 l4', .vI32 0#32, .vI32 0#32, .vI32 (BitVec.ofNat 32 memSnapBase)] msEnd := by
        rw [wasmStepInst.wasmEvalInsts.eq_def]; dsimp only
        rw [wasmStepInst.eq_def]; dsimp only
        rw [wasmStepInst.wasmEvalInsts.eq_def]; dsimp only
        rw [wasmStepInst_mono hSnapFullLoop (by intro hc; cases hc) (by decide)]; rfl
      have hEnd : wasmStepInst.wasmEvalInsts deckWasmAst defaultF32Oracle rewindLTypes 10
          [.i32Const 0, .localGet 1, .i32Store 2 0, .i32Const 16384]
          [] [.vI32 0#32, .vI32 0#32, .vI32 0#32, .vI32 65536#32, .vI32 l4', .vI32 0#32, .vI32 0#32, .vI32 (BitVec.ofNat 32 memSnapBase)] msEnd =
          .ok [.vI32 16384#32] [.vI32 0#32, .vI32 0#32, .vI32 0#32, .vI32 65536#32, .vI32 l4', .vI32 0#32, .vI32 0#32, .vI32 (BitVec.ofNat 32 memSnapBase)] mRew1 := by
        simp [wasmStepInst.wasmEvalInsts, wasmStepInst, popI32, hmRew1]
      have h23 := wasmEvalInsts_append_ok hBlk hEnd (by intro hc; cases hc)
      have h123 := wasmEvalInsts_append_ok hSetup h23 (by intro hc; cases hc)
      exact wasmEvalInsts_mono h123 (by intro hc; cases hc) (by decide)
    rw [evalWasmBytesCall_deck]
    unfold evalWasmCall
    have hE : findExportFunc deckWasmAst "deck_sim_rewind" = some 5 := by decide
    rw [hE]
    have hFn : deckWasmAst.funcs[5]? = some deckSimRewindFunc := rfl
    have hFt : deckWasmAst.types[0]? = some { params := [], results := [.i32] } := rfl
    have hTi : deckSimRewindFunc.typeIdx = 0 := rfl
    have hLoc : deckSimRewindFunc.locals = rewindLTypes := rfl
    simp only [hFn, hTi, hFt, checkValTypes, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
      hLoc, List.nil_append, rewindLTypes, List.map_cons, List.map_nil, WasmValType.zeroVal]
    have hPre0 : wasmStepInst.wasmEvalInsts deckWasmAst defaultF32Oracle rewindLTypes 10
        [.i32Const 0, .i32Load 2 4, .localTee 0, .i32Eqz] []
        [.vI32 0#32, .vI32 0#32, .vI32 0#32, .vI32 0#32, .vI32 0#32, .vI32 0#32, .vI32 0#32, .vI32 0#32] mWr =
        .ok [.vI32 0#32] [.vI32 1#32, .vI32 0#32, .vI32 0#32, .vI32 0#32, .vI32 0#32, .vI32 0#32, .vI32 0#32, .vI32 0#32] mWr := by
      simp [rewindLTypes, wasmStepInst.wasmEvalInsts, wasmStepInst, popI32, hWrD,
        WasmVal.valType, wasmValType_beq_self, List.set]
    have hElseBody : wasmStepInst.wasmEvalInsts deckWasmAst defaultF32Oracle rewindLTypes 2950000
        rewindElseBody []
        [.vI32 1#32, .vI32 0#32, .vI32 0#32, .vI32 0#32, .vI32 0#32, .vI32 0#32, .vI32 0#32, .vI32 0#32] mWr =
        .ok [.vI32 16384#32] [.vI32 0#32, .vI32 0#32, .vI32 0#32, .vI32 65536#32, .vI32 l4', .vI32 0#32, .vI32 16384#32, .vI32 (BitVec.ofNat 32 memSnapBase)] mRew := by
      have hStep1 : wasmStepInst.wasmEvalInsts deckWasmAst defaultF32Oracle rewindLTypes 30
          [.i32Const 0, .localGet 0, .i32Const 1, .i32Sub, .localTee 0, .i32Store 2 4,
           .localGet 0, .i32Const 4, .i32Mul, .i32Load 2 256, .localSet 1,
           .i32Const 0, .i32Load 2 36, .localTee 7, .i32Eqz, .i32Eqz,
           .localGet 7, .localGet 0, .i32Const 1, .i32Add, .i32LeU, .i32And,
           .localGet 0, .i32Const 4, .i32LtU, .i32And]
          [] [.vI32 1#32, .vI32 0#32, .vI32 0#32, .vI32 0#32, .vI32 0#32, .vI32 0#32, .vI32 0#32, .vI32 0#32] mWr =
          .ok [.vI32 1#32] [.vI32 0#32, .vI32 0#32, .vI32 0#32, .vI32 0#32, .vI32 0#32, .vI32 0#32, .vI32 0#32, .vI32 1#32] mrD := by
        simp [rewindLTypes, wasmStepInst.wasmEvalInsts, wasmStepInst, popI32, hmrD, hRD_B0, hRD_Sn,
          WasmVal.valType, wasmValType_beq_self, List.set]
      have hIf2 : wasmStepInst deckWasmAst defaultF32Oracle rewindLTypes 2910000
          rewindInnerIf
          [.vI32 1#32] [.vI32 0#32, .vI32 0#32, .vI32 0#32, .vI32 0#32, .vI32 0#32, .vI32 0#32, .vI32 0#32, .vI32 1#32] mrD =
          .ok [.vI32 16384#32] [.vI32 0#32, .vI32 0#32, .vI32 0#32, .vI32 65536#32, .vI32 l4', .vI32 0#32, .vI32 0#32, .vI32 (BitVec.ofNat 32 memSnapBase)] mRew1 := by
        have hIfEq : rewindInnerIf = .ifElse (.val .i32) rewindOvThenBody
            [.i32Const 0, .i32Load 2 0, .localSet 2, .i32Const 0, .localSet 6,
             .block .empty [rewindUndoLoop], .i32Const 0, .localGet 1, .i32Store 2 0, .localGet 6] := rfl
        rw [hIfEq, wasmStepInst.eq_def]; dsimp only
        simp only [popI32, show (1#32 != 0#32) = true from rfl, ↓reduceIte]
        rw [wasmEvalInsts_mono (f' := 2909999) hOvBranch (by intro hc; cases hc) (by decide)]
        simp [checkBlockExitExact, WasmVal.valType, wasmValType_beq_self]
      have hTail : wasmStepInst.wasmEvalInsts deckWasmAst defaultF32Oracle rewindLTypes 20
          [.localSet 6, .localGet 0, .i32Eqz,
           .ifElse .empty [.i32Const 0, .i32Const 0, .i32Store 2 36] [], .localGet 6]
          [.vI32 16384#32] [.vI32 0#32, .vI32 0#32, .vI32 0#32, .vI32 65536#32, .vI32 l4', .vI32 0#32, .vI32 0#32, .vI32 (BitVec.ofNat 32 memSnapBase)] mRew1 =
          .ok [.vI32 16384#32] [.vI32 0#32, .vI32 0#32, .vI32 0#32, .vI32 65536#32, .vI32 l4', .vI32 0#32, .vI32 16384#32, .vI32 (BitVec.ofNat 32 memSnapBase)] mRew := by
        simp [rewindLTypes, wasmStepInst.wasmEvalInsts, wasmStepInst, popI32, hmRew,
          WasmVal.valType, wasmValType_beq_self, List.set, checkBlockExitExact]
      have h23 := wasmEvalInsts_cons_ok hIf2 hTail (by intro hc; cases hc)
      have h123 := wasmEvalInsts_append_ok hStep1 h23 (by intro hc; cases hc)
      exact wasmEvalInsts_mono h123 (by intro hc; cases hc) (by decide)
    have hIfOut : wasmStepInst.wasmEvalInsts deckWasmAst defaultF32Oracle rewindLTypes 2960000
        [rewindOuterIf] [.vI32 0#32]
        [.vI32 1#32, .vI32 0#32, .vI32 0#32, .vI32 0#32, .vI32 0#32, .vI32 0#32, .vI32 0#32, .vI32 0#32] mWr =
        .ok [.vI32 16384#32] [.vI32 0#32, .vI32 0#32, .vI32 0#32, .vI32 65536#32, .vI32 l4', .vI32 0#32, .vI32 16384#32, .vI32 (BitVec.ofNat 32 memSnapBase)] mRew := by
      have hOutEq : rewindOuterIf = .ifElse (.val .i32) [.i32Const 0] rewindElseBody := rfl
      rw [hOutEq, wasmStepInst.wasmEvalInsts.eq_def]; dsimp only
      rw [wasmStepInst.eq_def]; dsimp only
      simp only [popI32, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
      rw [wasmEvalInsts_mono (f' := 2959998) hElseBody (by intro hc; cases hc) (by decide)]
      simp [checkBlockExitExact, WasmVal.valType, wasmValType_beq_self]; rfl
    have hSp : deckSimRewindFunc.body =
        [.i32Const 0, .i32Load 2 4, .localTee 0, .i32Eqz] ++ [rewindOuterIf] := rfl
    have hAll := wasmEvalInsts_mono (f' := 3000000) (wasmEvalInsts_append_ok hPre0 hIfOut (by intro hc; cases hc))
      (by intro hc; cases hc) (by decide)
    unfold rewindLTypes at hAll
    rw [hSp, hAll]
    rfl
  have hRewS0 : wasmReadU32LE mRew memSimBase = some 0x11223344#32 := by
    rw [wasmReadU32LE_writeU32LE_disjoint hmRew (Or.inr (by unfold memSimBase; omega)),
        wasmReadU32LE_writeU32LE_disjoint hmRew1 (Or.inr (by unfold memSimBase; omega)),
        wasmReadU32LE_congr (hPsEnd.trans hPs0.symm) (fun b hb => hsEndFr (memSimBase + b)
          (Or.inr (by unfold memSimBase; omega)) (Or.inl (by omega)))]
    simpa using hs0S0
  have hRewS4 : wasmReadU32LE mRew (4 + memSimBase) = some 0#32 := by
    rw [wasmReadU32LE_writeU32LE_disjoint hmRew (Or.inr (by unfold memSimBase; omega)),
        wasmReadU32LE_writeU32LE_disjoint hmRew1 (Or.inr (by unfold memSimBase; omega)),
        Nat.add_comm]
    exact hsEndZ 1 (by omega) (by omega)
  have hRewLo : wasmReadU64LE mRew 8 = some (0#64 ^^^ (phiLoSpec 0#32 0#32 ^^^ phiLoSpec 0#32 0x11223344#32)) := by
    rw [wasmReadU64LE_writeU32LE_disjoint hmRew (Or.inl (by omega)),
        wasmReadU64LE_writeU32LE_disjoint hmRew1 (Or.inr (by omega)), hsEndLo]
    have : phiLoSpec 0#32 0#32 = 0#64 := rfl
    simp [this]
  have hRewHi : wasmReadU64LE mRew 16 = some (0#64 ^^^ (phiHiSpec 0#32 0#32 ^^^ phiHiSpec 0#32 0x11223344#32)) := by
    rw [wasmReadU64LE_writeU32LE_disjoint hmRew (Or.inl (by omega)),
        wasmReadU64LE_writeU32LE_disjoint hmRew1 (Or.inr (by omega)), hsEndHi]
    have : phiHiSpec 0#32 0#32 = 0#64 := rfl
    simp [this]
  -- Part B: markStack overflow (`markDepth == 4`) returns `-1` (`0xFFFFFFFF#32`) safely
  rcases deck_sim_write32_depth0 0#32 0xCAFEBABE#32 0#32 0#64 0#64 (emptyWasmMem 16) rfl
      (hE0 _ (by simp [memSimBase])) (hE0 4 (by omega)) (hE64 8 (by omega)) (hE64 16 (by omega)) with
    ⟨mCap0, hCap0Call, hPCap0, hCap0S0, _, _, _⟩
  rcases wasmWriteU32LE_exists mCap0 4 (BitVec.ofNat 32 wasmMemMarkStackCap) (by rw [hSz mCap0 hPCap0]; omega) with
    ⟨mCap1, hmCap1⟩
  have hPCap1 : mCap1.pages = 16 := (wasmWriteU32LE_pages hmCap1).trans hPCap0
  rcases deck_sim_mark_cap (BitVec.ofNat 32 wasmMemMarkStackCap) mCap1 hPCap1
      (wasmReadU32LE_writeU32LE_same hmCap1) (by unfold wasmMemMarkStackCap; decide) with
    ⟨mCapRes, hCapResCall, hPCapRes, hCapResFr⟩
  have hCapResS0 : wasmReadU32LE mCapRes memSimBase = some 0xCAFEBABE#32 := by
    rw [wasmReadU32LE_congr (hPCapRes.trans hPCap1.symm) (fun b hb => hCapResFr (memSimBase + b)
          (Or.inr (by unfold memGateBmBase memSimBase; omega))),
        wasmReadU32LE_writeU32LE_disjoint hmCap1 (Or.inr (by unfold memSimBase; omega))]
    simpa using hCap0S0
  refine ⟨3000000, mPre, mMk, mFull, mWr, mRew, _, _, mCap0, mCap1, mCapRes,
    evalWasmBytesCall_mono hPreCall (by intro hc; cases hc) (by decide),
    deck_sim_hash_lo_eval _ mPre 3000000 (by omega) hPreLo,
    deck_sim_hash_hi_eval _ mPre 3000000 (by omega) hPreHi,
    evalWasmBytesCall_mono hMkCall (by intro hc; cases hc) (by decide),
    hmFull,
    evalWasmBytesCall_mono hWrCall (by intro hc; cases hc) (by decide),
    deck_sim_read32_eval 0#32 0x11223344#32 mWr 3000000 (by omega) (by simpa using hWrS0),
    hRewCall,
    deck_sim_read32_eval 0#32 0x11223344#32 mRew 3000000 (by omega) (by simpa using hRewS0),
    deck_sim_read32_eval 4#32 0#32 mRew 3000000 (by omega) (by simpa using hRewS4),
    deck_sim_hash_lo_eval _ mRew 3000000 (by omega) hRewLo,
    deck_sim_hash_hi_eval _ mRew 3000000 (by omega) hRewHi,
    evalWasmBytesCall_mono hCap0Call (by intro hc; cases hc) (by decide),
    hmCap1,
    evalWasmBytesCall_mono hCapResCall (by intro hc; cases hc) (by decide),
    deck_sim_read32_eval 0#32 0xCAFEBABE#32 mCapRes 3000000 (by omega) (by simpa using hCapResS0)⟩

-- ============================================================================
-- Section 6: Clause 3 (`abiVersionAndInit`)
-- ============================================================================

theorem clause3_abiVersionAndInit :
    ∀ (off val : BitVec 32),
      ∃ fuel mD1 mD2 mD3 mD4 mInit hTmp,
        evalWasmBytesCall runtimeWasmEmitterImpl.deckWasmBytes "deck_abi_version" [] (emptyWasmMem 16) fuel =
          .ok [.vI32 1#32] (emptyWasmMem 16) ∧
        evalWasmBytesCall runtimeWasmEmitterImpl.deckWasmBytes "deck_sim_write32" [.vI32 off, .vI32 val] (emptyWasmMem 16) fuel =
          .ok [.vI32 (off &&& 0xFFFC#32)] mD1 ∧
        evalWasmBytesCall runtimeWasmEmitterImpl.deckWasmBytes "deck_sim_mark" [] mD1 fuel = .ok [.vI32 1#32] mD2 ∧
        evalWasmBytesCall runtimeWasmEmitterImpl.deckWasmBytes "deck_lru_alloc" [] mD2 fuel = .ok [.vI32 hTmp] mD3 ∧
        evalWasmBytesCall runtimeWasmEmitterImpl.deckWasmBytes "deck_tick_render" [.vI32 21#32, .vI32 0#32, .vI32 1#32] mD3 fuel =
          .ok [.vI32 6#32] mD4 ∧
        evalWasmBytesCall runtimeWasmEmitterImpl.deckWasmBytes "deck_init" [] mD4 fuel = .ok [.vI32 0#32] mInit ∧
        evalWasmBytesCall runtimeWasmEmitterImpl.deckWasmBytes "deck_sim_read32" [.vI32 off] mInit fuel = .ok [.vI32 0#32] mInit ∧
        evalWasmBytesCall runtimeWasmEmitterImpl.deckWasmBytes "deck_sim_read32" [.vI32 0#32] mInit fuel = .ok [.vI32 0#32] mInit ∧
        evalWasmBytesCall runtimeWasmEmitterImpl.deckWasmBytes "deck_sim_hash_lo" [] mInit fuel = .ok [.vI64 0#64] mInit ∧
        evalWasmBytesCall runtimeWasmEmitterImpl.deckWasmBytes "deck_sim_hash_hi" [] mInit fuel = .ok [.vI64 0#64] mInit ∧
        wasmReadU32LE mInit 0 = some 0#32 ∧
        wasmReadU32LE mInit 4 = some 0#32 ∧
        wasmReadU64LE mInit 8 = some 0#64 ∧
        wasmReadU64LE mInit 16 = some 0#64 ∧
        wasmReadU32LE mInit 24 = some 0#32 ∧
        wasmReadU32LE mInit 28 = some 0#32 ∧
        wasmReadU32LE mInit 32 = some 0#32 ∧
        wasmReadU32LE mInit 36 = some 0#32 := by
  intro off val
  have hB := masked_off_bounds off
  have hE0 := wasmReadU32LE_empty 16
  have hE64 := wasmReadU64LE_empty 16
  have hSz : ∀ m : WasmMem, m.pages = 16 → wasmMemByteSize m = 1048576 := fun m hm => by
    unfold wasmMemByteSize; rw [hm]
  -- 1. Dirty write(off, val) -> mD1
  rcases deck_sim_write32_depth0 off val 0#32 0#64 0#64 (emptyWasmMem 16) rfl
      (hE0 _ (by unfold memSimBase; omega)) (hE0 4 (by omega)) (hE64 8 (by omega)) (hE64 16 (by omega)) with
    ⟨mD1, hD1Call, hPD1, _, hD1Lo, hD1Hi, hD1Fr⟩
  have hD1R : ∀ a, (a + 4 ≤ 8 ∨ (24 ≤ a ∧ a + 4 ≤ memGateBmBase)) → wasmReadU32LE mD1 a = some 0#32 := fun a ha => by
    rw [wasmReadU32LE_congr hPD1 (fun k hk => hD1Fr (a + k) (by omega)
      (Or.inl (by unfold memGateBmBase at ha ⊢; omega)) (Or.inl (by unfold memGateBmBase at ha; unfold memSimBase; omega)))]
    exact hE0 a (by unfold memGateBmBase at ha; omega)
  -- 2. Dirty mark -> mD2 (depth = 1)
  rcases deck_sim_mark_eval 0#32 0#32 mD1 hPD1 (hD1R 4 (Or.inl (by omega))) (by decide) (hD1R 0 (Or.inl (by omega))) with
    ⟨mD2, hD2Call, hPD2, hD2D, _, _, hD2Fr⟩
  have hD2Cur : wasmReadU32LE mD2 24 = some 0#32 := by
    rw [wasmReadU32LE_congr (hPD2.trans hPD1.symm) (fun k hk => hD2Fr (24 + k) (Or.inr (by omega))
      (Or.inl (by omega)) (Or.inl (by unfold memGateBmBase; omega)) (Or.inl (by simp [memSnapBase]; omega)))]
    exact hD1R 24 (Or.inr (by unfold memGateBmBase; omega))
  have hD2Gen : wasmReadU32LE mD2 ((0#32 * 4#32).toNat + memLruGenBase) = some 0#32 := by
    rw [wasmReadU32LE_congr (hPD2.trans hPD1.symm) (fun k hk => hD2Fr _ (Or.inr (by unfold memLruGenBase; omega))
      (Or.inr (by simp [memLruGenBase]; omega)) (Or.inl (by simp [memLruGenBase, memGateBmBase]; omega))
      (Or.inl (by simp [memLruGenBase, memSnapBase]; omega)))]
    exact hD1R _ (Or.inr (by simp [memLruGenBase, memGateBmBase]))
  -- 3. Dirty lru_alloc -> mD3
  rcases deck_lru_alloc_eval 0#32 0#32 mD2 hPD2 hD2Cur (by decide) hD2Gen with
    ⟨mD3a, mD3, hmD3a, hmD3, hD3Call, hPD3⟩
  -- 4. Dirty tick_render(21, 0, 1) -> mD4 (using logged write at depth = 1, uTop = 0)
  rcases deck_tick_render_prefix 21#32 0#32 1#32 mD3 hPD3 with ⟨mPre, hPre, hPPre, hFrPre, _⟩
  have hDisj0_24 := tickRenderStoreItems_disj_from_range 0 24 (by decide)
  have hPreD : wasmReadU32LE mPre 4 = some 1#32 := by
    rw [wasmReadU32LE_congr (hPPre.trans hPD3.symm) (fun k hk => hFrPre (4 + k) (hDisj0_24 (4 + k) (by omega) (by omega))),
        wasmReadU32LE_writeU32LE_disjoint hmD3 (Or.inl (by unfold memLruGenBase; omega)),
        wasmReadU32LE_writeU32LE_disjoint hmD3a (Or.inl (by omega)), hD2D]; rfl
  have hPreUT : wasmReadU32LE mPre 0 = some 0#32 := by
    rw [wasmReadU32LE_congr (hPPre.trans hPD3.symm) (fun k hk => hFrPre (0 + k) (hDisj0_24 (0 + k) (by omega) (by omega))),
        wasmReadU32LE_writeU32LE_disjoint hmD3 (Or.inl (by unfold memLruGenBase; omega)),
        wasmReadU32LE_writeU32LE_disjoint hmD3a (Or.inl (by omega)),
        wasmReadU32LE_congr (hPD2.trans hPD1.symm) (fun k hk => hD2Fr (0 + k) (Or.inl (by omega))
          (Or.inl (by omega)) (Or.inl (by unfold memGateBmBase; omega)) (Or.inl (by simp [memSnapBase]; omega)))]
    exact hD1R 0 (Or.inl (by omega))
  rcases wasmReadU32LE_exists mPre memSimBase (by rw [hSz mPre hPPre]; unfold memSimBase; omega) with ⟨oldS0, hOldS0⟩
  rcases wasmReadU64LE_exists mPre 8 (by rw [hSz mPre hPPre]; omega) with ⟨curLo, hCurLo⟩
  rcases wasmReadU64LE_exists mPre 16 (by rw [hSz mPre hPPre]; omega) with ⟨curHi, hCurHi⟩
  rcases deck_sim_write32_logged_body 0#32 1#32 oldS0 0#32 1#32 curLo curHi mPre hPPre
      (by simpa using hOldS0) hPreD (by decide) hPreUT (by unfold memUndoRingCap; decide) hCurLo hCurHi with
    ⟨mD4, hSimBody, hPD4, _, _, _, _, _, _, _⟩
  have hD4Call := deck_tick_render_compose 21#32 0#32 1#32 mD3 mPre mD4 hPre hSimBody
  -- 5. Clean deck_init on mD4 -> mInit
  rcases deck_init_eval mD4 hPD4 with ⟨fInit, mInit, hInitCall, _, hInitSim, hI0, hI4, hI8, hI16, hI24, hI28, hI32, hI36⟩
  let F := max 360000 fInit
  refine ⟨F, mD1, mD2, mD3, mD4, mInit, _,
    deck_abi_version_eval (emptyWasmMem 16) F (by omega),
    evalWasmBytesCall_mono hD1Call (by intro hc; cases hc) (by omega),
    evalWasmBytesCall_mono hD2Call (by intro hc; cases hc) (by omega),
    evalWasmBytesCall_mono hD3Call (by intro hc; cases hc) (by omega),
    evalWasmBytesCall_mono hD4Call (by intro hc; cases hc) (by omega),
    evalWasmBytesCall_mono hInitCall (by intro hc; cases hc) (by omega),
    deck_sim_read32_eval off 0#32 mInit F (by omega) (hInitSim off),
    deck_sim_read32_eval 0#32 0#32 mInit F (by omega) (hInitSim 0#32),
    deck_sim_hash_lo_eval 0#64 mInit F (by omega) hI8,
    deck_sim_hash_hi_eval 0#64 mInit F (by omega) hI16,
    hI0, hI4, hI8, hI16, hI24, hI28, hI32, hI36⟩

end Wrela.Proof.WasmSemanticsRollback
