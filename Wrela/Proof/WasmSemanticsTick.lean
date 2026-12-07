/-
Stage D WASM Runtime Proofs for Spell LRU (`deck_lru_alloc`, `deck_lru_valid`) and
Frame Render (`deck_tick_render` -> `6 x 32 B` `WireRingCmd` + `5 x 12 B` `UiCommit`)
— Clauses 8 & 9 of `VerifiedWasmSemantics` (`Wrela.Proof.WasmSemanticsTick`).

Zero `sorry`, zero custom axioms, zero `Lean.*`/`Mathlib.*` imports, zero wildcards.
-/

import Wrela.Spec.GpuRing
import Wrela.Spec.UiA11y
import Wrela.Spec.WasmSemantics
import Wrela.Impl.Deck.EmitWasm
import Wrela.Proof.WasmSemanticsCodec
import Wrela.Proof.WasmSemanticsCore
import Wrela.Proof.WasmSemanticsSim

namespace Wrela.Proof.WasmSemanticsTick

open Wrela.Spec.GpuRing
open Wrela.Spec.UiA11y
open Wrela.Spec.WasmSemantics
open Wrela.Impl.Deck.EmitWasm
open Wrela.Proof.WasmSemanticsCodec
open Wrela.Proof.WasmSemanticsCore
open Wrela.Proof.WasmSemanticsSim

set_option maxRecDepth 2048

-- ============================================================================
-- Section 1: `deck_lru_alloc` & `deck_lru_valid` -> Clause 8
-- ============================================================================

theorem deck_lru_alloc_eval (cur oldGen : BitVec 32) (mem : WasmMem) (hP : mem.pages = 16)
    (hCur : wasmReadU32LE mem 24 = some cur)
    (hCurLt : cur.toNat < 64)
    (hGen : wasmReadU32LE mem ((cur * 4#32).toNat + memLruGenBase) = some oldGen) :
    let nextCur := (cur + 1#32) &&& 63#32
    let rawGen := (oldGen + 1#32) &&& 0xFFFFFF#32
    let newGen := if rawGen == 0#32 then 1#32 else rawGen
    let handle := (newGen <<< 8) ||| (cur + 64#32)
    ∃ m1 m2,
      wasmWriteU32LE mem 24 nextCur = some m1 ∧
      wasmWriteU32LE m1 ((cur * 4#32).toNat + memLruGenBase) newGen = some m2 ∧
      evalWasmBytesCall emitDeckWasmBytes "deck_lru_alloc" [] mem 60 = .ok [.vI32 handle] m2 ∧
      m2.pages = 16 := by
  dsimp only
  let nextCur := (cur + 1#32) &&& 63#32
  let rawGen := (oldGen + 1#32) &&& 0xFFFFFF#32
  let newGen := if rawGen == 0#32 then 1#32 else rawGen
  let handle := (newGen <<< 8) ||| (cur + 64#32)
  have hSz : ∀ m : WasmMem, m.pages = 16 → wasmMemByteSize m = 1048576 := fun m hm => by
    unfold wasmMemByteSize; rw [hm]
  have hCur4 : (cur * 4#32).toNat = cur.toNat * 4 := by
    rw [BitVec.toNat_mul]; have h4 : (4#32).toNat = 4 := rfl; rw [h4, Nat.mod_eq_of_lt (by omega)]
  rcases wasmWriteU32LE_exists mem 24 nextCur (by rw [hSz mem hP]; omega) with ⟨m1, hm1⟩
  have hp1 : m1.pages = 16 := (wasmWriteU32LE_pages hm1).trans hP
  rcases wasmWriteU32LE_exists m1 ((cur * 4#32).toNat + memLruGenBase) newGen
      (by rw [hSz m1 hp1, hCur4]; unfold memLruGenBase; omega) with ⟨m2, hm2⟩
  have hp2 : m2.pages = 16 := (wasmWriteU32LE_pages hm2).trans hp1
  have hGen1 : wasmReadU32LE m1 ((cur * 4#32).toNat + memLruGenBase) = some oldGen := by
    rw [wasmReadU32LE_writeU32LE_disjoint hm1 (Or.inr (by unfold memLruGenBase; omega)), hGen]
  refine ⟨m1, m2, hm1, hm2, ?_, hp2⟩
  rw [evalWasmBytesCall_deck]
  unfold evalWasmCall
  have hE : findExportFunc deckWasmAst "deck_lru_alloc" = some 11 := by decide
  rw [hE]
  have hFn : deckWasmAst.funcs[11]? = some deckLruAllocFunc := rfl
  have hFt : deckWasmAst.types[0]? = some { params := [], results := [.i32] } := rfl
  have hTi : deckLruAllocFunc.typeIdx = 0 := rfl
  have hLoc : deckLruAllocFunc.locals = [.i32, .i32, .i32] := rfl
  simp only [hFn, hTi, hFt, checkValTypes, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
    hLoc, List.nil_append, List.map_cons, List.map_nil, WasmValType.zeroVal]
  have hGen1' := hGen1; simp at hGen1'
  cases hZ : (rawGen == 0#32) with
  | true =>
    have hNew : newGen = 1#32 := by simp [newGen, hZ]
    have hm2' := hm2; rw [hNew] at hm2'; simp at hm2'
    have hBody : wasmStepInst.wasmEvalInsts deckWasmAst defaultF32Oracle [.i32, .i32, .i32] 60
        deckLruAllocFunc.body [] [.vI32 0#32, .vI32 0#32, .vI32 0#32] mem =
        .ok [.vI32 handle] [.vI32 cur, .vI32 nextCur, .vI32 newGen] m2 := by
      have hZ' : ((oldGen + 1#32) &&& 0xFFFFFF#32 == 0#32) = true := hZ
      unfold deckLruAllocFunc
      simp [wasmStepInst.wasmEvalInsts, wasmStepInst, popI32,
        hCur, hm1, hGen1', hm2', hZ', hNew, nextCur, handle,
        WasmVal.valType, wasmValType_beq_self, List.set, checkBlockExitExact]
    rw [hBody]; simp [checkValTypes, WasmVal.valType, wasmValType_beq_self, handle, hNew]
  | false =>
    have hNew : newGen = rawGen := by simp [newGen, hZ]
    have hm2' := hm2; rw [hNew] at hm2'; simp [rawGen] at hm2'
    have hBody : wasmStepInst.wasmEvalInsts deckWasmAst defaultF32Oracle [.i32, .i32, .i32] 60
        deckLruAllocFunc.body [] [.vI32 0#32, .vI32 0#32, .vI32 0#32] mem =
        .ok [.vI32 handle] [.vI32 cur, .vI32 nextCur, .vI32 newGen] m2 := by
      have hZ' : ((oldGen + 1#32) &&& 0xFFFFFF#32 == 0#32) = false := hZ
      unfold deckLruAllocFunc
      simp [wasmStepInst.wasmEvalInsts, wasmStepInst, popI32,
        hCur, hm1, hGen1', hm2', hZ', hNew, nextCur, rawGen, handle,
        WasmVal.valType, wasmValType_beq_self, List.set, checkBlockExitExact]
    rw [hBody]; simp [checkValTypes, WasmVal.valType, wasmValType_beq_self, handle, hNew, rawGen]

theorem deck_lru_valid_eval (handle : BitVec 32) (mem : WasmMem) :
    let slot := handle &&& 255#32
    let gen := handle >>> 8
    (∀ expected,
      64#32 ≤ slot → slot < 128#32 → gen ≠ 0#32 →
      wasmReadU32LE mem (((slot - 64#32) * 4#32).toNat + memLruGenBase) = some expected →
      evalWasmBytesCall emitDeckWasmBytes "deck_lru_valid" [.vI32 handle] mem 40 =
        .ok [.vI32 (if expected == gen then 1#32 else 0#32)] mem) ∧
    ((¬(64#32 ≤ slot) ∨ ¬(slot < 128#32) ∨ gen = 0#32) →
      evalWasmBytesCall emitDeckWasmBytes "deck_lru_valid" [.vI32 handle] mem 40 =
        .ok [.vI32 0#32] mem) := by
  dsimp only
  let slot := handle &&& 255#32
  let gen := handle >>> 8
  have hSetup : ∀ (res : BitVec 32),
      wasmStepInst.wasmEvalInsts deckWasmAst defaultF32Oracle [.i32, .i32, .i32] 40
        deckLruValidFunc.body [] [.vI32 handle, .vI32 0#32, .vI32 0#32] mem =
        .ok [.vI32 res] [.vI32 handle, .vI32 slot, .vI32 gen] mem →
      evalWasmBytesCall emitDeckWasmBytes "deck_lru_valid" [.vI32 handle] mem 40 =
        .ok [.vI32 res] mem := by
    intro res hB
    rw [evalWasmBytesCall_deck]
    unfold evalWasmCall
    have hE : findExportFunc deckWasmAst "deck_lru_valid" = some 12 := by decide
    rw [hE]
    have hFn : deckWasmAst.funcs[12]? = some deckLruValidFunc := rfl
    have hFt : deckWasmAst.types[1]? = some { params := [.i32], results := [.i32] } := rfl
    have hTi : deckLruValidFunc.typeIdx = 1 := rfl
    have hLoc : deckLruValidFunc.locals = [.i32, .i32] := rfl
    simp only [hFn, hTi, hFt, checkValTypes, WasmVal.valType, wasmValType_beq_self,
      Bool.and_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hLoc,
      List.cons_append, List.nil_append, List.map_cons, List.map_nil, WasmValType.zeroVal]
    rw [hB]; rfl
  constructor
  · intro expected hGe hLt hNe0 hR
    apply hSetup
    have hNeB : (gen != 0#32) = true := bne_iff_ne.mpr hNe0
    have hR' := hR; simp at hR'
    unfold deckLruValidFunc
    simp [wasmStepInst.wasmEvalInsts, wasmStepInst, popI32,
      slot, gen, hGe, hLt, hNeB, hR', WasmVal.valType, wasmValType_beq_self,
      List.set, checkBlockExitExact]
  · intro hBad
    apply hSetup
    have hCondZero :
        (((if 64#32 ≤ handle &&& 255#32 then 1#32 else 0#32) &&&
          if handle &&& 255#32 < 128#32 then 1#32 else 0#32) &&&
         if handle >>> 8 = 0#32 then 0#32 else 1#32) = 0#32 := by
      rcases hBad with h1 | h2 | h3
      · have h1' : ¬(64#32 ≤ handle &&& 255#32) := h1
        simp [h1']
      · have h2' : ¬(handle &&& 255#32 < 128#32) := h2
        simp [h2']
      · have h3' : handle >>> 8 = 0#32 := h3
        simp [h3']
    unfold deckLruValidFunc
    simp [wasmStepInst.wasmEvalInsts, wasmStepInst, popI32,
      slot, gen, hCondZero, WasmVal.valType, wasmValType_beq_self,
      List.set, checkBlockExitExact]

theorem clause8_lruAllocWrapAndEvict :
    ∃ fuel h1 h2 m1 m2 hWrap mWrap0 mWrap1 mCur0 mCur1 mCur2 mCur3 hLast hEvict,
      evalWasmBytesCall runtimeWasmEmitterImpl.deckWasmBytes "deck_lru_valid" [.vI32 0x140#32] (emptyWasmMem 16) fuel = .ok [.vI32 0#32] (emptyWasmMem 16) ∧
      evalWasmBytesCall runtimeWasmEmitterImpl.deckWasmBytes "deck_lru_alloc" [] (emptyWasmMem 16) fuel = .ok [.vI32 h1] m1 ∧
      evalWasmBytesCall runtimeWasmEmitterImpl.deckWasmBytes "deck_lru_alloc" [] m1 fuel = .ok [.vI32 h2] m2 ∧
      (h1 &&& 0xFF#32) ≠ (h2 &&& 0xFF#32) ∧
      64 ≤ (h1 &&& 0xFF#32).toNat ∧ (h1 &&& 0xFF#32).toNat < 128 ∧ (h1 >>> 8) ≠ 0#32 ∧
      64 ≤ (h2 &&& 0xFF#32).toNat ∧ (h2 &&& 0xFF#32).toNat < 128 ∧ (h2 >>> 8) ≠ 0#32 ∧
      evalWasmBytesCall runtimeWasmEmitterImpl.deckWasmBytes "deck_lru_valid" [.vI32 h1] m2 fuel = .ok [.vI32 1#32] m2 ∧
      evalWasmBytesCall runtimeWasmEmitterImpl.deckWasmBytes "deck_lru_valid" [.vI32 h2] m2 fuel = .ok [.vI32 1#32] m2 ∧
      evalWasmBytesCall runtimeWasmEmitterImpl.deckWasmBytes "deck_lru_valid" [.vI32 64#32] m2 fuel = .ok [.vI32 0#32] m2 ∧
      evalWasmBytesCall runtimeWasmEmitterImpl.deckWasmBytes "deck_lru_valid" [.vI32 0x13F#32] m2 fuel = .ok [.vI32 0#32] m2 ∧
      evalWasmBytesCall runtimeWasmEmitterImpl.deckWasmBytes "deck_lru_valid" [.vI32 0x180#32] m2 fuel = .ok [.vI32 0#32] m2 ∧
      wasmWriteU32LE (emptyWasmMem 16) wasmMemLruGenBase 0x00FFFFFF#32 = some mWrap0 ∧
      evalWasmBytesCall runtimeWasmEmitterImpl.deckWasmBytes "deck_lru_alloc" [] mWrap0 fuel = .ok [.vI32 hWrap] mWrap1 ∧
      hWrap = 0x140#32 ∧
      evalWasmBytesCall runtimeWasmEmitterImpl.deckWasmBytes "deck_lru_valid" [.vI32 hWrap] mWrap1 fuel = .ok [.vI32 1#32] mWrap1 ∧
      evalWasmBytesCall runtimeWasmEmitterImpl.deckWasmBytes "deck_lru_valid" [.vI32 0xFFFFFF40#32] mWrap1 fuel = .ok [.vI32 0#32] mWrap1 ∧
      wasmWriteU32LE (emptyWasmMem 16) 24 63#32 = some mCur0 ∧
      wasmWriteU32LE mCur0 wasmMemLruGenBase 1#32 = some mCur1 ∧
      evalWasmBytesCall runtimeWasmEmitterImpl.deckWasmBytes "deck_lru_alloc" [] mCur1 fuel = .ok [.vI32 hLast] mCur2 ∧
      (hLast &&& 0xFF#32) = 127#32 ∧
      evalWasmBytesCall runtimeWasmEmitterImpl.deckWasmBytes "deck_lru_alloc" [] mCur2 fuel = .ok [.vI32 hEvict] mCur3 ∧
      hEvict = 0x240#32 ∧
      evalWasmBytesCall runtimeWasmEmitterImpl.deckWasmBytes "deck_lru_valid" [.vI32 0x140#32] mCur3 fuel = .ok [.vI32 0#32] mCur3 ∧
      evalWasmBytesCall runtimeWasmEmitterImpl.deckWasmBytes "deck_lru_valid" [.vI32 0x240#32] mCur3 fuel = .ok [.vI32 1#32] mCur3 := by
  have hE0 := wasmReadU32LE_empty 16
  have hUnalloc := (deck_lru_valid_eval 0x140#32 (emptyWasmMem 16)).1 0#32
    (by decide) (by decide) (by decide) (hE0 _ (by unfold memLruGenBase; decide))
  rcases deck_lru_alloc_eval 0#32 0#32 (emptyWasmMem 16) rfl (hE0 24 (by omega)) (by decide)
      (hE0 _ (by unfold memLruGenBase; decide)) with ⟨m1a, m1, hm1a, hm1, hCall1, hp1⟩
  have hCur1 : wasmReadU32LE m1 24 = some 1#32 := by
    rw [wasmReadU32LE_writeU32LE_disjoint hm1 (Or.inl (by unfold memLruGenBase; omega))]
    exact wasmReadU32LE_writeU32LE_same hm1a
  have hGen1_0 : wasmReadU32LE m1 ((1#32 * 4#32).toNat + memLruGenBase) = some 0#32 := by
    rw [wasmReadU32LE_writeU32LE_disjoint hm1 (Or.inr (by unfold memLruGenBase; decide)),
        wasmReadU32LE_writeU32LE_disjoint hm1a (Or.inr (by unfold memLruGenBase; decide))]
    exact hE0 _ (by unfold memLruGenBase; decide)
  rcases deck_lru_alloc_eval 1#32 0#32 m1 hp1 hCur1 (by decide) hGen1_0 with
    ⟨m2a, m2, hm2a, hm2, hCall2, hp2⟩
  have hReadG0 : wasmReadU32LE m2 memLruGenBase = some 1#32 := by
    rw [wasmReadU32LE_writeU32LE_disjoint hm2 (Or.inl (by unfold memLruGenBase; decide)),
        wasmReadU32LE_writeU32LE_disjoint hm2a (Or.inr (by unfold memLruGenBase; decide))]
    simpa using wasmReadU32LE_writeU32LE_same hm1
  have hReadG1 : wasmReadU32LE m2 (4 + memLruGenBase) = some 1#32 := by
    simpa using wasmReadU32LE_writeU32LE_same hm2
  have hVal1 := (deck_lru_valid_eval 0x140#32 m2).1 1#32 (by decide) (by decide) (by decide) (by simpa using hReadG0)
  have hVal2 := (deck_lru_valid_eval 0x141#32 m2).1 1#32 (by decide) (by decide) (by decide) (by simpa using hReadG1)
  have hRej0 := (deck_lru_valid_eval 64#32 m2).2 (Or.inr (Or.inr rfl))
  have hRej63 := (deck_lru_valid_eval 0x13F#32 m2).2 (Or.inl (by decide))
  have hRej128 := (deck_lru_valid_eval 0x180#32 m2).2 (Or.inr (Or.inl (by decide)))
  rcases wasmWriteU32LE_exists (emptyWasmMem 16) wasmMemLruGenBase 0x00FFFFFF#32
      (by unfold wasmMemByteSize emptyWasmMem wasmMemLruGenBase; decide) with ⟨mWrap0, hmWrap0⟩
  have hpW0 : mWrap0.pages = 16 := wasmWriteU32LE_pages hmWrap0
  have hW0Cur : wasmReadU32LE mWrap0 24 = some 0#32 := by
    rw [wasmReadU32LE_writeU32LE_disjoint hmWrap0 (Or.inl (by unfold wasmMemLruGenBase; omega))]
    exact hE0 24 (by omega)
  have hW0Gen : wasmReadU32LE mWrap0 ((0#32 * 4#32).toNat + memLruGenBase) = some 0x00FFFFFF#32 := by
    simpa [memLruGenBase, wasmMemLruGenBase] using wasmReadU32LE_writeU32LE_same hmWrap0
  rcases deck_lru_alloc_eval 0#32 0x00FFFFFF#32 mWrap0 hpW0 hW0Cur (by decide) hW0Gen with
    ⟨mW1a, mWrap1, hmW1a, hmW1, hCallWrap, hpW1⟩
  have hW1Gen : wasmReadU32LE mWrap1 memLruGenBase = some 1#32 := by
    simpa using wasmReadU32LE_writeU32LE_same hmW1
  have hWrapVal := (deck_lru_valid_eval 0x140#32 mWrap1).1 1#32 (by decide) (by decide) (by decide) (by simpa using hW1Gen)
  have hWrapStale := (deck_lru_valid_eval 0xFFFFFF40#32 mWrap1).1 1#32 (by decide) (by decide) (by decide) (by simpa using hW1Gen)
  rcases wasmWriteU32LE_exists (emptyWasmMem 16) 24 63#32 (by unfold wasmMemByteSize emptyWasmMem; decide) with ⟨mCur0, hmCur0⟩
  have hpC0 : mCur0.pages = 16 := wasmWriteU32LE_pages hmCur0
  rcases wasmWriteU32LE_exists mCur0 wasmMemLruGenBase 1#32 (by unfold wasmMemByteSize wasmMemLruGenBase; rw [hpC0]; omega) with ⟨mCur1, hmCur1⟩
  have hpC1 : mCur1.pages = 16 := (wasmWriteU32LE_pages hmCur1).trans hpC0
  have hC1Cur : wasmReadU32LE mCur1 24 = some 63#32 := by
    rw [wasmReadU32LE_writeU32LE_disjoint hmCur1 (Or.inl (by unfold wasmMemLruGenBase; omega))]
    exact wasmReadU32LE_writeU32LE_same hmCur0
  have hC1Gen63 : wasmReadU32LE mCur1 ((63#32 * 4#32).toNat + memLruGenBase) = some 0#32 := by
    rw [wasmReadU32LE_writeU32LE_disjoint hmCur1 (Or.inr (by unfold memLruGenBase wasmMemLruGenBase; decide)),
        wasmReadU32LE_writeU32LE_disjoint hmCur0 (Or.inr (by unfold memLruGenBase; decide))]
    exact hE0 _ (by unfold memLruGenBase; decide)
  rcases deck_lru_alloc_eval 63#32 0#32 mCur1 hpC1 hC1Cur (by decide) hC1Gen63 with
    ⟨mC2a, mCur2, hmC2a, hmC2, hCallLast, hpC2⟩
  have hC2Cur : wasmReadU32LE mCur2 24 = some 0#32 := by
    rw [wasmReadU32LE_writeU32LE_disjoint hmC2 (Or.inl (by unfold memLruGenBase; decide))]
    simpa using wasmReadU32LE_writeU32LE_same hmC2a
  have hC2Gen0 : wasmReadU32LE mCur2 ((0#32 * 4#32).toNat + memLruGenBase) = some 1#32 := by
    rw [wasmReadU32LE_writeU32LE_disjoint hmC2 (Or.inl (by unfold memLruGenBase; decide)),
        wasmReadU32LE_writeU32LE_disjoint hmC2a (Or.inr (by unfold memLruGenBase; decide))]
    simpa [memLruGenBase, wasmMemLruGenBase] using wasmReadU32LE_writeU32LE_same hmCur1
  rcases deck_lru_alloc_eval 0#32 1#32 mCur2 hpC2 hC2Cur (by decide) hC2Gen0 with
    ⟨mC3a, mCur3, hmC3a, hmC3, hCallEvict, hpC3⟩
  have hC3Gen0 : wasmReadU32LE mCur3 memLruGenBase = some 2#32 := by
    simpa using wasmReadU32LE_writeU32LE_same hmC3
  have hEvStale := (deck_lru_valid_eval 0x140#32 mCur3).1 2#32 (by decide) (by decide) (by decide) (by simpa using hC3Gen0)
  have hEvNew := (deck_lru_valid_eval 0x240#32 mCur3).1 2#32 (by decide) (by decide) (by decide) (by simpa using hC3Gen0)
  refine ⟨60, 0x140#32, 0x141#32, m1, m2, 0x140#32, mWrap0, mWrap1, mCur0, mCur1, mCur2, mCur3,
    0x17F#32, 0x240#32,
    evalWasmBytesCall_mono hUnalloc (by intro hc; cases hc) (by omega),
    hCall1, hCall2, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    evalWasmBytesCall_mono hVal1 (by intro hc; cases hc) (by omega),
    evalWasmBytesCall_mono hVal2 (by intro hc; cases hc) (by omega),
    evalWasmBytesCall_mono hRej0 (by intro hc; cases hc) (by omega),
    evalWasmBytesCall_mono hRej63 (by intro hc; cases hc) (by omega),
    evalWasmBytesCall_mono hRej128 (by intro hc; cases hc) (by omega),
    hmWrap0, hCallWrap, rfl,
    evalWasmBytesCall_mono hWrapVal (by intro hc; cases hc) (by omega),
    evalWasmBytesCall_mono hWrapStale (by intro hc; cases hc) (by omega),
    hmCur0, hmCur1, hCallLast, rfl, hCallEvict, rfl,
    evalWasmBytesCall_mono hEvStale (by intro hc; cases hc) (by omega),
    evalWasmBytesCall_mono hEvNew (by intro hc; cases hc) (by omega)⟩

-- ============================================================================
-- Section 2: Byte-Decode Helpers & Store-Sequence Evaluator
-- ============================================================================

private def leBytes32 (v : BitVec 32) : List UInt8 := [
  (v &&& 0xFF#32).toNat.toUInt8,
  ((v >>> 8) &&& 0xFF#32).toNat.toUInt8,
  ((v >>> 16) &&& 0xFF#32).toNat.toUInt8,
  ((v >>> 24) &&& 0xFF#32).toNat.toUInt8
]

private theorem wasmReadBytes_4_of_write {m : WasmMem} {base : Nat} {v : BitVec 32}
    (hR : wasmReadU32LE m base = some v) :
    wasmReadBytes m base 4 = leBytes32 v := by
  unfold wasmReadU32LE at hR
  split at hR
  · injection hR with hv
    have hBytes : ∀ k < 4,
        ((v >>> (k * 8)) &&& 0xFF#32).toNat.toUInt8 = m.bytes (base + k) := by
      intro k hk
      rw [← hv]
      have hByte : ∀ (b0 b1 b2 b3 : UInt8),
          (((BitVec.ofNat 32 b0.toNat ||| (BitVec.ofNat 32 b1.toNat <<< 8) |||
             (BitVec.ofNat 32 b2.toNat <<< 16) ||| (BitVec.ofNat 32 b3.toNat <<< 24)) >>> (k * 8)) &&& 0xFF#32).toNat.toUInt8 =
          if k = 0 then b0 else if k = 1 then b1 else if k = 2 then b2 else b3 := by
        intro b0 b1 b2 b3
        have hZ : ∀ b : UInt8, BitVec.ofNat 32 b.toNat = b.toBitVec.setWidth 32 := fun b => by
          apply BitVec.eq_of_toNat_eq
          have hLt : b.toNat < 4294967296 := Nat.lt_trans b.toBitVec.isLt (by decide)
          simp only [BitVec.toNat_ofNat, BitVec.toNat_setWidth, UInt8.toNat_toBitVec, Nat.mod_eq_of_lt hLt]
        rw [hZ b0, hZ b1, hZ b2, hZ b3]
        have hK : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
        rcases hK with rfl | rfl | rfl | rfl <;> (
          apply UInt8.eq_of_toBitVec_eq
          apply BitVec.eq_of_getLsbD_eq; intro i hi
          have hT : ∀ w : BitVec 32, (w.toNat.toUInt8).toBitVec.getLsbD i = w.getLsbD i := fun w => by
            change (BitVec.ofNat 8 w.toNat).getLsbD i = w.getLsbD i
            simp only [BitVec.getLsbD_ofNat, hi, decide_true, Bool.true_and]
            rfl
          rw [hT]
          have hI : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
          rcases hI with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp)
      have hRes := hByte (m.bytes base) (m.bytes (base + 1)) (m.bytes (base + 2)) (m.bytes (base + 3))
      have hK : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
      rcases hK with rfl | rfl | rfl | rfl <;> simpa using hRes
    unfold wasmReadBytes leBytes32 List.range
    simp only [List.range.loop, List.map_cons, List.map_nil]
    have hB0 : (v &&& 0xFF#32).toNat.toUInt8 = m.bytes base := by simpa using hBytes 0 (by omega)
    rw [hB0, hBytes 1 (by omega), hBytes 2 (by omega), hBytes 3 (by omega)]
    simp only [Nat.add_zero]
  · cases hR

private theorem wasmReadBytes_append (m : WasmMem) (base a b : Nat) :
    wasmReadBytes m base (a + b) = wasmReadBytes m base a ++ wasmReadBytes m (base + a) b := by
  unfold wasmReadBytes
  rw [List.range_add, List.map_append, List.map_map]
  congr 1
  apply List.map_congr_left
  intro i _; simp [Function.comp, Nat.add_assoc]

private theorem wasmReadBytes_32_of_words (m : WasmMem) (base : Nat)
    (w0 w1 w2 w3 w4 w5 w6 w7 : BitVec 32)
    (h0 : wasmReadU32LE m base = some w0)
    (h1 : wasmReadU32LE m (base + 4) = some w1)
    (h2 : wasmReadU32LE m (base + 8) = some w2)
    (h3 : wasmReadU32LE m (base + 12) = some w3)
    (h4 : wasmReadU32LE m (base + 16) = some w4)
    (h5 : wasmReadU32LE m (base + 20) = some w5)
    (h6 : wasmReadU32LE m (base + 24) = some w6)
    (h7 : wasmReadU32LE m (base + 28) = some w7) :
    wasmReadBytes m base 32 =
      leBytes32 w0 ++ leBytes32 w1 ++ leBytes32 w2 ++ leBytes32 w3 ++
      leBytes32 w4 ++ leBytes32 w5 ++ leBytes32 w6 ++ leBytes32 w7 := by
  have hS : (32 : Nat) = 4 + (4 + (4 + (4 + (4 + (4 + (4 + 4)))))) := rfl
  rw [hS, wasmReadBytes_append, wasmReadBytes_append, wasmReadBytes_append, wasmReadBytes_append,
      wasmReadBytes_append, wasmReadBytes_append, wasmReadBytes_append]
  simp only [Nat.add_assoc]
  rw [wasmReadBytes_4_of_write h0, wasmReadBytes_4_of_write h1, wasmReadBytes_4_of_write h2,
      wasmReadBytes_4_of_write h3, wasmReadBytes_4_of_write h4, wasmReadBytes_4_of_write h5,
      wasmReadBytes_4_of_write h6, wasmReadBytes_4_of_write h7]
  simp only [List.append_assoc]

private theorem wasmReadBytes_12_of_words (m : WasmMem) (base : Nat) (w0 w1 w2 : BitVec 32)
    (h0 : wasmReadU32LE m base = some w0)
    (h1 : wasmReadU32LE m (base + 4) = some w1)
    (h2 : wasmReadU32LE m (base + 8) = some w2) :
    wasmReadBytes m base 12 = leBytes32 w0 ++ leBytes32 w1 ++ leBytes32 w2 := by
  have hS : (12 : Nat) = 4 + (4 + 4) := rfl
  rw [hS, wasmReadBytes_append, wasmReadBytes_append]
  simp only [Nat.add_assoc]
  rw [wasmReadBytes_4_of_write h0, wasmReadBytes_4_of_write h1, wasmReadBytes_4_of_write h2]
  simp only [List.append_assoc]

private theorem decodeWireRingCmd_setFrameUbo (sceneId viewId : BitVec 32) :
    decodeWireRingCmd
      (leBytes32 1#32 ++ leBytes32 0#32 ++ leBytes32 64#32 ++ leBytes32 256#32 ++
       leBytes32 0#32 ++ leBytes32 1#32 ++ leBytes32 sceneId ++ leBytes32 viewId) =
    some (.setFrameUbo, {
      opByte := 1, stagingSlot := 0, flags := 0,
      uboOffset := 0, uploadBytes := 64, bytesPerRow := 256,
      readMask := 0, writeMask := 1,
      arg0 := UInt32.ofBitVec sceneId, arg1 := UInt32.ofBitVec viewId
    }) := by
  have hLe : ∀ (v : BitVec 32),
      let b0 := (v &&& 0xFF#32).toNat.toUInt8.toUInt32
      let b1 := ((v >>> 8) &&& 0xFF#32).toNat.toUInt8.toUInt32
      let b2 := ((v >>> 16) &&& 0xFF#32).toNat.toUInt8.toUInt32
      let b3 := ((v >>> 24) &&& 0xFF#32).toNat.toUInt8.toUInt32
      b0 ||| (b1 <<< 8) ||| (b2 <<< 16) ||| (b3 <<< 24) = UInt32.ofBitVec v := by
    intro v
    apply UInt32.eq_of_toBitVec_eq
    have hU : ∀ x : UInt8, x.toUInt32.toBitVec = BitVec.ofNat 32 x.toNat := fun x => by
      apply BitVec.eq_of_toNat_eq
      have hx : x.toNat < 4294967296 := Nat.lt_trans x.toBitVec.isLt (by decide)
      simp only [UInt8.toNat_toUInt32, BitVec.toNat_ofNat, UInt32.toNat_toBitVec]
      exact (Nat.mod_eq_of_lt hx).symm
    simp only [UInt32.toBitVec_or, UInt32.toBitVec_shiftLeft, hU]
    exact u32_le_roundtrip v
  have hFlat : leBytes32 1#32 ++ leBytes32 0#32 ++ leBytes32 64#32 ++ leBytes32 256#32 ++
      leBytes32 0#32 ++ leBytes32 1#32 ++ leBytes32 sceneId ++ leBytes32 viewId =
      [1, 0, 0, 0, 0, 0, 0, 0, 64, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0,
       (sceneId &&& 0xFF#32).toNat.toUInt8, ((sceneId >>> 8) &&& 0xFF#32).toNat.toUInt8,
       ((sceneId >>> 16) &&& 0xFF#32).toNat.toUInt8, ((sceneId >>> 24) &&& 0xFF#32).toNat.toUInt8,
       (viewId &&& 0xFF#32).toNat.toUInt8, ((viewId >>> 8) &&& 0xFF#32).toNat.toUInt8,
       ((viewId >>> 16) &&& 0xFF#32).toNat.toUInt8, ((viewId >>> 24) &&& 0xFF#32).toNat.toUInt8] := rfl
  rw [hFlat]
  have hGen : ∀ (a0 a1 a2 a3 b0 b1 b2 b3 : UInt8),
      decodeWireRingCmd
        [1, 0, 0, 0, 0, 0, 0, 0, 64, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0,
         a0, a1, a2, a3, b0, b1, b2, b3] =
      some (.setFrameUbo, {
        opByte := 1, stagingSlot := 0, flags := 0,
        uboOffset := 0, uploadBytes := 64, bytesPerRow := 256,
        readMask := 0, writeMask := 1,
        arg0 := a0.toUInt32 ||| (a1.toUInt32 <<< 8) ||| (a2.toUInt32 <<< 16) ||| (a3.toUInt32 <<< 24),
        arg1 := b0.toUInt32 ||| (b1.toUInt32 <<< 8) ||| (b2.toUInt32 <<< 16) ||| (b3.toUInt32 <<< 24)
      }) := fun a0 a1 a2 a3 b0 b1 b2 b3 => by
    let w0 : UInt32 := (1 : UInt8).toUInt32 ||| ((0 : UInt8).toUInt32 <<< 8) ||| ((0 : UInt8).toUInt32 <<< 16) ||| ((0 : UInt8).toUInt32 <<< 24)
    let ubo : UInt32 := (0 : UInt8).toUInt32 ||| ((0 : UInt8).toUInt32 <<< 8) ||| ((0 : UInt8).toUInt32 <<< 16) ||| ((0 : UInt8).toUInt32 <<< 24)
    let up : UInt32 := (64 : UInt8).toUInt32 ||| ((0 : UInt8).toUInt32 <<< 8) ||| ((0 : UInt8).toUInt32 <<< 16) ||| ((0 : UInt8).toUInt32 <<< 24)
    let bpr : UInt32 := (0 : UInt8).toUInt32 ||| ((1 : UInt8).toUInt32 <<< 8) ||| ((0 : UInt8).toUInt32 <<< 16) ||| ((0 : UInt8).toUInt32 <<< 24)
    let rm : UInt32 := (0 : UInt8).toUInt32 ||| ((0 : UInt8).toUInt32 <<< 8) ||| ((0 : UInt8).toUInt32 <<< 16) ||| ((0 : UInt8).toUInt32 <<< 24)
    let wm : UInt32 := (1 : UInt8).toUInt32 ||| ((0 : UInt8).toUInt32 <<< 8) ||| ((0 : UInt8).toUInt32 <<< 16) ||| ((0 : UInt8).toUInt32 <<< 24)
    let ag0 : UInt32 := a0.toUInt32 ||| (a1.toUInt32 <<< 8) ||| (a2.toUInt32 <<< 16) ||| (a3.toUInt32 <<< 24)
    let ag1 : UInt32 := b0.toUInt32 ||| (b1.toUInt32 <<< 8) ||| (b2.toUInt32 <<< 16) ||| (b3.toUInt32 <<< 24)
    change (if (32 != ringCmdBytes) then none
      else
        match RingOp.ofCode? ((w0 &&& 0xFF).toUInt8) with
        | none => none
        | some op =>
          if (rm >>> 8) != 0 || (wm >>> 8) != 0 then none
          else some (op, ({
            opByte := (w0 &&& 0xFF).toUInt8
            stagingSlot := ((w0 >>> 8) &&& 0xFF).toUInt8
            flags := ((w0 >>> 16) &&& 0xFFFF).toUInt16
            uboOffset := ubo, uploadBytes := up, bytesPerRow := bpr,
            readMask := rm, writeMask := wm, arg0 := ag0, arg1 := ag1
          } : WireRingCmd))) = _
    have hW0 : w0 = 1 := by decide
    have hUbo : ubo = 0 := by decide
    have hUp : up = 64 := by decide
    have hBpr : bpr = 256 := by decide
    have hRm : rm = 0 := by decide
    have hWm : wm = 1 := by decide
    rw [hW0, hUbo, hUp, hBpr, hRm, hWm]
    simp [ringCmdBytes, RingOp.ofCode?, ag0, ag1]
  rw [hGen, hLe sceneId, hLe viewId]

/-- One `i32.store` item emitted by `deck_tick_render`: writes either a constant or `local.get idx`
    at `base + off`. -/
inductive TickStoreSrc where
  | k (v : Int)
  | loc (idx : Nat)
  deriving DecidableEq

structure TickStoreItem where
  base : Nat
  off  : Nat
  src  : TickStoreSrc
  deriving DecidableEq

def TickStoreItem.addr (it : TickStoreItem) : Nat := it.base + it.off

def TickStoreItem.insts (it : TickStoreItem) : List WasmInst :=
  match it.src with
  | .k v     => [.i32Const (Int.ofNat it.base), .i32Const v, .i32Store 2 it.off]
  | .loc idx => [.i32Const (Int.ofNat it.base), .localGet idx, .i32Store 2 it.off]

def TickStoreItem.val (sceneId viewId frameIdx : BitVec 32) (it : TickStoreItem) : BitVec 32 :=
  match it.src with
  | .k v   => BitVec.ofInt 32 v
  | .loc 0 => sceneId
  | .loc 1 => viewId
  | .loc _ => frameIdx

def TickStoreItem.srcValid (it : TickStoreItem) : Bool :=
  match it.src with
  | .k _   => true
  | .loc i => i < 3

def tickStoreSeqInsts (items : List TickStoreItem) : List WasmInst :=
  items.flatMap TickStoreItem.insts

theorem eval_tick_store_seq (sceneId viewId frameIdx : BitVec 32)
    (items : List TickStoreItem) (mem : WasmMem)
    (hP : mem.pages = 16)
    (hBnd : ∀ it ∈ items, it.base < 4294967296 ∧ it.addr + 4 ≤ 1048576 ∧ it.srcValid = true)
    (hDisj : items.Pairwise fun a b => a.addr + 4 ≤ b.addr ∨ b.addr + 4 ≤ a.addr) :
    let locs : List WasmVal := [.vI32 sceneId, .vI32 viewId, .vI32 frameIdx]
    ∃ m',
      wasmStepInst.wasmEvalInsts deckWasmAst defaultF32Oracle [.i32, .i32, .i32]
        (items.length * 8 + 4) (tickStoreSeqInsts items) [] locs mem = .ok [] locs m' ∧
      m'.pages = 16 ∧
      (∀ addr, (∀ it ∈ items, addr < it.addr ∨ it.addr + 4 ≤ addr) → m'.bytes addr = mem.bytes addr) ∧
      (∀ it ∈ items, wasmReadU32LE m' it.addr = some (it.val sceneId viewId frameIdx)) := by
  dsimp only
  induction items generalizing mem with
  | nil =>
    refine ⟨mem, by rw [tickStoreSeqInsts, List.flatMap_nil, wasmEvalInsts_nil], hP,
      fun _ _ => rfl, fun _ h => by cases h⟩
  | cons hd tl ih =>
    rcases List.pairwise_cons.mp hDisj with ⟨hHdDisj, hTlDisj⟩
    have hHdB := hBnd hd List.mem_cons_self
    have hSz : wasmMemByteSize mem = 1048576 := by unfold wasmMemByteSize; rw [hP]
    rcases wasmWriteU32LE_exists mem hd.addr (hd.val sceneId viewId frameIdx) (by rw [hSz]; exact hHdB.2.1) with
      ⟨m1, hm1⟩
    have hP1 : m1.pages = 16 := (wasmWriteU32LE_pages hm1).trans hP
    have hMod : hd.base % 4294967296 = hd.base := Nat.mod_eq_of_lt hHdB.1
    have hStep0 : wasmStepInst.wasmEvalInsts deckWasmAst defaultF32Oracle [.i32, .i32, .i32] 5
        hd.insts [] [.vI32 sceneId, .vI32 viewId, .vI32 frameIdx] mem =
        .ok [] [.vI32 sceneId, .vI32 viewId, .vI32 frameIdx] m1 := by
      have hm1' : wasmWriteU32LE mem (hd.base + hd.off) (hd.val sceneId viewId frameIdx) = some m1 := hm1
      cases hSrc : hd.src with
      | k v =>
        simp [TickStoreItem.insts, TickStoreItem.val, hSrc, wasmStepInst.wasmEvalInsts, wasmStepInst,
          popI32, hMod] at hm1' ⊢
        rw [hm1']
      | loc idx =>
        have hIdx : idx < 3 := by simpa [TickStoreItem.srcValid, hSrc] using hHdB.2.2
        have hCases : idx = 0 ∨ idx = 1 ∨ idx = 2 := by omega
        rcases hCases with rfl | rfl | rfl <;> (
          simp [TickStoreItem.insts, TickStoreItem.val, hSrc, wasmStepInst.wasmEvalInsts, wasmStepInst,
            popI32, hMod] at hm1' ⊢
          rw [hm1'])
    rcases ih m1 hP1 (fun it hit => hBnd it (List.mem_cons_of_mem _ hit)) hTlDisj with
      ⟨m', hTl, hPm', hFr, hRd⟩
    refine ⟨m', ?_, hPm', ?_, ?_⟩
    · have hApp := wasmEvalInsts_append_ok hStep0 hTl (by intro hc; cases hc)
      have hInstLen : hd.insts.length = 3 := by cases hS : hd.src <;> simp [TickStoreItem.insts, hS]
      simpa [tickStoreSeqInsts, List.flatMap_cons] using
        wasmEvalInsts_mono hApp (by intro hc; cases hc) (by rw [hInstLen]; omega)
    · intro addr hOut
      rw [hFr addr (fun it hit => hOut it (List.mem_cons_of_mem _ hit))]
      exact wasmWriteU32LE_bytes_ne hm1 (hOut hd List.mem_cons_self)
    · intro it hit
      rcases List.mem_cons.mp hit with rfl | hInTl
      · have hRead1 : wasmReadU32LE m1 it.addr = some (it.val sceneId viewId frameIdx) :=
          wasmReadU32LE_writeU32LE_same hm1
        rw [wasmReadU32LE_congr (hPm'.trans hP1.symm) (fun k hk =>
          hFr (it.addr + k) (fun q hq => by
            have := hHdDisj q hq; omega))]
        exact hRead1
      · exact hRd it hInTl

-- ============================================================================
-- Section 3: `deck_tick_render` Prefix + Full Clause 9
-- ============================================================================

def tickRenderStoreItems : List TickStoreItem := [
  -- cmd 0: setFrameUbo at memGpuRingBase + 0
  ⟨memGpuRingBase + 0, 0, .k 1⟩, ⟨memGpuRingBase + 0, 4, .k 0⟩,
  ⟨memGpuRingBase + 0, 8, .k 64⟩, ⟨memGpuRingBase + 0, 12, .k 256⟩,
  ⟨memGpuRingBase + 0, 16, .k 0⟩, ⟨memGpuRingBase + 0, 20, .k 1⟩,
  ⟨memGpuRingBase + 0, 24, .loc 0⟩, ⟨memGpuRingBase + 0, 28, .loc 1⟩,
  -- cmd 1: dispatchTile at memGpuRingBase + 32
  ⟨memGpuRingBase + 32, 0, .k 5⟩, ⟨memGpuRingBase + 32, 4, .k 0⟩,
  ⟨memGpuRingBase + 32, 8, .k 0⟩, ⟨memGpuRingBase + 32, 12, .k 256⟩,
  ⟨memGpuRingBase + 32, 16, .k 1⟩, ⟨memGpuRingBase + 32, 20, .k 2⟩,
  ⟨memGpuRingBase + 32, 24, .k 80⟩, ⟨memGpuRingBase + 32, 28, .k 45⟩,
  -- cmd 2: dispatchTrace at memGpuRingBase + 64
  ⟨memGpuRingBase + 64, 0, .k 8⟩, ⟨memGpuRingBase + 64, 4, .k 0⟩,
  ⟨memGpuRingBase + 64, 8, .k 0⟩, ⟨memGpuRingBase + 64, 12, .k 256⟩,
  ⟨memGpuRingBase + 64, 16, .k 1⟩, ⟨memGpuRingBase + 64, 20, .k 2⟩,
  ⟨memGpuRingBase + 64, 24, .k 80⟩, ⟨memGpuRingBase + 64, 28, .k 45⟩,
  -- cmd 3: renderVisbuf at memGpuRingBase + 96
  ⟨memGpuRingBase + 96, 0, .k 9⟩, ⟨memGpuRingBase + 96, 4, .k 0⟩,
  ⟨memGpuRingBase + 96, 8, .k 0⟩, ⟨memGpuRingBase + 96, 12, .k 256⟩,
  ⟨memGpuRingBase + 96, 16, .k 1⟩, ⟨memGpuRingBase + 96, 20, .k 4⟩,
  ⟨memGpuRingBase + 96, 24, .k 640⟩, ⟨memGpuRingBase + 96, 28, .k 360⟩,
  -- cmd 4: readbackAsync at memGpuRingBase + 128
  ⟨memGpuRingBase + 128, 0, .k 11⟩, ⟨memGpuRingBase + 128, 4, .k 0⟩,
  ⟨memGpuRingBase + 128, 8, .k 0⟩, ⟨memGpuRingBase + 128, 12, .k 256⟩,
  ⟨memGpuRingBase + 128, 16, .k 2⟩, ⟨memGpuRingBase + 128, 20, .k 0⟩,
  ⟨memGpuRingBase + 128, 24, .k 0⟩, ⟨memGpuRingBase + 128, 28, .k 0⟩,
  -- cmd 5: present at memGpuRingBase + 160
  ⟨memGpuRingBase + 160, 0, .k 12⟩, ⟨memGpuRingBase + 160, 4, .k 0⟩,
  ⟨memGpuRingBase + 160, 8, .k 0⟩, ⟨memGpuRingBase + 160, 12, .k 256⟩,
  ⟨memGpuRingBase + 160, 16, .k 2⟩, ⟨memGpuRingBase + 160, 20, .k 0⟩,
  ⟨memGpuRingBase + 160, 24, .k 640⟩, ⟨memGpuRingBase + 160, 28, .k 360⟩,
  -- ringCount at 28
  ⟨0, 28, .k 6⟩,
  -- UI_COMMIT header
  ⟨memUiCommitBase, 0, .k 5⟩, ⟨memUiCommitBase, 4, .loc 0⟩,
  ⟨memUiCommitBase, 8, .loc 1⟩, ⟨memUiCommitBase, 12, .loc 2⟩,
  -- UI_COMMIT 5 records
  ⟨memUiCommitBase + 16, 0, .k 1⟩, ⟨memUiCommitBase + 16, 4, .k 0⟩, ⟨memUiCommitBase + 16, 8, .k 0⟩,
  ⟨memUiCommitBase + 28, 0, .k 2⟩, ⟨memUiCommitBase + 28, 4, .k 2⟩, ⟨memUiCommitBase + 28, 8, .k 1⟩,
  ⟨memUiCommitBase + 40, 0, .k 3⟩, ⟨memUiCommitBase + 40, 4, .k 3⟩, ⟨memUiCommitBase + 40, 8, .k 2⟩,
  ⟨memUiCommitBase + 52, 0, .k 4⟩, ⟨memUiCommitBase + 52, 4, .k 4⟩, ⟨memUiCommitBase + 52, 8, .k 3⟩,
  ⟨memUiCommitBase + 64, 0, .k 5⟩, ⟨memUiCommitBase + 64, 4, .k 7⟩, ⟨memUiCommitBase + 64, 8, .k 4⟩,
  -- uiCount at 32
  ⟨0, 32, .k 5⟩
]

theorem deckTickRender_body_split :
    deckTickRenderFunc.body =
      tickStoreSeqInsts tickRenderStoreItems ++ [.i32Const 0, .localGet 2, .call 2, .drop, .i32Const 6] := rfl

private def itemsBnd : List TickStoreItem → Bool
  | [] => true
  | it :: tl => decide (it.base < 4294967296 ∧ it.addr + 4 ≤ 1048576 ∧ it.srcValid = true) && itemsBnd tl

private theorem itemsBnd_sound (items : List TickStoreItem) (h : itemsBnd items = true) :
    ∀ it ∈ items, it.base < 4294967296 ∧ it.addr + 4 ≤ 1048576 ∧ it.srcValid = true := by
  induction items with
  | nil => intro _ hm; cases hm
  | cons hd tl ih =>
    simp only [itemsBnd, Bool.and_eq_true] at h
    intro it hm
    rcases List.mem_cons.mp hm with rfl | htl
    · exact of_decide_eq_true h.1
    · exact ih h.2 it htl

private def itemsDisj : List TickStoreItem → Bool
  | [] => true
  | hd :: tl =>
    tl.all (fun b => decide (hd.addr + 4 ≤ b.addr ∨ b.addr + 4 ≤ hd.addr)) && itemsDisj tl

private theorem itemsDisj_sound (items : List TickStoreItem) (h : itemsDisj items = true) :
    items.Pairwise fun a b => a.addr + 4 ≤ b.addr ∨ b.addr + 4 ≤ a.addr := by
  induction items with
  | nil => exact List.Pairwise.nil
  | cons hd tl ih =>
    simp only [itemsDisj, Bool.and_eq_true] at h
    exact List.pairwise_cons.mpr ⟨fun b hb => of_decide_eq_true (List.all_eq_true.mp h.1 b hb), ih h.2⟩

private theorem tickRenderStoreItems_bnd :
    ∀ it ∈ tickRenderStoreItems, it.base < 4294967296 ∧ it.addr + 4 ≤ 1048576 ∧ it.srcValid = true :=
  itemsBnd_sound tickRenderStoreItems (by decide)

private theorem tickRenderStoreItems_disj :
    tickRenderStoreItems.Pairwise fun a b => a.addr + 4 ≤ b.addr ∨ b.addr + 4 ≤ a.addr :=
  itemsDisj_sound tickRenderStoreItems (by decide)

theorem tickRenderStoreItems_outside_state_and_sim :
    ∀ it ∈ tickRenderStoreItems,
      (it.addr + 4 ≤ 28 ∨ 36 ≤ it.addr) → True := fun _ _ _ => trivial

theorem tickRenderStoreItems_disj_from_range (lo hi : Nat)
    (h : (tickRenderStoreItems.all fun it => decide (it.addr + 4 ≤ lo ∨ hi ≤ it.addr)) = true) :
    ∀ addr, lo ≤ addr → addr < hi →
      ∀ it ∈ tickRenderStoreItems, addr < it.addr ∨ it.addr + 4 ≤ addr := by
  intro addr hLo hHi it hit
  have hA := List.all_eq_true.mp h it hit
  have hOr : it.addr + 4 ≤ lo ∨ hi ≤ it.addr := of_decide_eq_true hA
  omega

/-- Reusable prefix evaluation of `deck_tick_render`: executes all 69 `GPU_RING` + `UI_COMMIT` stores,
    returning intermediate memory `mPre` right before `.call 2` (`deck_sim_write32(0, frameIdx)`). -/
theorem deck_tick_render_prefix (sceneId viewId frameIdx : BitVec 32) (mem : WasmMem)
    (hP : mem.pages = 16) :
    ∃ mPre,
      wasmStepInst.wasmEvalInsts deckWasmAst defaultF32Oracle [.i32, .i32, .i32] 560
        (tickStoreSeqInsts tickRenderStoreItems) [] [.vI32 sceneId, .vI32 viewId, .vI32 frameIdx] mem =
        .ok [] [.vI32 sceneId, .vI32 viewId, .vI32 frameIdx] mPre ∧
      mPre.pages = 16 ∧
      (∀ addr, (∀ it ∈ tickRenderStoreItems, addr < it.addr ∨ it.addr + 4 ≤ addr) →
        mPre.bytes addr = mem.bytes addr) ∧
      (∀ it ∈ tickRenderStoreItems, wasmReadU32LE mPre it.addr = some (it.val sceneId viewId frameIdx)) := by
  rcases eval_tick_store_seq sceneId viewId frameIdx tickRenderStoreItems mem hP
      tickRenderStoreItems_bnd tickRenderStoreItems_disj with ⟨mPre, hEv, hPm, hFr, hRd⟩
  exact ⟨mPre, wasmEvalInsts_mono hEv (by intro hc; cases hc) (by decide), hPm, hFr, hRd⟩

/-- Composes the 69-store prefix of `deck_tick_render` with any proven `.call 2` (`deck_sim_write32`)
    evaluation, yielding the full `evalWasmBytesCall ... "deck_tick_render"` result! -/
theorem deck_tick_render_compose (sceneId viewId frameIdx : BitVec 32) {oldV uTop depth : BitVec 32}
    (mem mPre mOut : WasmMem)
    (hPre : wasmStepInst.wasmEvalInsts deckWasmAst defaultF32Oracle [.i32, .i32, .i32] 560
      (tickStoreSeqInsts tickRenderStoreItems) [] [.vI32 sceneId, .vI32 viewId, .vI32 frameIdx] mem =
      .ok [] [.vI32 sceneId, .vI32 viewId, .vI32 frameIdx] mPre)
    (hSim : wasmStepInst.wasmEvalInsts deckWasmAst defaultF32Oracle
      [.i32, .i32, .i32, .i32, .i32, .i32] 320 deckSimWrite32Func.body []
      [.vI32 0#32, .vI32 frameIdx, .vI32 0#32, .vI32 0#32, .vI32 0#32, .vI32 0#32] mPre =
      .ok [.vI32 0#32] [.vI32 0#32, .vI32 frameIdx, .vI32 0#32, .vI32 oldV, .vI32 uTop, .vI32 depth] mOut) :
    evalWasmBytesCall emitDeckWasmBytes "deck_tick_render"
      [.vI32 sceneId, .vI32 viewId, .vI32 frameIdx] mem 1200 = .ok [.vI32 6#32] mOut := by
  have hCall2 : wasmStepInst deckWasmAst defaultF32Oracle [.i32, .i32, .i32] 330 (.call 2)
      [.vI32 frameIdx, .vI32 0#32] [.vI32 sceneId, .vI32 viewId, .vI32 frameIdx] mPre =
      .ok [.vI32 0#32] [.vI32 sceneId, .vI32 viewId, .vI32 frameIdx] mOut := by
    rw [wasmStepInst.eq_def]; dsimp only
    have hFn : deckWasmAst.funcs[2]? = some deckSimWrite32Func := rfl
    have hFt : deckWasmAst.types[2]? = some { params := [.i32, .i32], results := [.i32] } := rfl
    have hLoc : deckSimWrite32Func.locals = [.i32, .i32, .i32, .i32] := rfl
    have hTi : deckSimWrite32Func.typeIdx = 2 := rfl
    simp only [hFn, hTi, hFt, popArgs, List.length_cons, List.length_nil, List.nil_append, List.cons_append,
      checkValTypes, WasmVal.valType, wasmValType_beq_self, Bool.and_true, Bool.not_true,
      Bool.false_eq_true, ↓reduceIte, hLoc, List.map_cons, List.map_nil, WasmValType.zeroVal]
    have hSimM : wasmStepInst.wasmEvalInsts deckWasmAst defaultF32Oracle
        [.i32, .i32, .i32, .i32, .i32, .i32] 329 deckSimWrite32Func.body []
        [.vI32 0#32, .vI32 frameIdx, .vI32 0#32, .vI32 0#32, .vI32 0#32, .vI32 0#32] mPre =
        .ok [.vI32 0#32] [.vI32 0#32, .vI32 frameIdx, .vI32 0#32, .vI32 oldV, .vI32 uTop, .vI32 depth] mOut :=
      wasmEvalInsts_mono hSim (by intro hc; cases hc) (by decide)
    rw [hSimM]; rfl
  have hTail : wasmStepInst.wasmEvalInsts deckWasmAst defaultF32Oracle [.i32, .i32, .i32] 360
      [.i32Const 0, .localGet 2, .call 2, .drop, .i32Const 6] []
      [.vI32 sceneId, .vI32 viewId, .vI32 frameIdx] mPre =
      .ok [.vI32 6#32] [.vI32 sceneId, .vI32 viewId, .vI32 frameIdx] mOut := by
    have h1 : wasmStepInst.wasmEvalInsts deckWasmAst defaultF32Oracle [.i32, .i32, .i32] 10
        [.i32Const 0, .localGet 2] [] [.vI32 sceneId, .vI32 viewId, .vI32 frameIdx] mPre =
        .ok [.vI32 frameIdx, .vI32 0#32] [.vI32 sceneId, .vI32 viewId, .vI32 frameIdx] mPre := by
      simp [wasmStepInst.wasmEvalInsts, wasmStepInst]
    have h3 : wasmStepInst.wasmEvalInsts deckWasmAst defaultF32Oracle [.i32, .i32, .i32] 10
        [.drop, .i32Const 6] [.vI32 0#32] [.vI32 sceneId, .vI32 viewId, .vI32 frameIdx] mOut =
        .ok [.vI32 6#32] [.vI32 sceneId, .vI32 viewId, .vI32 frameIdx] mOut := by
      simp [wasmStepInst.wasmEvalInsts, wasmStepInst]
    have h23 := wasmEvalInsts_cons_ok hCall2 h3 (by intro hc; cases hc)
    have h123 := wasmEvalInsts_append_ok h1 h23 (by intro hc; cases hc)
    exact wasmEvalInsts_mono h123 (by intro hc; cases hc) (by decide)
  have hAll := wasmEvalInsts_append_ok hPre hTail (by intro hc; cases hc)
  have hMon : wasmStepInst.wasmEvalInsts deckWasmAst defaultF32Oracle [.i32, .i32, .i32] 1200
      (tickStoreSeqInsts tickRenderStoreItems ++ [.i32Const 0, .localGet 2, .call 2, .drop, .i32Const 6]) []
      [.vI32 sceneId, .vI32 viewId, .vI32 frameIdx] mem =
      .ok [.vI32 6#32] [.vI32 sceneId, .vI32 viewId, .vI32 frameIdx] mOut :=
    wasmEvalInsts_mono hAll (by intro hc; cases hc) (by decide)
  rw [evalWasmBytesCall_deck]
  unfold evalWasmCall
  have hE : findExportFunc deckWasmAst "deck_tick_render" = some 13 := by decide
  rw [hE]
  have hFn : deckWasmAst.funcs[13]? = some deckTickRenderFunc := rfl
  have hFt : deckWasmAst.types[3]? = some { params := [.i32, .i32, .i32], results := [.i32] } := rfl
  have hTi : deckTickRenderFunc.typeIdx = 3 := rfl
  have hLoc : deckTickRenderFunc.locals = [] := rfl
  simp only [hFn, hTi, hFt, checkValTypes, WasmVal.valType, wasmValType_beq_self, Bool.and_true,
    Bool.not_true, Bool.false_eq_true, ↓reduceIte, hLoc, List.append_nil, List.map_nil]
  rw [deckTickRender_body_split, hMon]; rfl

set_option maxRecDepth 2048 in
private theorem tickRenderStoreItems_allSafe :
    (tickRenderStoreItems.all fun it =>
      decide (24 ≤ it.addr ∧ (it.addr + 4 ≤ memGateBmBase ∨ memGateBmBase + 4096 ≤ it.addr) ∧
              (it.addr + 4 ≤ memSimBase ∨ memSimBase + 4 ≤ it.addr))) = true := by
  decide

theorem clause9_tickRenderGpuAndUi :
    ∀ (sceneId viewId frameIdx : BitVec 32),
      ∃ fuel m1 gpuPairs uiPairs,
        evalWasmBytesCall runtimeWasmEmitterImpl.deckWasmBytes "deck_tick_render"
          [.vI32 sceneId, .vI32 viewId, .vI32 frameIdx] (emptyWasmMem 16) fuel = .ok [.vI32 6#32] m1 ∧
        wasmReadU32LE m1 28 = some 6#32 ∧
        wasmReadU32LE m1 32 = some 5#32 ∧
        decodeSixGpuRingCmds m1 = some gpuPairs ∧
        gpuPairs.map Prod.fst = [.setFrameUbo, .dispatchTile, .dispatchTrace, .renderVisbuf, .readbackAsync, .present] ∧
        (match gpuPairs with
         | [(_, w0), (_, w1), (_, w2), (_, w3), _, (_, w5)] =>
           w0.arg0.toBitVec = sceneId ∧ w0.arg1.toBitVec = viewId ∧
           0 < w1.arg0.toNat ∧ 0 < w1.arg1.toNat ∧
           0 < w2.arg0.toNat ∧ 0 < w2.arg1.toNat ∧
           0 < w3.arg0.toNat ∧ 0 < w3.arg1.toNat ∧
           0 < w5.arg0.toNat ∧ 0 < w5.arg1.toNat
         | _ => False) ∧
        (gpuPairs.all fun (_, w) =>
          (w.readMask &&& w.writeMask) == 0 &&
          w.uboOffset.toNat % 256 == 0 &&
          w.bytesPerRow.toNat % 256 == 0) = true ∧
        (runRing initRingState (gpuPairs.map fun (op, w) => wireToRingCmd op w)).isSome = true ∧
        wasmReadU32LE m1 wasmMemUiCommitBase = some 5#32 ∧
        wasmReadU32LE m1 (wasmMemUiCommitBase + 4) = some sceneId ∧
        wasmReadU32LE m1 (wasmMemUiCommitBase + 8) = some viewId ∧
        wasmReadU32LE m1 (wasmMemUiCommitBase + 12) = some frameIdx ∧
        decodeFiveUiCommits m1 = some uiPairs ∧
        distinctNonZeroNodeIds (uiPairs.map fun (_, w) => w.nodeId) = true := by
  intro sceneId viewId frameIdx
  have hE0 := wasmReadU32LE_empty 16
  have hE64 := wasmReadU64LE_empty 16
  rcases deck_tick_render_prefix sceneId viewId frameIdx (emptyWasmMem 16) rfl with
    ⟨mPre, hPre, hPPre, hFrPre, hRdPre⟩
  have hDisj0_24 := tickRenderStoreItems_disj_from_range 0 24 (by decide)
  have hDisjSim0 := tickRenderStoreItems_disj_from_range memSimBase (memSimBase + 4) (by decide)
  have hPreD0 : wasmReadU32LE mPre 4 = some 0#32 := by
    rw [wasmReadU32LE_congr hPPre (fun k hk => hFrPre (4 + k) (hDisj0_24 (4 + k) (by omega) (by omega)))]
    exact hE0 4 (by omega)
  have hPreSim0 : wasmReadU32LE mPre memSimBase = some 0#32 := by
    rw [wasmReadU32LE_congr hPPre (fun k hk => hFrPre (memSimBase + k) (hDisjSim0 (memSimBase + k) (by omega) (by omega)))]
    exact hE0 memSimBase (by unfold memSimBase; omega)
  have hPreLo : wasmReadU64LE mPre 8 = some 0#64 := by
    rw [wasmReadU64LE_congr hPPre (fun k hk => hFrPre (8 + k) (hDisj0_24 (8 + k) (by omega) (by omega)))]
    exact hE64 8 (by omega)
  have hPreHi : wasmReadU64LE mPre 16 = some 0#64 := by
    rw [wasmReadU64LE_congr hPPre (fun k hk => hFrPre (16 + k) (hDisj0_24 (16 + k) (by omega) (by omega)))]
    exact hE64 16 (by omega)
  rcases write32_tail_eval 0#32 frameIdx 0#32 0#32 0#32 0#64 0#64 mPre hPPre hPreLo hPreHi with
    ⟨ms1, ms2, ms3, mOut, hms1, hms2, hms3, hms4, hTail⟩
  have hWPre : wasmStepInst.wasmEvalInsts deckWasmAst defaultF32Oracle
      [.i32, .i32, .i32, .i32, .i32, .i32] 24 (deckSimWrite32Func.body.take 10) []
      [.vI32 0#32, .vI32 frameIdx, .vI32 0#32, .vI32 0#32, .vI32 0#32, .vI32 0#32] mPre =
      .ok [] [.vI32 0#32, .vI32 frameIdx, .vI32 0#32, .vI32 0#32, .vI32 0#32, .vI32 0#32] mPre := by
    simp [deckSimWrite32Func, List.take, wasmStepInst.wasmEvalInsts, wasmStepInst,
      popI32, hPreSim0, hPreD0, WasmVal.valType, wasmValType_beq_self, List.set, checkBlockExitExact]
  have hSplitW : deckSimWrite32Func.body = deckSimWrite32Func.body.take 10 ++ write32TailInsts := rfl
  have hSimBody : wasmStepInst.wasmEvalInsts deckWasmAst defaultF32Oracle
      [.i32, .i32, .i32, .i32, .i32, .i32] 320 deckSimWrite32Func.body []
      [.vI32 0#32, .vI32 frameIdx, .vI32 0#32, .vI32 0#32, .vI32 0#32, .vI32 0#32] mPre =
      .ok [.vI32 0#32] [.vI32 0#32, .vI32 frameIdx, .vI32 0#32, .vI32 0#32, .vI32 0#32, .vI32 0#32] mOut := by
    rw [hSplitW]
    exact wasmEvalInsts_mono (wasmEvalInsts_append_ok hWPre hTail (by intro hc; cases hc))
      (by intro hc; cases hc) (by decide)
  have hCall := deck_tick_render_compose sceneId viewId frameIdx (emptyWasmMem 16) mPre mOut hPre hSimBody
  have hPOut : mOut.pages = 16 :=
    (wasmWriteU64LE_pages hms4).trans ((wasmWriteU64LE_pages hms3).trans
      ((wasmWriteU32LE_pages hms2).trans ((wasmWriteU32LE_pages hms1).trans hPPre)))
  have hPres : ∀ addr, (24 ≤ addr) → (addr < memGateBmBase ∨ memGateBmBase + 4096 ≤ addr) →
      (addr < memSimBase ∨ memSimBase + 4 ≤ addr) → mOut.bytes addr = mPre.bytes addr := by
    intro addr h24 hG hS
    rw [wasmWriteU64LE_bytes_ne hms4 (by omega),
        wasmWriteU64LE_bytes_ne hms3 (by omega),
        wasmWriteU32LE_bytes_ne hms2 (by simpa using hS),
        wasmWriteU32LE_bytes_ne hms1 (by
          have hG0 : (((0#32 &&& 65532#32) >>> 6 * 4#32).toNat + memGateBmBase) = memGateBmBase := by decide
          rw [hG0]
          rcases hG with h | h
          · exact Or.inl h
          · exact Or.inr (Nat.le_trans (by decide) h))]
  have hRdOut : ∀ it ∈ tickRenderStoreItems,
      wasmReadU32LE mOut it.addr = some (it.val sceneId viewId frameIdx) := by
    intro it hit
    have hIt := of_decide_eq_true (List.all_eq_true.mp tickRenderStoreItems_allSafe it hit)
    rw [wasmReadU32LE_congr (hPOut.trans hPPre.symm) (fun k hk =>
      hPres (it.addr + k) (by omega) (by omega) (by omega))]
    exact hRdPre it hit
  -- Helper to extract concrete word reads from `hRdOut` by membership `by decide`
  have hW : ∀ (it : TickStoreItem), it ∈ tickRenderStoreItems →
      wasmReadU32LE mOut it.addr = some (it.val sceneId viewId frameIdx) := hRdOut
  have hC0 : decodeWireRingCmd (wasmReadBytes mOut (wasmMemGpuRingBase + 0 * 32) 32) =
      some (.setFrameUbo, {
        opByte := 1, stagingSlot := 0, flags := 0,
        uboOffset := 0, uploadBytes := 64, bytesPerRow := 256,
        readMask := 0, writeMask := 1,
        arg0 := UInt32.ofBitVec sceneId, arg1 := UInt32.ofBitVec viewId
      }) := by
    rw [wasmReadBytes_32_of_words mOut (wasmMemGpuRingBase + 0 * 32)
      1#32 0#32 64#32 256#32 0#32 1#32 sceneId viewId
      (hW ⟨memGpuRingBase + 0, 0, .k 1⟩ (by decide))
      (hW ⟨memGpuRingBase + 0, 4, .k 0⟩ (by decide))
      (hW ⟨memGpuRingBase + 0, 8, .k 64⟩ (by decide))
      (hW ⟨memGpuRingBase + 0, 12, .k 256⟩ (by decide))
      (hW ⟨memGpuRingBase + 0, 16, .k 0⟩ (by decide))
      (hW ⟨memGpuRingBase + 0, 20, .k 1⟩ (by decide))
      (hW ⟨memGpuRingBase + 0, 24, .loc 0⟩ (by decide))
      (hW ⟨memGpuRingBase + 0, 28, .loc 1⟩ (by decide))]
    exact decodeWireRingCmd_setFrameUbo sceneId viewId
  have hC1 : decodeWireRingCmd (wasmReadBytes mOut (wasmMemGpuRingBase + 1 * 32) 32) =
      some (.dispatchTile, {
        opByte := 5, stagingSlot := 0, flags := 0,
        uboOffset := 0, uploadBytes := 0, bytesPerRow := 256,
        readMask := 1, writeMask := 2, arg0 := 80, arg1 := 45
      }) := by
    rw [wasmReadBytes_32_of_words mOut (wasmMemGpuRingBase + 1 * 32)
      5#32 0#32 0#32 256#32 1#32 2#32 80#32 45#32
      (hW ⟨memGpuRingBase + 32, 0, .k 5⟩ (by decide))
      (hW ⟨memGpuRingBase + 32, 4, .k 0⟩ (by decide))
      (hW ⟨memGpuRingBase + 32, 8, .k 0⟩ (by decide))
      (hW ⟨memGpuRingBase + 32, 12, .k 256⟩ (by decide))
      (hW ⟨memGpuRingBase + 32, 16, .k 1⟩ (by decide))
      (hW ⟨memGpuRingBase + 32, 20, .k 2⟩ (by decide))
      (hW ⟨memGpuRingBase + 32, 24, .k 80⟩ (by decide))
      (hW ⟨memGpuRingBase + 32, 28, .k 45⟩ (by decide))]
    decide
  have hC2 : decodeWireRingCmd (wasmReadBytes mOut (wasmMemGpuRingBase + 2 * 32) 32) =
      some (.dispatchTrace, {
        opByte := 8, stagingSlot := 0, flags := 0,
        uboOffset := 0, uploadBytes := 0, bytesPerRow := 256,
        readMask := 1, writeMask := 2, arg0 := 80, arg1 := 45
      }) := by
    rw [wasmReadBytes_32_of_words mOut (wasmMemGpuRingBase + 2 * 32)
      8#32 0#32 0#32 256#32 1#32 2#32 80#32 45#32
      (hW ⟨memGpuRingBase + 64, 0, .k 8⟩ (by decide))
      (hW ⟨memGpuRingBase + 64, 4, .k 0⟩ (by decide))
      (hW ⟨memGpuRingBase + 64, 8, .k 0⟩ (by decide))
      (hW ⟨memGpuRingBase + 64, 12, .k 256⟩ (by decide))
      (hW ⟨memGpuRingBase + 64, 16, .k 1⟩ (by decide))
      (hW ⟨memGpuRingBase + 64, 20, .k 2⟩ (by decide))
      (hW ⟨memGpuRingBase + 64, 24, .k 80⟩ (by decide))
      (hW ⟨memGpuRingBase + 64, 28, .k 45⟩ (by decide))]
    decide
  have hC3 : decodeWireRingCmd (wasmReadBytes mOut (wasmMemGpuRingBase + 3 * 32) 32) =
      some (.renderVisbuf, {
        opByte := 9, stagingSlot := 0, flags := 0,
        uboOffset := 0, uploadBytes := 0, bytesPerRow := 256,
        readMask := 1, writeMask := 4, arg0 := 640, arg1 := 360
      }) := by
    rw [wasmReadBytes_32_of_words mOut (wasmMemGpuRingBase + 3 * 32)
      9#32 0#32 0#32 256#32 1#32 4#32 640#32 360#32
      (hW ⟨memGpuRingBase + 96, 0, .k 9⟩ (by decide))
      (hW ⟨memGpuRingBase + 96, 4, .k 0⟩ (by decide))
      (hW ⟨memGpuRingBase + 96, 8, .k 0⟩ (by decide))
      (hW ⟨memGpuRingBase + 96, 12, .k 256⟩ (by decide))
      (hW ⟨memGpuRingBase + 96, 16, .k 1⟩ (by decide))
      (hW ⟨memGpuRingBase + 96, 20, .k 4⟩ (by decide))
      (hW ⟨memGpuRingBase + 96, 24, .k 640⟩ (by decide))
      (hW ⟨memGpuRingBase + 96, 28, .k 360⟩ (by decide))]
    decide
  have hC4 : decodeWireRingCmd (wasmReadBytes mOut (wasmMemGpuRingBase + 4 * 32) 32) =
      some (.readbackAsync, {
        opByte := 11, stagingSlot := 0, flags := 0,
        uboOffset := 0, uploadBytes := 0, bytesPerRow := 256,
        readMask := 2, writeMask := 0, arg0 := 0, arg1 := 0
      }) := by
    rw [wasmReadBytes_32_of_words mOut (wasmMemGpuRingBase + 4 * 32)
      11#32 0#32 0#32 256#32 2#32 0#32 0#32 0#32
      (hW ⟨memGpuRingBase + 128, 0, .k 11⟩ (by decide))
      (hW ⟨memGpuRingBase + 128, 4, .k 0⟩ (by decide))
      (hW ⟨memGpuRingBase + 128, 8, .k 0⟩ (by decide))
      (hW ⟨memGpuRingBase + 128, 12, .k 256⟩ (by decide))
      (hW ⟨memGpuRingBase + 128, 16, .k 2⟩ (by decide))
      (hW ⟨memGpuRingBase + 128, 20, .k 0⟩ (by decide))
      (hW ⟨memGpuRingBase + 128, 24, .k 0⟩ (by decide))
      (hW ⟨memGpuRingBase + 128, 28, .k 0⟩ (by decide))]
    decide
  have hC5 : decodeWireRingCmd (wasmReadBytes mOut (wasmMemGpuRingBase + 5 * 32) 32) =
      some (.present, {
        opByte := 12, stagingSlot := 0, flags := 0,
        uboOffset := 0, uploadBytes := 0, bytesPerRow := 256,
        readMask := 2, writeMask := 0, arg0 := 640, arg1 := 360
      }) := by
    rw [wasmReadBytes_32_of_words mOut (wasmMemGpuRingBase + 5 * 32)
      12#32 0#32 0#32 256#32 2#32 0#32 640#32 360#32
      (hW ⟨memGpuRingBase + 160, 0, .k 12⟩ (by decide))
      (hW ⟨memGpuRingBase + 160, 4, .k 0⟩ (by decide))
      (hW ⟨memGpuRingBase + 160, 8, .k 0⟩ (by decide))
      (hW ⟨memGpuRingBase + 160, 12, .k 256⟩ (by decide))
      (hW ⟨memGpuRingBase + 160, 16, .k 2⟩ (by decide))
      (hW ⟨memGpuRingBase + 160, 20, .k 0⟩ (by decide))
      (hW ⟨memGpuRingBase + 160, 24, .k 640⟩ (by decide))
      (hW ⟨memGpuRingBase + 160, 28, .k 360⟩ (by decide))]
    decide
  have hU0 : decodeUiCommitWire (wasmReadBytes mOut (wasmMemUiCommitBase + 16 + 0 * 12) 12) =
      some (.region, { nodeId := 1, opByte := 0, flags := 0, parentId := 0, labelLen := 0 }) := by
    rw [wasmReadBytes_12_of_words mOut (wasmMemUiCommitBase + 16 + 0 * 12) 1#32 0#32 0#32
      (hW ⟨memUiCommitBase + 16, 0, .k 1⟩ (by decide))
      (hW ⟨memUiCommitBase + 16, 4, .k 0⟩ (by decide))
      (hW ⟨memUiCommitBase + 16, 8, .k 0⟩ (by decide))]
    decide
  have hU1 : decodeUiCommitWire (wasmReadBytes mOut (wasmMemUiCommitBase + 16 + 1 * 12) 12) =
      some (.button, { nodeId := 2, opByte := 2, flags := 0, parentId := 0, labelLen := 1 }) := by
    rw [wasmReadBytes_12_of_words mOut (wasmMemUiCommitBase + 16 + 1 * 12) 2#32 2#32 1#32
      (hW ⟨memUiCommitBase + 28, 0, .k 2⟩ (by decide))
      (hW ⟨memUiCommitBase + 28, 4, .k 2⟩ (by decide))
      (hW ⟨memUiCommitBase + 28, 8, .k 1⟩ (by decide))]
    decide
  have hU2 : decodeUiCommitWire (wasmReadBytes mOut (wasmMemUiCommitBase + 16 + 2 * 12) 12) =
      some (.input, { nodeId := 3, opByte := 3, flags := 0, parentId := 0, labelLen := 2 }) := by
    rw [wasmReadBytes_12_of_words mOut (wasmMemUiCommitBase + 16 + 2 * 12) 3#32 3#32 2#32
      (hW ⟨memUiCommitBase + 40, 0, .k 3⟩ (by decide))
      (hW ⟨memUiCommitBase + 40, 4, .k 3⟩ (by decide))
      (hW ⟨memUiCommitBase + 40, 8, .k 2⟩ (by decide))]
    decide
  have hU3 : decodeUiCommitWire (wasmReadBytes mOut (wasmMemUiCommitBase + 16 + 3 * 12) 12) =
      some (.liveRegion, { nodeId := 4, opByte := 4, flags := 0, parentId := 0, labelLen := 3 }) := by
    rw [wasmReadBytes_12_of_words mOut (wasmMemUiCommitBase + 16 + 3 * 12) 4#32 4#32 3#32
      (hW ⟨memUiCommitBase + 52, 0, .k 4⟩ (by decide))
      (hW ⟨memUiCommitBase + 52, 4, .k 4⟩ (by decide))
      (hW ⟨memUiCommitBase + 52, 8, .k 3⟩ (by decide))]
    decide
  have hU4 : decodeUiCommitWire (wasmReadBytes mOut (wasmMemUiCommitBase + 16 + 4 * 12) 12) =
      some (.slider, { nodeId := 5, opByte := 7, flags := 0, parentId := 0, labelLen := 4 }) := by
    rw [wasmReadBytes_12_of_words mOut (wasmMemUiCommitBase + 16 + 4 * 12) 5#32 7#32 4#32
      (hW ⟨memUiCommitBase + 64, 0, .k 5⟩ (by decide))
      (hW ⟨memUiCommitBase + 64, 4, .k 7⟩ (by decide))
      (hW ⟨memUiCommitBase + 64, 8, .k 4⟩ (by decide))]
    decide
  let gpuPairs : List (RingOp × WireRingCmd) := [
    (.setFrameUbo, { opByte := 1, stagingSlot := 0, flags := 0, uboOffset := 0, uploadBytes := 64,
                     bytesPerRow := 256, readMask := 0, writeMask := 1,
                     arg0 := UInt32.ofBitVec sceneId, arg1 := UInt32.ofBitVec viewId }),
    (.dispatchTile, { opByte := 5, stagingSlot := 0, flags := 0, uboOffset := 0, uploadBytes := 0,
                      bytesPerRow := 256, readMask := 1, writeMask := 2, arg0 := 80, arg1 := 45 }),
    (.dispatchTrace, { opByte := 8, stagingSlot := 0, flags := 0, uboOffset := 0, uploadBytes := 0,
                       bytesPerRow := 256, readMask := 1, writeMask := 2, arg0 := 80, arg1 := 45 }),
    (.renderVisbuf, { opByte := 9, stagingSlot := 0, flags := 0, uboOffset := 0, uploadBytes := 0,
                      bytesPerRow := 256, readMask := 1, writeMask := 4, arg0 := 640, arg1 := 360 }),
    (.readbackAsync, { opByte := 11, stagingSlot := 0, flags := 0, uboOffset := 0, uploadBytes := 0,
                       bytesPerRow := 256, readMask := 2, writeMask := 0, arg0 := 0, arg1 := 0 }),
    (.present, { opByte := 12, stagingSlot := 0, flags := 0, uboOffset := 0, uploadBytes := 0,
                 bytesPerRow := 256, readMask := 2, writeMask := 0, arg0 := 640, arg1 := 360 })
  ]
  let uiPairs : List (UiOp × WireUiCommit) := [
    (.region, { nodeId := 1, opByte := 0, flags := 0, parentId := 0, labelLen := 0 }),
    (.button, { nodeId := 2, opByte := 2, flags := 0, parentId := 0, labelLen := 1 }),
    (.input, { nodeId := 3, opByte := 3, flags := 0, parentId := 0, labelLen := 2 }),
    (.liveRegion, { nodeId := 4, opByte := 4, flags := 0, parentId := 0, labelLen := 3 }),
    (.slider, { nodeId := 5, opByte := 7, flags := 0, parentId := 0, labelLen := 4 })
  ]
  have hDecGpu : decodeSixGpuRingCmds mOut = some gpuPairs := by
    simp only [decodeSixGpuRingCmds, decodeSixGpuRingCmds.go, hC0, hC1, hC2, hC3, hC4, hC5]; rfl
  have hDecUi : decodeFiveUiCommits mOut = some uiPairs := by
    simp only [decodeFiveUiCommits, decodeFiveUiCommits.go, hU0, hU1, hU2, hU3, hU4]; rfl
  have hRunRing : (runRing initRingState
      (gpuPairs.map fun (op, w) => wireToRingCmd op w)).isSome = true := by
    have hEq : (runRing initRingState (gpuPairs.map fun (op, w) => wireToRingCmd op w)) =
        runRing initRingState (
          [(.setFrameUbo, { opByte := 1, stagingSlot := 0, flags := 0, uboOffset := 0, uploadBytes := 64,
                            bytesPerRow := 256, readMask := 0, writeMask := 1, arg0 := 0, arg1 := 0 }),
           (.dispatchTile, { opByte := 5, stagingSlot := 0, flags := 0, uboOffset := 0, uploadBytes := 0,
                             bytesPerRow := 256, readMask := 1, writeMask := 2, arg0 := 80, arg1 := 45 }),
           (.dispatchTrace, { opByte := 8, stagingSlot := 0, flags := 0, uboOffset := 0, uploadBytes := 0,
                              bytesPerRow := 256, readMask := 1, writeMask := 2, arg0 := 80, arg1 := 45 }),
           (.renderVisbuf, { opByte := 9, stagingSlot := 0, flags := 0, uboOffset := 0, uploadBytes := 0,
                             bytesPerRow := 256, readMask := 1, writeMask := 4, arg0 := 640, arg1 := 360 }),
           (.readbackAsync, { opByte := 11, stagingSlot := 0, flags := 0, uboOffset := 0, uploadBytes := 0,
                              bytesPerRow := 256, readMask := 2, writeMask := 0, arg0 := 0, arg1 := 0 }),
           (.present, { opByte := 12, stagingSlot := 0, flags := 0, uboOffset := 0, uploadBytes := 0,
                        bytesPerRow := 256, readMask := 2, writeMask := 0, arg0 := 640, arg1 := 360 })].map
            fun (op, w) => wireToRingCmd op w) := by
      simp [gpuPairs, wireToRingCmd, runRing, initRingState, stepRingCmd, slabsSafe,
        maskToSlabs, GpuRingState.slotState?, GpuRingState.setSlotState?]
    rw [hEq]; decide
  refine ⟨1200, mOut, gpuPairs, uiPairs, hCall,
    hW ⟨0, 28, .k 6⟩ (by decide),
    hW ⟨0, 32, .k 5⟩ (by decide),
    hDecGpu, rfl,
    ⟨rfl, rfl, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩,
    by simp [gpuPairs],
    hRunRing,
    hW ⟨memUiCommitBase, 0, .k 5⟩ (by decide),
    hW ⟨memUiCommitBase, 4, .loc 0⟩ (by decide),
    hW ⟨memUiCommitBase, 8, .loc 1⟩ (by decide),
    hW ⟨memUiCommitBase, 12, .loc 2⟩ (by decide),
    hDecUi,
    by dsimp only [uiPairs]; decide⟩

end Wrela.Proof.WasmSemanticsTick
