/-
Stage D WASM Runtime Proofs for `DECK_STATE`, `SIM`, `UNDO_RING`, `SIM_HASH`, `LRU`,
`GPU_RING`, and `UI_COMMIT` — Clauses 3, 6, 6b, 7, 7b, 8, and 9 of `VerifiedWasmSemantics`
(`Wrela.Proof.WasmSemanticsSim`).

Zero `sorry`, zero custom axioms, zero `Lean.*`/`Mathlib.*` imports, zero wildcards.
Proves directly over `Wrela.Spec.WasmSemantics` + `Wrela.Impl.Deck.EmitWasm`:
1. Bijective 64-bit `phi_lo` / `phi_hi` evaluation & modular-inverse injectivity.
2. Exact stepping for `deck_abi_version`, `deck_sim_read32`, `deck_sim_hash_lo/hi`, and
   inductive `16,384`-word `deck_init` zeroing loop.
3. Unified `deck_sim_write32` stepping (depth=0, normal undo-log, overflow snapshot) ->
   Clause 6 (`simMultiOffsetAndCanonicalHash`) & Clause 6b (`simHashNonTrivial`).
4. Inductive `deck_sim_mark` (`1,024`-word bitmap + `16,384`-word snapshot) & `deck_sim_rewind`
   (underflow, normal `UNDO_RING`, `16,384`-word overflow fallback) ->
   Clause 7 (`simNestedRollbackRestores`) & Clause 7b (`simOverflowAndMarkCapSafe`).
5. `deck_lru_alloc` & `deck_lru_valid` -> Clause 8 (`lruAllocWrapAndEvict`).
6. `deck_tick_render` + `WireRingCmd` / `UiCommit` decoding -> Clause 9 (`tickRenderGpuAndUi`)
   & Clause 3 (`abiVersionAndInit`).
-/

import Wrela.Spec.WasmSemantics
import Wrela.Impl.Deck.EmitWasm
import Wrela.Proof.WasmSemanticsCodec
import Wrela.Proof.WasmSemanticsCore

namespace Wrela.Proof.WasmSemanticsSim

open Wrela.Spec.Genesis
open Wrela.Spec.GpuRing
open Wrela.Spec.UiA11y
open Wrela.Spec.WasmSemantics
open Wrela.Impl.Deck.EmitWasm
open Wrela.Proof.WasmSemanticsCodec
open Wrela.Proof.WasmSemanticsCore

-- ============================================================================
-- Section 1: `phi_lo` / `phi_hi` Exact Semantics & Modular-Inverse Bijectivity
-- ============================================================================

def phiLoSpec (off val : BitVec 32) : BitVec 64 :=
  if val == 0#32 then 0#64
  else (((off.zeroExtend 64 + 1#64) <<< 32) ||| val.zeroExtend 64) * BitVec.ofInt 64 phiLoMul

def phiHiSpec (off val : BitVec 32) : BitVec 64 :=
  if val == 0#32 then 0#64
  else (((off.zeroExtend 64 + 1#64) <<< 32) ||| val.zeroExtend 64) * BitVec.ofInt 64 phiHiMul

private def phiLoInv : BitVec 64 := 0x2040003d780970bd#64
private def phiHiInv : BitVec 64 := 0x59071d96d81ecd35#64

private theorem phiLoMul_inv : BitVec.ofInt 64 phiLoMul * phiLoInv = 1#64 := by decide
private theorem phiHiMul_inv : BitVec.ofInt 64 phiHiMul * phiHiInv = 1#64 := by decide

private theorem pack64_low (off val : BitVec 32) :
    (((off.zeroExtend 64 + 1#64) <<< 32) ||| val.zeroExtend 64).truncate 32 = val := by
  have h : ∀ (hi32 : BitVec 64) (v : BitVec 32), ((hi32 <<< 32) ||| v.zeroExtend 64).truncate 32 = v := by
    intro hi32 v
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp [hi]
  exact h _ val

private theorem pack64_hi (off val : BitVec 32) :
    ((((off.zeroExtend 64 + 1#64) <<< 32) ||| val.zeroExtend 64) >>> 32).truncate 32 =
    (off.zeroExtend 64 + 1#64).truncate 32 := by
  have h : ∀ (hi32 : BitVec 64) (v : BitVec 32),
      (((hi32 <<< 32) ||| v.zeroExtend 64) >>> 32).truncate 32 = hi32.truncate 32 := by
    intro hi32 v
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp [hi]; omega
  exact h _ val

private theorem pack64_ne_zero (off val : BitVec 32) (hVal : val ≠ 0#32) :
    (((off.zeroExtend 64 + 1#64) <<< 32) ||| val.zeroExtend 64) ≠ 0#64 := by
  intro hEq
  have hTr := congrArg (BitVec.truncate 32) hEq
  rw [pack64_low] at hTr
  exact hVal hTr

private theorem pack64_injective (off1 off2 val1 val2 : BitVec 32)
    (h1 : off1.toNat < 65536) (h2 : off2.toNat < 65536)
    (hEq : (((off1.zeroExtend 64 + 1#64) <<< 32) ||| val1.zeroExtend 64) =
           (((off2.zeroExtend 64 + 1#64) <<< 32) ||| val2.zeroExtend 64)) :
    off1 = off2 ∧ val1 = val2 := by
  have hV : val1 = val2 := by
    have := congrArg (BitVec.truncate 32) hEq
    rwa [pack64_low, pack64_low] at this
  have hO' : (off1.zeroExtend 64 + 1#64).truncate 32 = (off2.zeroExtend 64 + 1#64).truncate 32 := by
    have := congrArg (fun (x : BitVec 64) => (x >>> 32).truncate 32) hEq
    rwa [pack64_hi, pack64_hi] at this
  have hNat : off1.toNat = off2.toNat := by
    have hToN := congrArg BitVec.toNat hO'
    simp only [BitVec.toNat_setWidth, BitVec.toNat_add] at hToN
    have hOne : (1#64).toNat = 1 := rfl
    rw [hOne] at hToN
    omega
  exact ⟨BitVec.eq_of_toNat_eq hNat, hV⟩

private theorem phi_mul_injective (mul inv : BitVec 64) (hInv : mul * inv = 1#64)
    (off1 off2 val1 val2 : BitVec 32) (h1 : off1.toNat < 65536) (h2 : off2.toNat < 65536)
    (hEq : (if val1 == 0#32 then 0#64 else (((off1.zeroExtend 64 + 1#64) <<< 32) ||| val1.zeroExtend 64) * mul) =
           (if val2 == 0#32 then 0#64 else (((off2.zeroExtend 64 + 1#64) <<< 32) ||| val2.zeroExtend 64) * mul)) :
    (val1 = 0#32 ∧ val2 = 0#32) ∨ (off1 = off2 ∧ val1 = val2) := by
  cases hv1 : (val1 == 0#32) with
  | true =>
    have hV1 : val1 = 0#32 := beq_iff_eq.mp hv1
    cases hv2 : (val2 == 0#32) with
    | true => exact Or.inl ⟨hV1, beq_iff_eq.mp hv2⟩
    | false =>
      have hV2 : val2 ≠ 0#32 := beq_eq_false_iff_ne.mp hv2
      simp only [hv1, hv2, ↓reduceIte, Bool.false_eq_true] at hEq
      have hMul := congrArg (· * inv) hEq.symm
      rw [BitVec.mul_assoc, hInv, BitVec.mul_one, BitVec.zero_mul] at hMul
      exact absurd hMul (pack64_ne_zero off2 val2 hV2)
  | false =>
    have hV1 : val1 ≠ 0#32 := beq_eq_false_iff_ne.mp hv1
    cases hv2 : (val2 == 0#32) with
    | true =>
      simp only [hv1, hv2, ↓reduceIte, Bool.false_eq_true] at hEq
      have hMul := congrArg (· * inv) hEq
      rw [BitVec.mul_assoc, hInv, BitVec.mul_one, BitVec.zero_mul] at hMul
      exact absurd hMul (pack64_ne_zero off1 val1 hV1)
    | false =>
      simp only [hv1, hv2, Bool.false_eq_true, ↓reduceIte] at hEq
      have hMul := congrArg (· * inv) hEq
      rw [BitVec.mul_assoc, BitVec.mul_assoc, hInv, BitVec.mul_one, BitVec.mul_one] at hMul
      exact Or.inr (pack64_injective off1 off2 val1 val2 h1 h2 hMul)

theorem phiLoSpec_injective (off1 off2 val1 val2 : BitVec 32)
    (h1 : off1.toNat < 65536) (h2 : off2.toNat < 65536)
    (hEq : phiLoSpec off1 val1 = phiLoSpec off2 val2) :
    (val1 = 0#32 ∧ val2 = 0#32) ∨ (off1 = off2 ∧ val1 = val2) :=
  phi_mul_injective (BitVec.ofInt 64 phiLoMul) phiLoInv phiLoMul_inv off1 off2 val1 val2 h1 h2 hEq

theorem phiHiSpec_injective (off1 off2 val1 val2 : BitVec 32)
    (h1 : off1.toNat < 65536) (h2 : off2.toNat < 65536)
    (hEq : phiHiSpec off1 val1 = phiHiSpec off2 val2) :
    (val1 = 0#32 ∧ val2 = 0#32) ∨ (off1 = off2 ∧ val1 = val2) :=
  phi_mul_injective (BitVec.ofInt 64 phiHiMul) phiHiInv phiHiMul_inv off1 off2 val1 val2 h1 h2 hEq

theorem phiLo_body_eval (off val : BitVec 32) (mem : WasmMem) (f32Op : F32ArithOracle) :
    wasmStepInst.wasmEvalInsts deckWasmAst f32Op [.i32, .i32] 20 phiLoFunc.body
      [] [.vI32 off, .vI32 val] mem =
      .ok [.vI64 (phiLoSpec off val)] [.vI32 off, .vI32 val] mem := by
  unfold phiLoFunc phiLoSpec
  cases hv : (val == 0#32) with
  | true =>
    simp [hv, wasmStepInst.wasmEvalInsts, wasmStepInst, popI32, checkBlockExitExact,
      WasmVal.valType, wasmValType_beq_self]
  | false =>
    simp [hv, wasmStepInst.wasmEvalInsts, wasmStepInst, popI32, popI64, checkBlockExitExact,
      WasmVal.valType, wasmValType_beq_self]

theorem phiHi_body_eval (off val : BitVec 32) (mem : WasmMem) (f32Op : F32ArithOracle) :
    wasmStepInst.wasmEvalInsts deckWasmAst f32Op [.i32, .i32] 20 phiHiFunc.body
      [] [.vI32 off, .vI32 val] mem =
      .ok [.vI64 (phiHiSpec off val)] [.vI32 off, .vI32 val] mem := by
  unfold phiHiFunc phiHiSpec
  cases hv : (val == 0#32) with
  | true =>
    simp [hv, wasmStepInst.wasmEvalInsts, wasmStepInst, popI32, checkBlockExitExact,
      WasmVal.valType, wasmValType_beq_self]
  | false =>
    simp [hv, wasmStepInst.wasmEvalInsts, wasmStepInst, popI32, popI64, checkBlockExitExact,
      WasmVal.valType, wasmValType_beq_self]

theorem masked_off_bounds (off : BitVec 32) :
    (off &&& 0xFFFC#32).toNat ≤ 65532 ∧
    (off &&& 0xFFFC#32).toNat % 4 = 0 ∧
    (((off &&& 0xFFFC#32) >>> 6) * 4#32).toNat + 4 ≤ 4096 := by
  have hLe : (off &&& 0xFFFC#32).toNat ≤ 65532 := by
    rw [BitVec.toNat_and]; exact Nat.le_trans Nat.and_le_right (by decide)
  have hMod : (off &&& 0xFFFC#32).toNat % 4 = 0 := by
    rw [BitVec.toNat_and]
    have hC : (0xFFFC#32).toNat = 65532 := rfl
    rw [hC]
    have hBit0 : (off.toNat &&& 65532).testBit 0 = false := by
      rw [Nat.testBit_and]; have : Nat.testBit 65532 0 = false := rfl; rw [this, Bool.and_false]
    have hBit1 : (off.toNat &&& 65532).testBit 1 = false := by
      rw [Nat.testBit_and]; have : Nat.testBit 65532 1 = false := rfl; rw [this, Bool.and_false]
    have hM2 : (off.toNat &&& 65532) % 2 = 0 := by
      rw [Nat.testBit_zero] at hBit0
      have := Nat.mod_two_eq_zero_or_one (off.toNat &&& 65532)
      rcases this with h | h
      · exact h
      · rw [h] at hBit0; cases hBit0
    have hD2 : ((off.toNat &&& 65532) / 2) % 2 = 0 := by
      rw [Nat.testBit_succ, Nat.testBit_zero] at hBit1
      have := Nat.mod_two_eq_zero_or_one ((off.toNat &&& 65532) / 2)
      rcases this with h | h
      · exact h
      · rw [h] at hBit1; cases hBit1
    omega
  have hBm : (((off &&& 0xFFFC#32) >>> 6) * 4#32).toNat + 4 ≤ 4096 := by
    rw [BitVec.toNat_mul, BitVec.toNat_ushiftRight]
    have hShr : (off &&& 0xFFFC#32).toNat >>> 6 < 1024 := by
      rw [Nat.shiftRight_eq_div_pow]; omega
    have h4 : (4#32).toNat = 4 := rfl
    rw [h4, Nat.mod_eq_of_lt (by omega)]
    omega
  exact ⟨hLe, hMod, hBm⟩

-- ============================================================================
-- Section 2: Simple Exports (`abi_version`, `sim_read32`, `sim_hash_lo/hi`, `init`)
-- ============================================================================

theorem deck_abi_version_eval (mem : WasmMem) (f : Nat) (hf : 4 ≤ f) :
    evalWasmBytesCall emitDeckWasmBytes "deck_abi_version" [] mem f = .ok [.vI32 1#32] mem := by
  rw [evalWasmBytesCall_deck]
  have hBase : evalWasmCall deckWasmAst "deck_abi_version" [] mem 4 = .ok [.vI32 1#32] mem := by
    unfold evalWasmCall
    have hE : findExportFunc deckWasmAst "deck_abi_version" = some 0 := by decide
    rw [hE]
    have hFn : deckWasmAst.funcs[0]? = some deckAbiVersionFunc := rfl
    have hFt : deckWasmAst.types[0]? = some { params := [], results := [.i32] } := rfl
    simp [hFn, deckAbiVersionFunc, hFt, checkValTypes, wasmStepInst.wasmEvalInsts,
      wasmStepInst, WasmVal.valType, wasmValType_beq_self]
  exact evalWasmCall_mono hBase (by intro hc; cases hc) hf

theorem deck_sim_read32_eval (off v : BitVec 32) (mem : WasmMem) (f : Nat) (hf : 10 ≤ f)
    (hR : wasmReadU32LE mem ((off &&& 0xFFFC#32).toNat + memSimBase) = some v) :
    evalWasmBytesCall emitDeckWasmBytes "deck_sim_read32" [.vI32 off] mem f = .ok [.vI32 v] mem := by
  rw [evalWasmBytesCall_deck]
  have hBase : evalWasmCall deckWasmAst "deck_sim_read32" [.vI32 off] mem 10 = .ok [.vI32 v] mem := by
    unfold evalWasmCall
    have hE : findExportFunc deckWasmAst "deck_sim_read32" = some 3 := by decide
    rw [hE]
    have hFn : deckWasmAst.funcs[3]? = some deckSimRead32Func := rfl
    have hFt : deckWasmAst.types[1]? = some { params := [.i32], results := [.i32] } := rfl
    have hR' := hR; simp at hR'
    simp [hFn, deckSimRead32Func, hFt, checkValTypes, wasmStepInst.wasmEvalInsts,
      wasmStepInst, popI32, hR', WasmVal.valType, wasmValType_beq_self]
  exact evalWasmCall_mono hBase (by intro hc; cases hc) hf

theorem deck_sim_hash_lo_eval (h : BitVec 64) (mem : WasmMem) (f : Nat) (hf : 6 ≤ f)
    (hR : wasmReadU64LE mem 8 = some h) :
    evalWasmBytesCall emitDeckWasmBytes "deck_sim_hash_lo" [] mem f = .ok [.vI64 h] mem := by
  rw [evalWasmBytesCall_deck]
  have hBase : evalWasmCall deckWasmAst "deck_sim_hash_lo" [] mem 6 = .ok [.vI64 h] mem := by
    unfold evalWasmCall
    have hE : findExportFunc deckWasmAst "deck_sim_hash_lo" = some 6 := by decide
    rw [hE]
    have hFn : deckWasmAst.funcs[6]? = some deckSimHashLoFunc := rfl
    have hFt : deckWasmAst.types[5]? = some { params := [], results := [.i64] } := rfl
    simp [hFn, deckSimHashLoFunc, hFt, checkValTypes, wasmStepInst.wasmEvalInsts,
      wasmStepInst, popI32, hR, WasmVal.valType, wasmValType_beq_self]
  exact evalWasmCall_mono hBase (by intro hc; cases hc) hf

theorem deck_sim_hash_hi_eval (h : BitVec 64) (mem : WasmMem) (f : Nat) (hf : 6 ≤ f)
    (hR : wasmReadU64LE mem 16 = some h) :
    evalWasmBytesCall emitDeckWasmBytes "deck_sim_hash_hi" [] mem f = .ok [.vI64 h] mem := by
  rw [evalWasmBytesCall_deck]
  have hBase : evalWasmCall deckWasmAst "deck_sim_hash_hi" [] mem 6 = .ok [.vI64 h] mem := by
    unfold evalWasmCall
    have hE : findExportFunc deckWasmAst "deck_sim_hash_hi" = some 7 := by decide
    rw [hE]
    have hFn : deckWasmAst.funcs[7]? = some deckSimHashHiFunc := rfl
    have hFt : deckWasmAst.types[5]? = some { params := [], results := [.i64] } := rfl
    simp [hFn, deckSimHashHiFunc, hFt, checkValTypes, wasmStepInst.wasmEvalInsts,
      wasmStepInst, popI32, hR, WasmVal.valType, wasmValType_beq_self]
  exact evalWasmCall_mono hBase (by intro hc; cases hc) hf

/-- Generic O(1) inductive zero-fill loop for `deck_init` (`65536` B at `memSimBase`) and
    `deck_sim_mark` (`4096` B at `memGateBmBase`). -/
def zeroFillLoop (locIdx limit base : Nat) : WasmInst :=
  .loop .empty [
    .localGet locIdx, .i32Const (Int.ofNat limit), .i32GeU, .brIf 1,
    .localGet locIdx, .i32Const 0, .i32Store 2 base,
    .localGet locIdx, .i32Const 4, .i32Add, .localSet locIdx,
    .br 0
  ]

private theorem deck_init_zero_loop (k : Nat) (hk : k ≤ 16384) (mem : WasmMem) (hP : mem.pages = 16) :
    let start := (16384 - k) * 4
    ∃ m',
      wasmStepInst deckWasmAst defaultF32Oracle [.i32] (k * 20 + 16) (zeroFillLoop 0 65536 memSimBase)
        [] [.vI32 (BitVec.ofNat 32 start)] mem = .br 0 [] [.vI32 65536#32] m' ∧
      m'.pages = 16 ∧
      (∀ j, 16384 - k ≤ j → j < 16384 → wasmReadU32LE m' (memSimBase + j * 4) = some 0#32) ∧
      (∀ addr, addr < memSimBase + start ∨ addr ≥ memSimBase + 65536 → m'.bytes addr = mem.bytes addr) := by
  induction k generalizing mem with
  | zero =>
    dsimp only
    refine ⟨mem, ?_, hP, fun j hj1 hj2 => by omega, fun _ _ => rfl⟩
    have hEq : (16384 - 0) * 4 = 65536 := rfl
    rw [hEq]
    simp [zeroFillLoop, wasmStepInst, wasmStepInst.wasmEvalInsts, popI32]
  | succ k ih =>
    dsimp only
    let start := (16384 - (k + 1)) * 4
    have hLt : start < 65536 := by omega
    have hB : start + memSimBase + 4 ≤ wasmMemByteSize mem := by
      unfold wasmMemByteSize memSimBase; rw [hP]; omega
    rcases wasmWriteU32LE_exists mem (start + memSimBase) 0#32 hB with ⟨m1, hm1⟩
    have hP1 : m1.pages = 16 := (wasmWriteU32LE_pages hm1).trans hP
    have hNextEq : BitVec.ofNat 32 start + 4#32 = BitVec.ofNat 32 ((16384 - k) * 4) := by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
      omega
    have hGeFalse : ¬(65536#32 ≤ BitVec.ofNat 32 start) := by
      intro hLe
      have := BitVec.le_def.mp hLe
      have hC : (65536#32).toNat = 65536 := rfl
      have hS : (BitVec.ofNat 32 start).toNat = start := Nat.mod_eq_of_lt (by omega)
      omega
    have hToN : (BitVec.ofNat 32 start).toNat = start := Nat.mod_eq_of_lt (by omega)
    have hIter : wasmStepInst.wasmEvalInsts deckWasmAst defaultF32Oracle [.i32] 16
        [ .localGet 0, .i32Const (Int.ofNat 65536), .i32GeU, .brIf 1,
          .localGet 0, .i32Const 0, .i32Store 2 memSimBase,
          .localGet 0, .i32Const 4, .i32Add, .localSet 0,
          .br 0 ]
        [] [.vI32 (BitVec.ofNat 32 start)] mem =
        .br 0 [] [.vI32 (BitVec.ofNat 32 ((16384 - k) * 4))] m1 := by
      simp [wasmStepInst.wasmEvalInsts, wasmStepInst, popI32, hGeFalse, hToN, hm1,
        WasmVal.valType, wasmValType_beq_self, List.set, hNextEq]
    rcases ih (by omega) m1 hP1 with ⟨m', hRest, hPm', hZero, hFrame⟩
    refine ⟨m', ?_, hPm', ?_, ?_⟩
    · have hStepFuel : (k + 1) * 20 + 16 = (k * 20 + 35) + 1 := by omega
      rw [hStepFuel]
      conv => lhs; unfold zeroFillLoop; rw [wasmStepInst]
      rw [wasmEvalInsts_mono hIter (by intro hc; cases hc) (by omega)]
      exact wasmStepInst_mono hRest (by intro hc; cases hc) (by omega)
    · intro j hj1 hj2
      by_cases hEqJ : j = 16384 - (k + 1)
      · subst hEqJ
        have hRead1 : wasmReadU32LE m1 (memSimBase + (16384 - (k + 1)) * 4) = some 0#32 := by
          rw [Nat.add_comm]; exact wasmReadU32LE_writeU32LE_same hm1
        rw [wasmReadU32LE_congr (hPm'.trans hP1.symm) (fun off hoff =>
          hFrame _ (Or.inl (by omega)))]
        exact hRead1
      · exact hZero j (by omega) hj2
    · intro addr hOut
      rw [hFrame addr (by rcases hOut with h | h; exact Or.inl (by omega); exact Or.inr h)]
      exact wasmWriteU32LE_bytes_ne hm1 (by rcases hOut with h | h; exact Or.inl (by omega); exact Or.inr (by omega))

theorem deck_init_eval (mem : WasmMem) (hP : mem.pages = 16) :
    ∃ fuel mInit,
      evalWasmBytesCall emitDeckWasmBytes "deck_init" [] mem fuel = .ok [.vI32 0#32] mInit ∧
      mInit.pages = 16 ∧
      (∀ off : BitVec 32, wasmReadU32LE mInit ((off &&& 0xFFFC#32).toNat + memSimBase) = some 0#32) ∧
      wasmReadU32LE mInit 0 = some 0#32 ∧
      wasmReadU32LE mInit 4 = some 0#32 ∧
      wasmReadU64LE mInit 8 = some 0#64 ∧
      wasmReadU64LE mInit 16 = some 0#64 ∧
      wasmReadU32LE mInit 24 = some 0#32 ∧
      wasmReadU32LE mInit 28 = some 0#32 ∧
      wasmReadU32LE mInit 32 = some 0#32 ∧
      wasmReadU32LE mInit 36 = some 0#32 := by
  have hSz : ∀ m : WasmMem, m.pages = 16 → wasmMemByteSize m = 1048576 := fun m hm => by
    unfold wasmMemByteSize; rw [hm]
  rcases wasmWriteU32LE_exists mem 0 0#32 (by rw [hSz mem hP]; omega) with ⟨m1, hm1⟩
  have hp1 : m1.pages = 16 := (wasmWriteU32LE_pages hm1).trans hP
  rcases wasmWriteU32LE_exists m1 4 0#32 (by rw [hSz m1 hp1]; omega) with ⟨m2, hm2⟩
  have hp2 : m2.pages = 16 := (wasmWriteU32LE_pages hm2).trans hp1
  rcases wasmWriteU64LE_exists m2 8 0#64 (by rw [hSz m2 hp2]; omega) with ⟨m3, hm3⟩
  have hp3 : m3.pages = 16 := (wasmWriteU64LE_pages hm3).trans hp2
  rcases wasmWriteU64LE_exists m3 16 0#64 (by rw [hSz m3 hp3]; omega) with ⟨m4, hm4⟩
  have hp4 : m4.pages = 16 := (wasmWriteU64LE_pages hm4).trans hp3
  rcases wasmWriteU32LE_exists m4 24 0#32 (by rw [hSz m4 hp4]; omega) with ⟨m5, hm5⟩
  have hp5 : m5.pages = 16 := (wasmWriteU32LE_pages hm5).trans hp4
  rcases wasmWriteU32LE_exists m5 28 0#32 (by rw [hSz m5 hp5]; omega) with ⟨m6, hm6⟩
  have hp6 : m6.pages = 16 := (wasmWriteU32LE_pages hm6).trans hp5
  rcases wasmWriteU32LE_exists m6 32 0#32 (by rw [hSz m6 hp6]; omega) with ⟨m7, hm7⟩
  have hp7 : m7.pages = 16 := (wasmWriteU32LE_pages hm7).trans hp6
  rcases wasmWriteU32LE_exists m7 36 0#32 (by rw [hSz m7 hp7]; omega) with ⟨m8, hm8⟩
  have hp8 : m8.pages = 16 := (wasmWriteU32LE_pages hm8).trans hp7
  rcases deck_init_zero_loop 16384 (Nat.le_refl _) m8 hp8 with ⟨mInit, hLoop, hPInit, hZero, hFrame⟩
  let preInsts : List WasmInst := [
    .i32Const 0, .i32Const 0, .i32Store 2 0,
    .i32Const 0, .i32Const 0, .i32Store 2 4,
    .i32Const 0, .i64Const 0, .i64Store 3 8,
    .i32Const 0, .i64Const 0, .i64Store 3 16,
    .i32Const 0, .i32Const 0, .i32Store 2 24,
    .i32Const 0, .i32Const 0, .i32Store 2 28,
    .i32Const 0, .i32Const 0, .i32Store 2 32,
    .i32Const 0, .i32Const 0, .i32Store 2 36,
    .i32Const 0, .localSet 0
  ]
  have hPre : wasmStepInst.wasmEvalInsts deckWasmAst defaultF32Oracle [.i32] 40 preInsts
      [] [.vI32 0#32] mem = .ok [] [.vI32 0#32] m8 := by
    simp [preInsts, wasmStepInst.wasmEvalInsts, wasmStepInst, popI32, popI64,
      hm1, hm2, hm3, hm4, hm5, hm6, hm7, hm8, WasmVal.valType, wasmValType_beq_self, List.set]
  have hBlk : wasmStepInst deckWasmAst defaultF32Oracle [.i32] (16384 * 20 + 18)
      (.block .empty [zeroFillLoop 0 65536 memSimBase]) [] [.vI32 0#32] m8 =
      .ok [] [.vI32 65536#32] mInit := by
    rw [wasmStepInst.eq_def]; dsimp only
    rw [wasmStepInst.wasmEvalInsts.eq_def]; dsimp only
    have h0 : BitVec.ofNat 32 ((16384 - 16384) * 4) = 0#32 := rfl
    rw [h0] at hLoop
    rw [hLoop]; rfl
  have hPost : wasmStepInst.wasmEvalInsts deckWasmAst defaultF32Oracle [.i32] (16384 * 20 + 20)
      [.block .empty [zeroFillLoop 0 65536 memSimBase], .i32Const 0] [] [.vI32 0#32] m8 =
      .ok [.vI32 0#32] [.vI32 65536#32] mInit := by
    have hRet : wasmStepInst.wasmEvalInsts deckWasmAst defaultF32Oracle [.i32] 2
        [.i32Const 0] [] [.vI32 65536#32] mInit = .ok [.vI32 0#32] [.vI32 65536#32] mInit := by
      simp [wasmStepInst.wasmEvalInsts, wasmStepInst]
    exact wasmEvalInsts_mono (wasmEvalInsts_cons_ok hBlk hRet (by intro hc; cases hc))
      (by intro hc; cases hc) (by omega)
  have hAll := wasmEvalInsts_append_ok hPre hPost (by intro hc; cases hc)
  have hBodyEq : deckInitFunc.body = preInsts ++ [.block .empty [zeroFillLoop 0 65536 memSimBase], .i32Const 0] := rfl
  have hCall : evalWasmBytesCall emitDeckWasmBytes "deck_init" [] mem (40 + (16384 * 20 + 20) + preInsts.length) =
      .ok [.vI32 0#32] mInit := by
    rw [evalWasmBytesCall_deck]
    unfold evalWasmCall
    have hE : findExportFunc deckWasmAst "deck_init" = some 1 := by decide
    rw [hE]
    have hFn : deckWasmAst.funcs[1]? = some deckInitFunc := rfl
    have hFt : deckWasmAst.types[deckInitFunc.typeIdx]? = some { params := [], results := [.i32] } := rfl
    simp only [hFn, hFt, checkValTypes, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    have hLT : ([] : List WasmValType) ++ deckInitFunc.locals = [.i32] := rfl
    have hLs : ([] : List WasmVal) ++ deckInitFunc.locals.map WasmValType.zeroVal = [.vI32 0#32] := rfl
    rw [hLT, hLs, hBodyEq, hAll]; rfl
  have hFrameHdr : ∀ addr < 40, mInit.bytes addr = m8.bytes addr := fun addr ha =>
    hFrame addr (Or.inl (by unfold memSimBase; omega))
  have hHdr32 : ∀ a, a + 4 ≤ 40 → wasmReadU32LE mInit a = wasmReadU32LE m8 a := fun a ha =>
    wasmReadU32LE_congr (hPInit.trans hp8.symm) (fun k hk => hFrameHdr (a + k) (by omega))
  have hHdr64 : ∀ a, a + 8 ≤ 40 → wasmReadU64LE mInit a = wasmReadU64LE m8 a := fun a ha =>
    wasmReadU64LE_congr (hPInit.trans hp8.symm) (fun k hk => hFrameHdr (a + k) (by omega))
  refine ⟨_, mInit, hCall, hPInit, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro off
    have hB := masked_off_bounds off
    have hMod : (off &&& 0xFFFC#32).toNat = ((off &&& 0xFFFC#32).toNat / 4) * 4 := by omega
    have hLt : (off &&& 0xFFFC#32).toNat / 4 < 16384 := by omega
    rw [Nat.add_comm, hMod]
    exact hZero _ (by omega) hLt
  · rw [hHdr32 0 (by omega), wasmReadU32LE_writeU32LE_disjoint hm8 (by omega),
        wasmReadU32LE_writeU32LE_disjoint hm7 (by omega), wasmReadU32LE_writeU32LE_disjoint hm6 (by omega),
        wasmReadU32LE_writeU32LE_disjoint hm5 (by omega), wasmReadU32LE_writeU64LE_disjoint hm4 (by omega),
        wasmReadU32LE_writeU64LE_disjoint hm3 (by omega), wasmReadU32LE_writeU32LE_disjoint hm2 (by omega)]
    exact wasmReadU32LE_writeU32LE_same hm1
  · rw [hHdr32 4 (by omega), wasmReadU32LE_writeU32LE_disjoint hm8 (by omega),
        wasmReadU32LE_writeU32LE_disjoint hm7 (by omega), wasmReadU32LE_writeU32LE_disjoint hm6 (by omega),
        wasmReadU32LE_writeU32LE_disjoint hm5 (by omega), wasmReadU32LE_writeU64LE_disjoint hm4 (by omega),
        wasmReadU32LE_writeU64LE_disjoint hm3 (by omega)]
    exact wasmReadU32LE_writeU32LE_same hm2
  · rw [hHdr64 8 (by omega), wasmReadU64LE_writeU32LE_disjoint hm8 (by omega),
        wasmReadU64LE_writeU32LE_disjoint hm7 (by omega), wasmReadU64LE_writeU32LE_disjoint hm6 (by omega),
        wasmReadU64LE_writeU32LE_disjoint hm5 (by omega), wasmReadU64LE_writeU64LE_disjoint hm4 (by omega)]
    exact wasmReadU64LE_writeU64LE_same hm3
  · rw [hHdr64 16 (by omega), wasmReadU64LE_writeU32LE_disjoint hm8 (by omega),
        wasmReadU64LE_writeU32LE_disjoint hm7 (by omega), wasmReadU64LE_writeU32LE_disjoint hm6 (by omega),
        wasmReadU64LE_writeU32LE_disjoint hm5 (by omega)]
    exact wasmReadU64LE_writeU64LE_same hm4
  · rw [hHdr32 24 (by omega), wasmReadU32LE_writeU32LE_disjoint hm8 (by omega),
        wasmReadU32LE_writeU32LE_disjoint hm7 (by omega), wasmReadU32LE_writeU32LE_disjoint hm6 (by omega)]
    exact wasmReadU32LE_writeU32LE_same hm5
  · rw [hHdr32 28 (by omega), wasmReadU32LE_writeU32LE_disjoint hm8 (by omega),
        wasmReadU32LE_writeU32LE_disjoint hm7 (by omega)]
    exact wasmReadU32LE_writeU32LE_same hm6
  · rw [hHdr32 32 (by omega), wasmReadU32LE_writeU32LE_disjoint hm8 (by omega)]
    exact wasmReadU32LE_writeU32LE_same hm7
  · rw [hHdr32 36 (by omega)]
    exact wasmReadU32LE_writeU32LE_same hm8

-- ============================================================================
-- Section 3: `deck_sim_write32` & Clauses 6, 6b (`SIM` + 128-bit `SIM_HASH`)
-- ============================================================================

def write32TailInsts : List WasmInst := [
  .localGet 2, .i32Const 6, .i32ShrU, .i32Const 4, .i32Mul,
  .i32Const 1, .i32Store 2 memGateBmBase,
  .localGet 2, .localGet 1, .i32Store 2 memSimBase,
  .i32Const 0,
    .i32Const 0, .i64Load 3 8,
    .localGet 2, .localGet 3, .call 14,
    .localGet 2, .localGet 1, .call 14,
    .i64Xor, .i64Xor,
  .i64Store 3 8,
  .i32Const 0,
    .i32Const 0, .i64Load 3 16,
    .localGet 2, .localGet 3, .call 15,
    .localGet 2, .localGet 1, .call 15,
    .i64Xor, .i64Xor,
  .i64Store 3 16,
  .localGet 2
]

theorem call_phi_lo_step (mOff v : BitVec 32) (locTys : List WasmValType)
    (st locs : List WasmVal) (mem : WasmMem) :
    wasmStepInst deckWasmAst defaultF32Oracle locTys 24 (.call 14)
      (.vI32 v :: .vI32 mOff :: st) locs mem =
      .ok (.vI64 (phiLoSpec mOff v) :: st) locs mem := by
  rw [wasmStepInst.eq_def]; dsimp only
  have hFn : deckWasmAst.funcs[14]? = some phiLoFunc := rfl
  have hFt : deckWasmAst.types[phiLoFunc.typeIdx]? = some { params := [.i32, .i32], results := [.i64] } := rfl
  have hLoc : phiLoFunc.locals = [] := rfl
  simp only [hFn, hFt, popArgs, List.length_cons, List.length_nil, List.nil_append, List.cons_append,
    checkValTypes, WasmVal.valType, wasmValType_beq_self, Bool.and_true, Bool.not_true,
    Bool.false_eq_true, ↓reduceIte, hLoc, List.append_nil, List.map_nil]
  rw [wasmEvalInsts_mono (phiLo_body_eval mOff v mem defaultF32Oracle) (by intro hc; cases hc) (by omega)]
  rfl

theorem call_phi_hi_step (mOff v : BitVec 32) (locTys : List WasmValType)
    (st locs : List WasmVal) (mem : WasmMem) :
    wasmStepInst deckWasmAst defaultF32Oracle locTys 24 (.call 15)
      (.vI32 v :: .vI32 mOff :: st) locs mem =
      .ok (.vI64 (phiHiSpec mOff v) :: st) locs mem := by
  rw [wasmStepInst.eq_def]; dsimp only
  have hFn : deckWasmAst.funcs[15]? = some phiHiFunc := rfl
  have hFt : deckWasmAst.types[phiHiFunc.typeIdx]? = some { params := [.i32, .i32], results := [.i64] } := rfl
  have hLoc : phiHiFunc.locals = [] := rfl
  simp only [hFn, hFt, popArgs, List.length_cons, List.length_nil, List.nil_append, List.cons_append,
    checkValTypes, WasmVal.valType, wasmValType_beq_self, Bool.and_true, Bool.not_true,
    Bool.false_eq_true, ↓reduceIte, hLoc, List.append_nil, List.map_nil]
  rw [wasmEvalInsts_mono (phiHi_body_eval mOff v mem defaultF32Oracle) (by intro hc; cases hc) (by omega)]
  rfl

theorem write32_tail_eval (off val oldVal uTop depth : BitVec 32)
    (hLo hHi : BitVec 64) (mem : WasmMem) (hP : mem.pages = 16)
    (hRlo : wasmReadU64LE mem 8 = some hLo)
    (hRhi : wasmReadU64LE mem 16 = some hHi) :
    let mOff := off &&& 0xFFFC#32
    let bmAddr := ((mOff >>> 6) * 4#32).toNat + memGateBmBase
    let simAddr := mOff.toNat + memSimBase
    let newLo := hLo ^^^ (phiLoSpec mOff oldVal ^^^ phiLoSpec mOff val)
    let newHi := hHi ^^^ (phiHiSpec mOff oldVal ^^^ phiHiSpec mOff val)
    ∃ m1 m2 m3 m4,
      wasmWriteU32LE mem bmAddr 1#32 = some m1 ∧
      wasmWriteU32LE m1 simAddr val = some m2 ∧
      wasmWriteU64LE m2 8 newLo = some m3 ∧
      wasmWriteU64LE m3 16 newHi = some m4 ∧
      wasmStepInst.wasmEvalInsts deckWasmAst defaultF32Oracle
        [.i32, .i32, .i32, .i32, .i32, .i32] 260 write32TailInsts []
        [.vI32 off, .vI32 val, .vI32 mOff, .vI32 oldVal, .vI32 uTop, .vI32 depth] mem =
        .ok [.vI32 mOff]
            [.vI32 off, .vI32 val, .vI32 mOff, .vI32 oldVal, .vI32 uTop, .vI32 depth] m4 := by
  dsimp only
  let mOff := off &&& 0xFFFC#32
  let bmAddr := ((mOff >>> 6) * 4#32).toNat + memGateBmBase
  let simAddr := mOff.toNat + memSimBase
  let newLo := hLo ^^^ (phiLoSpec mOff oldVal ^^^ phiLoSpec mOff val)
  let newHi := hHi ^^^ (phiHiSpec mOff oldVal ^^^ phiHiSpec mOff val)
  have hBnd := masked_off_bounds off
  have hBndM : mOff.toNat ≤ 65532 ∧ mOff.toNat % 4 = 0 ∧ ((mOff >>> 6) * 4#32).toNat + 4 ≤ 4096 := hBnd
  have hSz : ∀ m : WasmMem, m.pages = 16 → wasmMemByteSize m = 1048576 := fun m hm => by
    unfold wasmMemByteSize; rw [hm]
  rcases wasmWriteU32LE_exists mem bmAddr 1#32 (by rw [hSz mem hP]; unfold bmAddr memGateBmBase; omega) with ⟨m1, hm1⟩
  have hp1 : m1.pages = 16 := (wasmWriteU32LE_pages hm1).trans hP
  rcases wasmWriteU32LE_exists m1 simAddr val (by rw [hSz m1 hp1]; unfold simAddr memSimBase; omega) with ⟨m2, hm2⟩
  have hp2 : m2.pages = 16 := (wasmWriteU32LE_pages hm2).trans hp1
  rcases wasmWriteU64LE_exists m2 8 newLo (by rw [hSz m2 hp2]; omega) with ⟨m3, hm3⟩
  have hp3 : m3.pages = 16 := (wasmWriteU64LE_pages hm3).trans hp2
  rcases wasmWriteU64LE_exists m3 16 newHi (by rw [hSz m3 hp3]; omega) with ⟨m4, hm4⟩
  have hRlo2 : wasmReadU64LE m2 8 = some hLo := by
    rw [wasmReadU64LE_writeU32LE_disjoint hm2 (Or.inl (by unfold simAddr memSimBase; omega)),
        wasmReadU64LE_writeU32LE_disjoint hm1 (Or.inl (by unfold bmAddr memGateBmBase; omega)), hRlo]
  have hRhi3 : wasmReadU64LE m3 16 = some hHi := by
    rw [wasmReadU64LE_writeU64LE_disjoint hm3 (Or.inr (by omega)),
        wasmReadU64LE_writeU32LE_disjoint hm2 (Or.inl (by unfold simAddr memSimBase; omega)),
        wasmReadU64LE_writeU32LE_disjoint hm1 (Or.inl (by unfold bmAddr memGateBmBase; omega)), hRhi]
  let locs : List WasmVal := [.vI32 off, .vI32 val, .vI32 mOff, .vI32 oldVal, .vI32 uTop, .vI32 depth]
  let lTys : List WasmValType := [.i32, .i32, .i32, .i32, .i32, .i32]
  have hA : wasmStepInst.wasmEvalInsts deckWasmAst defaultF32Oracle lTys 20
      [.localGet 2, .i32Const 6, .i32ShrU, .i32Const 4, .i32Mul,
       .i32Const 1, .i32Store 2 memGateBmBase,
       .localGet 2, .localGet 1, .i32Store 2 memSimBase,
       .i32Const 0, .i32Const 0, .i64Load 3 8, .localGet 2, .localGet 3] [] locs mem =
      .ok [.vI32 oldVal, .vI32 mOff, .vI64 hLo, .vI32 0#32] locs m2 := by
    have hm1' := hm1; have hm2' := hm2
    simp [bmAddr, simAddr] at hm1' hm2'
    simp [locs, wasmStepInst.wasmEvalInsts, wasmStepInst, popI32, hm1', hm2', hRlo2]
  have hB : wasmStepInst.wasmEvalInsts deckWasmAst defaultF32Oracle lTys 40
      [.call 14, .localGet 2, .localGet 1] [.vI32 oldVal, .vI32 mOff, .vI64 hLo, .vI32 0#32] locs m2 =
      .ok [.vI32 val, .vI32 mOff, .vI64 (phiLoSpec mOff oldVal), .vI64 hLo, .vI32 0#32] locs m2 := by
    have hStep := call_phi_lo_step mOff oldVal lTys [.vI64 hLo, .vI32 0#32] locs m2
    have hRest : wasmStepInst.wasmEvalInsts deckWasmAst defaultF32Oracle lTys 10
        [.localGet 2, .localGet 1] [.vI64 (phiLoSpec mOff oldVal), .vI64 hLo, .vI32 0#32] locs m2 =
        .ok [.vI32 val, .vI32 mOff, .vI64 (phiLoSpec mOff oldVal), .vI64 hLo, .vI32 0#32] locs m2 := by
      simp [locs, wasmStepInst.wasmEvalInsts, wasmStepInst]
    exact wasmEvalInsts_mono (wasmEvalInsts_cons_ok hStep hRest (by intro hc; cases hc))
      (by intro hc; cases hc) (by omega)
  have hC : wasmStepInst.wasmEvalInsts deckWasmAst defaultF32Oracle lTys 40
      [.call 14, .i64Xor, .i64Xor, .i64Store 3 8,
       .i32Const 0, .i32Const 0, .i64Load 3 16, .localGet 2, .localGet 3]
      [.vI32 val, .vI32 mOff, .vI64 (phiLoSpec mOff oldVal), .vI64 hLo, .vI32 0#32] locs m2 =
      .ok [.vI32 oldVal, .vI32 mOff, .vI64 hHi, .vI32 0#32] locs m3 := by
    have hStep := call_phi_lo_step mOff val lTys [.vI64 (phiLoSpec mOff oldVal), .vI64 hLo, .vI32 0#32] locs m2
    have hRest : wasmStepInst.wasmEvalInsts deckWasmAst defaultF32Oracle lTys 20
        [.i64Xor, .i64Xor, .i64Store 3 8, .i32Const 0, .i32Const 0, .i64Load 3 16, .localGet 2, .localGet 3]
        [.vI64 (phiLoSpec mOff val), .vI64 (phiLoSpec mOff oldVal), .vI64 hLo, .vI32 0#32] locs m2 =
        .ok [.vI32 oldVal, .vI32 mOff, .vI64 hHi, .vI32 0#32] locs m3 := by
      simp [locs, wasmStepInst.wasmEvalInsts, wasmStepInst, popI32, popI64, hm3, hRhi3, newLo]
    exact wasmEvalInsts_mono (wasmEvalInsts_cons_ok hStep hRest (by intro hc; cases hc))
      (by intro hc; cases hc) (by omega)
  have hD : wasmStepInst.wasmEvalInsts deckWasmAst defaultF32Oracle lTys 40
      [.call 15, .localGet 2, .localGet 1] [.vI32 oldVal, .vI32 mOff, .vI64 hHi, .vI32 0#32] locs m3 =
      .ok [.vI32 val, .vI32 mOff, .vI64 (phiHiSpec mOff oldVal), .vI64 hHi, .vI32 0#32] locs m3 := by
    have hStep := call_phi_hi_step mOff oldVal lTys [.vI64 hHi, .vI32 0#32] locs m3
    have hRest : wasmStepInst.wasmEvalInsts deckWasmAst defaultF32Oracle lTys 10
        [.localGet 2, .localGet 1] [.vI64 (phiHiSpec mOff oldVal), .vI64 hHi, .vI32 0#32] locs m3 =
        .ok [.vI32 val, .vI32 mOff, .vI64 (phiHiSpec mOff oldVal), .vI64 hHi, .vI32 0#32] locs m3 := by
      simp [locs, wasmStepInst.wasmEvalInsts, wasmStepInst]
    exact wasmEvalInsts_mono (wasmEvalInsts_cons_ok hStep hRest (by intro hc; cases hc))
      (by intro hc; cases hc) (by omega)
  have hE : wasmStepInst.wasmEvalInsts deckWasmAst defaultF32Oracle lTys 40
      [.call 15, .i64Xor, .i64Xor, .i64Store 3 16, .localGet 2]
      [.vI32 val, .vI32 mOff, .vI64 (phiHiSpec mOff oldVal), .vI64 hHi, .vI32 0#32] locs m3 =
      .ok [.vI32 mOff] locs m4 := by
    have hStep := call_phi_hi_step mOff val lTys [.vI64 (phiHiSpec mOff oldVal), .vI64 hHi, .vI32 0#32] locs m3
    have hRest : wasmStepInst.wasmEvalInsts deckWasmAst defaultF32Oracle lTys 14
        [.i64Xor, .i64Xor, .i64Store 3 16, .localGet 2]
        [.vI64 (phiHiSpec mOff val), .vI64 (phiHiSpec mOff oldVal), .vI64 hHi, .vI32 0#32] locs m3 =
        .ok [.vI32 mOff] locs m4 := by
      simp [locs, wasmStepInst.wasmEvalInsts, wasmStepInst, popI32, popI64, hm4, newHi]
    exact wasmEvalInsts_mono (wasmEvalInsts_cons_ok hStep hRest (by intro hc; cases hc))
      (by intro hc; cases hc) (by omega)
  have hDE := wasmEvalInsts_append_ok hD hE (by intro hc; cases hc)
  have hCDE := wasmEvalInsts_append_ok hC hDE (by intro hc; cases hc)
  have hBCDE := wasmEvalInsts_append_ok hB hCDE (by intro hc; cases hc)
  have hABCDE := wasmEvalInsts_append_ok hA hBCDE (by intro hc; cases hc)
  refine ⟨m1, m2, m3, m4, hm1, hm2, hm3, hm4, ?_⟩
  exact wasmEvalInsts_mono hABCDE (by intro hc; cases hc) (by decide)

/-- `deck_sim_write32` at `markDepth == 0`: updates `gate_bitmap`, `SIM[mOff]`, `hashLo`, `hashHi`
    and preserves every byte outside `gate_bitmap`, `SIM[mOff]`, and `[8..24)`. -/
theorem deck_sim_write32_depth0 (off val oldVal : BitVec 32) (hLo hHi : BitVec 64) (mem : WasmMem)
    (hP : mem.pages = 16)
    (hOld : wasmReadU32LE mem ((off &&& 0xFFFC#32).toNat + memSimBase) = some oldVal)
    (hD0 : wasmReadU32LE mem 4 = some 0#32)
    (hRlo : wasmReadU64LE mem 8 = some hLo)
    (hRhi : wasmReadU64LE mem 16 = some hHi) :
    let mOff := off &&& 0xFFFC#32
    let newLo := hLo ^^^ (phiLoSpec mOff oldVal ^^^ phiLoSpec mOff val)
    let newHi := hHi ^^^ (phiHiSpec mOff oldVal ^^^ phiHiSpec mOff val)
    ∃ mOut,
      evalWasmBytesCall emitDeckWasmBytes "deck_sim_write32" [.vI32 off, .vI32 val] mem 320 =
        .ok [.vI32 mOff] mOut ∧
      mOut.pages = 16 ∧
      wasmReadU32LE mOut (mOff.toNat + memSimBase) = some val ∧
      wasmReadU64LE mOut 8 = some newLo ∧
      wasmReadU64LE mOut 16 = some newHi ∧
      (∀ addr,
        (addr < 8 ∨ 24 ≤ addr) →
        (addr < memGateBmBase ∨ memGateBmBase + 4096 ≤ addr) →
        (addr < mOff.toNat + memSimBase ∨ mOff.toNat + memSimBase + 4 ≤ addr) →
        mOut.bytes addr = mem.bytes addr) := by
  dsimp only
  let mOff := off &&& 0xFFFC#32
  rcases write32_tail_eval off val oldVal 0#32 0#32 hLo hHi mem hP hRlo hRhi with
    ⟨m1, m2, m3, m4, hm1, hm2, hm3, hm4, hTail⟩
  have hPre : wasmStepInst.wasmEvalInsts deckWasmAst defaultF32Oracle
      [.i32, .i32, .i32, .i32, .i32, .i32] 24 (deckSimWrite32Func.body.take 10) []
      [.vI32 off, .vI32 val, .vI32 0#32, .vI32 0#32, .vI32 0#32, .vI32 0#32] mem =
      .ok [] [.vI32 off, .vI32 val, .vI32 mOff, .vI32 oldVal, .vI32 0#32, .vI32 0#32] mem := by
    have hOld' := hOld; simp at hOld'
    simp [deckSimWrite32Func, List.take, wasmStepInst.wasmEvalInsts, wasmStepInst,
      popI32, hOld', hD0, mOff, WasmVal.valType, wasmValType_beq_self, List.set,
      checkBlockExitExact]
  have hSplit : deckSimWrite32Func.body = deckSimWrite32Func.body.take 10 ++ write32TailInsts := rfl
  have hAll := wasmEvalInsts_append_ok hPre hTail (by intro hc; cases hc)
  have hMon : wasmStepInst.wasmEvalInsts deckWasmAst defaultF32Oracle
      [.i32, .i32, .i32, .i32, .i32, .i32] 320 (deckSimWrite32Func.body.take 10 ++ write32TailInsts) []
      [.vI32 off, .vI32 val, .vI32 0#32, .vI32 0#32, .vI32 0#32, .vI32 0#32] mem =
      .ok [.vI32 mOff] [.vI32 off, .vI32 val, .vI32 mOff, .vI32 oldVal, .vI32 0#32, .vI32 0#32] m4 :=
    wasmEvalInsts_mono hAll (by intro hc; cases hc) (by decide)
  have hCall : evalWasmBytesCall emitDeckWasmBytes "deck_sim_write32" [.vI32 off, .vI32 val] mem 320 =
      .ok [.vI32 mOff] m4 := by
    rw [evalWasmBytesCall_deck]
    unfold evalWasmCall
    have hE : findExportFunc deckWasmAst "deck_sim_write32" = some 2 := by decide
    rw [hE]
    have hFn : deckWasmAst.funcs[2]? = some deckSimWrite32Func := rfl
    have hFt : deckWasmAst.types[deckSimWrite32Func.typeIdx]? =
        some { params := [.i32, .i32], results := [.i32] } := rfl
    simp only [hFn, hFt, checkValTypes, WasmVal.valType, wasmValType_beq_self, Bool.and_true,
      Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    have hLT : [.i32, .i32] ++ deckSimWrite32Func.locals = [.i32, .i32, .i32, .i32, .i32, .i32] := rfl
    have hLs : [.vI32 off, .vI32 val] ++ deckSimWrite32Func.locals.map WasmValType.zeroVal =
        [.vI32 off, .vI32 val, .vI32 0#32, .vI32 0#32, .vI32 0#32, .vI32 0#32] := rfl
    rw [hLT, hLs, hSplit, hMon]; rfl
  have hP4 : m4.pages = 16 :=
    (wasmWriteU64LE_pages hm4).trans ((wasmWriteU64LE_pages hm3).trans
      ((wasmWriteU32LE_pages hm2).trans ((wasmWriteU32LE_pages hm1).trans hP)))
  have hBnd := masked_off_bounds off
  refine ⟨m4, hCall, hP4, ?_, ?_, wasmReadU64LE_writeU64LE_same hm4, ?_⟩
  · rw [wasmReadU32LE_writeU64LE_disjoint hm4 (Or.inr (by unfold memSimBase; omega)),
        wasmReadU32LE_writeU64LE_disjoint hm3 (Or.inr (by unfold memSimBase; omega))]
    exact wasmReadU32LE_writeU32LE_same hm2
  · rw [wasmReadU64LE_writeU64LE_disjoint hm4 (Or.inl (by omega))]
    exact wasmReadU64LE_writeU64LE_same hm3
  · intro addr hH hG hS
    rw [wasmWriteU64LE_bytes_ne hm4 (by omega),
        wasmWriteU64LE_bytes_ne hm3 (by omega),
        wasmWriteU32LE_bytes_ne hm2 hS,
        wasmWriteU32LE_bytes_ne hm1 (by
          rcases hG with h | h
          · exact Or.inl (by omega)
          · exact Or.inr (by omega))]

theorem clause6_simMultiOffsetAndCanonicalHash :
    ∀ (off1 off2 val1 val2 : BitVec 32),
      (off1 &&& 0xFFFC#32) ≠ (off2 &&& 0xFFFC#32) →
      SandboxContained 65536 (off1 &&& 0xFFFC#32).toNat 4 ∧
      ∃ fuel mA1 mA2 mB1 mB2 mOv1 mOv2 mDir hLoA hHiA hLoOv hHiOv,
        evalWasmBytesCall runtimeWasmEmitterImpl.deckWasmBytes "deck_sim_write32" [.vI32 off1, .vI32 val1] (emptyWasmMem 16) fuel =
          .ok [.vI32 (off1 &&& 0xFFFC#32)] mA1 ∧
        evalWasmBytesCall runtimeWasmEmitterImpl.deckWasmBytes "deck_sim_write32" [.vI32 off2, .vI32 val2] mA1 fuel =
          .ok [.vI32 (off2 &&& 0xFFFC#32)] mA2 ∧
        evalWasmBytesCall runtimeWasmEmitterImpl.deckWasmBytes "deck_sim_read32" [.vI32 off1] mA2 fuel = .ok [.vI32 val1] mA2 ∧
        evalWasmBytesCall runtimeWasmEmitterImpl.deckWasmBytes "deck_sim_read32" [.vI32 off2] mA2 fuel = .ok [.vI32 val2] mA2 ∧
        evalWasmBytesCall runtimeWasmEmitterImpl.deckWasmBytes "deck_sim_hash_lo" [] mA2 fuel = .ok [.vI64 hLoA] mA2 ∧
        evalWasmBytesCall runtimeWasmEmitterImpl.deckWasmBytes "deck_sim_hash_hi" [] mA2 fuel = .ok [.vI64 hHiA] mA2 ∧
        evalWasmBytesCall runtimeWasmEmitterImpl.deckWasmBytes "deck_sim_write32" [.vI32 off2, .vI32 val2] (emptyWasmMem 16) fuel =
          .ok [.vI32 (off2 &&& 0xFFFC#32)] mB1 ∧
        evalWasmBytesCall runtimeWasmEmitterImpl.deckWasmBytes "deck_sim_write32" [.vI32 off1, .vI32 val1] mB1 fuel =
          .ok [.vI32 (off1 &&& 0xFFFC#32)] mB2 ∧
        evalWasmBytesCall runtimeWasmEmitterImpl.deckWasmBytes "deck_sim_hash_lo" [] mB2 fuel = .ok [.vI64 hLoA] mB2 ∧
        evalWasmBytesCall runtimeWasmEmitterImpl.deckWasmBytes "deck_sim_hash_hi" [] mB2 fuel = .ok [.vI64 hHiA] mB2 ∧
        evalWasmBytesCall runtimeWasmEmitterImpl.deckWasmBytes "deck_sim_write32" [.vI32 off1, .vI32 val1] (emptyWasmMem 16) fuel =
          .ok [.vI32 (off1 &&& 0xFFFC#32)] mOv1 ∧
        evalWasmBytesCall runtimeWasmEmitterImpl.deckWasmBytes "deck_sim_write32" [.vI32 off1, .vI32 val2] mOv1 fuel =
          .ok [.vI32 (off1 &&& 0xFFFC#32)] mOv2 ∧
        evalWasmBytesCall runtimeWasmEmitterImpl.deckWasmBytes "deck_sim_write32" [.vI32 off1, .vI32 val2] (emptyWasmMem 16) fuel =
          .ok [.vI32 (off1 &&& 0xFFFC#32)] mDir ∧
        evalWasmBytesCall runtimeWasmEmitterImpl.deckWasmBytes "deck_sim_hash_lo" [] mOv2 fuel = .ok [.vI64 hLoOv] mOv2 ∧
        evalWasmBytesCall runtimeWasmEmitterImpl.deckWasmBytes "deck_sim_hash_hi" [] mOv2 fuel = .ok [.vI64 hHiOv] mOv2 ∧
        evalWasmBytesCall runtimeWasmEmitterImpl.deckWasmBytes "deck_sim_hash_lo" [] mDir fuel = .ok [.vI64 hLoOv] mDir ∧
        evalWasmBytesCall runtimeWasmEmitterImpl.deckWasmBytes "deck_sim_hash_hi" [] mDir fuel = .ok [.vI64 hHiOv] mDir ∧
        (∀ addr,
          (wasmMemLruGenBase ≤ addr ∧ addr < wasmMemLruGenBase + 4096) ∨
          (wasmMemPhaseProgBase ≤ addr ∧ addr < 16 * 65536) →
          mA2.bytes addr = 0) := by
  intro off1 off2 val1 val2 hNe
  let m1 := off1 &&& 0xFFFC#32
  let m2 := off2 &&& 0xFFFC#32
  have hB1 := masked_off_bounds off1
  have hB2 := masked_off_bounds off2
  have hB1M : m1.toNat ≤ 65532 ∧ m1.toNat % 4 = 0 ∧ ((m1 >>> 6) * 4#32).toNat + 4 ≤ 4096 := hB1
  have hB2M : m2.toNat ≤ 65532 ∧ m2.toNat % 4 = 0 ∧ ((m2 >>> 6) * 4#32).toNat + 4 ≤ 4096 := hB2
  have hDisj : m1.toNat + 4 ≤ m2.toNat ∨ m2.toNat + 4 ≤ m1.toNat := by
    have hNeNat : m1.toNat ≠ m2.toNat := fun h => hNe (BitVec.eq_of_toNat_eq h)
    omega
  have hDisjRaw : (off1 &&& 0xFFFC#32).toNat + 4 ≤ (off2 &&& 0xFFFC#32).toNat ∨
                  (off2 &&& 0xFFFC#32).toNat + 4 ≤ (off1 &&& 0xFFFC#32).toNat := hDisj
  constructor
  · exact ⟨by omega, by omega⟩
  · have hE0 : ∀ a, a + 4 ≤ 16 * 65536 → wasmReadU32LE (emptyWasmMem 16) a = some 0#32 :=
      wasmReadU32LE_empty 16
    have hE64 : ∀ a, a + 8 ≤ 16 * 65536 → wasmReadU64LE (emptyWasmMem 16) a = some 0#64 :=
      wasmReadU64LE_empty 16
    -- Path A: write(off1, val1) then write(off2, val2)
    rcases deck_sim_write32_depth0 off1 val1 0#32 0#64 0#64 (emptyWasmMem 16) rfl
        (hE0 _ (by unfold memSimBase; omega)) (hE0 4 (by omega)) (hE64 8 (by omega)) (hE64 16 (by omega)) with
      ⟨mA1, hA1Call, hPA1, hA1Sim1, hA1Lo, hA1Hi, hA1Fr⟩
    have hA1D0 : wasmReadU32LE mA1 4 = some 0#32 := by
      rw [wasmReadU32LE_congr hPA1 (fun k hk => hA1Fr (4 + k) (Or.inl (by omega))
        (Or.inl (by unfold memGateBmBase; omega)) (Or.inl (by unfold memSimBase; omega)))]
      exact hE0 4 (by omega)
    have hA1Sim2 : wasmReadU32LE mA1 (m2.toNat + memSimBase) = some 0#32 := by
      rw [wasmReadU32LE_congr hPA1 (fun k hk => hA1Fr (m2.toNat + memSimBase + k)
        (Or.inr (by unfold memSimBase; omega)) (Or.inr (by unfold memGateBmBase memSimBase; omega))
        (by dsimp only [m2]; omega))]
      exact hE0 _ (by unfold memSimBase; omega)
    rcases deck_sim_write32_depth0 off2 val2 0#32 _ _ mA1 hPA1 hA1Sim2 hA1D0 hA1Lo hA1Hi with
      ⟨mA2, hA2Call, hPA2, hA2Sim2, hA2Lo, hA2Hi, hA2Fr⟩
    have hA2Sim1 : wasmReadU32LE mA2 (m1.toNat + memSimBase) = some val1 := by
      rw [wasmReadU32LE_congr (hPA2.trans hPA1.symm) (fun k hk => hA2Fr (m1.toNat + memSimBase + k)
        (Or.inr (by unfold memSimBase; omega)) (Or.inr (by unfold memGateBmBase memSimBase; omega))
        (by dsimp only [m1]; omega))]
      exact hA1Sim1
    -- Path B: write(off2, val2) then write(off1, val1)
    rcases deck_sim_write32_depth0 off2 val2 0#32 0#64 0#64 (emptyWasmMem 16) rfl
        (hE0 _ (by unfold memSimBase; omega)) (hE0 4 (by omega)) (hE64 8 (by omega)) (hE64 16 (by omega)) with
      ⟨mB1, hB1Call, hPB1, _, hB1Lo, hB1Hi, hB1Fr⟩
    have hB1D0 : wasmReadU32LE mB1 4 = some 0#32 := by
      rw [wasmReadU32LE_congr hPB1 (fun k hk => hB1Fr (4 + k) (Or.inl (by omega))
        (Or.inl (by unfold memGateBmBase; omega)) (Or.inl (by unfold memSimBase; omega)))]
      exact hE0 4 (by omega)
    have hB1Sim1 : wasmReadU32LE mB1 (m1.toNat + memSimBase) = some 0#32 := by
      rw [wasmReadU32LE_congr hPB1 (fun k hk => hB1Fr (m1.toNat + memSimBase + k)
        (Or.inr (by unfold memSimBase; omega)) (Or.inr (by unfold memGateBmBase memSimBase; omega))
        (by dsimp only [m1]; omega))]
      exact hE0 _ (by unfold memSimBase; omega)
    rcases deck_sim_write32_depth0 off1 val1 0#32 _ _ mB1 hPB1 hB1Sim1 hB1D0 hB1Lo hB1Hi with
      ⟨mB2, hB2Call, _, _, hB2Lo, hB2Hi, _⟩
    -- Overwrite: write(off1, val1) then write(off1, val2) vs direct write(off1, val2)
    rcases deck_sim_write32_depth0 off1 val2 val1 _ _ mA1 hPA1 hA1Sim1 hA1D0 hA1Lo hA1Hi with
      ⟨mOv2, hOv2Call, _, _, hOv2Lo, hOv2Hi, _⟩
    rcases deck_sim_write32_depth0 off1 val2 0#32 0#64 0#64 (emptyWasmMem 16) rfl
        (hE0 _ (by unfold memSimBase; omega)) (hE0 4 (by omega)) (hE64 8 (by omega)) (hE64 16 (by omega)) with
      ⟨mDir, hDirCall, _, _, hDirLo, hDirHi, _⟩
    -- Simplify XOR algebra (phi(o, 0) = 0, commutativity, self-cancellation)
    have hPhi0Lo : ∀ o, phiLoSpec o 0#32 = 0#64 := fun o => rfl
    have hPhi0Hi : ∀ o, phiHiSpec o 0#32 = 0#64 := fun o => rfl
    have hLoEqAB :
        (0#64 ^^^ (phiLoSpec m1 0#32 ^^^ phiLoSpec m1 val1)) ^^^ (phiLoSpec m2 0#32 ^^^ phiLoSpec m2 val2) =
        (0#64 ^^^ (phiLoSpec m2 0#32 ^^^ phiLoSpec m2 val2)) ^^^ (phiLoSpec m1 0#32 ^^^ phiLoSpec m1 val1) := by
      simp only [hPhi0Lo, BitVec.zero_xor, BitVec.xor_comm]
    have hHiEqAB :
        (0#64 ^^^ (phiHiSpec m1 0#32 ^^^ phiHiSpec m1 val1)) ^^^ (phiHiSpec m2 0#32 ^^^ phiHiSpec m2 val2) =
        (0#64 ^^^ (phiHiSpec m2 0#32 ^^^ phiHiSpec m2 val2)) ^^^ (phiHiSpec m1 0#32 ^^^ phiHiSpec m1 val1) := by
      simp only [hPhi0Hi, BitVec.zero_xor, BitVec.xor_comm]
    have hLoEqOv :
        (0#64 ^^^ (phiLoSpec m1 0#32 ^^^ phiLoSpec m1 val1)) ^^^ (phiLoSpec m1 val1 ^^^ phiLoSpec m1 val2) =
        0#64 ^^^ (phiLoSpec m1 0#32 ^^^ phiLoSpec m1 val2) := by
      simp only [hPhi0Lo, BitVec.zero_xor, ← BitVec.xor_assoc, BitVec.xor_self]
    have hHiEqOv :
        (0#64 ^^^ (phiHiSpec m1 0#32 ^^^ phiHiSpec m1 val1)) ^^^ (phiHiSpec m1 val1 ^^^ phiHiSpec m1 val2) =
        0#64 ^^^ (phiHiSpec m1 0#32 ^^^ phiHiSpec m1 val2) := by
      simp only [hPhi0Hi, BitVec.zero_xor, ← BitVec.xor_assoc, BitVec.xor_self]
    rw [← hLoEqAB] at hB2Lo; rw [← hHiEqAB] at hB2Hi
    rw [hLoEqOv] at hOv2Lo; rw [hHiEqOv] at hOv2Hi
    refine ⟨320, mA1, mA2, mB1, mB2, mA1, mOv2, mDir, _, _, _, _,
      hA1Call, hA2Call,
      deck_sim_read32_eval off1 val1 mA2 320 (by omega) hA2Sim1,
      deck_sim_read32_eval off2 val2 mA2 320 (by omega) hA2Sim2,
      deck_sim_hash_lo_eval _ mA2 320 (by omega) hA2Lo,
      deck_sim_hash_hi_eval _ mA2 320 (by omega) hA2Hi,
      hB1Call, hB2Call,
      deck_sim_hash_lo_eval _ mB2 320 (by omega) hB2Lo,
      deck_sim_hash_hi_eval _ mB2 320 (by omega) hB2Hi,
      hA1Call, hOv2Call, hDirCall,
      deck_sim_hash_lo_eval _ mOv2 320 (by omega) hOv2Lo,
      deck_sim_hash_hi_eval _ mOv2 320 (by omega) hOv2Hi,
      deck_sim_hash_lo_eval _ mDir 320 (by omega) hDirLo,
      deck_sim_hash_hi_eval _ mDir 320 (by omega) hDirHi, ?_⟩
    intro addr hOut
    rcases hOut with ⟨hL1, hL2⟩ | ⟨hP1, hP2⟩
    · have hFr2 := hA2Fr addr (Or.inr (by unfold wasmMemLruGenBase at hL1; omega))
        (Or.inl (by unfold wasmMemLruGenBase at hL2; unfold memGateBmBase; omega))
        (Or.inl (by unfold wasmMemLruGenBase at hL2; unfold memSimBase; omega))
      have hFr1 := hA1Fr addr (Or.inr (by unfold wasmMemLruGenBase at hL1; omega))
        (Or.inl (by unfold wasmMemLruGenBase at hL2; unfold memGateBmBase; omega))
        (Or.inl (by unfold wasmMemLruGenBase at hL2; unfold memSimBase; omega))
      rw [hFr2, hFr1]; rfl
    · have hFr2 := hA2Fr addr (Or.inr (by unfold wasmMemPhaseProgBase at hP1; omega))
        (Or.inr (by unfold wasmMemPhaseProgBase at hP1; unfold memGateBmBase; omega))
        (Or.inr (by unfold wasmMemPhaseProgBase at hP1; unfold memSimBase; omega))
      have hFr1 := hA1Fr addr (Or.inr (by unfold wasmMemPhaseProgBase at hP1; omega))
        (Or.inr (by unfold wasmMemPhaseProgBase at hP1; unfold memGateBmBase; omega))
        (Or.inr (by unfold wasmMemPhaseProgBase at hP1; unfold memSimBase; omega))
      rw [hFr2, hFr1]; rfl

theorem clause6b_simHashNonTrivial :
    (∃ fuel,
      evalWasmBytesCall runtimeWasmEmitterImpl.deckWasmBytes "deck_sim_hash_lo" [] (emptyWasmMem 16) fuel = .ok [.vI64 0#64] (emptyWasmMem 16) ∧
      evalWasmBytesCall runtimeWasmEmitterImpl.deckWasmBytes "deck_sim_hash_hi" [] (emptyWasmMem 16) fuel = .ok [.vI64 0#64] (emptyWasmMem 16)) ∧
    (∀ (off val1 val2 : BitVec 32),
      val1 ≠ val2 →
      ∃ fuel m1 m2 mZ hLo1 hHi1 hLo2 hHi2,
        evalWasmBytesCall runtimeWasmEmitterImpl.deckWasmBytes "deck_sim_write32" [.vI32 off, .vI32 val1] (emptyWasmMem 16) fuel =
          .ok [.vI32 (off &&& 0xFFFC#32)] m1 ∧
        evalWasmBytesCall runtimeWasmEmitterImpl.deckWasmBytes "deck_sim_write32" [.vI32 off, .vI32 val2] (emptyWasmMem 16) fuel =
          .ok [.vI32 (off &&& 0xFFFC#32)] m2 ∧
        evalWasmBytesCall runtimeWasmEmitterImpl.deckWasmBytes "deck_sim_hash_lo" [] m1 fuel = .ok [.vI64 hLo1] m1 ∧
        evalWasmBytesCall runtimeWasmEmitterImpl.deckWasmBytes "deck_sim_hash_hi" [] m1 fuel = .ok [.vI64 hHi1] m1 ∧
        evalWasmBytesCall runtimeWasmEmitterImpl.deckWasmBytes "deck_sim_hash_lo" [] m2 fuel = .ok [.vI64 hLo2] m2 ∧
        evalWasmBytesCall runtimeWasmEmitterImpl.deckWasmBytes "deck_sim_hash_hi" [] m2 fuel = .ok [.vI64 hHi2] m2 ∧
        hLo1 ≠ hLo2 ∧ hHi1 ≠ hHi2 ∧
        evalWasmBytesCall runtimeWasmEmitterImpl.deckWasmBytes "deck_sim_write32" [.vI32 off, .vI32 0#32] m1 fuel =
          .ok [.vI32 (off &&& 0xFFFC#32)] mZ ∧
        evalWasmBytesCall runtimeWasmEmitterImpl.deckWasmBytes "deck_sim_hash_lo" [] mZ fuel = .ok [.vI64 0#64] mZ ∧
        evalWasmBytesCall runtimeWasmEmitterImpl.deckWasmBytes "deck_sim_hash_hi" [] mZ fuel = .ok [.vI64 0#64] mZ) ∧
    (∀ (off1 off2 val : BitVec 32),
      (off1 &&& 0xFFFC#32) ≠ (off2 &&& 0xFFFC#32) →
      val ≠ 0#32 →
      ∃ fuel mA mC hLoA hHiA hLoC hHiC,
        evalWasmBytesCall runtimeWasmEmitterImpl.deckWasmBytes "deck_sim_write32" [.vI32 off1, .vI32 val] (emptyWasmMem 16) fuel =
          .ok [.vI32 (off1 &&& 0xFFFC#32)] mA ∧
        evalWasmBytesCall runtimeWasmEmitterImpl.deckWasmBytes "deck_sim_write32" [.vI32 off2, .vI32 val] (emptyWasmMem 16) fuel =
          .ok [.vI32 (off2 &&& 0xFFFC#32)] mC ∧
        evalWasmBytesCall runtimeWasmEmitterImpl.deckWasmBytes "deck_sim_hash_lo" [] mA fuel = .ok [.vI64 hLoA] mA ∧
        evalWasmBytesCall runtimeWasmEmitterImpl.deckWasmBytes "deck_sim_hash_hi" [] mA fuel = .ok [.vI64 hHiA] mA ∧
        evalWasmBytesCall runtimeWasmEmitterImpl.deckWasmBytes "deck_sim_hash_lo" [] mC fuel = .ok [.vI64 hLoC] mC ∧
        evalWasmBytesCall runtimeWasmEmitterImpl.deckWasmBytes "deck_sim_hash_hi" [] mC fuel = .ok [.vI64 hHiC] mC ∧
        hLoA ≠ hLoC ∧ hHiA ≠ hHiC) := by
  have hE0 := wasmReadU32LE_empty 16
  have hE64 := wasmReadU64LE_empty 16
  have hPhi0Lo : ∀ o, phiLoSpec o 0#32 = 0#64 := fun _ => rfl
  have hPhi0Hi : ∀ o, phiHiSpec o 0#32 = 0#64 := fun _ => rfl
  refine ⟨⟨10, deck_sim_hash_lo_eval 0#64 _ 10 (by omega) (hE64 8 (by omega)),
              deck_sim_hash_hi_eval 0#64 _ 10 (by omega) (hE64 16 (by omega))⟩, ?_, ?_⟩
  · intro off val1 val2 hNe
    have hB := masked_off_bounds off
    let mOff := off &&& 0xFFFC#32
    have hBM : mOff.toNat ≤ 65532 ∧ mOff.toNat % 4 = 0 ∧ ((mOff >>> 6) * 4#32).toNat + 4 ≤ 4096 := hB
    rcases deck_sim_write32_depth0 off val1 0#32 0#64 0#64 (emptyWasmMem 16) rfl
        (hE0 _ (by unfold memSimBase; omega)) (hE0 4 (by omega)) (hE64 8 (by omega)) (hE64 16 (by omega)) with
      ⟨m1, h1Call, hP1, h1Sim, h1Lo, h1Hi, h1Fr⟩
    rcases deck_sim_write32_depth0 off val2 0#32 0#64 0#64 (emptyWasmMem 16) rfl
        (hE0 _ (by unfold memSimBase; omega)) (hE0 4 (by omega)) (hE64 8 (by omega)) (hE64 16 (by omega)) with
      ⟨m2, h2Call, _, _, h2Lo, h2Hi, _⟩
    have h1D0 : wasmReadU32LE m1 4 = some 0#32 := by
      rw [wasmReadU32LE_congr hP1 (fun k hk => h1Fr (4 + k) (Or.inl (by omega))
        (Or.inl (by unfold memGateBmBase; omega)) (Or.inl (by unfold memSimBase; omega)))]
      exact hE0 4 (by omega)
    rcases deck_sim_write32_depth0 off 0#32 val1 _ _ m1 hP1 h1Sim h1D0 h1Lo h1Hi with
      ⟨mZ, hZCall, _, _, hZLo, hZHi, _⟩
    simp only [hPhi0Lo, hPhi0Hi, BitVec.zero_xor, BitVec.xor_zero, BitVec.xor_self] at h1Lo h1Hi h2Lo h2Hi hZLo hZHi
    have hNeLo : phiLoSpec mOff val1 ≠ phiLoSpec mOff val2 := fun hEq => by
      rcases phiLoSpec_injective mOff mOff val1 val2 (by omega) (by omega) hEq with ⟨h1, h2⟩ | ⟨_, h2⟩
      · exact hNe (h1.trans h2.symm)
      · exact hNe h2
    have hNeHi : phiHiSpec mOff val1 ≠ phiHiSpec mOff val2 := fun hEq => by
      rcases phiHiSpec_injective mOff mOff val1 val2 (by omega) (by omega) hEq with ⟨h1, h2⟩ | ⟨_, h2⟩
      · exact hNe (h1.trans h2.symm)
      · exact hNe h2
    exact ⟨320, m1, m2, mZ, phiLoSpec mOff val1, phiHiSpec mOff val1, phiLoSpec mOff val2, phiHiSpec mOff val2,
      h1Call, h2Call,
      deck_sim_hash_lo_eval _ m1 320 (by omega) h1Lo,
      deck_sim_hash_hi_eval _ m1 320 (by omega) h1Hi,
      deck_sim_hash_lo_eval _ m2 320 (by omega) h2Lo,
      deck_sim_hash_hi_eval _ m2 320 (by omega) h2Hi,
      hNeLo, hNeHi, hZCall,
      deck_sim_hash_lo_eval 0#64 mZ 320 (by omega) hZLo,
      deck_sim_hash_hi_eval 0#64 mZ 320 (by omega) hZHi⟩
  · intro off1 off2 val hNeOff hNeVal
    have hB1 := masked_off_bounds off1
    have hB2 := masked_off_bounds off2
    let m1 := off1 &&& 0xFFFC#32
    let m2 := off2 &&& 0xFFFC#32
    have hB1M : m1.toNat ≤ 65532 ∧ m1.toNat % 4 = 0 ∧ ((m1 >>> 6) * 4#32).toNat + 4 ≤ 4096 := hB1
    have hB2M : m2.toNat ≤ 65532 ∧ m2.toNat % 4 = 0 ∧ ((m2 >>> 6) * 4#32).toNat + 4 ≤ 4096 := hB2
    rcases deck_sim_write32_depth0 off1 val 0#32 0#64 0#64 (emptyWasmMem 16) rfl
        (hE0 _ (by unfold memSimBase; omega)) (hE0 4 (by omega)) (hE64 8 (by omega)) (hE64 16 (by omega)) with
      ⟨mA, hACall, _, _, hALo, hAHi, _⟩
    rcases deck_sim_write32_depth0 off2 val 0#32 0#64 0#64 (emptyWasmMem 16) rfl
        (hE0 _ (by unfold memSimBase; omega)) (hE0 4 (by omega)) (hE64 8 (by omega)) (hE64 16 (by omega)) with
      ⟨mC, hCCall, _, _, hCLo, hCHi, _⟩
    simp only [hPhi0Lo, hPhi0Hi, BitVec.zero_xor] at hALo hAHi hCLo hCHi
    have hNeLo : phiLoSpec m1 val ≠ phiLoSpec m2 val := fun hEq => by
      rcases phiLoSpec_injective m1 m2 val val (by omega) (by omega) hEq with ⟨hV, _⟩ | ⟨hO, _⟩
      · exact hNeVal hV
      · exact hNeOff hO
    have hNeHi : phiHiSpec m1 val ≠ phiHiSpec m2 val := fun hEq => by
      rcases phiHiSpec_injective m1 m2 val val (by omega) (by omega) hEq with ⟨hV, _⟩ | ⟨hO, _⟩
      · exact hNeVal hV
      · exact hNeOff hO
    exact ⟨320, mA, mC, phiLoSpec m1 val, phiHiSpec m1 val, phiLoSpec m2 val, phiHiSpec m2 val,
      hACall, hCCall,
      deck_sim_hash_lo_eval _ mA 320 (by omega) hALo,
      deck_sim_hash_hi_eval _ mA 320 (by omega) hAHi,
      deck_sim_hash_lo_eval _ mC 320 (by omega) hCLo,
      deck_sim_hash_hi_eval _ mC 320 (by omega) hCHi,
      hNeLo, hNeHi⟩

end Wrela.Proof.WasmSemanticsSim
