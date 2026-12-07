/-
Core Linear-Memory Algebra, Fuel-Parametric Operational Stepping Combinators, and
Clauses 5, 10, 11 of `VerifiedWasmSemantics` (`Wrela.Proof.WasmSemanticsCore`).

Zero `sorry`, zero custom axioms, zero `Lean.*`/`Mathlib.*` imports, zero wildcards.
Proves directly over `Wrela.Spec.WasmSemantics` + `Wrela.Impl.Deck.EmitWasm`:
1. Complete `wasmReadU32LE` / `wasmWriteU32LE` / `wasmReadU64LE` / `wasmWriteU64LE` algebra.
2. Fuel monotonicity (`wasmStepInst_mono`, `wasmEvalInsts_mono`, `evalWasmCall_mono`) and
   exact fuel-lower-bounded WASM 2.0 stepping combinators.
3. Clause 5 (`phaseDivRemExact`): `deck_phase_div_s32` & `deck_phase_rem_s32` over all `2^64` `(a, b)`.
4. Clause 10 (`fluxEvalOpExact`): `deck_flux_eval_op` over all `a, b, opCode, f32Op, mem`.
5. Clause 11 (`modal16ClampAndRender`): `clamp_sample` over all `2^32` bits & `modal16_render`
   over all `f32Op, ptr` for `count = 0, 2, 4`.
-/

import Wrela.Spec.WasmSemantics
import Wrela.Impl.Deck.EmitWasm
import Wrela.Proof.WasmSemanticsCodec

namespace Wrela.Proof.WasmSemanticsCore

open Wrela.Spec.PhaseIsa
open Wrela.Spec.FluxIsa
open Wrela.Spec.WasmSemantics
open Wrela.Impl.Deck.EmitWasm
open Wrela.Proof.WasmSemanticsCodec

-- ============================================================================
-- Section 1: Pure-Kernel BitVec & Little-Endian Linear Memory Algebra
-- ============================================================================

private theorem bv32_byte_toUInt8_toNat (v : BitVec 32) (k : Nat) :
    (((v >>> k) &&& 0xFF#32).toNat.toUInt8).toNat = ((v >>> k) &&& 0xFF#32).toNat := by
  have hLt : ((v >>> k) &&& 0xFF#32).toNat < 256 := by
    rw [BitVec.toNat_and]
    exact Nat.lt_of_le_of_lt (Nat.and_le_right) (by decide)
  change (UInt8.ofNat ((v >>> k) &&& 0xFF#32).toNat).toBitVec.toNat = _
  change (BitVec.ofNat 8 ((v >>> k) &&& 0xFF#32).toNat).toNat = _
  rw [BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt hLt

theorem wasmValType_beq_self (t : WasmValType) : (t == t) = true := by
  cases t <;> rfl

theorem bv32_ofInt_ofNat (n : Nat) : BitVec.ofInt 32 (Int.ofNat n) = BitVec.ofNat 32 n := rfl
theorem bv64_ofInt_ofNat (n : Nat) : BitVec.ofInt 64 (Int.ofNat n) = BitVec.ofNat 64 n := rfl

theorem u32_le_roundtrip (v : BitVec 32) :
    let b0 := BitVec.ofNat 32 ((v &&& 0xFF#32).toNat.toUInt8).toNat
    let b1 := BitVec.ofNat 32 (((v >>> 8) &&& 0xFF#32).toNat.toUInt8).toNat
    let b2 := BitVec.ofNat 32 (((v >>> 16) &&& 0xFF#32).toNat.toUInt8).toNat
    let b3 := BitVec.ofNat 32 (((v >>> 24) &&& 0xFF#32).toNat.toUInt8).toNat
    b0 ||| (b1 <<< 8) ||| (b2 <<< 16) ||| (b3 <<< 24) = v := by
  dsimp only
  have h0 : ((v &&& 0xFF#32).toNat.toUInt8).toNat = (v &&& 0xFF#32).toNat := by
    simpa using bv32_byte_toUInt8_toNat v 0
  rw [h0, bv32_byte_toUInt8_toNat v 8, bv32_byte_toUInt8_toNat v 16, bv32_byte_toUInt8_toNat v 24]
  simp only [BitVec.ofNat_toNat, BitVec.setWidth_eq]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_and,
    BitVec.getLsbD_ushiftRight, hi, decide_true, Bool.true_and]
  have hMask : ∀ j : Nat, j < 8 → (0xFF#32).getLsbD j = true := by
    intro j hj
    have : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  have hMaskHi : ∀ j : Nat, 8 ≤ j → (0xFF#32).getLsbD j = false := by
    intro j hj
    rw [BitVec.getLsbD]
    have hVal : (0xFF#32).toNat = 255 := rfl
    rw [hVal]
    exact Nat.testBit_lt_two_pow (by
      have hPow : 2 ^ 8 ≤ 2 ^ j := Nat.pow_le_pow_right (by omega) hj
      omega)
  by_cases h1 : i < 8
  · have h2 : i < 16 := by omega
    have h3 : i < 24 := by omega
    simp [h1, h2, h3, hMask i h1]
  · by_cases h2 : i < 16
    · have h3 : i < 24 := by omega
      have hSub : i - 8 < 8 := by omega
      have hAdd : 8 + (i - 8) = i := by omega
      simp [h1, h2, h3, hMaskHi i (by omega), hMask (i - 8) hSub, hAdd]
    · by_cases h3 : i < 24
      · have hSub2 : i - 16 < 8 := by omega
        have hAdd : 16 + (i - 16) = i := by omega
        simp [h1, h2, h3, hMaskHi i (by omega), hMaskHi (i - 8) (by omega), hMask (i - 16) hSub2, hAdd]
      · have hSub3 : i - 24 < 8 := by omega
        have hAdd : 24 + (i - 24) = i := by omega
        simp [h1, h2, h3, hMaskHi i (by omega), hMaskHi (i - 8) (by omega), hMaskHi (i - 16) (by omega),
              hMask (i - 24) hSub3, hAdd]

theorem u64_le_roundtrip (v : BitVec 64) :
    (v.truncate 32).zeroExtend 64 ||| (((v >>> 32).truncate 32).zeroExtend 64 <<< 32) = v := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth,
    BitVec.getLsbD_ushiftRight, hi, decide_true, Bool.true_and]
  by_cases h : i < 32
  · simp [h]
  · have hSub : i - 32 < 32 := by omega
    have hSub64 : i - 32 < 64 := by omega
    have hAdd : 32 + (i - 32) = i := by omega
    simp [h, hSub, hSub64, hAdd]

theorem wasmWriteU32LE_eq_some (m : WasmMem) (addr : Nat) (v : BitVec 32)
    (hB : addr + 4 ≤ wasmMemByteSize m) :
    wasmWriteU32LE m addr v = some {
      pages := m.pages,
      bytes := fun i =>
        if i == addr then (v &&& 0xFF#32).toNat.toUInt8
        else if i == addr + 1 then ((v >>> 8) &&& 0xFF#32).toNat.toUInt8
        else if i == addr + 2 then ((v >>> 16) &&& 0xFF#32).toNat.toUInt8
        else if i == addr + 3 then ((v >>> 24) &&& 0xFF#32).toNat.toUInt8
        else m.bytes i
    } := by
  unfold wasmWriteU32LE; simp only [hB, ↓reduceIte]

theorem wasmWriteU32LE_exists (m : WasmMem) (addr : Nat) (v : BitVec 32)
    (hB : addr + 4 ≤ wasmMemByteSize m) :
    ∃ m', wasmWriteU32LE m addr v = some m' :=
  ⟨_, wasmWriteU32LE_eq_some m addr v hB⟩

theorem wasmWriteU32LE_pages {m m' : WasmMem} {addr : Nat} {v : BitVec 32}
    (h : wasmWriteU32LE m addr v = some m') : m'.pages = m.pages := by
  unfold wasmWriteU32LE at h
  split at h
  · injection h with hm; subst hm; rfl
  · cases h

theorem wasmWriteU32LE_bytes_ne {m m' : WasmMem} {addr i : Nat} {v : BitVec 32}
    (h : wasmWriteU32LE m addr v = some m') (hNe : i < addr ∨ addr + 4 ≤ i) :
    m'.bytes i = m.bytes i := by
  unfold wasmWriteU32LE at h
  split at h
  · injection h with hm; subst hm
    have h0 : (i == addr) = false := beq_false_of_ne (by omega)
    have h1 : (i == addr + 1) = false := beq_false_of_ne (by omega)
    have h2 : (i == addr + 2) = false := beq_false_of_ne (by omega)
    have h3 : (i == addr + 3) = false := beq_false_of_ne (by omega)
    simp only [h0, h1, h2, h3, Bool.false_eq_true, ↓reduceIte]
  · cases h

theorem wasmReadU32LE_writeU32LE_same {m m' : WasmMem} {addr : Nat} {v : BitVec 32}
    (h : wasmWriteU32LE m addr v = some m') :
    wasmReadU32LE m' addr = some v := by
  unfold wasmWriteU32LE at h
  split at h
  · rename_i hB
    injection h with hm; subst hm
    unfold wasmReadU32LE
    unfold wasmMemByteSize at hB ⊢
    simp only [hB, ↓reduceIte, beq_self_eq_true]
    have h10 : (addr + 1 == addr) = false := beq_false_of_ne (by omega)
    have h20 : (addr + 2 == addr) = false := beq_false_of_ne (by omega)
    have h21 : (addr + 2 == addr + 1) = false := beq_false_of_ne (by omega)
    have h30 : (addr + 3 == addr) = false := beq_false_of_ne (by omega)
    have h31 : (addr + 3 == addr + 1) = false := beq_false_of_ne (by omega)
    have h32 : (addr + 3 == addr + 2) = false := beq_false_of_ne (by omega)
    simp only [h10, h20, h21, h30, h31, h32, Bool.false_eq_true, ↓reduceIte]
    exact congrArg some (u32_le_roundtrip v)
  · cases h

theorem wasmReadU32LE_congr {m1 m2 : WasmMem} {addr : Nat}
    (hP : m1.pages = m2.pages)
    (hB : ∀ k, k < 4 → m1.bytes (addr + k) = m2.bytes (addr + k)) :
    wasmReadU32LE m1 addr = wasmReadU32LE m2 addr := by
  unfold wasmReadU32LE wasmMemByteSize
  rw [hP]
  have h0 : m1.bytes addr = m2.bytes addr := by simpa using hB 0 (by omega)
  have h1 := hB 1 (by omega)
  have h2 := hB 2 (by omega)
  have h3 := hB 3 (by omega)
  rw [h0, h1, h2, h3]

theorem wasmReadU64LE_congr {m1 m2 : WasmMem} {addr : Nat}
    (hP : m1.pages = m2.pages)
    (hB : ∀ k, k < 8 → m1.bytes (addr + k) = m2.bytes (addr + k)) :
    wasmReadU64LE m1 addr = wasmReadU64LE m2 addr := by
  unfold wasmReadU64LE wasmMemByteSize
  rw [hP]
  rw [wasmReadU32LE_congr hP (fun k hk => hB k (by omega))]
  rw [wasmReadU32LE_congr hP (fun k hk => by
    have := hB (4 + k) (by omega)
    rwa [← Nat.add_assoc] at this)]

theorem wasmReadBytes_congr {m1 m2 : WasmMem} {base len : Nat}
    (hB : ∀ k, k < len → m1.bytes (base + k) = m2.bytes (base + k)) :
    wasmReadBytes m1 base len = wasmReadBytes m2 base len := by
  unfold wasmReadBytes
  apply List.map_congr_left
  intro i hi
  rw [List.mem_range] at hi
  exact hB i hi

theorem wasmReadU32LE_writeU32LE_disjoint {m m' : WasmMem} {a1 a2 : Nat} {v : BitVec 32}
    (h : wasmWriteU32LE m a1 v = some m') (hDisj : a2 + 4 ≤ a1 ∨ a1 + 4 ≤ a2) :
    wasmReadU32LE m' a2 = wasmReadU32LE m a2 :=
  wasmReadU32LE_congr (wasmWriteU32LE_pages h) fun k hk =>
    wasmWriteU32LE_bytes_ne h (by omega)

theorem wasmReadU64LE_writeU32LE_disjoint {m m' : WasmMem} {a1 a2 : Nat} {v : BitVec 32}
    (h : wasmWriteU32LE m a1 v = some m') (hDisj : a2 + 8 ≤ a1 ∨ a1 + 4 ≤ a2) :
    wasmReadU64LE m' a2 = wasmReadU64LE m a2 :=
  wasmReadU64LE_congr (wasmWriteU32LE_pages h) fun k hk =>
    wasmWriteU32LE_bytes_ne h (by omega)

theorem wasmWriteU64LE_pages {m m' : WasmMem} {addr : Nat} {v : BitVec 64}
    (h : wasmWriteU64LE m addr v = some m') : m'.pages = m.pages := by
  unfold wasmWriteU64LE at h
  split at h
  · cases h1 : wasmWriteU32LE m addr (v.truncate 32) with
    | none => simp only [h1] at h; cases h
    | some m1 =>
      simp only [h1] at h
      exact (wasmWriteU32LE_pages h).trans (wasmWriteU32LE_pages h1)
  · cases h

theorem wasmWriteU64LE_bytes_ne {m m' : WasmMem} {addr i : Nat} {v : BitVec 64}
    (h : wasmWriteU64LE m addr v = some m') (hNe : i < addr ∨ addr + 8 ≤ i) :
    m'.bytes i = m.bytes i := by
  unfold wasmWriteU64LE at h
  split at h
  · cases h1 : wasmWriteU32LE m addr (v.truncate 32) with
    | none => simp only [h1] at h; cases h
    | some m1 =>
      simp only [h1] at h
      exact (wasmWriteU32LE_bytes_ne h (by omega)).trans (wasmWriteU32LE_bytes_ne h1 (by omega))
  · cases h

theorem wasmWriteU64LE_exists (m : WasmMem) (addr : Nat) (v : BitVec 64)
    (hB : addr + 8 ≤ wasmMemByteSize m) :
    ∃ m', wasmWriteU64LE m addr v = some m' := by
  unfold wasmWriteU64LE
  simp only [hB, ↓reduceIte]
  rcases wasmWriteU32LE_exists m addr (v.truncate 32) (by omega) with ⟨m1, hm1⟩
  rw [hm1]
  exact wasmWriteU32LE_exists m1 (addr + 4) ((v >>> 32).truncate 32) (by
    unfold wasmMemByteSize at hB ⊢; rw [wasmWriteU32LE_pages hm1]; omega)

theorem wasmReadU64LE_writeU64LE_same {m m' : WasmMem} {addr : Nat} {v : BitVec 64}
    (h : wasmWriteU64LE m addr v = some m') :
    wasmReadU64LE m' addr = some v := by
  unfold wasmWriteU64LE at h
  split at h
  · rename_i hB
    cases h1 : wasmWriteU32LE m addr (v.truncate 32) with
    | none => simp only [h1] at h; cases h
    | some m1 =>
      simp only [h1] at h
      have hP : wasmMemByteSize m' = wasmMemByteSize m := by
        unfold wasmMemByteSize
        rw [wasmWriteU32LE_pages h, wasmWriteU32LE_pages h1]
      unfold wasmReadU64LE
      rw [hP]
      simp only [hB, ↓reduceIte]
      have hLo : wasmReadU32LE m' addr = some (v.truncate 32) := by
        rw [wasmReadU32LE_writeU32LE_disjoint h (by omega)]
        exact wasmReadU32LE_writeU32LE_same h1
      have hHi : wasmReadU32LE m' (addr + 4) = some ((v >>> 32).truncate 32) :=
        wasmReadU32LE_writeU32LE_same h
      rw [hLo, hHi]
      exact congrArg some (u64_le_roundtrip v)
  · cases h

theorem wasmReadU64LE_writeU64LE_disjoint {m m' : WasmMem} {a1 a2 : Nat} {v : BitVec 64}
    (h : wasmWriteU64LE m a1 v = some m') (hDisj : a2 + 8 ≤ a1 ∨ a1 + 8 ≤ a2) :
    wasmReadU64LE m' a2 = wasmReadU64LE m a2 :=
  wasmReadU64LE_congr (wasmWriteU64LE_pages h) fun k hk =>
    wasmWriteU64LE_bytes_ne h (by omega)

theorem wasmReadU32LE_writeU64LE_disjoint {m m' : WasmMem} {a1 a2 : Nat} {v : BitVec 64}
    (h : wasmWriteU64LE m a1 v = some m') (hDisj : a2 + 4 ≤ a1 ∨ a1 + 8 ≤ a2) :
    wasmReadU32LE m' a2 = wasmReadU32LE m a2 :=
  wasmReadU32LE_congr (wasmWriteU64LE_pages h) fun k hk =>
    wasmWriteU64LE_bytes_ne h (by omega)

theorem wasmReadU32LE_empty (pages addr : Nat) (hB : addr + 4 ≤ pages * 65536) :
    wasmReadU32LE (emptyWasmMem pages) addr = some 0#32 := by
  unfold wasmReadU32LE emptyWasmMem wasmMemByteSize
  simp only [hB, ↓reduceIte]; rfl

theorem wasmReadU64LE_empty (pages addr : Nat) (hB : addr + 8 ≤ pages * 65536) :
    wasmReadU64LE (emptyWasmMem pages) addr = some 0#64 := by
  unfold wasmReadU64LE wasmMemByteSize
  have hS : (emptyWasmMem pages).pages * 65536 = pages * 65536 := rfl
  rw [hS]; simp only [hB, ↓reduceIte]
  rw [wasmReadU32LE_empty pages addr (by omega), wasmReadU32LE_empty pages (addr + 4) (by omega)]
  rfl

-- ============================================================================
-- Section 2: Fuel Monotonicity & Operational Stepping Combinators
-- ============================================================================

private theorem wasmStep_and_eval_mono (mod : WasmModule) (f32Op : F32ArithOracle) :
    ∀ f,
      (∀ locTys inst st locs mem f', f ≤ f' →
        wasmStepInst mod f32Op locTys f inst st locs mem ≠ .outOfFuel →
        wasmStepInst mod f32Op locTys f' inst st locs mem = wasmStepInst mod f32Op locTys f inst st locs mem) ∧
      (∀ locTys insts st locs mem f', f ≤ f' →
        wasmStepInst.wasmEvalInsts mod f32Op locTys f insts st locs mem ≠ .outOfFuel →
        wasmStepInst.wasmEvalInsts mod f32Op locTys f' insts st locs mem =
          wasmStepInst.wasmEvalInsts mod f32Op locTys f insts st locs mem) := by
  intro f
  induction f with
  | zero =>
    constructor
    · intro locTys inst st locs mem f' _ hNe
      rw [wasmStepInst.eq_def] at hNe
      exact absurd rfl hNe
    · intro locTys insts st locs mem f' _ hNe
      cases insts with
      | nil =>
        rw [wasmStepInst.wasmEvalInsts.eq_def, wasmStepInst.wasmEvalInsts.eq_def]
      | cons i rest =>
        rw [wasmStepInst.wasmEvalInsts.eq_def] at hNe
        exact absurd rfl hNe
  | succ f ih =>
    constructor
    · intro locTys inst st locs mem f' hLe hNe
      cases f' with
      | zero => omega
      | succ f1 =>
        have hLe1 : f ≤ f1 := by omega
        cases inst with
        | block bt body =>
          rw [wasmStepInst.eq_def] at hNe
          conv => lhs; rw [wasmStepInst.eq_def]
          conv => rhs; rw [wasmStepInst.eq_def]
          dsimp only at hNe ⊢
          cases hE : wasmStepInst.wasmEvalInsts mod f32Op locTys f body [] locs mem with
          | outOfFuel => rw [hE] at hNe; exact absurd rfl hNe
          | ok s' l' m' =>
            rw [ih.2 locTys body [] locs mem f1 hLe1 (by rw [hE]; intro h; cases h), hE]
          | br d s' l' m' =>
            rw [ih.2 locTys body [] locs mem f1 hLe1 (by rw [hE]; intro h; cases h), hE]
          | ret s' m' =>
            rw [ih.2 locTys body [] locs mem f1 hLe1 (by rw [hE]; intro h; cases h), hE]
          | trap =>
            rw [ih.2 locTys body [] locs mem f1 hLe1 (by rw [hE]; intro h; cases h), hE]
        | loop bt body =>
          rw [wasmStepInst.eq_def] at hNe
          conv => lhs; rw [wasmStepInst.eq_def]
          conv => rhs; rw [wasmStepInst.eq_def]
          dsimp only at hNe ⊢
          cases hE : wasmStepInst.wasmEvalInsts mod f32Op locTys f body [] locs mem with
          | outOfFuel => rw [hE] at hNe; exact absurd rfl hNe
          | ok s' l' m' =>
            rw [ih.2 locTys body [] locs mem f1 hLe1 (by rw [hE]; intro h; cases h), hE]
          | br d s' l' m' =>
            rw [ih.2 locTys body [] locs mem f1 hLe1 (by rw [hE]; intro h; cases h), hE]
            cases d with
            | zero =>
              rw [hE] at hNe
              exact ih.1 locTys (.loop bt body) st l' m' f1 hLe1 hNe
            | succ d' => rfl
          | ret s' m' =>
            rw [ih.2 locTys body [] locs mem f1 hLe1 (by rw [hE]; intro h; cases h), hE]
          | trap =>
            rw [ih.2 locTys body [] locs mem f1 hLe1 (by rw [hE]; intro h; cases h), hE]
        | ifElse bt tb eb =>
          rw [wasmStepInst.eq_def] at hNe
          conv => lhs; rw [wasmStepInst.eq_def]
          conv => rhs; rw [wasmStepInst.eq_def]
          dsimp only at hNe ⊢
          cases hPop : popI32 st with
          | none => rfl
          | some p =>
            rcases p with ⟨c, rest⟩
            rw [hPop] at hNe
            dsimp only at hNe ⊢
            cases hE : wasmStepInst.wasmEvalInsts mod f32Op locTys f (if c != 0#32 then tb else eb) [] locs mem with
            | outOfFuel => rw [hE] at hNe; exact absurd rfl hNe
            | ok s' l' m' =>
              rw [ih.2 locTys _ [] locs mem f1 hLe1 (by rw [hE]; intro h; cases h), hE]
            | br d s' l' m' =>
              rw [ih.2 locTys _ [] locs mem f1 hLe1 (by rw [hE]; intro h; cases h), hE]
            | ret s' m' =>
              rw [ih.2 locTys _ [] locs mem f1 hLe1 (by rw [hE]; intro h; cases h), hE]
            | trap =>
              rw [ih.2 locTys _ [] locs mem f1 hLe1 (by rw [hE]; intro h; cases h), hE]
        | call fnIdx =>
          rw [wasmStepInst.eq_def] at hNe
          conv => lhs; rw [wasmStepInst.eq_def]
          conv => rhs; rw [wasmStepInst.eq_def]
          dsimp only at hNe ⊢
          cases hFn : mod.funcs[fnIdx]? with
          | none => rfl
          | some fn =>
            rw [hFn] at hNe; dsimp only at hNe ⊢
            cases hFt : mod.types[fn.typeIdx]? with
            | none => rfl
            | some ft =>
              rw [hFt] at hNe; dsimp only at hNe ⊢
              cases hArgs : popArgs ft.params.length st with
              | none => rfl
              | some p =>
                rcases p with ⟨args, remStack⟩
                rw [hArgs] at hNe; dsimp only at hNe ⊢
                cases hChk : checkValTypes args ft.params with
                | false => rfl
                | true =>
                  rw [hChk] at hNe; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hNe ⊢
                  cases hE : wasmStepInst.wasmEvalInsts mod f32Op (ft.params ++ fn.locals) f fn.body []
                      (args ++ fn.locals.map WasmValType.zeroVal) mem with
                  | outOfFuel => rw [hE] at hNe; exact absurd rfl hNe
                  | ok s' l' m' =>
                    rw [ih.2 _ fn.body [] _ mem f1 hLe1 (by rw [hE]; intro h; cases h), hE]
                  | br d s' l' m' =>
                    rw [ih.2 _ fn.body [] _ mem f1 hLe1 (by rw [hE]; intro h; cases h), hE]
                  | ret s' m' =>
                    rw [ih.2 _ fn.body [] _ mem f1 hLe1 (by rw [hE]; intro h; cases h), hE]
                  | trap =>
                    rw [ih.2 _ fn.body [] _ mem f1 hLe1 (by rw [hE]; intro h; cases h), hE]
        | nop | drop | select | br _ | brIf _ | ret
        | localGet _ | localSet _ | localTee _
        | i32Load _ _ | i64Load _ _ | i32Store _ _ | i64Store _ _ | f32Store _ _
        | i32Const _ | i64Const _ | f32Const _
        | i32Eqz | i32Eq | i32Ne | i32LtS | i32LtU | i32GtS | i32LeU | i32GeU
        | i32Add | i32Sub | i32Mul | i32DivS | i32DivU | i32RemS | i32RemU
        | i32And | i32Or | i32Xor | i32Shl | i32ShrS | i32ShrU
        | i64Eqz | i64Eq | i64LtS
        | i64Add | i64Sub | i64Mul | i64DivS | i64DivU | i64RemS | i64RemU
        | i64And | i64Or | i64Xor | i64Shl | i64ShrS | i64ShrU
        | i32WrapI64 | i64ExtendI32S | i64ExtendI32U
        | f32Eq | f32Lt | f32Gt | f32Abs | f32Neg | f32Sqrt
        | f32Add | f32Sub | f32Mul | f32Div
        | i32ReinterpretF32 | f32ReinterpretI32 =>
          conv => lhs; rw [wasmStepInst.eq_def]
          conv => rhs; rw [wasmStepInst.eq_def]
    · intro locTys insts st locs mem f' hLe hNe
      cases f' with
      | zero => omega
      | succ f1 =>
        have hLe1 : f ≤ f1 := by omega
        cases insts with
        | nil =>
          conv => lhs; rw [wasmStepInst.wasmEvalInsts.eq_def]
          conv => rhs; rw [wasmStepInst.wasmEvalInsts.eq_def]
        | cons i rest =>
          rw [wasmStepInst.wasmEvalInsts.eq_def] at hNe
          conv => lhs; rw [wasmStepInst.wasmEvalInsts.eq_def]
          conv => rhs; rw [wasmStepInst.wasmEvalInsts.eq_def]
          dsimp only at hNe ⊢
          cases hS : wasmStepInst mod f32Op locTys f i st locs mem with
          | outOfFuel => rw [hS] at hNe; exact absurd rfl hNe
          | ok s' l' m' =>
            rw [hS] at hNe
            rw [ih.1 locTys i st locs mem f1 hLe1 (by rw [hS]; intro h; cases h), hS]
            exact ih.2 locTys rest s' l' m' f1 hLe1 hNe
          | br d s' l' m' =>
            rw [ih.1 locTys i st locs mem f1 hLe1 (by rw [hS]; intro h; cases h), hS]
          | ret s' m' =>
            rw [ih.1 locTys i st locs mem f1 hLe1 (by rw [hS]; intro h; cases h), hS]
          | trap =>
            rw [ih.1 locTys i st locs mem f1 hLe1 (by rw [hS]; intro h; cases h), hS]

theorem wasmStepInst_mono {mod : WasmModule} {f32Op : F32ArithOracle} {locTys : List WasmValType}
    {f f' : Nat} {inst : WasmInst} {st locs : List WasmVal} {mem : WasmMem} {out : WasmExecOutcome}
    (h : wasmStepInst mod f32Op locTys f inst st locs mem = out)
    (hNe : out ≠ .outOfFuel) (hLe : f ≤ f') :
    wasmStepInst mod f32Op locTys f' inst st locs mem = out := by
  rw [(wasmStep_and_eval_mono mod f32Op f).1 locTys inst st locs mem f' hLe (by rw [h]; exact hNe), h]

theorem wasmEvalInsts_mono {mod : WasmModule} {f32Op : F32ArithOracle} {locTys : List WasmValType}
    {f f' : Nat} {insts : List WasmInst} {st locs : List WasmVal} {mem : WasmMem} {out : WasmExecOutcome}
    (h : wasmStepInst.wasmEvalInsts mod f32Op locTys f insts st locs mem = out)
    (hNe : out ≠ .outOfFuel) (hLe : f ≤ f') :
    wasmStepInst.wasmEvalInsts mod f32Op locTys f' insts st locs mem = out := by
  rw [(wasmStep_and_eval_mono mod f32Op f).2 locTys insts st locs mem f' hLe (by rw [h]; exact hNe), h]

theorem evalWasmCall_mono {mod : WasmModule} {fnName : String} {args : List WasmVal} {mem : WasmMem}
    {f f' : Nat} {f32Op : F32ArithOracle} {res : WasmCallRes}
    (h : evalWasmCall mod fnName args mem f f32Op = res)
    (hNe : res ≠ .outOfFuel) (hLe : f ≤ f') :
    evalWasmCall mod fnName args mem f' f32Op = res := by
  unfold evalWasmCall at h ⊢
  cases hExp : findExportFunc mod fnName with
  | none => rw [hExp] at h; exact h
  | some fnIdx =>
    rw [hExp] at h; dsimp only at h ⊢
    cases hFn : mod.funcs[fnIdx]? with
    | none => rw [hFn] at h; exact h
    | some fn =>
      rw [hFn] at h; dsimp only at h ⊢
      cases hFt : mod.types[fn.typeIdx]? with
      | none => rw [hFt] at h; exact h
      | some ft =>
        rw [hFt] at h; dsimp only at h ⊢
        cases hChk : checkValTypes args ft.params with
        | false => rw [hChk] at h; exact h
        | true =>
          rw [hChk] at h; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h ⊢
          cases hE : wasmStepInst.wasmEvalInsts mod f32Op (ft.params ++ fn.locals) f fn.body []
              (args ++ fn.locals.map WasmValType.zeroVal) mem with
          | outOfFuel => rw [hE] at h; exact absurd h.symm hNe
          | ok s' l' m' =>
            rw [wasmEvalInsts_mono hE (by intro hc; cases hc) hLe]; rw [hE] at h; exact h
          | br d s' l' m' =>
            rw [wasmEvalInsts_mono hE (by intro hc; cases hc) hLe]; rw [hE] at h; exact h
          | ret s' m' =>
            rw [wasmEvalInsts_mono hE (by intro hc; cases hc) hLe]; rw [hE] at h; exact h
          | trap =>
            rw [wasmEvalInsts_mono hE (by intro hc; cases hc) hLe]; rw [hE] at h; exact h

theorem evalWasmBytesCall_mono {bs : List UInt8} {fnName : String} {args : List WasmVal} {mem : WasmMem}
    {f f' : Nat} {f32Op : F32ArithOracle} {res : WasmCallRes}
    (h : evalWasmBytesCall bs fnName args mem f f32Op = res)
    (hNe : res ≠ .outOfFuel) (hLe : f ≤ f') :
    evalWasmBytesCall bs fnName args mem f' f32Op = res := by
  unfold evalWasmBytesCall at h ⊢
  cases hD : decodeWasmModule bs with
  | none => rw [hD] at h; exact h
  | some mod => rw [hD] at h; exact evalWasmCall_mono h hNe hLe

theorem wasmEvalInsts_nil (mod : WasmModule) (f32Op : F32ArithOracle) (locTys : List WasmValType)
    (f : Nat) (st locs : List WasmVal) (mem : WasmMem) :
    wasmStepInst.wasmEvalInsts mod f32Op locTys f [] st locs mem = .ok st locs mem := by
  rw [wasmStepInst.wasmEvalInsts.eq_def]

theorem wasmEvalInsts_cons_ok {mod : WasmModule} {f32Op : F32ArithOracle} {locTys : List WasmValType}
    {i : WasmInst} {rest : List WasmInst} {st locs s1 l1 : List WasmVal} {mem m1 : WasmMem}
    {out : WasmExecOutcome} {f1 f2 : Nat}
    (h1 : wasmStepInst mod f32Op locTys f1 i st locs mem = .ok s1 l1 m1)
    (h2 : wasmStepInst.wasmEvalInsts mod f32Op locTys f2 rest s1 l1 m1 = out)
    (hNe : out ≠ .outOfFuel) :
    wasmStepInst.wasmEvalInsts mod f32Op locTys (max f1 f2 + 1) (i :: rest) st locs mem = out := by
  rw [wasmStepInst.wasmEvalInsts.eq_def]
  dsimp only
  rw [wasmStepInst_mono h1 (by intro hc; cases hc) (Nat.le_max_left f1 f2)]
  exact wasmEvalInsts_mono h2 hNe (Nat.le_max_right f1 f2)

theorem wasmEvalInsts_append_ok {mod : WasmModule} {f32Op : F32ArithOracle} {locTys : List WasmValType}
    {xs ys : List WasmInst} {st locs s1 l1 : List WasmVal} {mem m1 : WasmMem}
    {out : WasmExecOutcome} {f1 f2 : Nat}
    (h1 : wasmStepInst.wasmEvalInsts mod f32Op locTys f1 xs st locs mem = .ok s1 l1 m1)
    (h2 : wasmStepInst.wasmEvalInsts mod f32Op locTys f2 ys s1 l1 m1 = out)
    (hNe : out ≠ .outOfFuel) :
    wasmStepInst.wasmEvalInsts mod f32Op locTys (f1 + f2 + xs.length) (xs ++ ys) st locs mem = out := by
  induction xs generalizing st locs mem f1 with
  | nil =>
    rw [wasmEvalInsts_nil] at h1
    injection h1 with hs hl hm
    subst hs; subst hl; subst hm
    exact wasmEvalInsts_mono h2 hNe (by simp)
  | cons a tl ih =>
    cases f1 with
    | zero => rw [wasmStepInst.wasmEvalInsts.eq_def] at h1; cases h1
    | succ f1' =>
      rw [wasmStepInst.wasmEvalInsts.eq_def] at h1
      dsimp only at h1
      cases hS : wasmStepInst mod f32Op locTys f1' a st locs mem with
      | ok sa la ma =>
        rw [hS] at h1
        have hTail := ih h1
        have hEqFuel : f1' + 1 + f2 + (a :: tl).length = (f1' + f2 + tl.length + 1) + 1 := by
          simp only [List.length_cons]; omega
        rw [List.cons_append, hEqFuel, wasmStepInst.wasmEvalInsts.eq_def]
        dsimp only
        rw [wasmStepInst_mono hS (by intro hc; cases hc) (by omega)]
        exact wasmEvalInsts_mono hTail hNe (by omega)
      | br _ _ _ _ | ret _ _ | trap | outOfFuel => rw [hS] at h1; cases h1

theorem wasmEvalInsts_append_ret {mod : WasmModule} {f32Op : F32ArithOracle} {locTys : List WasmValType}
    {xs ys : List WasmInst} {st locs s1 : List WasmVal} {mem m1 : WasmMem} {f1 : Nat}
    (h1 : wasmStepInst.wasmEvalInsts mod f32Op locTys f1 xs st locs mem = .ret s1 m1) :
    wasmStepInst.wasmEvalInsts mod f32Op locTys f1 (xs ++ ys) st locs mem = .ret s1 m1 := by
  induction xs generalizing st locs mem f1 with
  | nil => rw [wasmEvalInsts_nil] at h1; cases h1
  | cons a tl ih =>
    cases f1 with
    | zero => rw [wasmStepInst.wasmEvalInsts.eq_def] at h1; cases h1
    | succ f1' =>
      rw [wasmStepInst.wasmEvalInsts.eq_def] at h1
      rw [List.cons_append, wasmStepInst.wasmEvalInsts.eq_def]
      dsimp only at h1 ⊢
      cases hS : wasmStepInst mod f32Op locTys f1' a st locs mem with
      | ok sa la ma => rw [hS] at h1; exact ih h1
      | ret sr mr => rw [hS] at h1; exact h1
      | br _ _ _ _ | trap | outOfFuel => rw [hS] at h1; cases h1

theorem wasmEvalInsts_append_br {mod : WasmModule} {f32Op : F32ArithOracle} {locTys : List WasmValType}
    {xs ys : List WasmInst} {st locs s1 l1 : List WasmVal} {mem m1 : WasmMem} {d f1 : Nat}
    (h1 : wasmStepInst.wasmEvalInsts mod f32Op locTys f1 xs st locs mem = .br d s1 l1 m1) :
    wasmStepInst.wasmEvalInsts mod f32Op locTys f1 (xs ++ ys) st locs mem = .br d s1 l1 m1 := by
  induction xs generalizing st locs mem f1 with
  | nil => rw [wasmEvalInsts_nil] at h1; cases h1
  | cons a tl ih =>
    cases f1 with
    | zero => rw [wasmStepInst.wasmEvalInsts.eq_def] at h1; cases h1
    | succ f1' =>
      rw [wasmStepInst.wasmEvalInsts.eq_def] at h1
      rw [List.cons_append, wasmStepInst.wasmEvalInsts.eq_def]
      dsimp only at h1 ⊢
      cases hS : wasmStepInst mod f32Op locTys f1' a st locs mem with
      | ok sa la ma => rw [hS] at h1; exact ih h1
      | br db sb lb mb => rw [hS] at h1; exact h1
      | ret _ _ | trap | outOfFuel => rw [hS] at h1; cases h1

-- ============================================================================
-- Section 3: Clause 5 — Exhaustive `2^64` `deck_phase_div_s32` / `rem_s32`
-- ============================================================================

private theorem bv32_ofInt_min : BitVec.ofInt 32 (-2147483648) = 0x80000000#32 := rfl
private theorem bv32_ofInt_neg1 : BitVec.ofInt 32 (-1) = 0xFFFFFFFF#32 := rfl
private theorem bv32_ofInt_0 : BitVec.ofInt 32 0 = 0#32 := rfl

theorem deck_phase_div_s32_body (a b : BitVec 32) (mem : WasmMem) (f32Op : F32ArithOracle) :
    wasmStepInst.wasmEvalInsts deckWasmAst f32Op [.i32, .i32] 20 deckPhaseDivS32Func.body
      [] [.vI32 a, .vI32 b] mem =
      .ok [.vI32 (trapFreeDivS32 a b)] [.vI32 a, .vI32 b] mem := by
  unfold deckPhaseDivS32Func trapFreeDivS32
  cases hb0 : (b == 0#32) with
  | true =>
    simp [wasmStepInst.wasmEvalInsts, wasmStepInst, popI32, checkBlockExitExact, WasmVal.valType,
      wasmValType_beq_self, hb0]
  | false =>
    cases ha : (a == 0x80000000#32) with
    | true =>
      cases hb1 : (b == 0xFFFFFFFF#32) with
      | true =>
        simp [wasmStepInst.wasmEvalInsts, wasmStepInst, popI32, checkBlockExitExact, WasmVal.valType,
          wasmValType_beq_self, hb0, ha, hb1, bv32_ofInt_min, bv32_ofInt_neg1]
      | false =>
        simp [wasmStepInst.wasmEvalInsts, wasmStepInst, popI32, checkBlockExitExact, WasmVal.valType,
          wasmValType_beq_self, hb0, ha, hb1, bv32_ofInt_min, bv32_ofInt_neg1]
    | false =>
      simp [wasmStepInst.wasmEvalInsts, wasmStepInst, popI32, checkBlockExitExact, WasmVal.valType,
        wasmValType_beq_self, hb0, ha, bv32_ofInt_min, bv32_ofInt_neg1]

theorem deck_phase_rem_s32_body (a b : BitVec 32) (mem : WasmMem) (f32Op : F32ArithOracle) :
    wasmStepInst.wasmEvalInsts deckWasmAst f32Op [.i32, .i32] 20 deckPhaseRemS32Func.body
      [] [.vI32 a, .vI32 b] mem =
      .ok [.vI32 (trapFreeRemS32 a b)] [.vI32 a, .vI32 b] mem := by
  unfold deckPhaseRemS32Func trapFreeRemS32
  cases hb0 : (b == 0#32) with
  | true =>
    simp [wasmStepInst.wasmEvalInsts, wasmStepInst, popI32, checkBlockExitExact, WasmVal.valType,
      wasmValType_beq_self, hb0]
  | false =>
    cases ha : (a == 0x80000000#32) with
    | true =>
      cases hb1 : (b == 0xFFFFFFFF#32) with
      | true =>
        simp [wasmStepInst.wasmEvalInsts, wasmStepInst, popI32, checkBlockExitExact, WasmVal.valType,
          wasmValType_beq_self, hb0, ha, hb1, bv32_ofInt_min, bv32_ofInt_neg1]
      | false =>
        simp [wasmStepInst.wasmEvalInsts, wasmStepInst, popI32, checkBlockExitExact, WasmVal.valType,
          wasmValType_beq_self, hb0, ha, hb1, bv32_ofInt_min, bv32_ofInt_neg1]
    | false =>
      simp [wasmStepInst.wasmEvalInsts, wasmStepInst, popI32, checkBlockExitExact, WasmVal.valType,
        wasmValType_beq_self, hb0, ha, bv32_ofInt_min, bv32_ofInt_neg1]

theorem clause5_phaseDivRemExact :
    ∀ (a b : BitVec 32) (mem : WasmMem),
      mem.pages = 16 →
      ∃ fuel,
        evalWasmBytesCall runtimeWasmEmitterImpl.deckWasmBytes "deck_phase_div_s32" [.vI32 a, .vI32 b] mem fuel =
          .ok [.vI32 (trapFreeDivS32 a b)] mem ∧
        evalWasmBytesCall runtimeWasmEmitterImpl.deckWasmBytes "deck_phase_rem_s32" [.vI32 a, .vI32 b] mem fuel =
          .ok [.vI32 (trapFreeRemS32 a b)] mem := by
  intro a b mem _
  refine ⟨20, ?_, ?_⟩
  · change evalWasmBytesCall emitDeckWasmBytes "deck_phase_div_s32" [.vI32 a, .vI32 b] mem 20 = _
    rw [evalWasmBytesCall_deck]
    unfold evalWasmCall
    have hExp : findExportFunc deckWasmAst "deck_phase_div_s32" = some 8 := by decide
    rw [hExp]
    have hFn : deckWasmAst.funcs[8]? = some deckPhaseDivS32Func := rfl
    have hFt : deckWasmAst.types[deckPhaseDivS32Func.typeIdx]? = some { params := [.i32, .i32], results := [.i32] } := rfl
    simp only [hFn, hFt, checkValTypes, WasmVal.valType, wasmValType_beq_self, Bool.and_true,
      Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    have hLT : [.i32, .i32] ++ deckPhaseDivS32Func.locals = [.i32, .i32] := rfl
    have hLs : [.vI32 a, .vI32 b] ++ deckPhaseDivS32Func.locals.map WasmValType.zeroVal = [.vI32 a, .vI32 b] := rfl
    rw [hLT, hLs, deck_phase_div_s32_body a b mem defaultF32Oracle]
    rfl
  · change evalWasmBytesCall emitDeckWasmBytes "deck_phase_rem_s32" [.vI32 a, .vI32 b] mem 20 = _
    rw [evalWasmBytesCall_deck]
    unfold evalWasmCall
    have hExp : findExportFunc deckWasmAst "deck_phase_rem_s32" = some 9 := by decide
    rw [hExp]
    have hFn : deckWasmAst.funcs[9]? = some deckPhaseRemS32Func := rfl
    have hFt : deckWasmAst.types[deckPhaseRemS32Func.typeIdx]? = some { params := [.i32, .i32], results := [.i32] } := rfl
    simp only [hFn, hFt, checkValTypes, WasmVal.valType, wasmValType_beq_self, Bool.and_true,
      Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    have hLT : [.i32, .i32] ++ deckPhaseRemS32Func.locals = [.i32, .i32] := rfl
    have hLs : [.vI32 a, .vI32 b] ++ deckPhaseRemS32Func.locals.map WasmValType.zeroVal = [.vI32 a, .vI32 b] := rfl
    rw [hLT, hLs, deck_phase_rem_s32_body a b mem defaultF32Oracle]
    rfl

-- ============================================================================
-- Section 4: Clause 10 — Exact `deck_flux_eval_op` Refinement & NaN-Freedom
-- ============================================================================

theorem wasmSanitizeF32_finite_and_no_negzero (x : BitVec 32) :
    isF32Finite (wasmSanitizeF32 x) = true ∧ wasmSanitizeF32 x ≠ 0x80000000#32 := by
  unfold wasmSanitizeF32
  dsimp only
  cases hBad : (decide (x &&& 0x7FFFFFFF#32 ≥ 0x7F800000#32) || (x &&& 0x7FFFFFFF#32 == 0#32)) with
  | true =>
    simp only [↓reduceIte]
    exact ⟨rfl, by decide⟩
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not, beq_eq_false_iff_ne] at hBad
    rcases hBad with ⟨hLt, hNe0⟩
    constructor
    · unfold isF32Finite
      rw [bne_iff_ne]
      intro hInf
      have hNat1 : ((x >>> 23) &&& 0xFF#32).toNat = 255 := by rw [hInf]; rfl
      have hDiv : (x.toNat / 2 ^ 23) % 256 = 255 := by
        have hEq : ((x >>> 23) &&& 0xFF#32).toNat = (x.toNat / 2 ^ 23) % 256 := by
          rw [BitVec.toNat_and, BitVec.toNat_ushiftRight]
          have h255 : (0xFF#32).toNat = 2 ^ 8 - 1 := rfl
          rw [h255, Nat.and_two_pow_sub_one_eq_mod, Nat.shiftRight_eq_div_pow]
        rw [← hEq, hNat1]
      have hAbsNat : (x &&& 0x7FFFFFFF#32).toNat = x.toNat % 2 ^ 31 := by
        rw [BitVec.toNat_and]
        have hM : (0x7FFFFFFF#32).toNat = 2 ^ 31 - 1 := rfl
        rw [hM, Nat.and_two_pow_sub_one_eq_mod]
      have hXlt : x.toNat < 2 ^ 32 := x.isLt
      have hGe : (0x7F800000#32).toNat ≤ (x &&& 0x7FFFFFFF#32).toNat := by
        rw [hAbsNat]
        have hC : (0x7F800000#32).toNat = 255 * 2 ^ 23 := rfl
        rw [hC]
        omega
      exact hLt (BitVec.le_def.mpr hGe)
    · intro hEq
      subst hEq
      exact hNe0 rfl

private theorem deck_flux_eval_sanitize (raw : BitVec 32) (a b opCode : BitVec 32)
    (mem : WasmMem) (f32Op : F32ArithOracle) :
    wasmStepInst.wasmEvalInsts deckWasmAst f32Op [.f32, .f32, .i32, .f32, .i32] 16
      [ .localTee 3,
        .i32ReinterpretF32, .i32Const 0x7FFFFFFF, .i32And, .localTee 4,
        .i32Const 0x7F800000, .i32GeU,
        .localGet 4, .i32Eqz, .i32Or,
        .ifElse (.val .f32) [.f32Const 0#32] [.localGet 3] ]
      [.vF32 raw] [.vF32 a, .vF32 b, .vI32 opCode, .vF32 0#32, .vI32 0#32] mem =
      .ok [.vF32 (wasmSanitizeF32 raw)]
          [.vF32 a, .vF32 b, .vI32 opCode, .vF32 raw, .vI32 (raw &&& 0x7FFFFFFF#32)] mem := by
  unfold wasmSanitizeF32
  cases hGe : decide (0x7F800000#32 ≤ raw &&& 0x7FFFFFFF#32) with
  | true =>
    have hGe' : (0x7F800000#32 ≤ raw &&& 0x7FFFFFFF#32) := of_decide_eq_true hGe
    cases hZ : (raw &&& 0x7FFFFFFF#32 == 0#32) with
    | true =>
      simp [wasmStepInst.wasmEvalInsts, wasmStepInst, popI32, popF32,
        checkBlockExitExact, hGe', hZ, WasmVal.valType, wasmValType_beq_self]
    | false =>
      simp [wasmStepInst.wasmEvalInsts, wasmStepInst, popI32, popF32,
        checkBlockExitExact, hGe', hZ, WasmVal.valType, wasmValType_beq_self]
  | false =>
    have hGe' : ¬(0x7F800000#32 ≤ raw &&& 0x7FFFFFFF#32) := of_decide_eq_false hGe
    cases hZ : (raw &&& 0x7FFFFFFF#32 == 0#32) with
    | true =>
      simp [wasmStepInst.wasmEvalInsts, wasmStepInst, popI32, popF32,
        checkBlockExitExact, hGe', hZ, WasmVal.valType, wasmValType_beq_self]
    | false =>
      simp [wasmStepInst.wasmEvalInsts, wasmStepInst, popI32, popF32,
        checkBlockExitExact, hGe', hZ, WasmVal.valType, wasmValType_beq_self]

private theorem deck_flux_eval_dispatch (a b opCode : BitVec 32) (mem : WasmMem) (f32Op : F32ArithOracle) :
    let raw : BitVec 32 :=
      if opCode == 1#32 then f32Op .add a b
      else if opCode == 2#32 then f32Op .sub a b
      else if opCode == 3#32 then f32Op .mul a b
      else if opCode == 4#32 then if f32EqBits b 0#32 then 0#32 else f32Op .div a b
      else if opCode == 6#32 then if f32LtBits a b then a else b
      else if opCode == 7#32 then if f32GtBits a b then a else b
      else if opCode == 8#32 then f32AbsBits a
      else if opCode == 9#32 then f32NegBits a
      else if opCode == 10#32 then f32Op .sqrt (if f32GtBits a 0#32 then a else 0#32) 0#32
      else a
    wasmStepInst.wasmEvalInsts deckWasmAst f32Op [.f32, .f32, .i32, .f32, .i32] 72
      (deckFluxEvalOpFunc.body.take 4) [] [.vF32 a, .vF32 b, .vI32 opCode, .vF32 0#32, .vI32 0#32] mem =
      .ok [.vF32 raw] [.vF32 a, .vF32 b, .vI32 opCode, .vF32 0#32, .vI32 0#32] mem := by
  dsimp only [deckFluxEvalOpFunc, List.take]
  cases h1 : (opCode == 1#32) with
  | true =>
    simp [h1, wasmStepInst.wasmEvalInsts, wasmStepInst, popI32, popF32, checkBlockExitExact, WasmVal.valType, wasmValType_beq_self]
  | false =>
    cases h2 : (opCode == 2#32) with
    | true =>
      simp [h1, h2, wasmStepInst.wasmEvalInsts, wasmStepInst, popI32, popF32, checkBlockExitExact, WasmVal.valType, wasmValType_beq_self]
    | false =>
      cases h3 : (opCode == 3#32) with
      | true =>
        simp [h1, h2, h3, wasmStepInst.wasmEvalInsts, wasmStepInst, popI32, popF32, checkBlockExitExact, WasmVal.valType, wasmValType_beq_self]
      | false =>
        cases h4 : (opCode == 4#32) with
        | true =>
          cases hB0 : f32EqBits b 0#32 <;>
            simp [h1, h2, h3, h4, hB0, wasmStepInst.wasmEvalInsts, wasmStepInst,
              popI32, popF32, checkBlockExitExact, WasmVal.valType, wasmValType_beq_self]
        | false =>
          cases h6 : (opCode == 6#32) with
          | true =>
            cases hLt : f32LtBits a b <;>
              simp [h1, h2, h3, h4, h6, hLt, wasmStepInst.wasmEvalInsts, wasmStepInst,
                popI32, popF32, checkBlockExitExact, WasmVal.valType, wasmValType_beq_self]
          | false =>
            cases h7 : (opCode == 7#32) with
            | true =>
              cases hGt : f32GtBits a b <;>
                simp [h1, h2, h3, h4, h6, h7, hGt, wasmStepInst.wasmEvalInsts, wasmStepInst,
                  popI32, popF32, checkBlockExitExact, WasmVal.valType, wasmValType_beq_self]
            | false =>
              cases h8 : (opCode == 8#32) with
              | true =>
                simp [h1, h2, h3, h4, h6, h7, h8, wasmStepInst.wasmEvalInsts, wasmStepInst,
                  popI32, popF32, checkBlockExitExact, WasmVal.valType, wasmValType_beq_self]
              | false =>
                cases h9 : (opCode == 9#32) with
                | true =>
                  simp [h1, h2, h3, h4, h6, h7, h8, h9, wasmStepInst.wasmEvalInsts, wasmStepInst,
                    popI32, popF32, checkBlockExitExact, WasmVal.valType, wasmValType_beq_self]
                | false =>
                  cases h10 : (opCode == 10#32) with
                  | true =>
                    cases hGt0 : f32GtBits a 0#32 <;>
                      simp [h1, h2, h3, h4, h6, h7, h8, h9, h10, hGt0,
                        wasmStepInst.wasmEvalInsts, wasmStepInst,
                        popI32, popF32, checkBlockExitExact, WasmVal.valType, wasmValType_beq_self]
                  | false =>
                    simp [h1, h2, h3, h4, h6, h7, h8, h9, h10,
                      wasmStepInst.wasmEvalInsts, wasmStepInst,
                      popI32, checkBlockExitExact, WasmVal.valType, wasmValType_beq_self]

theorem clause10_fluxEvalOpExact :
    ∀ (a b opCode : BitVec 32) (f32Op : F32ArithOracle) (mem : WasmMem),
      mem.pages = 16 →
      ∃ fuel,
        evalWasmBytesCall runtimeWasmEmitterImpl.deckWasmBytes "deck_flux_eval_op"
          [.vF32 a, .vF32 b, .vI32 opCode] mem fuel f32Op =
          .ok [.vF32 (specFluxEvalOp f32Op a b opCode)] mem ∧
        isF32Finite (specFluxEvalOp f32Op a b opCode) = true ∧
        specFluxEvalOp f32Op a b opCode ≠ 0x80000000#32 := by
  intro a b opCode f32Op mem _
  refine ⟨96, ?_, wasmSanitizeF32_finite_and_no_negzero _⟩
  change evalWasmBytesCall emitDeckWasmBytes "deck_flux_eval_op"
    [.vF32 a, .vF32 b, .vI32 opCode] mem 96 f32Op = _
  rw [evalWasmBytesCall_deck "deck_flux_eval_op" _ _ _ f32Op]
  unfold evalWasmCall
  have hExp : findExportFunc deckWasmAst "deck_flux_eval_op" = some 10 := by decide
  rw [hExp]
  have hFn : deckWasmAst.funcs[10]? = some deckFluxEvalOpFunc := rfl
  have hFt : deckWasmAst.types[deckFluxEvalOpFunc.typeIdx]? =
      some { params := [.f32, .f32, .i32], results := [.f32] } := rfl
  simp only [hFn, hFt, checkValTypes, WasmVal.valType, wasmValType_beq_self, Bool.and_true,
    Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  have hSplit : deckFluxEvalOpFunc.body =
      deckFluxEvalOpFunc.body.take 4 ++
      [ .localTee 3,
        .i32ReinterpretF32, .i32Const 0x7FFFFFFF, .i32And, .localTee 4,
        .i32Const 0x7F800000, .i32GeU,
        .localGet 4, .i32Eqz, .i32Or,
        .ifElse (.val .f32) [.f32Const 0#32] [.localGet 3] ] := rfl
  have hBody : wasmStepInst.wasmEvalInsts deckWasmAst f32Op [.f32, .f32, .i32, .f32, .i32] 96
      deckFluxEvalOpFunc.body [] [.vF32 a, .vF32 b, .vI32 opCode, .vF32 0#32, .vI32 0#32] mem =
      .ok [.vF32 (specFluxEvalOp f32Op a b opCode)]
          [.vF32 a, .vF32 b, .vI32 opCode,
           .vF32 (if opCode == 1#32 then f32Op .add a b
                  else if opCode == 2#32 then f32Op .sub a b
                  else if opCode == 3#32 then f32Op .mul a b
                  else if opCode == 4#32 then if f32EqBits b 0#32 then 0#32 else f32Op .div a b
                  else if opCode == 6#32 then if f32LtBits a b then a else b
                  else if opCode == 7#32 then if f32GtBits a b then a else b
                  else if opCode == 8#32 then f32AbsBits a
                  else if opCode == 9#32 then f32NegBits a
                  else if opCode == 10#32 then f32Op .sqrt (if f32GtBits a 0#32 then a else 0#32) 0#32
                  else a),
           .vI32 ((if opCode == 1#32 then f32Op .add a b
                   else if opCode == 2#32 then f32Op .sub a b
                   else if opCode == 3#32 then f32Op .mul a b
                   else if opCode == 4#32 then if f32EqBits b 0#32 then 0#32 else f32Op .div a b
                   else if opCode == 6#32 then if f32LtBits a b then a else b
                   else if opCode == 7#32 then if f32GtBits a b then a else b
                   else if opCode == 8#32 then f32AbsBits a
                   else if opCode == 9#32 then f32NegBits a
                   else if opCode == 10#32 then f32Op .sqrt (if f32GtBits a 0#32 then a else 0#32) 0#32
                   else a) &&& 0x7FFFFFFF#32)] mem := by
    rw [hSplit]
    have hApp := wasmEvalInsts_append_ok
      (deck_flux_eval_dispatch a b opCode mem f32Op)
      (deck_flux_eval_sanitize _ a b opCode mem f32Op)
      (by intro hc; cases hc)
    exact wasmEvalInsts_mono hApp (by intro hc; cases hc) (by decide)
  have hLocTys : [.f32, .f32, .i32] ++ deckFluxEvalOpFunc.locals = [.f32, .f32, .i32, .f32, .i32] := rfl
  have hLocs : [.vF32 a, .vF32 b, .vI32 opCode] ++ deckFluxEvalOpFunc.locals.map WasmValType.zeroVal =
      [.vF32 a, .vF32 b, .vI32 opCode, .vF32 0#32, .vI32 0#32] := rfl
  rw [hLocTys, hLocs, hBody]
  rfl

-- ============================================================================
-- Section 5: Clause 11 — `modal16.wasm` `clamp_sample` & `modal16_render`
-- ============================================================================

theorem clampAudioSampleF32_finite (bits : BitVec 32) :
    isF32Finite (clampAudioSampleF32 bits) = true := by
  unfold clampAudioSampleF32
  dsimp only
  cases hBad : (decide (bits &&& 0x7FFFFFFF#32 ≥ 0x7F800000#32) || (bits &&& 0x7FFFFFFF#32 == 0#32)) with
  | true => simp only [↓reduceIte]; rfl
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    cases hGt : f32GtBits bits 0x3F800000#32 with
    | true => simp only [↓reduceIte]; rfl
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      cases hLt : f32LtBits bits 0xBF800000#32 with
      | true => simp only [↓reduceIte]; rfl
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        have hSan := (wasmSanitizeF32_finite_and_no_negzero bits).1
        unfold wasmSanitizeF32 at hSan
        dsimp only at hSan
        rw [hBad] at hSan
        simpa using hSan

theorem modal16_clamp_body (bits : BitVec 32) (mem : WasmMem) (f32Op : F32ArithOracle) :
    wasmStepInst.wasmEvalInsts modal16WasmAst f32Op [.f32, .i32] 24
      (modal16WasmAst.funcs[0]'(by decide)).body [] [.vF32 bits, .vI32 0#32] mem =
      .ok [.vF32 (clampAudioSampleF32 bits)] [.vF32 bits, .vI32 (bits &&& 0x7FFFFFFF#32)] mem := by
  have hBodyEq : (modal16WasmAst.funcs[0]'(by decide)).body = [
      .localGet 0, .i32ReinterpretF32, .i32Const 0x7FFFFFFF, .i32And, .localTee 1,
      .i32Const 0x7F800000, .i32GeU,
      .localGet 1, .i32Eqz, .i32Or,
      .ifElse (.val .f32) [.f32Const 0#32] [
        .localGet 0, .f32Const 0x3F800000#32, .f32Gt,
        .ifElse (.val .f32) [.f32Const 0x3F800000#32] [
          .localGet 0, .f32Const 0xBF800000#32, .f32Lt,
          .ifElse (.val .f32) [.f32Const 0xBF800000#32] [.localGet 0]
        ]
      ]
    ] := rfl
  rw [hBodyEq]
  unfold clampAudioSampleF32
  dsimp only
  cases hGe : decide (0x7F800000#32 ≤ bits &&& 0x7FFFFFFF#32) with
  | true =>
    have hGe' : 0x7F800000#32 ≤ bits &&& 0x7FFFFFFF#32 := of_decide_eq_true hGe
    cases hZ : (bits &&& 0x7FFFFFFF#32 == 0#32) <;>
      simp [wasmStepInst.wasmEvalInsts, wasmStepInst, popI32, popF32,
        checkBlockExitExact, hGe', hZ, WasmVal.valType, wasmValType_beq_self]
  | false =>
    have hGe' : ¬(0x7F800000#32 ≤ bits &&& 0x7FFFFFFF#32) := of_decide_eq_false hGe
    cases hZ : (bits &&& 0x7FFFFFFF#32 == 0#32) with
    | true =>
      simp [wasmStepInst.wasmEvalInsts, wasmStepInst, popI32, popF32,
        checkBlockExitExact, hGe', hZ, WasmVal.valType, wasmValType_beq_self]
    | false =>
      cases hGt : f32GtBits bits 0x3F800000#32 with
      | true =>
        simp [wasmStepInst.wasmEvalInsts, wasmStepInst, popI32, popF32,
          checkBlockExitExact, hGe', hZ, hGt, WasmVal.valType, wasmValType_beq_self]
      | false =>
        cases hLt : f32LtBits bits 0xBF800000#32 <;>
          simp [wasmStepInst.wasmEvalInsts, wasmStepInst, popI32, popF32,
            checkBlockExitExact, hGe', hZ, hGt, hLt, WasmVal.valType, wasmValType_beq_self]

private theorem masked_slot_bound (x : BitVec 32) :
    (x &&& 0xFFFC#32).toNat + 4 ≤ 65536 := by
  have hAnd : (x &&& 0xFFFC#32).toNat ≤ (0xFFFC#32).toNat := by
    rw [BitVec.toNat_and]
    exact Nat.and_le_right
  have hC : (0xFFFC#32).toNat = 65532 := rfl
  omega

private theorem masked_slot_step_disjoint (ptr : BitVec 32) (d : Nat) (hD : d = 4 ∨ d = 8 ∨ d = 12) :
    let a := (ptr &&& 0xFFFC#32).toNat
    let b := ((ptr + BitVec.ofNat 32 d) &&& 0xFFFC#32).toNat
    a + 4 ≤ b ∨ b + 4 ≤ a := by
  dsimp only
  have hMod : ∀ y : BitVec 32, (y &&& 0xFFFC#32).toNat = ((y.toNat % 65536) / 4) * 4 := by
    intro y
    have h1 : (y &&& 0xFFFC#32).toNat = y.toNat &&& 65532 := by
      rw [BitVec.toNat_and]; rfl
    rw [h1]
    have h2 : y.toNat &&& 65532 = (y.toNat % 65536) &&& 65532 := by
      apply Nat.eq_of_testBit_eq; intro i
      simp only [Nat.testBit_and]
      by_cases hi : i < 16
      · have hModTb : Nat.testBit (y.toNat % 65536) i = Nat.testBit y.toNat i := by
          have hP : (65536 : Nat) = 2 ^ 16 := rfl
          rw [hP, Nat.testBit_mod_two_pow]; simp [hi]
        rw [hModTb]
      · have hZero : Nat.testBit 65532 i = false := Nat.testBit_lt_two_pow (by
          have : 2 ^ 16 ≤ 2 ^ i := Nat.pow_le_pow_right (by omega) (by omega); omega)
        simp [hZero]
    rw [h2]
    have h3 : ∀ n < 65536, n &&& 65532 = (n / 4) * 4 := by
      intro n hn
      apply Nat.eq_of_testBit_eq; intro i
      simp only [Nat.testBit_and]
      by_cases h0 : i = 0
      · subst h0; simp [Nat.testBit_zero]; omega
      · by_cases h1' : i = 1
        · subst h1'; simp [Nat.testBit_succ, Nat.testBit_zero]; omega
        · by_cases hi : i < 16
          · have hBit : Nat.testBit 65532 i = true := by
              have : i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨
                     i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 := by omega
              rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
            rw [hBit, Bool.and_true]
            have hEq : (n / 4) * 4 = (n >>> 2) <<< 2 := by
              simp [Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
            rw [hEq, Nat.testBit_shiftLeft, Nat.testBit_shiftRight]
            have hGe2 : 2 ≤ i := by omega
            have hAdd : 2 + (i - 2) = i := by omega
            simp [hGe2, hAdd]
          · have hZero1 : Nat.testBit 65532 i = false := Nat.testBit_lt_two_pow (by
              have : 2 ^ 16 ≤ 2 ^ i := Nat.pow_le_pow_right (by omega) (by omega); omega)
            have hZero2 : Nat.testBit ((n / 4) * 4) i = false := Nat.testBit_lt_two_pow (by
              have : 2 ^ 16 ≤ 2 ^ i := Nat.pow_le_pow_right (by omega) (by omega); omega)
            simp [hZero1, hZero2]
    exact h3 _ (Nat.mod_lt _ (by omega))
  rw [hMod ptr, hMod (ptr + BitVec.ofNat 32 d)]
  have hAddMod : (ptr + BitVec.ofNat 32 d).toNat % 65536 = (ptr.toNat % 65536 + d) % 65536 := by
    rw [BitVec.toNat_add]
    have hDlt : d < 2 ^ 32 := by omega
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hDlt]
    have hDiv : 65536 ∣ 2 ^ 32 := ⟨65536, by decide⟩
    rw [Nat.mod_mod_of_dvd _ hDiv]
    omega
  rw [hAddMod]
  omega

private def modal16LoopBody : List WasmInst := [
  .localGet 2, .localGet 1, .i32GeU, .brIf 1,
  .localGet 0, .localGet 2, .i32Const 4, .i32Mul, .i32Add, .i32Const 0xFFFC, .i32And,
  .localGet 3, .call 0, .f32Store 2 0,
  .localGet 3, .f32Const 0x3F7EF9DB#32, .f32Mul, .localSet 3,
  .localGet 2, .i32Const 1, .i32Add, .localSet 2,
  .br 0
]

private theorem modal16_loop_exit (ptr count i amp : BitVec 32) (mem : WasmMem) (f32Op : F32ArithOracle)
    (hGe : count ≤ i) :
    wasmStepInst modal16WasmAst f32Op [.i32, .i32, .i32, .f32] 10 (.loop .empty modal16LoopBody)
      [] [.vI32 ptr, .vI32 count, .vI32 i, .vF32 amp] mem =
      .br 0 [] [.vI32 ptr, .vI32 count, .vI32 i, .vF32 amp] mem := by
  simp [modal16LoopBody, wasmStepInst, wasmStepInst.wasmEvalInsts, popI32, hGe]

private theorem modal16_loop_step (ptr count i amp : BitVec 32) (mem m' : WasmMem)
    (f32Op : F32ArithOracle) (hLt : ¬(count ≤ i))
    (hW : wasmWriteU32LE mem (((ptr + i * 4#32) &&& 0xFFFC#32).toNat + 0) (clampAudioSampleF32 amp) = some m') :
    wasmStepInst.wasmEvalInsts modal16WasmAst f32Op [.i32, .i32, .i32, .f32] 80 modal16LoopBody
      [] [.vI32 ptr, .vI32 count, .vI32 i, .vF32 amp] mem =
      .br 0 [] [.vI32 ptr, .vI32 count, .vI32 (i + 1#32), .vF32 (f32Op .mul amp 0x3F7EF9DB#32)] m' := by
  have hSplit : modal16LoopBody =
      [.localGet 2, .localGet 1, .i32GeU, .brIf 1,
       .localGet 0, .localGet 2, .i32Const 4, .i32Mul, .i32Add, .i32Const 0xFFFC, .i32And,
       .localGet 3] ++
      ([.call 0] ++
       [.f32Store 2 0,
        .localGet 3, .f32Const 0x3F7EF9DB#32, .f32Mul, .localSet 3,
        .localGet 2, .i32Const 1, .i32Add, .localSet 2,
        .br 0]) := rfl
  have h1 : wasmStepInst.wasmEvalInsts modal16WasmAst f32Op [.i32, .i32, .i32, .f32] 16
      [.localGet 2, .localGet 1, .i32GeU, .brIf 1,
       .localGet 0, .localGet 2, .i32Const 4, .i32Mul, .i32Add, .i32Const 0xFFFC, .i32And,
       .localGet 3]
      [] [.vI32 ptr, .vI32 count, .vI32 i, .vF32 amp] mem =
      .ok [.vF32 amp, .vI32 ((ptr + i * 4#32) &&& 0xFFFC#32)]
          [.vI32 ptr, .vI32 count, .vI32 i, .vF32 amp] mem := by
    simp [wasmStepInst.wasmEvalInsts, wasmStepInst, popI32, hLt]
  have h2 : wasmStepInst.wasmEvalInsts modal16WasmAst f32Op [.i32, .i32, .i32, .f32] 26
      [.call 0]
      [.vF32 amp, .vI32 ((ptr + i * 4#32) &&& 0xFFFC#32)]
      [.vI32 ptr, .vI32 count, .vI32 i, .vF32 amp] mem =
      .ok [.vF32 (clampAudioSampleF32 amp), .vI32 ((ptr + i * 4#32) &&& 0xFFFC#32)]
          [.vI32 ptr, .vI32 count, .vI32 i, .vF32 amp] mem := by
    rw [wasmStepInst.wasmEvalInsts.eq_def]; dsimp only
    rw [wasmStepInst.eq_def]; dsimp only
    have hFn : modal16WasmAst.funcs[0]? = some (modal16WasmAst.funcs[0]'(by decide)) := rfl
    have hFt : modal16WasmAst.types[(modal16WasmAst.funcs[0]'(by decide)).typeIdx]? =
        some { params := [.f32], results := [.f32] } := rfl
    simp only [hFn, hFt, popArgs, List.length_cons, List.length_nil, List.nil_append,
      checkValTypes, WasmVal.valType, wasmValType_beq_self, Bool.and_true, Bool.not_true,
      Bool.false_eq_true, ↓reduceIte]
    have hLT0 : [.f32] ++ (modal16WasmAst.funcs[0]'(by decide)).locals = [.f32, .i32] := rfl
    have hLs0 : [.vF32 amp] ++ (modal16WasmAst.funcs[0]'(by decide)).locals.map WasmValType.zeroVal =
        [.vF32 amp, .vI32 0#32] := rfl
    have hBody := wasmEvalInsts_mono (modal16_clamp_body amp mem f32Op) (by intro hc; cases hc) (Nat.le_refl 24)
    rw [hLT0, hLs0, hBody]
    rfl
  have h3 : wasmStepInst.wasmEvalInsts modal16WasmAst f32Op [.i32, .i32, .i32, .f32] 16
      [.f32Store 2 0,
       .localGet 3, .f32Const 0x3F7EF9DB#32, .f32Mul, .localSet 3,
       .localGet 2, .i32Const 1, .i32Add, .localSet 2,
       .br 0]
      [.vF32 (clampAudioSampleF32 amp), .vI32 ((ptr + i * 4#32) &&& 0xFFFC#32)]
      [.vI32 ptr, .vI32 count, .vI32 i, .vF32 amp] mem =
      .br 0 [] [.vI32 ptr, .vI32 count, .vI32 (i + 1#32), .vF32 (f32Op .mul amp 0x3F7EF9DB#32)] m' := by
    have hW' : wasmWriteU32LE mem (((ptr + i * 4#32) &&& 0xFFFC#32).toNat) (clampAudioSampleF32 amp) = some m' := by
      simpa using hW
    simp at hW'
    simp [wasmStepInst.wasmEvalInsts, wasmStepInst, popI32, popF32, hW',
      WasmVal.valType, wasmValType_beq_self]
  have h23 := wasmEvalInsts_append_ok h2 h3 (by intro hc; cases hc)
  have hAll := wasmEvalInsts_append_ok h1 h23 (by intro hc; cases hc)
  rw [hSplit]
  exact wasmEvalInsts_mono hAll (by intro hc; cases hc) (by decide)

theorem modal16_render_body_eval (ptr count : BitVec 32) (mem mEnd : WasmMem)
    (f32Op : F32ArithOracle) (fuel : Nat) (ampEnd : BitVec 32)
    (hLoop : wasmStepInst modal16WasmAst f32Op [.i32, .i32, .i32, .f32] fuel (.loop .empty modal16LoopBody)
      [] [.vI32 ptr, .vI32 count, .vI32 0#32, .vF32 0x3E800000#32] mem =
      .br 0 [] [.vI32 ptr, .vI32 count, .vI32 count, .vF32 ampEnd] mEnd) :
    evalWasmBytesCall emitModal16WasmBytes "modal16_render" [.vI32 ptr, .vI32 count] mem (fuel + 20) f32Op =
      .ok [.vI32 count] mEnd := by
  rw [evalWasmBytesCall_modal16 "modal16_render" _ _ _ f32Op]
  unfold evalWasmCall
  have hExp : findExportFunc modal16WasmAst "modal16_render" = some 1 := by decide
  rw [hExp]
  have hFn : modal16WasmAst.funcs[1]? = some (modal16WasmAst.funcs[1]'(by decide)) := rfl
  have hFt : modal16WasmAst.types[(modal16WasmAst.funcs[1]'(by decide)).typeIdx]? =
      some { params := [.i32, .i32], results := [.i32] } := rfl
  simp only [hFn, hFt, checkValTypes, WasmVal.valType, wasmValType_beq_self, Bool.and_true,
    Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  have hPre : wasmStepInst.wasmEvalInsts modal16WasmAst f32Op [.i32, .i32, .i32, .f32] 8
      [.i32Const 0, .localSet 2, .f32Const 0x3E800000#32, .localSet 3]
      [] [.vI32 ptr, .vI32 count, .vI32 0#32, .vF32 0#32] mem =
      .ok [] [.vI32 ptr, .vI32 count, .vI32 0#32, .vF32 0x3E800000#32] mem := by
    simp [wasmStepInst.wasmEvalInsts, wasmStepInst, WasmVal.valType, wasmValType_beq_self]
  have hBlk : wasmStepInst modal16WasmAst f32Op [.i32, .i32, .i32, .f32] (fuel + 2)
      (.block .empty [.loop .empty modal16LoopBody])
      [] [.vI32 ptr, .vI32 count, .vI32 0#32, .vF32 0x3E800000#32] mem =
      .ok [] [.vI32 ptr, .vI32 count, .vI32 count, .vF32 ampEnd] mEnd := by
    rw [wasmStepInst.eq_def]; dsimp only
    rw [wasmStepInst.wasmEvalInsts.eq_def]; dsimp only
    rw [hLoop]; rfl
  have hPost : wasmStepInst.wasmEvalInsts modal16WasmAst f32Op [.i32, .i32, .i32, .f32] (fuel + 4)
      [.block .empty [.loop .empty modal16LoopBody], .localGet 1]
      [] [.vI32 ptr, .vI32 count, .vI32 0#32, .vF32 0x3E800000#32] mem =
      .ok [.vI32 count] [.vI32 ptr, .vI32 count, .vI32 count, .vF32 ampEnd] mEnd := by
    have hGet : wasmStepInst.wasmEvalInsts modal16WasmAst f32Op [.i32, .i32, .i32, .f32] 2
        [.localGet 1] [] [.vI32 ptr, .vI32 count, .vI32 count, .vF32 ampEnd] mEnd =
        .ok [.vI32 count] [.vI32 ptr, .vI32 count, .vI32 count, .vF32 ampEnd] mEnd := by
      simp [wasmStepInst.wasmEvalInsts, wasmStepInst]
    have hC := wasmEvalInsts_cons_ok hBlk hGet (by intro hc; cases hc)
    exact wasmEvalInsts_mono hC (by intro hc; cases hc) (by omega)
  have hAll := wasmEvalInsts_append_ok hPre hPost (by intro hc; cases hc)
  have hMon : wasmStepInst.wasmEvalInsts modal16WasmAst f32Op [.i32, .i32, .i32, .f32] (fuel + 20)
      ([.i32Const 0, .localSet 2, .f32Const 0x3E800000#32, .localSet 3] ++
       [.block .empty [.loop .empty modal16LoopBody], .localGet 1])
      [] [.vI32 ptr, .vI32 count, .vI32 0#32, .vF32 0#32] mem =
      .ok [.vI32 count] [.vI32 ptr, .vI32 count, .vI32 count, .vF32 ampEnd] mEnd :=
    wasmEvalInsts_mono hAll (by intro hc; cases hc) (by simp; omega)
  have hLocTys : [.i32, .i32] ++ (modal16WasmAst.funcs[1]'(by decide)).locals = [.i32, .i32, .i32, .f32] := rfl
  have hLocs : [.vI32 ptr, .vI32 count] ++ (modal16WasmAst.funcs[1]'(by decide)).locals.map WasmValType.zeroVal =
      [.vI32 ptr, .vI32 count, .vI32 0#32, .vF32 0#32] := rfl
  have hBodyEq : (modal16WasmAst.funcs[1]'(by decide)).body =
      [.i32Const 0, .localSet 2, .f32Const 0x3E800000#32, .localSet 3] ++
      [.block .empty [.loop .empty modal16LoopBody], .localGet 1] := rfl
  rw [hLocTys, hLocs, hBodyEq, hMon]
  rfl

private theorem modal16_loop_iter_cons {ptr count i amp ampEnd : BitVec 32} {mem m1 mEnd : WasmMem}
    {f32Op : F32ArithOracle} {fRest : Nat}
    (hLt : ¬(count ≤ i))
    (hW : wasmWriteU32LE mem (((ptr + i * 4#32) &&& 0xFFFC#32).toNat + 0) (clampAudioSampleF32 amp) = some m1)
    (hRest : wasmStepInst modal16WasmAst f32Op [.i32, .i32, .i32, .f32] fRest (.loop .empty modal16LoopBody)
      [] [.vI32 ptr, .vI32 count, .vI32 (i + 1#32), .vF32 (f32Op .mul amp 0x3F7EF9DB#32)] m1 =
      .br 0 [] [.vI32 ptr, .vI32 count, .vI32 count, .vF32 ampEnd] mEnd) :
    wasmStepInst modal16WasmAst f32Op [.i32, .i32, .i32, .f32] (max 80 fRest + 1) (.loop .empty modal16LoopBody)
      [] [.vI32 ptr, .vI32 count, .vI32 i, .vF32 amp] mem =
      .br 0 [] [.vI32 ptr, .vI32 count, .vI32 count, .vF32 ampEnd] mEnd := by
  rw [wasmStepInst.eq_def]; dsimp only
  rw [wasmEvalInsts_mono (modal16_loop_step ptr count i amp mem m1 f32Op hLt hW) (by intro hc; cases hc) (Nat.le_max_left 80 fRest)]
  exact wasmStepInst_mono hRest (by intro hc; cases hc) (Nat.le_max_right 80 fRest)

theorem clause11_modal16ClampAndRender :
    (∀ (bits : BitVec 32) (mem : WasmMem),
      mem.pages = 1 →
      ∃ fuel,
        evalWasmBytesCall runtimeWasmEmitterImpl.modal16WasmBytes "clamp_sample" [.vF32 bits] mem fuel =
          .ok [.vF32 (clampAudioSampleF32 bits)] mem) ∧
    (∀ (f32Op : F32ArithOracle) (ptr : BitVec 32),
      let a0 := (ptr &&& 0xFFFC#32).toNat
      let a1 := ((ptr + 4#32) &&& 0xFFFC#32).toNat
      let a2 := ((ptr + 8#32) &&& 0xFFFC#32).toNat
      let a3 := ((ptr + 12#32) &&& 0xFFFC#32).toNat
      let raw1 := f32Op .mul 0x3E800000#32 0x3F7EF9DB#32
      let raw2 := f32Op .mul raw1 0x3F7EF9DB#32
      let raw3 := f32Op .mul raw2 0x3F7EF9DB#32
      ∃ fuel mN0 mN1 mN2 mDirty mOut2 mOut4 s0 s1 u2 u3,
        wasmWriteU32LE (emptyWasmMem 1) a0 0x7FC00000#32 = some mN0 ∧
        wasmWriteU32LE mN0 a1 0x7FC00000#32 = some mN1 ∧
        wasmWriteU32LE mN1 a2 0x7FC00000#32 = some mN2 ∧
        wasmWriteU32LE mN2 a3 0x7FC00000#32 = some mDirty ∧
        evalWasmBytesCall runtimeWasmEmitterImpl.modal16WasmBytes "modal16_render" [.vI32 ptr, .vI32 0#32] mDirty fuel f32Op =
          .ok [.vI32 0#32] mDirty ∧
        evalWasmBytesCall runtimeWasmEmitterImpl.modal16WasmBytes "modal16_render" [.vI32 ptr, .vI32 2#32] mDirty fuel f32Op =
          .ok [.vI32 2#32] mOut2 ∧
        wasmReadU32LE mOut2 a0 = some s0 ∧ wasmReadU32LE mOut2 a1 = some s1 ∧
        s0 = 0x3E800000#32 ∧ s1 = clampAudioSampleF32 raw1 ∧
        isF32Finite s0 = true ∧ isF32Finite s1 = true ∧
        evalWasmBytesCall runtimeWasmEmitterImpl.modal16WasmBytes "modal16_render" [.vI32 ptr, .vI32 4#32] mDirty fuel f32Op =
          .ok [.vI32 4#32] mOut4 ∧
        wasmReadU32LE mOut4 a2 = some u2 ∧ wasmReadU32LE mOut4 a3 = some u3 ∧
        u2 = clampAudioSampleF32 raw2 ∧ u3 = clampAudioSampleF32 raw3 ∧
        isF32Finite u2 = true ∧ isF32Finite u3 = true) := by
  constructor
  · intro bits mem _
    refine ⟨24, ?_⟩
    change evalWasmBytesCall emitModal16WasmBytes "clamp_sample" [.vF32 bits] mem 24 = _
    rw [evalWasmBytesCall_modal16]
    unfold evalWasmCall
    have hExp : findExportFunc modal16WasmAst "clamp_sample" = some 0 := by decide
    rw [hExp]
    have hFn : modal16WasmAst.funcs[0]? = some (modal16WasmAst.funcs[0]'(by decide)) := rfl
    have hFt : modal16WasmAst.types[(modal16WasmAst.funcs[0]'(by decide)).typeIdx]? =
        some { params := [.f32], results := [.f32] } := rfl
    simp only [hFn, hFt, checkValTypes, WasmVal.valType, wasmValType_beq_self, Bool.and_true,
      Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    have hLocTys : [.f32] ++ (modal16WasmAst.funcs[0]'(by decide)).locals = [.f32, .i32] := rfl
    have hLocs : [.vF32 bits] ++ (modal16WasmAst.funcs[0]'(by decide)).locals.map WasmValType.zeroVal =
        [.vF32 bits, .vI32 0#32] := rfl
    rw [hLocTys, hLocs, modal16_clamp_body bits mem defaultF32Oracle]
    rfl
  · intro f32Op ptr
    let a0 := (ptr &&& 0xFFFC#32).toNat
    let a1 := ((ptr + 4#32) &&& 0xFFFC#32).toNat
    let a2 := ((ptr + 8#32) &&& 0xFFFC#32).toNat
    let a3 := ((ptr + 12#32) &&& 0xFFFC#32).toNat
    let raw1 := f32Op .mul 0x3E800000#32 0x3F7EF9DB#32
    let raw2 := f32Op .mul raw1 0x3F7EF9DB#32
    let raw3 := f32Op .mul raw2 0x3F7EF9DB#32
    have hb0 : a0 + 4 ≤ 65536 := masked_slot_bound ptr
    have hb1 : a1 + 4 ≤ 65536 := masked_slot_bound (ptr + 4#32)
    have hb2 : a2 + 4 ≤ 65536 := masked_slot_bound (ptr + 8#32)
    have hb3 : a3 + 4 ≤ 65536 := masked_slot_bound (ptr + 12#32)
    rcases wasmWriteU32LE_exists (emptyWasmMem 1) a0 0x7FC00000#32 hb0 with ⟨mN0, hmN0⟩
    have hpN0 : mN0.pages = 1 := wasmWriteU32LE_pages hmN0
    rcases wasmWriteU32LE_exists mN0 a1 0x7FC00000#32 (by unfold wasmMemByteSize; rw [hpN0]; omega) with ⟨mN1, hmN1⟩
    have hpN1 : mN1.pages = 1 := (wasmWriteU32LE_pages hmN1).trans hpN0
    rcases wasmWriteU32LE_exists mN1 a2 0x7FC00000#32 (by unfold wasmMemByteSize; rw [hpN1]; omega) with ⟨mN2, hmN2⟩
    have hpN2 : mN2.pages = 1 := (wasmWriteU32LE_pages hmN2).trans hpN1
    rcases wasmWriteU32LE_exists mN2 a3 0x7FC00000#32 (by unfold wasmMemByteSize; rw [hpN2]; omega) with ⟨mDirty, hmDirty⟩
    have hpDirty : mDirty.pages = 1 := (wasmWriteU32LE_pages hmDirty).trans hpN2
    have hClamp0 : clampAudioSampleF32 0x3E800000#32 = 0x3E800000#32 := by decide
    rcases wasmWriteU32LE_exists mDirty a0 0x3E800000#32 (by unfold wasmMemByteSize; rw [hpDirty]; omega) with ⟨mR1, hmR1⟩
    have hpR1 : mR1.pages = 1 := (wasmWriteU32LE_pages hmR1).trans hpDirty
    rcases wasmWriteU32LE_exists mR1 a1 (clampAudioSampleF32 raw1) (by unfold wasmMemByteSize; rw [hpR1]; omega) with ⟨mOut2, hmOut2⟩
    have hpR2 : mOut2.pages = 1 := (wasmWriteU32LE_pages hmOut2).trans hpR1
    rcases wasmWriteU32LE_exists mOut2 a2 (clampAudioSampleF32 raw2) (by unfold wasmMemByteSize; rw [hpR2]; omega) with ⟨mR3, hmR3⟩
    have hpR3 : mR3.pages = 1 := (wasmWriteU32LE_pages hmR3).trans hpR2
    rcases wasmWriteU32LE_exists mR3 a3 (clampAudioSampleF32 raw3) (by unfold wasmMemByteSize; rw [hpR3]; omega) with ⟨mOut4, hmOut4⟩
    have hW0 : wasmWriteU32LE mDirty (((ptr + 0#32 * 4#32) &&& 0xFFFC#32).toNat + 0) (clampAudioSampleF32 0x3E800000#32) = some mR1 := by
      simpa [a0, hClamp0] using hmR1
    have hW1 : wasmWriteU32LE mR1 (((ptr + 1#32 * 4#32) &&& 0xFFFC#32).toNat + 0) (clampAudioSampleF32 raw1) = some mOut2 := by
      simpa [a1] using hmOut2
    have hW2 : wasmWriteU32LE mOut2 (((ptr + 2#32 * 4#32) &&& 0xFFFC#32).toNat + 0) (clampAudioSampleF32 raw2) = some mR3 := by
      simpa [a2] using hmR3
    have hW3 : wasmWriteU32LE mR3 (((ptr + 3#32 * 4#32) &&& 0xFFFC#32).toNat + 0) (clampAudioSampleF32 raw3) = some mOut4 := by
      simpa [a3] using hmOut4
    -- Count = 0
    have hLoop0 := modal16_loop_exit ptr 0#32 0#32 0x3E800000#32 mDirty f32Op (by decide)
    have hRun0 := modal16_render_body_eval ptr 0#32 mDirty mDirty f32Op 10 0x3E800000#32 hLoop0
    -- Count = 2
    have hLoop2_2 := modal16_loop_exit ptr 2#32 2#32 raw2 mOut2 f32Op (by decide)
    have hLoop2_1 := modal16_loop_iter_cons (by decide) hW1 hLoop2_2
    have hLoop2_0 := modal16_loop_iter_cons (by decide) hW0 hLoop2_1
    have hRun2 := modal16_render_body_eval ptr 2#32 mDirty mOut2 f32Op _ raw2 hLoop2_0
    -- Count = 4
    have hLoop4_4 := modal16_loop_exit ptr 4#32 4#32 (f32Op .mul raw3 0x3F7EF9DB#32) mOut4 f32Op (by decide)
    have hLoop4_3 := modal16_loop_iter_cons (by decide) hW3 hLoop4_4
    have hLoop4_2 := modal16_loop_iter_cons (by decide) hW2 hLoop4_3
    have hLoop4_1 := modal16_loop_iter_cons (by decide) hW1 hLoop4_2
    have hLoop4_0 := modal16_loop_iter_cons (by decide) hW0 hLoop4_1
    have hRun4 := modal16_render_body_eval ptr 4#32 mDirty mOut4 f32Op _ (f32Op .mul raw3 0x3F7EF9DB#32) hLoop4_0
    -- Pairwise disjointness for readbacks
    have hDisj01 : a0 + 4 ≤ a1 ∨ a1 + 4 ≤ a0 := masked_slot_step_disjoint ptr 4 (Or.inl rfl)
    have hDisj23 : a2 + 4 ≤ a3 ∨ a3 + 4 ≤ a2 := by
      have h := masked_slot_step_disjoint (ptr + 8#32) 4 (Or.inl rfl)
      have hEq : ptr + 8#32 + 4#32 = ptr + 12#32 := by
        rw [BitVec.add_assoc]; rfl
      simpa [a2, a3, hEq] using h
    have hRead0 : wasmReadU32LE mOut2 a0 = some 0x3E800000#32 := by
      rw [wasmReadU32LE_writeU32LE_disjoint hmOut2 hDisj01]
      exact wasmReadU32LE_writeU32LE_same hmR1
    have hRead1 : wasmReadU32LE mOut2 a1 = some (clampAudioSampleF32 raw1) :=
      wasmReadU32LE_writeU32LE_same hmOut2
    have hRead2 : wasmReadU32LE mOut4 a2 = some (clampAudioSampleF32 raw2) := by
      rw [wasmReadU32LE_writeU32LE_disjoint hmOut4 hDisj23]
      exact wasmReadU32LE_writeU32LE_same hmR3
    have hRead3 : wasmReadU32LE mOut4 a3 = some (clampAudioSampleF32 raw3) :=
      wasmReadU32LE_writeU32LE_same hmOut4
    refine ⟨200, mN0, mN1, mN2, mDirty, mOut2, mOut4, 0x3E800000#32, clampAudioSampleF32 raw1,
            clampAudioSampleF32 raw2, clampAudioSampleF32 raw3,
            hmN0, hmN1, hmN2, hmDirty, ?_, ?_, hRead0, hRead1, rfl, rfl, rfl,
            clampAudioSampleF32_finite raw1, ?_, hRead2, hRead3, rfl, rfl,
            clampAudioSampleF32_finite raw2, clampAudioSampleF32_finite raw3⟩
    · exact evalWasmBytesCall_mono hRun0 (by intro hc; cases hc) (by omega)
    · exact evalWasmBytesCall_mono hRun2 (by intro hc; cases hc) (by omega)
    · exact evalWasmBytesCall_mono hRun4 (by intro hc; cases hc) (by omega)

end Wrela.Proof.WasmSemanticsCore
