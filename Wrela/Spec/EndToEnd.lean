/-
Locked Pure-Kernel Stage E Specification: Single Top-Level Char-to-Bytes End-to-End Refinement
(`Wrela.Spec.EndToEnd`).

Pure-Kernel Tier (zero `Wrela.Impl.*` imports, zero `Lean.*`/`Mathlib.*` imports,
zero `bv_decide`, zero `sorry`, zero custom axioms, zero wildcards on closed enums).

Exploits the hourglass architecture (`WrelaCore` → `PhaseIsa` / `FluxIsa` → `web/deck.wasm` /
`web/deck_*.wgsl`) to compose Stages A, B, 3, C, and D into one unified, non-vacuous
top-level refinement contract `VerifiedEndToEnd` and derived theorem
`wrela_char_to_bytes_refinement`.
-/

import Wrela.Spec.Genesis
import Wrela.Spec.Grammar
import Wrela.Spec.CoreSemantics
import Wrela.Spec.CompilerTV
import Wrela.Spec.LowerRefinement
import Wrela.Spec.WasmSemantics
import Wrela.Spec.WgslSemantics

namespace Wrela.Spec.EndToEnd

open Wrela.Spec.Genesis
open Wrela.Spec.Grammar
open Wrela.Spec.CoreSemantics
open Wrela.Spec.CompilerTV
open Wrela.Spec.LowerRefinement
open Wrela.Spec.WasmSemantics
open Wrela.Spec.WgslSemantics
open Wrela.Spec.DeckWasm
open Wrela.Spec.PhaseIsa
open Wrela.Spec.FluxIsa
open Wrela.Spec.WgslVm

-- ============================================================================
-- Section 1: Pure WASM Linear-Memory Loader & Bit-Exact Core Value Predicate
-- ============================================================================

/-- Extracts little-endian byte `lane ∈ 0..3` from a 32-bit word. -/
def u32ByteLE (v : BitVec 32) (lane : Nat) : UInt8 :=
  UInt8.ofNat ((v >>> (lane * 8)) &&& 0xFF#32).toNat

/-- Extracts little-endian byte `lane ∈ 0..7` from a 64-bit word. -/
def u64ByteLE (v : BitVec 64) (lane : Nat) : UInt8 :=
  UInt8.ofNat ((v >>> (lane * 8)) &&& 0xFF#64).toNat

/-- Total, computable WASM linear-memory loader placing a `PhaseIsa` word stream `words`
    and initial `PhaseExecState` `st` into `SCRATCH` (`0x40000..0x4430B`), preserving every
    byte of `baseMem` outside `[wasmMemPhaseProgBase, wasmMemPhaseStateBase + 12)`. -/
def loadPhaseStateMem (words : List (BitVec 32)) (st : PhaseExecState) (baseMem : WasmMem) : WasmMem :=
  { pages := baseMem.pages
    bytes := fun addr =>
      if wasmMemPhaseProgBase ≤ addr ∧ addr < wasmMemPhaseProgBase + words.length * 4 then
        let off := addr - wasmMemPhaseProgBase
        u32ByteLE (words.getD (off / 4) 0#32) (off % 4)
      else if wasmMemPhaseReg32Base ≤ addr ∧ addr < wasmMemPhaseReg32Base + 256 then
        let off := addr - wasmMemPhaseReg32Base
        u32ByteLE (reg32Get st.regs32 (off / 4)) (off % 4)
      else if wasmMemPhaseReg64Base ≤ addr ∧ addr < wasmMemPhaseReg64Base + 512 then
        let off := addr - wasmMemPhaseReg64Base
        u64ByteLE (reg64Get st.regs64 (off / 8)) (off % 8)
      else if wasmMemPhaseStateBase ≤ addr ∧ addr < wasmMemPhaseStateBase + 4 then
        u32ByteLE (BitVec.ofNat 32 st.pc) (addr - wasmMemPhaseStateBase)
      else if wasmMemPhaseStateBase + 4 ≤ addr ∧ addr < wasmMemPhaseStateBase + 8 then
        u32ByteLE (if st.halted then 1#32 else 0#32) (addr - (wasmMemPhaseStateBase + 4))
      else if wasmMemPhaseStateBase + 8 ≤ addr ∧ addr < wasmMemPhaseStateBase + 12 then
        u32ByteLE (if st.trapped then 1#32 else 0#32) (addr - (wasmMemPhaseStateBase + 8))
      else
        baseMem.bytes addr }

/-- Bit-exact correspondence between final WASM linear memory after `deck_phase_run`
    and a source-level `.wrela` `CoreVal` (`0` wildcards on `CoreVal`). -/
def wasmMemMatchesCoreVal (mem : WasmMem) (v : CoreVal) : Prop :=
  wasmReadU32LE mem (wasmMemPhaseStateBase + 4) = some 1#32 ∧
  wasmReadU32LE mem (wasmMemPhaseStateBase + 8) = some 0#32 ∧
  match v with
  | .vInt n   => wasmReadU64LE mem wasmMemPhaseReg64Base = some (BitVec.ofInt 64 n)
  | .vBool b  => wasmReadU32LE mem wasmMemPhaseReg32Base = some (if b then 1#32 else 0#32)
  | .vF32 raw => wasmReadU32LE mem wasmMemPhaseReg32Base = some raw.toBitVec

/-- Multi-chunk execution of the actual emitted `web/deck.wasm` `"deck_phase_run"` export:
    either a single `.single` call (with any `steps : BitVec 32`), or a non-degenerate
    `.step` chain (`chunk ≠ 0`, `restSteps > 0`) whose step budgets sum to `totalSteps`
    with zero step-count truncation. -/
inductive WasmPhaseRunRel (deckBytes : List UInt8) (progLen : BitVec 32) :
    Nat → WasmMem → BitVec 32 → WasmMem → Prop where
  | single (steps : BitVec 32) (fuel : Nat) (mem0 mem' : WasmMem) (retVal : BitVec 32) :
      evalWasmBytesCall deckBytes "deck_phase_run" [.vI32 progLen, .vI32 steps] mem0 fuel =
        .ok [.vI32 retVal] mem' →
      WasmPhaseRunRel deckBytes progLen steps.toNat mem0 retVal mem'
  | step (chunk : BitVec 32) (restSteps : Nat) (fuel : Nat) (mem0 memMid mem' : WasmMem)
      (retMid retFinal : BitVec 32) :
      chunk ≠ 0#32 →
      restSteps > 0 →
      evalWasmBytesCall deckBytes "deck_phase_run" [.vI32 progLen, .vI32 chunk] mem0 fuel =
        .ok [.vI32 retMid] memMid →
      WasmPhaseRunRel deckBytes progLen restSteps memMid retFinal mem' →
      WasmPhaseRunRel deckBytes progLen (chunk.toNat + restSteps) mem0 retFinal mem'

/-- Initializes Stage D's WGSL `FLUX` VM state (`WgslFluxVmState`) identically to Stage C's
    `initFluxExprStateWith` (loading `env[0..7]` into `regs[0..7]` with arbitrary caller-provided
    `junkRegs` and `junkOuts`). -/
def initWgslFluxStateWith (junkRegs junkOuts env : List Int) : WgslFluxVmState :=
  let st := initFluxExprStateWith junkRegs junkOuts env
  { pc := st.pc, regs := st.regs, outs := st.outs, halted := st.halted, trapped := st.trapped }

/-- Concrete parametric `.wrela` source generator for the `mkAddConstProg "add_k" k` family
    (`1,000,001` distinct valid `.wrela` source programs for `0 ≤ k ≤ 1000000`). -/
def mkAddConstSeg1 : String := "pub fn add_k(x: i64) -> i64 "
def mkAddConstSeg2 : String := "requires 0 <= x && x <= 1000000 "
def mkAddConstSeg3 : String := "ensures 0 <= result "
def mkAddConstSeg4 : String := "{ let y = x + "

def mkAddConstSourceSuffix : String :=
  "; return y; }"

def mkAddConstSource (k : Nat) : String :=
  mkAddConstSeg1 ++ (mkAddConstSeg2 ++ (mkAddConstSeg3 ++ (mkAddConstSeg4 ++ (String.ofList (natToCharsFuel 7 k []) ++ mkAddConstSourceSuffix))))

/-- Token stream for `mkAddConstSource k`. -/
def mkAddConstToks (k : Nat) : List CoreTok :=
  [.kwPub, .kwFn, .ident "add_k", .lparen, .ident "x", .colon, .kwI64, .rparen,
   .arrow, .kwI64,
   .kwRequires, .intLit 0, .ltEq, .ident "x", .andAnd, .ident "x", .ltEq, .intLit 1000000,
   .kwEnsures, .intLit 0, .ltEq, .ident "result",
   .lbrace, .kwLet, .ident "y", .eq, .ident "x", .plus, .intLit (Int.ofNat k), .semi,
   .kwReturn, .ident "y", .semi, .rbrace]

-- ============================================================================
-- Section 2: Pure-Kernel Byte Reassembly & Loader Soundness Lemmas
-- ============================================================================

private theorem bitvec_ofNat_u32ByteLE_toNat (v : BitVec 32) (k : Nat) :
    (BitVec.ofNat 32 (u32ByteLE v k).toNat).toNat = (v.toNat / 2 ^ (k * 8)) % 256 := by
  have hMod : ((v >>> (k * 8)) &&& 0xFF#32).toNat < 256 := by
    rw [BitVec.toNat_and]
    have h255 : (0xFF#32).toNat = 255 := rfl
    rw [h255]
    exact Nat.lt_of_le_of_lt Nat.and_le_right (by decide)
  have hAnd : ((v >>> (k * 8)) &&& 0xFF#32).toNat = (v.toNat / 2 ^ (k * 8)) % 256 := by
    have hEq : ((v >>> (k * 8)) &&& 0xFF#32).toNat = (v >>> (k * 8)).toNat % 256 := by
      have hM : (0xFF#32).toNat = 2 ^ 8 - 1 := rfl
      rw [BitVec.toNat_and, hM, Nat.and_two_pow_sub_one_eq_mod]
    rw [hEq, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  change ((UInt8.ofNat ((v >>> (k * 8)) &&& 0xFF#32).toNat).toNat) % 2 ^ 32 = _
  rw [UInt8.toNat_ofNat', Nat.mod_eq_of_lt hMod, Nat.mod_eq_of_lt (by omega), hAnd]

private theorem bitvec_ofNat_u64ByteLE_toNat (v : BitVec 64) (k : Nat) :
    (BitVec.ofNat 64 (u64ByteLE v k).toNat).toNat = (v.toNat / 2 ^ (k * 8)) % 256 := by
  have hMod : ((v >>> (k * 8)) &&& 0xFF#64).toNat < 256 := by
    rw [BitVec.toNat_and]
    have h255 : (0xFF#64).toNat = 255 := rfl
    rw [h255]
    exact Nat.lt_of_le_of_lt Nat.and_le_right (by decide)
  have hAnd : ((v >>> (k * 8)) &&& 0xFF#64).toNat = (v.toNat / 2 ^ (k * 8)) % 256 := by
    have hEq : ((v >>> (k * 8)) &&& 0xFF#64).toNat = (v >>> (k * 8)).toNat % 256 := by
      have hM : (0xFF#64).toNat = 2 ^ 8 - 1 := rfl
      rw [BitVec.toNat_and, hM, Nat.and_two_pow_sub_one_eq_mod]
    rw [hEq, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  change ((UInt8.ofNat ((v >>> (k * 8)) &&& 0xFF#64).toNat).toNat) % 2 ^ 64 = _
  rw [UInt8.toNat_ofNat', Nat.mod_eq_of_lt hMod, Nat.mod_eq_of_lt (by omega), hAnd]

private theorem u32_reassemble_le (v : BitVec 32) :
    BitVec.ofNat 32 (u32ByteLE v 0).toNat |||
    (BitVec.ofNat 32 (u32ByteLE v 1).toNat <<< 8) |||
    (BitVec.ofNat 32 (u32ByteLE v 2).toNat <<< 16) |||
    (BitVec.ofNat 32 (u32ByteLE v 3).toNat <<< 24) = v := by
  apply BitVec.eq_of_getElem_eq
  intro i hi
  have h0 := bitvec_ofNat_u32ByteLE_toNat v 0
  have h1 := bitvec_ofNat_u32ByteLE_toNat v 1
  have h2 := bitvec_ofNat_u32ByteLE_toNat v 2
  have h3 := bitvec_ofNat_u32ByteLE_toNat v 3
  simp only [BitVec.getElem_or, BitVec.getElem_shiftLeft]
  simp only [BitVec.getElem_eq_testBit_toNat, h0, h1, h2, h3]
  have h8 : (256 : Nat) = 2 ^ 8 := rfl
  rw [h8]
  simp only [Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow]
  by_cases c1 : i < 8
  · simp [c1, show i < 16 by omega, show i < 24 by omega]
  · by_cases c2 : i < 16
    · simp [c1, c2, show i < 24 by omega, show i - 8 < 8 by omega, show i - 8 + 8 = i by omega]
    · by_cases c3 : i < 24
      · simp [c1, c2, c3, show ¬(i - 8 < 8) by omega, show i - 16 < 8 by omega, show i - 16 + 16 = i by omega]
      · simp [c1, c2, c3, show ¬(i - 8 < 8) by omega, show ¬(i - 16 < 8) by omega,
          show i - 24 < 8 by omega, show i - 24 + 24 = i by omega]

private theorem u32ByteLE_truncate_lo (v : BitVec 64) (k : Nat) (hk : k < 4) :
    u32ByteLE (BitVec.truncate 32 v) k = u64ByteLE v k := by
  unfold u32ByteLE u64ByteLE
  apply congrArg UInt8.ofNat
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [BitVec.toNat_and, BitVec.toNat_ushiftRight, BitVec.toNat_setWidth,
    Nat.testBit_and, Nat.testBit_shiftRight]
  by_cases hi : i < 8
  · have h32 : (255#32 : BitVec 32).toNat.testBit i = true := by
      have : (255#32 : BitVec 32).toNat = 255 := rfl
      rw [this]; revert i hi; decide
    have h64 : (255#64 : BitVec 64).toNat.testBit i = true := by
      have : (255#64 : BitVec 64).toNat = 255 := rfl
      rw [this]; revert i hi; decide
    rw [h32, h64, Nat.testBit_mod_two_pow]
    simp [show k * 8 + i < 32 by omega]
  · have h32 : (255#32 : BitVec 32).toNat.testBit i = false := by
      have : (255#32 : BitVec 32).toNat = 255 := rfl
      rw [this]; exact Nat.testBit_lt_two_pow (by
        have hpow : 2 ^ 8 ≤ 2 ^ i := Nat.pow_le_pow_right (by omega) (by omega)
        omega)
    have h64 : (255#64 : BitVec 64).toNat.testBit i = false := by
      have : (255#64 : BitVec 64).toNat = 255 := rfl
      rw [this]; exact Nat.testBit_lt_two_pow (by
        have hpow : 2 ^ 8 ≤ 2 ^ i := Nat.pow_le_pow_right (by omega) (by omega)
        omega)
    rw [h32, h64]
    simp

private theorem u32ByteLE_truncate_hi (v : BitVec 64) (k : Nat) (hk : k < 4) :
    u32ByteLE (BitVec.truncate 32 (v >>> 32)) k = u64ByteLE v (k + 4) := by
  unfold u32ByteLE u64ByteLE
  apply congrArg UInt8.ofNat
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [BitVec.toNat_and, BitVec.toNat_ushiftRight, BitVec.toNat_setWidth,
    Nat.testBit_and, Nat.testBit_shiftRight]
  by_cases hi : i < 8
  · have h32 : (255#32 : BitVec 32).toNat.testBit i = true := by
      have : (255#32 : BitVec 32).toNat = 255 := rfl
      rw [this]; revert i hi; decide
    have h64 : (255#64 : BitVec 64).toNat.testBit i = true := by
      have : (255#64 : BitVec 64).toNat = 255 := rfl
      rw [this]; revert i hi; decide
    rw [h32, h64, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]
    simp [show k * 8 + i < 32 by omega, show 32 + (k * 8 + i) = (k + 4) * 8 + i by omega]
  · have h32 : (255#32 : BitVec 32).toNat.testBit i = false := by
      have : (255#32 : BitVec 32).toNat = 255 := rfl
      rw [this]; exact Nat.testBit_lt_two_pow (by
        have hpow : 2 ^ 8 ≤ 2 ^ i := Nat.pow_le_pow_right (by omega) (by omega)
        omega)
    have h64 : (255#64 : BitVec 64).toNat.testBit i = false := by
      have : (255#64 : BitVec 64).toNat = 255 := rfl
      rw [this]; exact Nat.testBit_lt_two_pow (by
        have hpow : 2 ^ 8 ≤ 2 ^ i := Nat.pow_le_pow_right (by omega) (by omega)
        omega)
    rw [h32, h64]
    simp

private theorem u64_reassemble_two_u32 (v : BitVec 64) :
    (BitVec.zeroExtend 64 (BitVec.truncate 32 v) |||
      BitVec.zeroExtend 64 (BitVec.truncate 32 (v >>> 32)) <<< 32) = v := by
  apply BitVec.eq_of_getElem_eq
  intro i hi
  simp only [BitVec.getElem_or, BitVec.getElem_shiftLeft]
  simp only [BitVec.getElem_eq_testBit_toNat, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight]
  simp only [Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]
  by_cases c : i < 32
  · simp [c, hi]
  · simp [c, hi, show i - 32 < 64 by omega, show i - 32 < 32 by omega, show 32 + (i - 32) = i by omega]

/-- `loadPhaseStateMem` always satisfies `PhaseMemRel` for any valid `words` (`≤ 4096`),
    valid `PhaseExecState` (`pc < 2^32`, `regs32.length = 64`, `regs64.length = 64`),
    and any 16-page `baseMem`. -/
theorem loadPhaseStateMem_satisfies_PhaseMemRel
    (words : List (BitVec 32)) (st : PhaseExecState) (baseMem : WasmMem)
    (hPages : baseMem.pages = 16)
    (hLen : words.length ≤ 4096)
    (hPc : st.pc < 4294967296)
    (hR32 : st.regs32.length = 64)
    (hR64 : st.regs64.length = 64) :
    PhaseMemRel (loadPhaseStateMem words st baseMem) words st := by
  have hRead32 : ∀ (addr : Nat) (v : BitVec 32),
      addr + 4 ≤ 16 * 65536 →
      (∀ k, k < 4 → (loadPhaseStateMem words st baseMem).bytes (addr + k) = u32ByteLE v k) →
      wasmReadU32LE (loadPhaseStateMem words st baseMem) addr = some v := by
    intro addr v hBound hB
    unfold wasmReadU32LE wasmMemByteSize
    have hPg : (loadPhaseStateMem words st baseMem).pages = 16 := hPages
    rw [hPg]
    simp only [hBound, ↓reduceIte]
    have b0 := hB 0 (by omega); simp only [Nat.add_zero] at b0
    rw [b0, hB 1 (by omega), hB 2 (by omega), hB 3 (by omega), u32_reassemble_le]
  have hRead64 : ∀ (addr : Nat) (v : BitVec 64),
      addr + 8 ≤ 16 * 65536 →
      (∀ k, k < 8 → (loadPhaseStateMem words st baseMem).bytes (addr + k) = u64ByteLE v k) →
      wasmReadU64LE (loadPhaseStateMem words st baseMem) addr = some v := by
    intro addr v hBound hB
    unfold wasmReadU64LE
    have hLo : wasmReadU32LE (loadPhaseStateMem words st baseMem) addr = some (BitVec.truncate 32 v) := by
      apply hRead32 addr (BitVec.truncate 32 v) (by omega)
      intro k hk
      rw [hB k (by omega), ← u32ByteLE_truncate_lo v k hk]
    have hHi : wasmReadU32LE (loadPhaseStateMem words st baseMem) (addr + 4) =
        some (BitVec.truncate 32 (v >>> 32)) := by
      apply hRead32 (addr + 4) (BitVec.truncate 32 (v >>> 32)) (by omega)
      intro k hk
      have hB' := hB (k + 4) (by omega)
      rw [show addr + 4 + k = addr + (k + 4) by omega, hB', ← u32ByteLE_truncate_hi v k hk]
    rw [hLo, hHi]
    dsimp only
    rw [u64_reassemble_two_u32]
    unfold wasmMemByteSize
    have hPg : (loadPhaseStateMem words st baseMem).pages = 16 := hPages
    rw [hPg]
    simp only [hBound, ↓reduceIte]
  refine ⟨hPages, hLen, hPc, hR32, hR64, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi
    apply hRead32 (wasmMemPhaseProgBase + i * 4) (words.getD i 0#32)
    · unfold wasmMemPhaseProgBase; omega
    · intro k hk
      unfold loadPhaseStateMem; dsimp only
      have c0 : wasmMemPhaseProgBase ≤ wasmMemPhaseProgBase + i * 4 + k ∧
          wasmMemPhaseProgBase + i * 4 + k < wasmMemPhaseProgBase + words.length * 4 := by omega
      simp only [c0, and_self, ↓reduceIte,
        show (wasmMemPhaseProgBase + i * 4 + k - wasmMemPhaseProgBase) / 4 = i by omega,
        show (wasmMemPhaseProgBase + i * 4 + k - wasmMemPhaseProgBase) % 4 = k by omega]
  · intro r hr
    apply hRead32 (wasmMemPhaseReg32Base + r * 4) (reg32Get st.regs32 r)
    · unfold wasmMemPhaseReg32Base; omega
    · intro k hk
      unfold loadPhaseStateMem; dsimp only
      have nP : ¬(wasmMemPhaseProgBase ≤ wasmMemPhaseReg32Base + r * 4 + k ∧
          wasmMemPhaseReg32Base + r * 4 + k < wasmMemPhaseProgBase + words.length * 4) := by
        unfold wasmMemPhaseProgBase wasmMemPhaseReg32Base; omega
      have c32 : wasmMemPhaseReg32Base ≤ wasmMemPhaseReg32Base + r * 4 + k ∧
          wasmMemPhaseReg32Base + r * 4 + k < wasmMemPhaseReg32Base + 256 := by omega
      simp only [nP, c32, and_self, ↓reduceIte,
        show (wasmMemPhaseReg32Base + r * 4 + k - wasmMemPhaseReg32Base) / 4 = r by omega,
        show (wasmMemPhaseReg32Base + r * 4 + k - wasmMemPhaseReg32Base) % 4 = k by omega]
  · intro r hr
    apply hRead64 (wasmMemPhaseReg64Base + r * 8) (reg64Get st.regs64 r)
    · unfold wasmMemPhaseReg64Base; omega
    · intro k hk
      unfold loadPhaseStateMem; dsimp only
      have nP : ¬(wasmMemPhaseProgBase ≤ wasmMemPhaseReg64Base + r * 8 + k ∧
          wasmMemPhaseReg64Base + r * 8 + k < wasmMemPhaseProgBase + words.length * 4) := by
        unfold wasmMemPhaseProgBase wasmMemPhaseReg64Base; omega
      have n32 : ¬(wasmMemPhaseReg32Base ≤ wasmMemPhaseReg64Base + r * 8 + k ∧
          wasmMemPhaseReg64Base + r * 8 + k < wasmMemPhaseReg32Base + 256) := by
        unfold wasmMemPhaseReg32Base wasmMemPhaseReg64Base; omega
      have c64 : wasmMemPhaseReg64Base ≤ wasmMemPhaseReg64Base + r * 8 + k ∧
          wasmMemPhaseReg64Base + r * 8 + k < wasmMemPhaseReg64Base + 512 := by omega
      simp only [nP, n32, c64, and_self, ↓reduceIte,
        show (wasmMemPhaseReg64Base + r * 8 + k - wasmMemPhaseReg64Base) / 8 = r by omega,
        show (wasmMemPhaseReg64Base + r * 8 + k - wasmMemPhaseReg64Base) % 8 = k by omega]
  · apply hRead32 wasmMemPhaseStateBase (BitVec.ofNat 32 st.pc)
    · unfold wasmMemPhaseStateBase; omega
    · intro k hk
      unfold loadPhaseStateMem; dsimp only
      have nP : ¬(wasmMemPhaseProgBase ≤ wasmMemPhaseStateBase + k ∧
          wasmMemPhaseStateBase + k < wasmMemPhaseProgBase + words.length * 4) := by
        unfold wasmMemPhaseProgBase wasmMemPhaseStateBase; omega
      have n32 : ¬(wasmMemPhaseReg32Base ≤ wasmMemPhaseStateBase + k ∧
          wasmMemPhaseStateBase + k < wasmMemPhaseReg32Base + 256) := by
        unfold wasmMemPhaseReg32Base wasmMemPhaseStateBase; omega
      have n64 : ¬(wasmMemPhaseReg64Base ≤ wasmMemPhaseStateBase + k ∧
          wasmMemPhaseStateBase + k < wasmMemPhaseReg64Base + 512) := by
        unfold wasmMemPhaseReg64Base wasmMemPhaseStateBase; omega
      have cSt : wasmMemPhaseStateBase ≤ wasmMemPhaseStateBase + k ∧
          wasmMemPhaseStateBase + k < wasmMemPhaseStateBase + 4 := by omega
      simp only [nP, n32, n64, cSt, and_self, ↓reduceIte,
        show wasmMemPhaseStateBase + k - wasmMemPhaseStateBase = k by omega]
  · apply hRead32 (wasmMemPhaseStateBase + 4) (if st.halted then 1#32 else 0#32)
    · unfold wasmMemPhaseStateBase; omega
    · intro k hk
      unfold loadPhaseStateMem; dsimp only
      have nP : ¬(wasmMemPhaseProgBase ≤ wasmMemPhaseStateBase + 4 + k ∧
          wasmMemPhaseStateBase + 4 + k < wasmMemPhaseProgBase + words.length * 4) := by
        unfold wasmMemPhaseProgBase wasmMemPhaseStateBase; omega
      have n32 : ¬(wasmMemPhaseReg32Base ≤ wasmMemPhaseStateBase + 4 + k ∧
          wasmMemPhaseStateBase + 4 + k < wasmMemPhaseReg32Base + 256) := by
        unfold wasmMemPhaseReg32Base wasmMemPhaseStateBase; omega
      have n64 : ¬(wasmMemPhaseReg64Base ≤ wasmMemPhaseStateBase + 4 + k ∧
          wasmMemPhaseStateBase + 4 + k < wasmMemPhaseReg64Base + 512) := by
        unfold wasmMemPhaseReg64Base wasmMemPhaseStateBase; omega
      have nSt0 : ¬(wasmMemPhaseStateBase ≤ wasmMemPhaseStateBase + 4 + k ∧
          wasmMemPhaseStateBase + 4 + k < wasmMemPhaseStateBase + 4) := by omega
      have cSt1 : wasmMemPhaseStateBase + 4 ≤ wasmMemPhaseStateBase + 4 + k ∧
          wasmMemPhaseStateBase + 4 + k < wasmMemPhaseStateBase + 8 := by omega
      simp only [nP, n32, n64, nSt0, cSt1, and_self, ↓reduceIte,
        show wasmMemPhaseStateBase + 4 + k - (wasmMemPhaseStateBase + 4) = k by omega]
  · apply hRead32 (wasmMemPhaseStateBase + 8) (if st.trapped then 1#32 else 0#32)
    · unfold wasmMemPhaseStateBase; omega
    · intro k hk
      unfold loadPhaseStateMem; dsimp only
      have nP : ¬(wasmMemPhaseProgBase ≤ wasmMemPhaseStateBase + 8 + k ∧
          wasmMemPhaseStateBase + 8 + k < wasmMemPhaseProgBase + words.length * 4) := by
        unfold wasmMemPhaseProgBase wasmMemPhaseStateBase; omega
      have n32 : ¬(wasmMemPhaseReg32Base ≤ wasmMemPhaseStateBase + 8 + k ∧
          wasmMemPhaseStateBase + 8 + k < wasmMemPhaseReg32Base + 256) := by
        unfold wasmMemPhaseReg32Base wasmMemPhaseStateBase; omega
      have n64 : ¬(wasmMemPhaseReg64Base ≤ wasmMemPhaseStateBase + 8 + k ∧
          wasmMemPhaseStateBase + 8 + k < wasmMemPhaseReg64Base + 512) := by
        unfold wasmMemPhaseReg64Base wasmMemPhaseStateBase; omega
      have nSt0 : ¬(wasmMemPhaseStateBase ≤ wasmMemPhaseStateBase + 8 + k ∧
          wasmMemPhaseStateBase + 8 + k < wasmMemPhaseStateBase + 4) := by omega
      have nSt1 : ¬(wasmMemPhaseStateBase + 4 ≤ wasmMemPhaseStateBase + 8 + k ∧
          wasmMemPhaseStateBase + 8 + k < wasmMemPhaseStateBase + 8) := by omega
      have cSt2 : wasmMemPhaseStateBase + 8 ≤ wasmMemPhaseStateBase + 8 + k ∧
          wasmMemPhaseStateBase + 8 + k < wasmMemPhaseStateBase + 12 := by omega
      simp only [nP, n32, n64, nSt0, nSt1, cSt2, and_self, ↓reduceIte,
        show wasmMemPhaseStateBase + 8 + k - (wasmMemPhaseStateBase + 8) = k by omega]

/-- `loadPhaseStateMem` preserves every byte outside `[wasmMemPhaseProgBase, wasmMemPhaseStateBase + 12)`. -/
theorem loadPhaseStateMem_frame (words : List (BitVec 32)) (st : PhaseExecState) (baseMem : WasmMem)
    (hLen : words.length ≤ 4096) (addr : Nat)
    (hOut : addr < wasmMemPhaseProgBase ∨ addr ≥ wasmMemPhaseStateBase + 12) :
    (loadPhaseStateMem words st baseMem).bytes addr = baseMem.bytes addr := by
  unfold loadPhaseStateMem; dsimp only
  have n1 : ¬(wasmMemPhaseProgBase ≤ addr ∧ addr < wasmMemPhaseProgBase + words.length * 4) := by
    unfold wasmMemPhaseProgBase wasmMemPhaseStateBase at *; omega
  have n2 : ¬(wasmMemPhaseReg32Base ≤ addr ∧ addr < wasmMemPhaseReg32Base + 256) := by
    unfold wasmMemPhaseProgBase wasmMemPhaseReg32Base wasmMemPhaseStateBase at *; omega
  have n3 : ¬(wasmMemPhaseReg64Base ≤ addr ∧ addr < wasmMemPhaseReg64Base + 512) := by
    unfold wasmMemPhaseProgBase wasmMemPhaseReg64Base wasmMemPhaseStateBase at *; omega
  have n4 : ¬(wasmMemPhaseStateBase ≤ addr ∧ addr < wasmMemPhaseStateBase + 4) := by
    unfold wasmMemPhaseProgBase wasmMemPhaseStateBase at *; omega
  have n5 : ¬(wasmMemPhaseStateBase + 4 ≤ addr ∧ addr < wasmMemPhaseStateBase + 8) := by
    unfold wasmMemPhaseProgBase wasmMemPhaseStateBase at *; omega
  have n6 : ¬(wasmMemPhaseStateBase + 8 ≤ addr ∧ addr < wasmMemPhaseStateBase + 12) := by
    unfold wasmMemPhaseProgBase wasmMemPhaseStateBase at *; omega
  simp only [n1, n2, n3, n4, n5, n6, ↓reduceIte]

private theorem evalPhaseStream_add (words : List (BitVec 32)) (a b : Nat) (st : PhaseExecState) :
    evalPhaseStream words (a + b) st = evalPhaseStream words b (evalPhaseStream words a st) := by
  induction a generalizing st with
  | zero => simp [evalPhaseStream]
  | succ k ih =>
    rw [Nat.succ_add]
    have hL : evalPhaseStream words (k + b + 1) st =
        if (st.halted || st.trapped) = true then st
        else if st.pc ≥ words.length then { st with halted := true, trapped := true }
        else evalPhaseStream words (k + b) (stepPhaseWord (words.getD st.pc 0#32) st) := rfl
    have hR : evalPhaseStream words (k + 1) st =
        if (st.halted || st.trapped) = true then st
        else if st.pc ≥ words.length then { st with halted := true, trapped := true }
        else evalPhaseStream words k (stepPhaseWord (words.getD st.pc 0#32) st) := rfl
    rw [hL, hR]
    cases hStop : (st.halted || st.trapped) with
    | true =>
      simp only [↓reduceIte]
      have hHalted : ∀ m, evalPhaseStream words m st = st := by
        intro m; cases m with
        | zero => rfl
        | succ m' => unfold evalPhaseStream; simp [hStop]
      rw [hHalted]
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      by_cases hOob : st.pc ≥ words.length
      · simp only [hOob, ↓reduceIte]
        have hTrapped : ∀ m, evalPhaseStream words m { st with halted := true, trapped := true } =
            { st with halted := true, trapped := true } := by
          intro m; cases m with
          | zero => rfl
          | succ m' => unfold evalPhaseStream; simp
        rw [hTrapped]
      · simp only [hOob, ↓reduceIte]
        exact ih (stepPhaseWord (words.getD st.pc 0#32) st)

private theorem phaseWordsValid_length_le (words : List (BitVec 32))
    (hValid : phaseWordsValid words = true) :
    words.length ≤ 4096 := by
  unfold phaseWordsValid at hValid
  simp only [Bool.and_eq_true] at hValid
  have hVal := hValid.1.2
  unfold Certifier.validatePhaseStream at hVal
  by_cases hGt : words.length > 4096
  · simp [hGt] at hVal
  · omega

private theorem phaseMemRel_matchesCoreVal (mem : WasmMem) (words : List (BitVec 32))
    (s : PhaseExecState) (v : CoreVal)
    (hRel : PhaseMemRel mem words s)
    (hMatch : phaseStateMatchesCoreVal s v) :
    wasmMemMatchesCoreVal mem v := by
  rcases hMatch with ⟨hH, hT, hV⟩
  refine ⟨?_, ?_, ?_⟩
  · simpa [hH] using hRel.2.2.2.2.2.2.2.2.2.1
  · simpa [hT] using hRel.2.2.2.2.2.2.2.2.2.2
  · cases v with
    | vInt n =>
      have hR := hRel.2.2.2.2.2.2.2.1 0 (by omega)
      simpa [hV] using hR
    | vBool b =>
      have hR := hRel.2.2.2.2.2.2.1 0 (by omega)
      simpa [hV] using hR
    | vF32 raw =>
      have hR := hRel.2.2.2.2.2.2.1 0 (by omega)
      simpa [hV] using hR

private theorem loadCoreArgsIntoState_lengths (idx : Nat) (args : List CoreVal) (s : PhaseExecState)
    (hPc : s.pc = 0) (h32 : s.regs32.length = 64) (h64 : s.regs64.length = 64) :
    let s' := loadCoreArgsIntoState idx args s
    s'.pc = 0 ∧ s'.regs32.length = 64 ∧ s'.regs64.length = 64 := by
  induction args generalizing idx s with
  | nil => exact ⟨hPc, h32, h64⟩
  | cons v vs ih =>
    dsimp only [loadCoreArgsIntoState]
    by_cases hIdx : idx < 64
    · simp only [hIdx, ↓reduceIte]
      cases v with
      | vInt n =>
        dsimp only
        exact ih (idx + 1) _ hPc h32 (by simp [reg64Set, h64])
      | vBool b =>
        dsimp only
        exact ih (idx + 1) _ hPc (by simp [reg32Set, h32]) h64
      | vF32 raw =>
        dsimp only
        exact ih (idx + 1) _ hPc (by simp [reg32Set, h32]) h64
    · simp only [hIdx, ↓reduceIte]
      exact ⟨hPc, h32, h64⟩

private theorem initCorePhaseStateWith_lengths (junk32 : List (BitVec 32)) (junk64 : List (BitVec 64))
    (args : List CoreVal) (h32 : junk32.length = 64) (h64 : junk64.length = 64) :
    let s := initCorePhaseStateWith junk32 junk64 args
    s.pc = 0 ∧ s.regs32.length = 64 ∧ s.regs64.length = 64 := by
  exact loadCoreArgsIntoState_lengths 0 args
    { regs32 := junk32, regs64 := junk64, pc := 0, halted := false, trapped := false } rfl h32 h64

private theorem loadPhaseVarsIntoStateAux_lengths (env : List (BitVec 32)) (k : Nat) (s : PhaseExecState)
    (hPc : s.pc = 0) (h32 : s.regs32.length = 64) (h64 : s.regs64.length = 64) :
    let s' := loadPhaseVarsIntoStateAux env k s
    s'.pc = 0 ∧ s'.regs32.length = 64 ∧ s'.regs64.length = 64 := by
  induction k with
  | zero => exact ⟨hPc, h32, h64⟩
  | succ k ih =>
    dsimp only [loadPhaseVarsIntoStateAux]
    rcases ih with ⟨ihPc, ih32, ih64⟩
    exact ⟨ihPc, by simp [reg32Set, ih32], ih64⟩

private theorem initPhaseExprStateWith_lengths (junk32 : List (BitVec 32)) (junk64 : List (BitVec 64))
    (env : List (BitVec 32)) (h32 : junk32.length = 64) (h64 : junk64.length = 64) :
    let s := initPhaseExprStateWith junk32 junk64 env
    s.pc = 0 ∧ s.regs32.length = 64 ∧ s.regs64.length = 64 := by
  exact loadPhaseVarsIntoStateAux_lengths env 16
    { regs32 := junk32, regs64 := junk64, pc := 0, halted := false, trapped := false } rfl h32 h64

private theorem wasmPhaseRun_of_phaseRunRefines {impl : WasmEmitterImpl}
    (hw : VerifiedWasmSemantics impl)
    (words : List (BitVec 32)) (steps : Nat) :
    ∀ (st : PhaseExecState) (mem0 : WasmMem),
      PhaseMemRel mem0 words st →
      ∃ mem',
        WasmPhaseRunRel impl.deckWasmBytes (BitVec.ofNat 32 words.length) steps mem0
          (if (evalPhaseStream words steps st).halted && !(evalPhaseStream words steps st).trapped
           then 1#32 else 0#32) mem' ∧
        PhaseMemRel mem' words (evalPhaseStream words steps st) ∧
        (∀ addr, addr < wasmMemPhaseReg32Base ∨ addr ≥ wasmMemPhaseStateBase + 12 →
          mem'.bytes addr = mem0.bytes addr) := by
  have hStrong : ∀ (n : Nat), ∀ (k : Nat), k ≤ n →
      ∀ (st : PhaseExecState) (mem0 : WasmMem),
        PhaseMemRel mem0 words st →
        ∃ mem',
          WasmPhaseRunRel impl.deckWasmBytes (BitVec.ofNat 32 words.length) k mem0
            (if (evalPhaseStream words k st).halted && !(evalPhaseStream words k st).trapped
             then 1#32 else 0#32) mem' ∧
          PhaseMemRel mem' words (evalPhaseStream words k st) ∧
          (∀ addr, addr < wasmMemPhaseReg32Base ∨ addr ≥ wasmMemPhaseStateBase + 12 →
            mem'.bytes addr = mem0.bytes addr) := by
    intro n
    induction n with
    | zero =>
      intro k hk st mem0 hRel
      have hk0 : k = 0 := by omega
      subst hk0
      rcases hw.phaseRunRefines words st mem0 0#32 hRel with ⟨fuel, mem', hCall, hRel', hFr⟩
      exact ⟨mem', WasmPhaseRunRel.single 0#32 fuel mem0 mem' _ hCall, hRel', hFr⟩
    | succ m ih =>
      intro k hk st mem0 hRel
      by_cases hSmall : k < 4294967296
      · let kBv : BitVec 32 := BitVec.ofNat 32 k
        have hToN : kBv.toNat = k := by
          simp [kBv, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hSmall]
        rcases hw.phaseRunRefines words st mem0 kBv hRel with ⟨fuel, mem', hCall, hRel', hFr⟩
        rw [hToN] at hCall hRel'
        refine ⟨mem', ?_, hRel', hFr⟩
        have hS := WasmPhaseRunRel.single kBv fuel mem0 mem' _ hCall
        rwa [hToN] at hS
      · let chunk : BitVec 32 := 0xFFFFFFFF#32
        have hCh : chunk.toNat = 4294967295 := rfl
        have hRemLe : k - 4294967295 ≤ m := by omega
        have hAddEq : chunk.toNat + (k - 4294967295) = k := by omega
        rcases hw.phaseRunRefines words st mem0 chunk hRel with ⟨fuel1, memMid, hCall1, hRelMid, hFr1⟩
        rcases ih (k - 4294967295) hRemLe (evalPhaseStream words chunk.toNat st) memMid hRelMid with
          ⟨mem', hRun2, hRel', hFr2⟩
        rw [← evalPhaseStream_add, hAddEq] at hRun2 hRel'
        refine ⟨mem', ?_, hRel', ?_⟩
        · have hSt := WasmPhaseRunRel.step chunk (k - 4294967295) fuel1 mem0 memMid mem' _ _
            (by decide) (by omega) hCall1 hRun2
          rwa [hAddEq] at hSt
        · intro addr hOut
          rw [hFr2 addr hOut, hFr1 addr hOut]
  intro st mem0 hRel
  exact hStrong steps steps (Nat.le_refl steps) st mem0 hRel

-- ---- Stage C -> Stage D WGSL FLUX VM Bridge & Capacity Lemmas ----

private theorem fluxInstModeled_not_ext_loop (acc : AccuracyClass) (poolLen : Nat) (inst : FluxInst)
    (hMod : fluxInstModeled acc poolLen inst = true) :
    inst.op ≠ .extOp ∧ inst.op ≠ .loopBegin ∧ inst.op ≠ .loopEnd := by
  unfold fluxInstModeled at hMod
  cases hOp : inst.op <;> simp [hOp] at hMod ⊢

private theorem validateFluxStream_scan_len_le
    (acc : AccuracyClass) (poolLen tierRegCap tierWcetCap total : Nat)
    (ws : List (BitVec 32)) :
    ∀ (pc wcet : Nat) (validPcs : List (Nat × List Nat)) (skipTargets : List (Nat × List Nat)),
      ws.all (fun w => match decodeFluxWord w with
        | none => false
        | some inst => fluxInstModeled acc poolLen inst) = true →
      FluxIsa.validateFluxStream.scan tierRegCap tierWcetCap total pc none [] wcet validPcs skipTargets ws = true →
      wcet + ws.length ≤ tierWcetCap := by
  induction ws with
  | nil =>
    intro pc wcet validPcs skipTargets _ hScan
    unfold FluxIsa.validateFluxStream.scan at hScan
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hScan
    simp only [List.length_nil]
    omega
  | cons w rest ih =>
    intro pc wcet validPcs skipTargets hAll hScan
    simp only [List.all_cons, Bool.and_eq_true] at hAll
    rcases hAll with ⟨hW, hRest⟩
    unfold FluxIsa.validateFluxStream.scan at hScan
    dsimp only at hScan
    cases hDec : decodeFluxWord w with
    | none => rw [hDec] at hW; cases hW
    | some inst =>
      rw [hDec] at hW hScan
      dsimp only at hScan
      by_cases hVal : fluxInstValidAt pc total tierRegCap inst = true
      · simp only [hVal, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hScan
        have hNot := fluxInstModeled_not_ext_loop acc poolLen inst hW
        have hStep :
            (if wcet + 1 > tierWcetCap then false
             else FluxIsa.validateFluxStream.scan tierRegCap tierWcetCap total (pc + 1) none [] (wcet + 1)
               ((pc, []) :: validPcs)
               (match inst.op with
                | .skipIfGt | .skipIfLe => (pc + inst.rc.toNat + 1, []) :: skipTargets
                | .nop | .add | .sub | .mul | .div | .fma | .min | .max
                | .abs | .neg | .sqrt | .rsqrt | .sin | .cos | .exp2 | .log2
                | .floor | .ceil | .fract | .clamp | .mix | .step | .smoothstep
                | .dot3 | .cross3 | .length3 | .norm3 | .select | .cmpLt | .cmpLe
                | .cmpEq | .mov | .constF12 | .loadEnv | .loadParam | .storeOut
                | .loopBegin | .loopEnd | .macroCall | .extOp => skipTargets)
               rest) = true := by
          cases hOp : inst.op <;>
          first
          | exact absurd hOp hNot.1
          | exact absurd hOp hNot.2.1
          | exact absurd hOp hNot.2.2
          | (rw [hOp] at hScan; exact hScan)
        by_cases hGt : wcet + 1 > tierWcetCap
        · simp [hGt] at hStep
        · simp only [hGt, ↓reduceIte] at hStep
          have hIh := ih (pc + 1) (wcet + 1) _ _ hRest hStep
          simp only [List.length_cons]
          omega
      · have hValF : fluxInstValidAt pc total tierRegCap inst = false := Bool.eq_false_iff.mpr hVal
        simp [hValF] at hScan

/-- Hardware capacity bridge: every Stage 0-certified `FluxIsa` stream (`fluxWordsValid = true`)
    fits inside `deckTile`/`deckWide`'s `var<workgroup> sh_prog: array<u32, 256>` (`words.length ≤ 256`)
    and `ro_slab` (`pool.length ≤ 4096 ≤ 16384`). -/
theorem fluxWordsValid_bounds (acc : AccuracyClass) (words : List (BitVec 32)) (pool : List Int)
    (hValid : fluxWordsValid acc words pool = true) :
    words.length ≤ 256 ∧ pool.length ≤ 4096 := by
  unfold fluxWordsValid at hValid
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hValid
  rcases hValid with ⟨⟨⟨_, hPool⟩, hScan⟩, hAll⟩
  unfold FluxIsa.validateFluxStream at hScan
  have hLen := validateFluxStream_scan_len_le acc pool.length 32 256 words.length words 0 0 [] [] hAll hScan
  omega

private def toWgslFluxState (st : FluxExecState) : WgslFluxVmState :=
  { pc := st.pc, regs := st.regs, outs := st.outs, halted := st.halted, trapped := st.trapped }

private theorem wgslStepFluxWord_matches_stepFluxWord (acc : AccuracyClass) (pool : List Int)
    (w : BitVec 32) (st : FluxExecState) :
    wgslStepFluxWord acc pool w (toWgslFluxState st) =
    toWgslFluxState (stepFluxWord acc pool w st) := by
  unfold wgslStepFluxWord stepFluxWord wgslDecodeFluxWord toWgslFluxState
  cases decodeFluxWord w with
  | none => rfl
  | some inst =>
    dsimp only
    cases inst.op <;> cases acc <;>
    first
    | rfl
    | (split <;> rfl)
    | (dsimp only; split <;> rfl)

/-- Direct Stage C → Stage D WGSL FLUX VM stream equivalence on `toWgslFluxState` / `initWgslFluxStateWith`. -/
theorem evalWgslFluxStream_matches_evalFluxStream
    (acc : AccuracyClass) (pool : List Int) (words : List (BitVec 32))
    (steps : Nat) (st : FluxExecState) :
    evalWgslFluxStream acc pool words steps (toWgslFluxState st) =
    toWgslFluxState (evalFluxStream acc pool words steps st) := by
  induction steps generalizing st with
  | zero => rfl
  | succ k ih =>
    unfold evalWgslFluxStream evalFluxStream
    by_cases hStop : (st.halted || st.trapped) = true
    · simp [hStop, toWgslFluxState]
    · by_cases hEnd : st.pc ≥ words.length
      · simp [hStop, hEnd, toWgslFluxState]
      · have hStopF : (st.halted || st.trapped) = false := Bool.eq_false_iff.mpr hStop
        change (if (st.halted || st.trapped) = true then toWgslFluxState st
          else if st.pc ≥ words.length then { toWgslFluxState st with halted := true }
          else evalWgslFluxStream acc pool words k
            (wgslStepFluxWord acc pool (words.getD st.pc 0#32) (toWgslFluxState st))) =
          toWgslFluxState (if (st.halted || st.trapped) = true then st
            else if st.pc ≥ words.length then { st with halted := true }
            else evalFluxStream acc pool words k (stepFluxWord acc pool (words.getD st.pc 0#32) st))
        simp only [hStopF, Bool.false_eq_true, ↓reduceIte, hEnd]
        rw [wgslStepFluxWord_matches_stepFluxWord]
        exact ih (stepFluxWord acc pool (words.getD st.pc 0#32) st)

-- ---- Unconditional Parametric Source-String Lex & Parse Proofs for `mkAddConstSource` ----

private theorem char_ofNat_digit_isDigit (d : Nat) (hd : d < 10) :
    isDigitChar (Char.ofNat (48 + d)) = true := by
  have hCases : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 ∨ d = 8 ∨ d = 9 := by omega
  rcases hCases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private theorem char_ofNat_digitVal (d : Nat) (hd : d < 10) :
    digitVal (Char.ofNat (48 + d)) = d := by
  have hCases : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 ∨ d = 8 ∨ d = 9 := by omega
  rcases hCases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private def tenPow : Nat → Nat
  | 0 => 1
  | k + 1 => tenPow k * 10

private theorem natToCharsFuel_props (fuel : Nat) :
    ∀ (n : Nat) (acc : List Char),
      fuel > 0 →
      n < tenPow fuel →
      (∀ c ∈ acc, isDigitChar c = true) →
      (∃ c tail, natToCharsFuel fuel n acc = c :: tail) ∧
      (∀ c ∈ natToCharsFuel fuel n acc, isDigitChar c = true) ∧
      digitsToNat (natToCharsFuel fuel n acc) 0 = digitsToNat acc n := by
  induction fuel with
  | zero => intro _ _ hPos; omega
  | succ k ih =>
    intro n acc _ hBound hAcc
    unfold natToCharsFuel
    dsimp only
    have hDig : isDigitChar (Char.ofNat (48 + n % 10)) = true :=
      char_ofNat_digit_isDigit (n % 10) (Nat.mod_lt n (by decide))
    have hVal : digitVal (Char.ofNat (48 + n % 10)) = n % 10 :=
      char_ofNat_digitVal (n % 10) (Nat.mod_lt n (by decide))
    by_cases hLt : n < 10
    · simp only [hLt, ↓reduceIte]
      refine ⟨⟨Char.ofNat (48 + n % 10), acc, rfl⟩, ?_, ?_⟩
      · intro c hc
        rcases List.mem_cons.mp hc with rfl | hIn
        · exact hDig
        · exact hAcc c hIn
      · change digitsToNat acc (0 * 10 + digitVal (Char.ofNat (48 + n % 10))) = digitsToNat acc n
        rw [hVal, Nat.zero_mul, Nat.zero_add, Nat.mod_eq_of_lt hLt]
    · simp only [hLt, ↓reduceIte]
      have hkPos : k > 0 := by
        cases k with
        | zero => simp [tenPow] at hBound; omega
        | succ _ => omega
      have hDivBound : n / 10 < tenPow k := by
        change n < tenPow k * 10 at hBound
        omega
      have hAcc' : ∀ c ∈ (Char.ofNat (48 + n % 10) :: acc), isDigitChar c = true := by
        intro c hc
        rcases List.mem_cons.mp hc with rfl | hIn
        · exact hDig
        · exact hAcc c hIn
      rcases ih (n / 10) (Char.ofNat (48 + n % 10) :: acc) hkPos hDivBound hAcc' with
        ⟨hNe, hAllDig, hDigNat⟩
      refine ⟨hNe, hAllDig, ?_⟩
      rw [hDigNat]
      change digitsToNat acc (n / 10 * 10 + digitVal (Char.ofNat (48 + n % 10))) = digitsToNat acc n
      rw [hVal, show n / 10 * 10 + n % 10 = n by omega]

private theorem takeWhileRel_digits_append (ds rem : List Char)
    (hDigs : ∀ c ∈ ds, isDigitChar c = true)
    (hNext : NextNot isDigitChar rem) :
    TakeWhileRel isDigitChar (ds ++ rem) ds rem := by
  induction ds with
  | nil => exact TakeWhileRel.nil hNext
  | cons d ds' ih =>
    apply TakeWhileRel.cons (hDigs d (List.mem_cons_self))
    exact ih (fun c hc => hDigs c (List.mem_cons_of_mem d hc))

private theorem mkAddConstSeg4_lex (tailChars : List Char) (tailToks : List CoreTok)
    (hTail : LexRel tailChars tailToks) :
    LexRel (mkAddConstSeg4.toList ++ tailChars)
      (.lbrace :: .kwLet :: .ident "y" :: .eq :: .ident "x" :: .plus :: tailToks) := by
  have hSeg4 : mkAddConstSeg4.toList =
      ['{',' ','l','e','t',' ','y',' ','=',' ','x',' ','+',' '] := rfl
  rw [hSeg4]
  change LexRel
    ('{' :: ' ' :: 'l' :: 'e' :: 't' :: ' ' :: 'y' :: ' ' :: '=' :: ' ' :: 'x' :: ' ' :: '+' :: ' ' :: tailChars) _
  refine LexRel.symUnambig rfl ?_
  refine LexRel.ws rfl ?_
  refine LexRel.word rfl (.cons rfl (.cons rfl (.nil rfl))) ?_
  refine LexRel.ws rfl ?_
  refine LexRel.word rfl (.nil rfl) ?_
  refine LexRel.ws rfl ?_
  refine LexRel.symEq (by intro _ h; cases h) ?_
  refine LexRel.ws rfl ?_
  refine LexRel.word rfl (.nil rfl) ?_
  refine LexRel.ws rfl ?_
  refine LexRel.symUnambig rfl ?_
  refine LexRel.ws rfl hTail

private theorem mkAddConstSeg3_lex (tailChars : List Char) (tailToks : List CoreTok)
    (hTail : LexRel tailChars tailToks) :
    LexRel (mkAddConstSeg3.toList ++ tailChars)
      (.kwEnsures :: .intLit 0 :: .ltEq :: .ident "result" :: tailToks) := by
  have hSeg3 : mkAddConstSeg3.toList =
      ['e','n','s','u','r','e','s',' ','0',' ','<','=',' ','r','e','s','u','l','t',' '] := rfl
  rw [hSeg3]
  change LexRel
    ('e' :: 'n' :: 's' :: 'u' :: 'r' :: 'e' :: 's' :: ' ' :: '0' :: ' ' :: '<' :: '=' :: ' ' ::
     'r' :: 'e' :: 's' :: 'u' :: 'l' :: 't' :: ' ' :: tailChars) _
  refine LexRel.word rfl
    (.cons rfl (.cons rfl (.cons rfl (.cons rfl
     (.cons rfl (.cons rfl (.nil rfl))))))) ?_
  refine LexRel.ws rfl ?_
  refine LexRel.intTok rfl (.nil rfl) rfl ?_
  refine LexRel.ws rfl ?_
  refine LexRel.symLtEq ?_
  refine LexRel.ws rfl ?_
  refine LexRel.word rfl
    (.cons rfl (.cons rfl (.cons rfl (.cons rfl
     (.cons rfl (.nil rfl)))))) ?_
  refine LexRel.ws rfl hTail

private theorem mkAddConstSeg2_lex (tailChars : List Char) (tailToks : List CoreTok)
    (hTail : LexRel tailChars tailToks) :
    LexRel (mkAddConstSeg2.toList ++ tailChars)
      (.kwRequires :: .intLit 0 :: .ltEq :: .ident "x" :: .andAnd :: .ident "x" :: .ltEq :: .intLit 1000000 :: tailToks) := by
  have hSeg2 : mkAddConstSeg2.toList =
      ['r','e','q','u','i','r','e','s',' ','0',' ','<','=',' ','x',' ','&','&',' ','x',' ','<','=',' ',
       '1','0','0','0','0','0','0',' '] := rfl
  rw [hSeg2]
  change LexRel
    ('r' :: 'e' :: 'q' :: 'u' :: 'i' :: 'r' :: 'e' :: 's' :: ' ' :: '0' :: ' ' :: '<' :: '=' :: ' ' ::
     'x' :: ' ' :: '&' :: '&' :: ' ' :: 'x' :: ' ' :: '<' :: '=' :: ' ' ::
     '1' :: '0' :: '0' :: '0' :: '0' :: '0' :: '0' :: ' ' :: tailChars) _
  refine LexRel.word rfl
    (.cons rfl (.cons rfl (.cons rfl (.cons rfl
     (.cons rfl (.cons rfl (.cons rfl (.nil rfl)))))))) ?_
  refine LexRel.ws rfl ?_
  refine LexRel.intTok rfl (.nil rfl) rfl ?_
  refine LexRel.ws rfl ?_
  refine LexRel.symLtEq ?_
  refine LexRel.ws rfl ?_
  refine LexRel.word rfl (.nil rfl) ?_
  refine LexRel.ws rfl ?_
  refine LexRel.symAndAnd ?_
  refine LexRel.ws rfl ?_
  refine LexRel.word rfl (.nil rfl) ?_
  refine LexRel.ws rfl ?_
  refine LexRel.symLtEq ?_
  refine LexRel.ws rfl ?_
  refine LexRel.intTok rfl
    (.cons rfl (.cons rfl (.cons rfl (.cons rfl
     (.cons rfl (.cons rfl (.nil rfl))))))) rfl ?_
  refine LexRel.ws rfl hTail

private theorem mkAddConstSeg1_lex (tailChars : List Char) (tailToks : List CoreTok)
    (hTail : LexRel tailChars tailToks) :
    LexRel (mkAddConstSeg1.toList ++ tailChars)
      (.kwPub :: .kwFn :: .ident "add_k" :: .lparen :: .ident "x" :: .colon :: .kwI64 :: .rparen :: .arrow :: .kwI64 :: tailToks) := by
  have hSeg1 : mkAddConstSeg1.toList =
      ['p','u','b',' ','f','n',' ','a','d','d','_','k','(','x',':',' ','i','6','4',')',' ','-','>',' ','i','6','4',' '] := rfl
  rw [hSeg1]
  change LexRel
    ('p' :: 'u' :: 'b' :: ' ' :: 'f' :: 'n' :: ' ' :: 'a' :: 'd' :: 'd' :: '_' :: 'k' ::
     '(' :: 'x' :: ':' :: ' ' :: 'i' :: '6' :: '4' :: ')' :: ' ' :: '-' :: '>' :: ' ' ::
     'i' :: '6' :: '4' :: ' ' :: tailChars) _
  refine LexRel.word rfl (.cons rfl (.cons rfl (.nil rfl))) ?_
  refine LexRel.ws rfl ?_
  refine LexRel.word rfl (.cons rfl (.nil rfl)) ?_
  refine LexRel.ws rfl ?_
  refine LexRel.word rfl
    (.cons rfl (.cons rfl (.cons rfl (.cons rfl (.nil rfl))))) ?_
  refine LexRel.symUnambig rfl ?_
  refine LexRel.word rfl (.nil rfl) ?_
  refine LexRel.symUnambig rfl ?_
  refine LexRel.ws rfl ?_
  refine LexRel.word rfl (.cons rfl (.cons rfl (.nil rfl))) ?_
  refine LexRel.symUnambig rfl ?_
  refine LexRel.ws rfl ?_
  refine LexRel.symArrow ?_
  refine LexRel.ws rfl ?_
  refine LexRel.word rfl (.cons rfl (.cons rfl (.nil rfl))) ?_
  refine LexRel.ws rfl hTail

private theorem mkAddConstSource_toList (k : Nat) :
    (mkAddConstSource k).toList =
      mkAddConstSeg1.toList ++ (mkAddConstSeg2.toList ++ (mkAddConstSeg3.toList ++
        (mkAddConstSeg4.toList ++ (natToCharsFuel 7 k [] ++ mkAddConstSourceSuffix.toList)))) := by
  unfold mkAddConstSource
  rw [String.toList_append, String.toList_append, String.toList_append,
      String.toList_append, String.toList_append, String.toList_ofList]

private theorem mkAddConstSuffix_lex :
    LexRel mkAddConstSourceSuffix.toList [.semi, .kwReturn, .ident "y", .semi, .rbrace] := by
  change LexRel [';', ' ', 'r', 'e', 't', 'u', 'r', 'n', ' ', 'y', ';', ' ', '}'] _
  refine LexRel.symUnambig rfl ?_
  refine LexRel.ws rfl ?_
  refine LexRel.word rfl
    (.cons rfl (.cons rfl (.cons rfl (.cons rfl (.cons rfl (.nil rfl)))))) ?_
  refine LexRel.ws rfl ?_
  refine LexRel.word rfl (.nil rfl) ?_
  refine LexRel.symUnambig rfl ?_
  refine LexRel.ws rfl ?_
  exact LexRel.symUnambig rfl LexRel.nil

private theorem mkAddConstTail_lex (k : Nat) (hk : k ≤ 1000000) :
    LexRel (natToCharsFuel 7 k [] ++ mkAddConstSourceSuffix.toList)
      [.intLit (Int.ofNat k), .semi, .kwReturn, .ident "y", .semi, .rbrace] := by
  have hkBound : k < tenPow 7 := Nat.lt_of_le_of_lt hk (by decide)
  rcases natToCharsFuel_props 7 k [] (by decide) hkBound (by intro _ h; cases h) with
    ⟨⟨d0, dTail, hEq⟩, hAllDig, hDigVal⟩
  have hD0 : isDigitChar d0 = true := hAllDig d0 (by rw [hEq]; exact List.mem_cons_self)
  have hDTail : ∀ c ∈ dTail, isDigitChar c = true := by
    intro c hc; exact hAllDig c (by rw [hEq]; exact List.mem_cons_of_mem d0 hc)
  have hDigK : digitsToNat (d0 :: dTail) 0 = k := by
    rw [← hEq]; simpa [digitsToNat] using hDigVal
  rw [hEq, List.cons_append]
  have hSufEq : mkAddConstSourceSuffix.toList =
      [';', ' ', 'r', 'e', 't', 'u', 'r', 'n', ' ', 'y', ';', ' ', '}'] := rfl
  have hNotDig : NextNot isDigitChar mkAddConstSourceSuffix.toList := by rw [hSufEq]; rfl
  have hNotAlpha : NextNot isAlphaChar mkAddConstSourceSuffix.toList := by rw [hSufEq]; rfl
  have hTok := LexRel.intTok hD0
    (takeWhileRel_digits_append dTail mkAddConstSourceSuffix.toList hDTail hNotDig)
    hNotAlpha mkAddConstSuffix_lex
  simpa [hDigK] using hTok

private theorem mkAddConstSource_lex (k : Nat) (hk : k ≤ 1000000) :
    LexRel (mkAddConstSource k).toList (mkAddConstToks k) := by
  rw [mkAddConstSource_toList]
  exact mkAddConstSeg1_lex _ _ (mkAddConstSeg2_lex _ _ (mkAddConstSeg3_lex _ _ (mkAddConstSeg4_lex _ _ (mkAddConstTail_lex k hk))))

private theorem mkAddConstSource_parse (k : Nat) :
    ParseRel (mkAddConstToks k) (mkAddConstProg "add_k" (Int.ofNat k)) := by
  unfold ParseRel mkAddConstToks mkAddConstProg
  refine ParseFnList.cons ?_ ParseFnList.nil
  refine ParseFn.mk ParseFnPrefix.pubReg
    (ParseParams.nonEmpty rfl ParseParamTail.close) rfl
    (ParseOptReq.some (ParseExpr.mk (ParseOr.mk (ParseAnd.mk
      (ParseCmp.mk (ParseAdd.mk (ParseMul.mk (ParseUnary.atom (by intro _ h; cases h) (by intro _ h; cases h) ParseAtom.intLit)
        (ParseMulTail.nil (by intro t r h; injection h with ht; subst ht; rfl)))
        (ParseAddTail.nil (by intro t r h; injection h with ht; subst ht; rfl)))
        (ParseCmpTail.cons rfl (ParseAdd.mk (ParseMul.mk (ParseUnary.atom (by intro _ h; cases h) (by intro _ h; cases h) (ParseAtom.var (by intro _ h; cases h)))
          (ParseMulTail.nil (by intro t r h; injection h with ht; subst ht; rfl)))
          (ParseAddTail.nil (by intro t r h; injection h with ht; subst ht; rfl)))))
      (ParseAndTail.cons
        (ParseCmp.mk (ParseAdd.mk (ParseMul.mk (ParseUnary.atom (by intro _ h; cases h) (by intro _ h; cases h) (ParseAtom.var (by intro _ h; cases h)))
          (ParseMulTail.nil (by intro t r h; injection h with ht; subst ht; rfl)))
          (ParseAddTail.nil (by intro t r h; injection h with ht; subst ht; rfl)))
          (ParseCmpTail.cons rfl (ParseAdd.mk (ParseMul.mk (ParseUnary.atom (by intro _ h; cases h) (by intro _ h; cases h) ParseAtom.intLit)
            (ParseMulTail.nil (by intro t r h; injection h with ht; subst ht; rfl)))
            (ParseAddTail.nil (by intro t r h; injection h with ht; subst ht; rfl)))))
        (ParseAndTail.nil (by intro _ h; cases h))))
      (ParseOrTail.nil (by intro _ h; cases h)))
      (ParseImpliesTail.nil (by intro _ h; cases h))))
    (ParseOptEns.some (ParseExpr.mk (ParseOr.mk (ParseAnd.mk
      (ParseCmp.mk (ParseAdd.mk (ParseMul.mk (ParseUnary.atom (by intro _ h; cases h) (by intro _ h; cases h) ParseAtom.intLit)
        (ParseMulTail.nil (by intro t r h; injection h with ht; subst ht; rfl)))
        (ParseAddTail.nil (by intro t r h; injection h with ht; subst ht; rfl)))
        (ParseCmpTail.cons rfl (ParseAdd.mk (ParseMul.mk (ParseUnary.atom (by intro _ h; cases h) (by intro _ h; cases h) (ParseAtom.var (by intro _ h; cases h)))
          (ParseMulTail.nil (by intro t r h; injection h with ht; subst ht; rfl)))
          (ParseAddTail.nil (by intro t r h; injection h with ht; subst ht; rfl)))))
      (ParseAndTail.nil (by intro _ h; cases h)))
      (ParseOrTail.nil (by intro _ h; cases h)))
      (ParseImpliesTail.nil (by intro _ h; cases h))))
    (ParseOptDec.none (by intro _ h; cases h))
    (ParseStmts.cons (by intro _ h; cases h)
      (ParseStmt.letBind (ParseExpr.mk (ParseOr.mk (ParseAnd.mk
        (ParseCmp.mk (ParseAdd.mk (ParseMul.mk (ParseUnary.atom (by intro _ h; cases h) (by intro _ h; cases h) (ParseAtom.var (by intro _ h; cases h)))
          (ParseMulTail.nil (by intro t r h; injection h with ht; subst ht; rfl)))
          (ParseAddTail.cons rfl (ParseMul.mk (ParseUnary.atom (by intro _ h; cases h) (by intro _ h; cases h) ParseAtom.intLit)
            (ParseMulTail.nil (by intro t r h; injection h with ht; subst ht; rfl)))
            (ParseAddTail.nil (by intro t r h; injection h with ht; subst ht; rfl))))
          (ParseCmpTail.nil (by intro t r h; injection h with ht; subst ht; rfl)))
        (ParseAndTail.nil (by intro _ h; cases h)))
        (ParseOrTail.nil (by intro _ h; cases h)))
        (ParseImpliesTail.nil (by intro _ h; cases h))))
      (ParseStmts.cons (by intro _ h; cases h)
        (ParseStmt.ret (ParseExpr.mk (ParseOr.mk (ParseAnd.mk
          (ParseCmp.mk (ParseAdd.mk (ParseMul.mk (ParseUnary.atom (by intro _ h; cases h) (by intro _ h; cases h) (ParseAtom.var (by intro _ h; cases h)))
            (ParseMulTail.nil (by intro t r h; injection h with ht; subst ht; rfl)))
            (ParseAddTail.nil (by intro t r h; injection h with ht; subst ht; rfl)))
            (ParseCmpTail.nil (by intro t r h; injection h with ht; subst ht; rfl)))
          (ParseAndTail.nil (by intro _ h; cases h)))
          (ParseOrTail.nil (by intro _ h; cases h)))
          (ParseImpliesTail.nil (by intro _ h; cases h))))
        ParseStmts.nil))

-- ============================================================================
-- Section 3: Unified End-to-End Pipeline Bundle & Locked Contract
-- ============================================================================

/-- Complete executable Char-to-Bytes compiler & VM-emitter pipeline bundle,
    combining production Stage A (`Grammar`), Stage B (`CoreSemantics`),
    Stage 3 (`CompilerTV`), Stage C (`LowerRefinement`), and Stage D
    (`WasmSemantics` + `WgslSemantics`) implementations. -/
structure EndToEndImpl where
  grammar           : GrammarImpl
  verifier          : CoreVerifierImpl
  compilerTv        : CompilerTvImpl
  lower             : LowerImpl
  wasm              : WasmEmitterImpl
  wgsl              : WgslEmitterImpl
  /-- Single production Char-to-PhaseIsa compilation entrypoint from raw `.wrela` source text
      and target function name to Stage 0-certified 32-bit `PhaseIsa` bytecode words. -/
  compileCoreSource : String → String → Option (List (BitVec 32))

/-- Canonical composition defining `compileCoreSource` strictly through Stages A → B → C
    with zero silent fallbacks or wildcards on closed enums. -/
def specCompileCoreSource (grammar : GrammarImpl) (verifier : CoreVerifierImpl)
    (lower : LowerImpl) (src : String) (fnName : String) : Option (List (BitVec 32)) :=
  match grammar.parseSource src with
  | .error _ => none
  | .ok prog =>
    if verifier.verifyProg prog then
      match prog.fns.find? (fun f => f.name == fnName) with
      | some fn => lower.lowerCoreFn fn
      | none => none
    else
      none

/-- Single locked Stage E Pure-Kernel End-to-End Refinement Contract (`0` wildcards). -/
structure VerifiedEndToEnd (impl : EndToEndImpl) : Prop where
  /-- Stage A: Certified lexer & unambiguous parser (`List Char ↔ WrelaCore AST`). -/
  grammarOk : VerifiedGrammar impl.grammar
  /-- Stage B: Certified `.wrela` Sema, operational semantics, and certificate-checked solver. -/
  coreOk : VerifiedCoreSemantics impl.verifier
  /-- Stage 3: Certified RVSDG translation validation & PGO optimizer. -/
  tvOk : VerifiedCompilerTV impl.compilerTv
  /-- Stage C: Certified `WrelaCore`/`PhaseExpr`/`FluxExpr` → `PhaseIsa`/`FluxIsa` lowering. -/
  lowerOk : VerifiedLowerRefinement impl.lower
  /-- Stage D (WASM): Certified `web/deck.wasm` & `web/modal16.wasm` Core WASM 2.0 semantics. -/
  wasmOk : VerifiedWasmSemantics impl.wasm
  /-- Stage D (WGSL): Certified `8/8` `web/deck_*.wgsl` Core WebGPU 1.0 & barrier/VRAM safety. -/
  wgslOk : VerifiedWgslSemantics impl.wgsl
  /-- Exact pipeline wiring: `compileCoreSource` MUST execute Stages A → B → C verbatim. -/
  compileCoreSourceEq :
    ∀ src fnName,
      impl.compileCoreSource src fnName =
        specCompileCoreSource impl.grammar impl.verifier impl.lower src fnName

-- ============================================================================
-- Section 4: Top-Level Derived End-to-End Refinement Theorems
-- ============================================================================

/-- **THE SINGLE TOP-LEVEL CHAR-TO-BYTES END-TO-END REFINEMENT THEOREM.**

    For ANY raw `.wrela` source string `src : String`, ANY function name `fnName : String`,
    and ANY 32-bit word stream `words` accepted by `impl.compileCoreSource src fnName = some words`:
    1. **Stage A:** `src` uniquely lexes & parses under declarative `LexRel`/`ParseRel` to a
       `WrelaCore` program `prog` containing `fn` (`fn.name = fnName`).
    2. **Stage B:** `prog` satisfies `ProgContractsSound prog` (well-typed Sema, total non-trapping
       execution on all valid inputs satisfying `requires`, postcondition `ensures` guaranteed).
    3. **Stage C:** `words` passes Stage 0 certification (`phaseWordsValid words = true`, `≤ 4096` words).
    4. **Stage D (Real Emitted `web/deck.wasm` Bytes):** For EVERY well-typed argument list `args`
       satisfying `fn.requiresClause`, EVERY 16-page base WASM memory `baseMem`, and EVERY arbitrary
       dirty 64-register scratch state `(junk32, junk64)`, loading `(words, initCorePhaseStateWith ...)`
       into `baseMem` via `loadPhaseStateMem` and executing the actual emitted `impl.wasm.deckWasmBytes`
       `"deck_phase_run"` export halts cleanly (`retVal = 1#32`, `trapped = 0`), produces final WASM
       linear memory `mem'` matching the source-level `.wrela` return value `v` bit-for-bit
       (`wasmMemMatchesCoreVal mem' v`), and preserves every byte outside `SCRATCH`! -/
theorem wrela_char_to_bytes_refinement {impl : EndToEndImpl} (hv : VerifiedEndToEnd impl)
    (src fnName : String) (words : List (BitVec 32))
    (hCompile : impl.compileCoreSource src fnName = some words) :
    ∃ (toks : List CoreTok) (prog : WrelaCore) (fn : CoreFnDecl),
      LexRel src.toList toks ∧
      ParseRel toks prog ∧
      prog.fns.find? (fun f => f.name == fnName) = some fn ∧
      fn.name = fnName ∧
      fn ∈ prog.fns ∧
      ProgContractsSound prog ∧
      phaseWordsValid words = true ∧
      words.length ≤ 4096 ∧
      (∀ (args : List CoreVal) (paramEnv : CoreEnv)
         (baseMem : WasmMem) (junk32 : List (BitVec 32)) (junk64 : List (BitVec 64)),
         bindCoreParams fn.params args = some paramEnv →
         ContractHolds prog paramEnv fn.requiresClause →
         baseMem.pages = 16 →
         junk32.length = 64 →
         junk64.length = 64 →
         ∃ (coreFuel : Nat) (v : CoreVal) (steps : Nat) (mem' : WasmMem),
           evalCoreFn prog coreFuel fn.name args = .ok v ∧
           typeOfVal v = fn.retTy ∧
           valWellFormed v ∧
           ContractHolds prog (envBind paramEnv "result" v) fn.ensuresClause ∧
           WasmPhaseRunRel impl.wasm.deckWasmBytes (BitVec.ofNat 32 words.length) steps
             (loadPhaseStateMem words (initCorePhaseStateWith junk32 junk64 args) baseMem)
             1#32 mem' ∧
           mem'.pages = 16 ∧
           wasmMemMatchesCoreVal mem' v ∧
           (∀ addr, addr < wasmMemPhaseReg32Base ∨ addr ≥ wasmMemPhaseStateBase + 12 →
             mem'.bytes addr =
               (loadPhaseStateMem words (initCorePhaseStateWith junk32 junk64 args) baseMem).bytes addr) ∧
           (∀ addr, addr < wasmMemPhaseProgBase ∨ addr ≥ wasmMemPhaseStateBase + 12 →
             mem'.bytes addr = baseMem.bytes addr)) := by
  rw [hv.compileCoreSourceEq] at hCompile
  unfold specCompileCoreSource at hCompile
  cases hParse : impl.grammar.parseSource src with
  | error e => rw [hParse] at hCompile; cases hCompile
  | ok prog =>
    rw [hParse] at hCompile
    cases hVer : impl.verifier.verifyProg prog with
    | false => simp [hVer] at hCompile
    | true =>
      simp only [hVer, ↓reduceIte] at hCompile
      cases hFind : prog.fns.find? (fun f => f.name == fnName) with
      | none => rw [hFind] at hCompile; cases hCompile
      | some fn =>
        rw [hFind] at hCompile
        rcases (hv.grammarOk.parseSource_iff src prog).mp hParse with ⟨toks, hLex, hParseRel⟩
        have hMemFn : fn ∈ prog.fns := List.mem_of_find?_eq_some hFind
        have hNameEq : fn.name = fnName := beq_iff_eq.mp (by simpa using List.find?_some hFind)
        have hSound : ProgContractsSound prog := hv.coreOk.verifySound prog hVer
        have hSema : checkCoreProgSema prog = true := hSound.1
        have hCert : phaseWordsValid words = true := hv.lowerOk.coreWordsCert fn words hCompile
        have hLen : words.length ≤ 4096 := phaseWordsValid_length_le words hCert
        refine ⟨toks, prog, fn, hLex, hParseRel, hFind, hNameEq, hMemFn, hSound, hCert, hLen, ?_⟩
        intro args paramEnv baseMem junk32 junk64 hBind hReq hPages h32 h64
        have hFnSound := hSound.2 fn hMemFn args paramEnv hBind
        rcases (hFnSound.2 hReq) with ⟨_, _, ⟨coreFuel, v, hEval, hTy, hWf⟩, hEns⟩
        have hPost := (hEns coreFuel v hEval).2
        rcases hv.lowerOk.coreRefines prog fn args words coreFuel v junk32 junk64
            hSema hMemFn hCompile h32 h64 hEval with ⟨steps, hMatch⟩
        have hStLen := initCorePhaseStateWith_lengths junk32 junk64 args h32 h64
        dsimp only at hStLen
        have hMemRel0 : PhaseMemRel (loadPhaseStateMem words (initCorePhaseStateWith junk32 junk64 args) baseMem)
            words (initCorePhaseStateWith junk32 junk64 args) :=
          loadPhaseStateMem_satisfies_PhaseMemRel words (initCorePhaseStateWith junk32 junk64 args) baseMem hPages hLen
            (by omega) hStLen.2.1 hStLen.2.2
        rcases wasmPhaseRun_of_phaseRunRefines hv.wasmOk words steps (initCorePhaseStateWith junk32 junk64 args)
            (loadPhaseStateMem words (initCorePhaseStateWith junk32 junk64 args) baseMem) hMemRel0 with
          ⟨mem', hWasmRun, hMemRel', hFr⟩
        have hRet1 : (if (evalPhaseStream words steps (initCorePhaseStateWith junk32 junk64 args)).halted &&
            !(evalPhaseStream words steps (initCorePhaseStateWith junk32 junk64 args)).trapped then 1#32 else 0#32) = 1#32 := by
          simp [hMatch.1, hMatch.2.1]
        rw [hRet1] at hWasmRun
        have hBaseFr : ∀ addr, addr < wasmMemPhaseProgBase ∨ addr ≥ wasmMemPhaseStateBase + 12 →
            mem'.bytes addr = baseMem.bytes addr := by
          intro addr hOut
          have hOutReg : addr < wasmMemPhaseReg32Base ∨ addr ≥ wasmMemPhaseStateBase + 12 := by
            unfold wasmMemPhaseProgBase wasmMemPhaseReg32Base wasmMemPhaseStateBase at *; omega
          rw [hFr addr hOutReg, loadPhaseStateMem_frame words _ baseMem hLen addr hOut]
        exact ⟨coreFuel, v, steps, mem', hEval, hTy, hWf, hPost, hWasmRun, hMemRel'.1,
          phaseMemRel_matchesCoreVal mem' words (evalPhaseStream words steps (initCorePhaseStateWith junk32 junk64 args)) v hMemRel' hMatch,
          hFr, hBaseFr⟩

/-- Non-vacuity corollary 1: every `VerifiedEndToEnd impl` genuinely compiles the concrete
    canonical `.wrela` source text `canonicalCoreSource` (`clamp_nonneg`) end-to-end into
    Stage 0-certified `PhaseIsa` words! -/
theorem wrela_char_to_bytes_canonical_nonvacuous {impl : EndToEndImpl} (hv : VerifiedEndToEnd impl) :
    ∃ words,
      impl.compileCoreSource canonicalCoreSource "clamp_nonneg" = some words ∧
      phaseWordsValid words = true := by
  have hParse : impl.grammar.parseSource canonicalCoreSource = .ok canonicalCoreAst :=
    (hv.grammarOk.parseSource_iff canonicalCoreSource canonicalCoreAst).mpr
      ⟨canonicalCoreToks, witness_accept_canonical_lex, witness_accept_canonical_parse⟩
  have hVer : impl.verifier.verifyProg canonicalCoreAst = true := hv.coreOk.verifyAcceptsCanon
  have hFindSome : (canonicalCoreAst.fns.find? (fun f => f.name == "clamp_nonneg")).isSome = true := by decide
  cases hFind : canonicalCoreAst.fns.find? (fun f => f.name == "clamp_nonneg") with
  | none => rw [hFind] at hFindSome; cases hFindSome
  | some fn =>
    have hMem : fn ∈ canonicalCoreAst.fns := List.mem_of_find?_eq_some hFind
    have hSome : (impl.lower.lowerCoreFn fn).isSome = true :=
      hv.lowerOk.coreAcceptsCanon fn hMem
    cases hLow : impl.lower.lowerCoreFn fn with
    | none => rw [hLow] at hSome; cases hSome
    | some words =>
      refine ⟨words, ?_, hv.lowerOk.coreWordsCert fn words hLow⟩
      rw [hv.compileCoreSourceEq]
      simp [specCompileCoreSource, hParse, hVer, hFind, hLow]

/-- Non-vacuity corollary 2 (UNCONDITIONAL parametric family — ZERO `hLex`/`hParse` hypotheses!):
    for EVERY `k ≤ 1000000` (`1,000,001` distinct raw `.wrela` source strings `mkAddConstSource k`),
    `impl.compileCoreSource (mkAddConstSource k) "add_k"` succeeds and produces certified words! -/
theorem wrela_char_to_bytes_add_family_nonvacuous {impl : EndToEndImpl} (hv : VerifiedEndToEnd impl)
    (k : Nat) (hk : k ≤ 1000000) :
    ∃ words,
      impl.compileCoreSource (mkAddConstSource k) "add_k" = some words ∧
      phaseWordsValid words = true := by
  have hP : impl.grammar.parseSource (mkAddConstSource k) = .ok (mkAddConstProg "add_k" (k : Int)) :=
    (hv.grammarOk.parseSource_iff (mkAddConstSource k) (mkAddConstProg "add_k" (k : Int))).mpr
      ⟨mkAddConstToks k, mkAddConstSource_lex k hk, mkAddConstSource_parse k⟩
  have hV : impl.verifier.verifyProg (mkAddConstProg "add_k" (k : Int)) = true :=
    hv.coreOk.verifyAddFamily "add_k" (k : Int) (by omega) (by omega)
  have hFnEq : (mkAddConstProg "add_k" (k : Int)).fns = [mkAddConstFn "add_k" (k : Int)] := rfl
  have hFind : (mkAddConstProg "add_k" (k : Int)).fns.find? (fun f => f.name == "add_k") =
      some (mkAddConstFn "add_k" (k : Int)) := by
    rw [hFnEq]; simp [List.find?, mkAddConstFn]
  have hSome : (impl.lower.lowerCoreFn (mkAddConstFn "add_k" (k : Int))).isSome = true :=
    hv.lowerOk.coreAcceptsAddFamily "add_k" (k : Int) (by omega) (by omega)
  cases hLow : impl.lower.lowerCoreFn (mkAddConstFn "add_k" (k : Int)) with
  | none => rw [hLow] at hSome; cases hSome
  | some words =>
    refine ⟨words, ?_, hv.lowerOk.coreWordsCert (mkAddConstFn "add_k" (k : Int)) words hLow⟩
    rw [hv.compileCoreSourceEq]
    simp [specCompileCoreSource, hP, hV, hFind, hLow]

/-- Stage 3 `CompilerTV` + Stage C `optLowerPhase` + Stage D `web/deck.wasm` End-to-End Refinement:
    any TV-optimized `PhaseExpr` lowered to `words` executes on the real emitted `deck.wasm`
    `"deck_phase_run"` export, writes the exact unoptimized `evalPhase env pe` into `REG32[0]`,
    and preserves all out-of-`SCRATCH` WASM linear memory bytes! -/
theorem wrela_phase_expr_to_wasm_bytes_refinement {impl : EndToEndImpl} (hv : VerifiedEndToEnd impl)
    (pe : PhaseExpr) (env : List (BitVec 32)) (words : List (BitVec 32))
    (baseMem : WasmMem) (junk32 : List (BitVec 32)) (junk64 : List (BitVec 64))
    (hOptLow : impl.lower.optLowerPhase impl.compilerTv pe = some words)
    (hVars : phaseExprVarsIn 16 (impl.compilerTv.optimizePhase pe) = true)
    (hPages : baseMem.pages = 16)
    (h32 : junk32.length = 64)
    (h64 : junk64.length = 64) :
    phaseWordsValid words = true ∧
    ∃ steps mem',
      WasmPhaseRunRel impl.wasm.deckWasmBytes (BitVec.ofNat 32 words.length) steps
        (loadPhaseStateMem words (initPhaseExprStateWith junk32 junk64 env) baseMem)
        1#32 mem' ∧
      mem'.pages = 16 ∧
      wasmReadU32LE mem' wasmMemPhaseReg32Base = some (evalPhase env pe) ∧
      wasmReadU32LE mem' (wasmMemPhaseStateBase + 4) = some 1#32 ∧
      wasmReadU32LE mem' (wasmMemPhaseStateBase + 8) = some 0#32 ∧
      (∀ addr, addr < wasmMemPhaseReg32Base ∨ addr ≥ wasmMemPhaseStateBase + 12 →
        mem'.bytes addr =
          (loadPhaseStateMem words (initPhaseExprStateWith junk32 junk64 env) baseMem).bytes addr) ∧
      (∀ addr, addr < wasmMemPhaseProgBase ∨ addr ≥ wasmMemPhaseStateBase + 12 →
        mem'.bytes addr = baseMem.bytes addr) := by
  rcases hv.lowerOk.optLowerPhaseRefines impl.compilerTv pe env words junk32 junk64
      hv.tvOk hOptLow hVars h32 h64 with ⟨steps, hCert, hH, hT, hReg⟩
  have hLen := phaseWordsValid_length_le words hCert
  have hStLen := initPhaseExprStateWith_lengths junk32 junk64 env h32 h64
  dsimp only at hStLen
  have hMemRel0 := loadPhaseStateMem_satisfies_PhaseMemRel words (initPhaseExprStateWith junk32 junk64 env) baseMem hPages hLen
    (by omega) hStLen.2.1 hStLen.2.2
  rcases wasmPhaseRun_of_phaseRunRefines hv.wasmOk words steps (initPhaseExprStateWith junk32 junk64 env)
      (loadPhaseStateMem words (initPhaseExprStateWith junk32 junk64 env) baseMem) hMemRel0 with
    ⟨mem', hWasmRun, hMemRel', hFr⟩
  have hRet1 : (if (evalPhaseStream words steps (initPhaseExprStateWith junk32 junk64 env)).halted &&
      !(evalPhaseStream words steps (initPhaseExprStateWith junk32 junk64 env)).trapped then 1#32 else 0#32) = 1#32 := by
    simp [hH, hT]
  rw [hRet1] at hWasmRun
  have hBaseFr : ∀ addr, addr < wasmMemPhaseProgBase ∨ addr ≥ wasmMemPhaseStateBase + 12 →
      mem'.bytes addr = baseMem.bytes addr := by
    intro addr hOut
    have hOutReg : addr < wasmMemPhaseReg32Base ∨ addr ≥ wasmMemPhaseStateBase + 12 := by
      unfold wasmMemPhaseProgBase wasmMemPhaseReg32Base wasmMemPhaseStateBase at *; omega
    rw [hFr addr hOutReg, loadPhaseStateMem_frame words _ baseMem hLen addr hOut]
  refine ⟨hCert, steps, mem', hWasmRun, hMemRel'.1, ?_, ?_, ?_, hFr, hBaseFr⟩
  · have hR0 := hMemRel'.2.2.2.2.2.2.1 0 (by omega)
    simpa [hReg] using hR0
  · simpa [hH] using hMemRel'.2.2.2.2.2.2.2.2.2.1
  · simpa [hT] using hMemRel'.2.2.2.2.2.2.2.2.2.2

/-- Unconditional non-vacuity corollary for Stage 3 + Stage C `optLowerPhase`:
    optimizing and lowering `.xor32 (.var32 0) (.var32 0)` ALWAYS succeeds with certified `PhaseIsa` words! -/
theorem wrela_phase_expr_optLower_nonvacuous {impl : EndToEndImpl} (hv : VerifiedEndToEnd impl) :
    ∃ words,
      impl.lower.optLowerPhase impl.compilerTv (.xor32 (.var32 0) (.var32 0)) = some words ∧
      phaseWordsValid words = true := by
  have hOpt : impl.compilerTv.optimizePhase (.xor32 (.var32 0) (.var32 0)) = .const32 0#32 :=
    hv.tvOk.phaseOptNonVacuous
  have hBind := hv.lowerOk.optLowerPhaseBindsOpt impl.compilerTv (.xor32 (.var32 0) (.var32 0))
  rw [hOpt] at hBind
  have hSome := hv.lowerOk.phaseExprAcceptsAll (.const32 0#32) (by decide) (by decide) (by decide)
  cases hLow : impl.lower.lowerPhaseExpr (.const32 0#32) with
  | none => rw [hLow] at hSome; cases hSome
  | some words =>
    rw [hLow] at hBind
    exact ⟨words, hBind, hv.lowerOk.phaseWordsCert (.const32 0#32) words hLow⟩

/-- Stage 3 `CompilerTV` + Stage C `optLowerFlux` + `FtzRel` + Stage D `WgslSemantics` End-to-End Refinement:
    any TV-optimized `FluxExpr` lowers to Stage 0-certified `FluxIsa` words fitting inside
    `deckTile`/`deckWide`'s `sh_prog[256]` & `ro_slab[4096]`, executes cleanly inside Stage D's
    `evalWgslFluxStream` WGSL FLUX VM to exact `evalFlux ctx.accuracy env fe`, satisfies full
    `FtzRel` f32 sanitization on both CPU (`impl.lower.sanitizeF32`) and WGSL (`wgslSafeF32Bits`),
    and witnesses validated `.deckTile`/`.deckWide` + all `8/8` `web/deck_*.wgsl` shaders with
    `UniformBarrier` + `NoVramAlias` across all positive lane counts and branch oracles! -/
theorem wrela_flux_expr_to_wgsl_refinement {impl : EndToEndImpl} (hv : VerifiedEndToEnd impl)
    (budget : PgoBudget) (ctx : TvContext) (fe : FluxExpr)
    (env : List Int) (words : List (BitVec 32)) (pool : List Int)
    (junkRegs junkOuts : List Int)
    (hFacts : envSatisfiesFacts ctx.valueFacts env)
    (hOptLow : impl.lower.optLowerFlux impl.compilerTv budget ctx fe = some (words, pool))
    (hVars : fluxExprVarsIn 8 (impl.compilerTv.optimizeFlux budget ctx fe).1 = true)
    (hJr : junkRegs.length = 32)
    (hJo : junkOuts.length = 16) :
    (fluxWordsValid ctx.accuracy words pool = true ∧
      words.length ≤ 256 ∧
      pool.length ≤ 4096) ∧
    (∃ steps,
      let vmF := evalWgslFluxStream ctx.accuracy pool words steps (initWgslFluxStateWith junkRegs junkOuts env)
      vmF.halted = true ∧ vmF.trapped = false ∧ intListGet vmF.outs 0 = evalFlux ctx.accuracy env fe) ∧
    (∀ bits : BitVec 32,
      (isF32Finite bits = true →
        FtzRel bits (impl.lower.sanitizeF32 bits) ∧
        (isF32SubnormalOrZero bits = true → impl.lower.sanitizeF32 bits = 0#32)) ∧
      (isF32Finite bits = false → impl.lower.sanitizeF32 bits = 0#32) ∧
      isF32Finite (wgslSafeF32Bits bits) = true ∧
      wgslSafeF32Bits bits ≠ 0x80000000#32 ∧
      (isF32Finite bits = true → FtzRel (wgslSafeF32Bits bits) bits)) ∧
    (∃ mTile ∈ impl.wgsl.modules,
      mTile.id = .deckTile ∧ checkEmittedWgslSource mTile (impl.wgsl.emitSource mTile) = true) ∧
    (∃ mWide ∈ impl.wgsl.modules,
      mWide.id = .deckWide ∧ checkEmittedWgslSource mWide (impl.wgsl.emitSource mWide) = true) ∧
    impl.wgsl.modules.map WgslModuleSpec.id = allWgslModules ∧
    (∀ m ∈ impl.wgsl.modules,
      m.valid = true ∧
      checkEmittedWgslSource m (impl.wgsl.emitSource m) = true ∧
      ∀ (nLanes : Nat) (oracle : WgslBranchOracle), 0 < nLanes →
        ∃ activeAfter trace nextStep,
          evalWgslWorkgroup m nLanes oracle = .ok activeAfter trace nextStep ∧
          (∀ mask, mask ∈ trace.barrierMasks → UniformBarrier mask) ∧
          (∀ slab, slab ∈ trace.writtenSlabs → slab ∈ m.writeSlabs ∧ slab ∉ m.readSlabs)) := by
  rcases hv.lowerOk.optLowerFluxRefines impl.compilerTv budget ctx fe env words pool junkRegs junkOuts
      hv.tvOk hFacts hOptLow hVars hJr hJo with ⟨steps, hCert, hH, hT, hOut⟩
  rcases fluxWordsValid_bounds ctx.accuracy words pool hCert with ⟨hWLen, hPLen⟩
  have hWgslEq := evalWgslFluxStream_matches_evalFluxStream ctx.accuracy pool words steps
    (initFluxExprStateWith junkRegs junkOuts env)
  have hTileMem : WgslModuleId.deckTile ∈ impl.wgsl.modules.map WgslModuleSpec.id := by
    rw [hv.wgslOk.exactEightModules]; simp [allWgslModules]
  rcases List.mem_map.mp hTileMem with ⟨mTile, hmTileIn, hmTileId⟩
  have hWideMem : WgslModuleId.deckWide ∈ impl.wgsl.modules.map WgslModuleSpec.id := by
    rw [hv.wgslOk.exactEightModules]; simp [allWgslModules]
  rcases List.mem_map.mp hWideMem with ⟨mWide, hmWideIn, hmWideId⟩
  refine ⟨⟨hCert, hWLen, hPLen⟩, ⟨steps, ?_⟩, ?_,
    ⟨mTile, hmTileIn, hmTileId, hv.wgslOk.allEmittedSourcesValid mTile hmTileIn⟩,
    ⟨mWide, hmWideIn, hmWideId, hv.wgslOk.allEmittedSourcesValid mWide hmWideIn⟩,
    hv.wgslOk.exactEightModules, ?_⟩
  · dsimp only [initWgslFluxStateWith]
    have hEq' : evalWgslFluxStream ctx.accuracy pool words steps
        { pc := (initFluxExprStateWith junkRegs junkOuts env).pc,
          regs := (initFluxExprStateWith junkRegs junkOuts env).regs,
          outs := (initFluxExprStateWith junkRegs junkOuts env).outs,
          halted := (initFluxExprStateWith junkRegs junkOuts env).halted,
          trapped := (initFluxExprStateWith junkRegs junkOuts env).trapped } =
        toWgslFluxState (evalFluxStream ctx.accuracy pool words steps (initFluxExprStateWith junkRegs junkOuts env)) :=
      hWgslEq
    rw [hEq']
    exact ⟨hH, hT, hOut⟩
  · intro bits
    have hFtz := hv.lowerOk.fluxFtzSound bits
    have hWgslFtz := wgslSafeF32Bits_sound bits
    exact ⟨hFtz.1, hFtz.2, hWgslFtz.1, hWgslFtz.2.1, hWgslFtz.2.2⟩
  · intro m hm
    exact ⟨hv.wgslOk.allModulesValid m hm, hv.wgslOk.allEmittedSourcesValid m hm,
      hv.wgslOk.workgroupExecSafe m hm⟩

/-- Unconditional non-vacuity corollary for Stage 3 + Stage C + Stage D `optLowerFlux`
    covering BOTH `.exact` AND `.fast` accuracy classes! -/
theorem wrela_flux_expr_optLower_nonvacuous {impl : EndToEndImpl} (hv : VerifiedEndToEnd impl) :
    let budget : PgoBudget := { maxSteps := 1, maxConflicts := 1 }
    let fe : FluxExpr := .add (.var 0) (.const 0)
    (∃ words pool,
      impl.lower.optLowerFlux impl.compilerTv budget { accuracy := .exact, valueFacts := [], mdtHash := 0, regionMasks := 0 } fe = some (words, pool) ∧
      fluxWordsValid .exact words pool = true ∧ words.length ≤ 256 ∧ pool.length ≤ 4096) ∧
    (∃ words pool,
      impl.lower.optLowerFlux impl.compilerTv budget { accuracy := .fast, valueFacts := [], mdtHash := 0, regionMasks := 0 } fe = some (words, pool) ∧
      fluxWordsValid .fast words pool = true ∧ words.length ≤ 256 ∧ pool.length ≤ 4096) := by
  let budget : PgoBudget := { maxSteps := 1, maxConflicts := 1 }
  let fe : FluxExpr := .add (.var 0) (.const 0)
  let ctxE : TvContext := { accuracy := .exact, valueFacts := [], mdtHash := 0, regionMasks := 0 }
  let ctxF : TvContext := { accuracy := .fast, valueFacts := [], mdtHash := 0, regionMasks := 0 }
  constructor
  · have hBind := hv.lowerOk.optLowerFluxBindsTv impl.compilerTv budget ctxE fe
    have hTv := hv.tvOk.pgoSelfValidates budget ctxE fe
    dsimp only at hBind hTv
    rw [hTv] at hBind
    simp only [↓reduceIte] at hBind
    have hOptVal : (impl.compilerTv.optimizeFlux budget ctxE fe).1 = .var 0 := by
      rw [hv.tvOk.optimizeFluxMatches]; rfl
    have hSome := hv.lowerOk.fluxExprAcceptsAll .exact (impl.compilerTv.optimizeFlux budget ctxE fe).1
      (by rw [hOptVal]; rfl) (by rw [hOptVal]; rfl) (by rw [hOptVal]; decide) (by rw [hOptVal]; decide)
    cases hLow : impl.lower.lowerFluxExpr .exact (impl.compilerTv.optimizeFlux budget ctxE fe).1 with
    | none => rw [hLow] at hSome; cases hSome
    | some wp =>
      rcases wp with ⟨words, pool⟩
      rw [hLow] at hBind
      have hCert := hv.lowerOk.fluxWordsCert .exact _ words pool hLow
      rcases fluxWordsValid_bounds .exact words pool hCert with ⟨hWLen, hPLen⟩
      exact ⟨words, pool, hBind, hCert, hWLen, hPLen⟩
  · have hBind := hv.lowerOk.optLowerFluxBindsTv impl.compilerTv budget ctxF fe
    have hTv := hv.tvOk.pgoSelfValidates budget ctxF fe
    dsimp only at hBind hTv
    rw [hTv] at hBind
    simp only [↓reduceIte] at hBind
    have hOptVal : (impl.compilerTv.optimizeFlux budget ctxF fe).1 = .var 0 := by
      rw [hv.tvOk.optimizeFluxMatches]; rfl
    have hSome := hv.lowerOk.fluxExprAcceptsAll .fast (impl.compilerTv.optimizeFlux budget ctxF fe).1
      (by rw [hOptVal]; rfl) (by rw [hOptVal]; rfl) (by rw [hOptVal]; decide) (by rw [hOptVal]; decide)
    cases hLow : impl.lower.lowerFluxExpr .fast (impl.compilerTv.optimizeFlux budget ctxF fe).1 with
    | none => rw [hLow] at hSome; cases hSome
    | some wp =>
      rcases wp with ⟨words, pool⟩
      rw [hLow] at hBind
      have hCert := hv.lowerOk.fluxWordsCert .fast _ words pool hLow
      rcases fluxWordsValid_bounds .fast words pool hCert with ⟨hWLen, hPLen⟩
      exact ⟨words, pool, hBind, hCert, hWLen, hPLen⟩

/-- Runtime WASM + WGSL Artifact Fidelity & Safety Summary directly implied by `VerifiedEndToEnd`. -/
theorem wrela_runtime_safety_summary {impl : EndToEndImpl} (hv : VerifiedEndToEnd impl) :
    impl.wasm.deckWasmBytes = encodeWasmModule impl.wasm.deckAst ∧
    impl.wasm.modal16WasmBytes = encodeWasmModule impl.wasm.modal16Ast ∧
    decodeWasmModule impl.wasm.deckWasmBytes = some impl.wasm.deckAst ∧
    validateWasmModule impl.wasm.deckAst = true ∧
    impl.wasm.deckWasmBytes.length ≤ maxDeckWasmRawBytes ∧
    decodeWasmModule impl.wasm.modal16WasmBytes = some impl.wasm.modal16Ast ∧
    validateWasmModule impl.wasm.modal16Ast = true ∧
    impl.wasm.modal16WasmBytes.length ≤ maxModal16WasmBytes ∧
    impl.wgsl.modules.map WgslModuleSpec.id = allWgslModules ∧
    (∀ m ∈ impl.wgsl.modules, checkEmittedWgslSource m (impl.wgsl.emitSource m) = true) :=
  ⟨hv.wasmOk.deckBuiltFromAst, hv.wasmOk.modal16BuiltFromAst,
   hv.wasmOk.deckDecodesClean.1, hv.wasmOk.deckDecodesClean.2.1,
   hv.wasmOk.deckDecodesClean.2.2.2.2.2.2.2.2.2,
   hv.wasmOk.modal16DecodesClean.1, hv.wasmOk.modal16DecodesClean.2.1,
   hv.wasmOk.modal16DecodesClean.2.2.2.2.2,
   hv.wgslOk.exactEightModules, hv.wgslOk.allEmittedSourcesValid⟩

-- ============================================================================
-- Section 5: Concrete Positive & Parametric Negative Falsification Witnesses
-- ============================================================================

/-- Positive witness: `loadPhaseStateMem` loads a certified `x + 1` `PhaseIsa` program
    and initial state (`x = 41`) into `emptyWasmMem 16` satisfying `PhaseMemRel`, and its
    halted final state (`42`) satisfies `wasmMemMatchesCoreVal` bit-for-bit. -/
theorem witness_accept_e2e_loader_and_core_match :
    let words : List (BitVec 32) := [
      encPhaseI .constI13 1#6 0#6 1#13,
      encPhaseR .convert 1#6 1#6 0#6,
      encPhaseR .i64Add 0#6 0#6 1#6,
      encPhaseR .retOp 0#6 0#6 0#6
    ]
    let st0 := initCorePhaseState [.vInt 41]
    let st1 := evalPhaseStream words 16 st0
    PhaseMemRel (loadPhaseStateMem words st0 (emptyWasmMem 16)) words st0 ∧
    wasmMemMatchesCoreVal (loadPhaseStateMem words st1 (emptyWasmMem 16)) (.vInt 42) := by
  let words : List (BitVec 32) := [
    encPhaseI .constI13 1#6 0#6 1#13,
    encPhaseR .convert 1#6 1#6 0#6,
    encPhaseR .i64Add 0#6 0#6 1#6,
    encPhaseR .retOp 0#6 0#6 0#6
  ]
  let st0 := initCorePhaseState [.vInt 41]
  let st1 := evalPhaseStream words 16 st0
  have hRel0 : PhaseMemRel (loadPhaseStateMem words st0 (emptyWasmMem 16)) words st0 :=
    loadPhaseStateMem_satisfies_PhaseMemRel words st0 (emptyWasmMem 16) rfl (by decide)
      (by decide) (by decide) (by decide)
  have hRel1 : PhaseMemRel (loadPhaseStateMem words st1 (emptyWasmMem 16)) words st1 :=
    loadPhaseStateMem_satisfies_PhaseMemRel words st1 (emptyWasmMem 16) rfl (by decide)
      (by decide) (by decide) (by decide)
  have hMatch : phaseStateMatchesCoreVal st1 (.vInt 42) := by
    refine ⟨?_, ?_, ?_⟩
    · exact witness_accept_lower_phase_add1.2.1
    · exact witness_accept_lower_phase_add1.2.2.1
    · exact witness_accept_lower_phase_add1.2.2.2
  exact ⟨hRel0, phaseMemRel_matchesCoreVal _ words st1 (.vInt 42) hRel1 hMatch⟩

/-- Negative witness 1 (`¬ VerifiedEndToEnd`): bypassing Stages A/B/C with a hardcoded
    `compileCoreSource` stub that returns bytecode on illegal syntax `"@"` is REJECTED! -/
theorem witness_reject_e2e_evil_compile_stub :
    ∀ (base : EndToEndImpl),
      ¬ VerifiedEndToEnd { base with compileCoreSource := fun _ _ => some [encPhaseR .retOp 0#6 0#6 0#6] } := by
  intro base hv
  have hEq := hv.compileCoreSourceEq "@" "f"
  dsimp only [specCompileCoreSource] at hEq
  cases hParse : base.grammar.parseSource "@" with
  | error e => rw [hParse] at hEq; cases hEq
  | ok prog =>
    rcases (hv.grammarOk.parseSource_iff "@" prog).mp hParse with ⟨toks, hLex, _⟩
    exact witness_reject_grammar_illegal_char ⟨toks, hLex⟩

/-- Negative witness 2 (`¬ VerifiedEndToEnd`): plugging an always-failing grammar stub
    into `EndToEndImpl` is REJECTED! -/
theorem witness_reject_e2e_evil_grammar :
    ∀ (base : EndToEndImpl),
      ¬ VerifiedEndToEnd {
        base with grammar := {
          lex := fun _ => .error "stub"
          parse := fun _ => .error "stub"
          parseSource := fun s =>
            if s == canonicalCoreSource then .ok canonicalCoreAst else .error "stub"
          observe := specObserveGrammar
        }
      } := by
  intro base hv
  exact witness_reject_grammar_evil_stub hv.grammarOk

/-- Negative witness 3 (`¬ VerifiedEndToEnd`): plugging an always-true verifier stub
    into `EndToEndImpl` is REJECTED! -/
theorem witness_reject_e2e_evil_verifier :
    ∀ (base : EndToEndImpl),
      ¬ VerifiedEndToEnd {
        base with verifier := {
          verifyProg := fun _ => true
          proveLiaUnsat := fun _ => none
          proveEGraphEq := fun _ _ => none
          provePropUnsat := fun _ => none
          observe := fun p => coreVerifierObs true p
        }
      } := by
  intro base hv
  exact witness_reject_core_evil_always_true hv.coreOk

/-- Negative witness 4 (`¬ VerifiedEndToEnd`): plugging an unsound Stage 3 `CompilerTV`
    that corrupts `optimizePhase` (`e -> const32 0`) into `EndToEndImpl` is REJECTED! -/
theorem witness_reject_e2e_evil_tv :
    ∀ (base : EndToEndImpl),
      ¬ VerifiedEndToEnd {
        base with compilerTv := {
          base.compilerTv with optimizePhase := fun _ => .const32 0#32
        }
      } := by
  intro base hv
  have hEq := hv.tvOk.phaseOptPreservesSem (.var32 0) [1#32]
  change (0#32 : BitVec 32) = 1#32 at hEq
  cases hEq

/-- Negative witness 5 (`¬ VerifiedEndToEnd`): plugging a lowerer that emits an empty
    `FluxIsa` stream (missing `storeOut`) into `EndToEndImpl` is REJECTED! -/
theorem witness_reject_e2e_evil_lower :
    ∀ (base : EndToEndImpl),
      ¬ VerifiedEndToEnd {
        base with lower := {
          lowerCoreFn := fun _ => none
          lowerPhaseExpr := fun _ => none
          lowerFluxExpr := fun _ _ => some ([], [])
          optLowerPhase := fun _ _ => none
          optLowerFlux := fun _ _ _ _ => none
          sanitizeF32 := fun b => b
          observe := specObserveLower
        }
      } := by
  intro base hv
  exact witness_reject_evil_empty_flux_impl hv.lowerOk

/-- Negative witness 6 (`¬ VerifiedEndToEnd`): plugging corrupted/empty `deck.wasm` bytes
    into `EndToEndImpl` is REJECTED! -/
theorem witness_reject_e2e_evil_wasm :
    ∀ (base : EndToEndImpl),
      ¬ VerifiedEndToEnd {
        base with wasm := { base.wasm with deckWasmBytes := [] }
      } := by
  intro base hv
  have hDec := hv.wasmOk.deckDecodesClean.1
  change decodeWasmModule [] = some base.wasm.deckAst at hDec
  have hNone : decodeWasmModule [] = none := rfl
  rw [hNone] at hDec
  cases hDec

/-- Negative witness 7 (`¬ VerifiedEndToEnd`): plugging an empty WGSL shader list
    into `EndToEndImpl` is REJECTED! -/
theorem witness_reject_e2e_evil_wgsl :
    ∀ (base : EndToEndImpl),
      ¬ VerifiedEndToEnd {
        base with wgsl := { base.wgsl with modules := [] }
      } := by
  intro base hv
  have hMod := hv.wgslOk.exactEightModules
  change ([] : List WgslModuleId) = allWgslModules at hMod
  cases hMod

/-- Negative witness 8 (`¬ VerifiedEndToEnd`): plugging an always-`none` `compileCoreSource`
    stub into `EndToEndImpl` is REJECTED (proving unconditional non-vacuity)! -/
theorem witness_reject_e2e_none_compile_stub :
    ∀ (base : EndToEndImpl),
      ¬ VerifiedEndToEnd { base with compileCoreSource := fun _ _ => none } := by
  intro base hv
  rcases wrela_char_to_bytes_canonical_nonvacuous hv with ⟨_, hSome, _⟩
  cases hSome

/-- Negative witness 9: `wasmMemMatchesCoreVal` strictly rejects trapped (`trapped = 1`),
    unhalted (`halted = 0`), and wrong-register (`regs64[0] ≠ v`) WASM linear memory images! -/
theorem witness_reject_e2e_wasm_mem_mismatch :
    let stTrapped : PhaseExecState :=
      { pc := 0, regs32 := List.replicate 64 0#32, regs64 := List.replicate 64 42#64,
        halted := true, trapped := true }
    let stUnhalted : PhaseExecState :=
      { pc := 0, regs32 := List.replicate 64 0#32, regs64 := List.replicate 64 42#64,
        halted := false, trapped := false }
    let stWrongVal : PhaseExecState :=
      { pc := 0, regs32 := List.replicate 64 0#32, regs64 := List.replicate 64 99#64,
        halted := true, trapped := false }
    ¬ wasmMemMatchesCoreVal (loadPhaseStateMem [] stTrapped (emptyWasmMem 16)) (.vInt 42) ∧
    ¬ wasmMemMatchesCoreVal (loadPhaseStateMem [] stUnhalted (emptyWasmMem 16)) (.vInt 42) ∧
    ¬ wasmMemMatchesCoreVal (loadPhaseStateMem [] stWrongVal (emptyWasmMem 16)) (.vInt 42) := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · intro h
    have hRel := loadPhaseStateMem_satisfies_PhaseMemRel []
      { pc := 0, regs32 := List.replicate 64 0#32, regs64 := List.replicate 64 42#64,
        halted := true, trapped := true } (emptyWasmMem 16) rfl (by decide) (by decide) (by decide) (by decide)
    have hT := hRel.2.2.2.2.2.2.2.2.2.2
    rw [h.2.1] at hT
    cases hT
  · intro h
    have hRel := loadPhaseStateMem_satisfies_PhaseMemRel []
      { pc := 0, regs32 := List.replicate 64 0#32, regs64 := List.replicate 64 42#64,
        halted := false, trapped := false } (emptyWasmMem 16) rfl (by decide) (by decide) (by decide) (by decide)
    have hH := hRel.2.2.2.2.2.2.2.2.2.1
    rw [h.1] at hH
    cases hH
  · intro h
    have hRel := loadPhaseStateMem_satisfies_PhaseMemRel []
      { pc := 0, regs32 := List.replicate 64 0#32, regs64 := List.replicate 64 99#64,
        halted := true, trapped := false } (emptyWasmMem 16) rfl (by decide) (by decide) (by decide) (by decide)
    have hR := hRel.2.2.2.2.2.2.2.1 0 (by omega)
    simp only [Nat.zero_mul, Nat.add_zero] at hR
    rw [h.2.2] at hR
    injection hR with hEq
    have hNe : (BitVec.ofInt 64 42 : BitVec 64) ≠ reg64Get (List.replicate 64 99#64) 0 := by decide
    exact hNe hEq

end Wrela.Spec.EndToEnd
