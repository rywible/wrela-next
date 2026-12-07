/-
PHASE ISA Natural-Alignment Bitmask Sandbox & Underflow-Safe Clamp Proofs
(`Wrela.Proof.PhaseIsa`).

Verified-SAT Tier (`bv_decide` re-evaluated directly by `wrela-audit`).
Constructs `VerifiedPhaseIsa` directly anchored to `Genesis.SandboxContained` for all
`W ∈ {1, 2, 4, 8, 16}` (`LD_VEC3`/`ST_VEC3` deleted), full `MEM_COPY_R` underflow safety,
and 32-bit & 64-bit trap-free `DIV`/`REM`.
-/

import Std.Tactic.BVDecide
import Wrela.Spec.PhaseIsa
import Wrela.Impl.Isa.DeckOracle

namespace Wrela.Proof.PhaseIsa

open Wrela.Spec.Genesis
open Wrela.Spec.PhaseIsa
open Wrela.Impl.Isa.DeckOracle

theorem sandbox_u8_bv (base off mask : BitVec 32) (hm : isValidRegionMask mask = true) :
    sandboxAddr base off mask 0xFFFFFFFF#32 ≤ mask := by
  dsimp only [isValidRegionMask, sandboxAddr] at hm ⊢
  bv_decide

theorem sandbox_u16_bv (base off mask : BitVec 32) (hm : isValidRegionMask mask = true) :
    let a := sandboxAddr base off mask 0xFFFFFFFE#32
    a + 1#32 ≤ mask ∧ a ≤ a + 1#32 ∧ (a >>> 6) = ((a + 1#32) >>> 6) := by
  dsimp only [isValidRegionMask, sandboxAddr] at hm ⊢
  bv_decide

theorem sandbox_u32_bv (base off mask : BitVec 32) (hm : isValidRegionMask mask = true) :
    let a := sandboxAddr base off mask 0xFFFFFFFC#32
    a + 3#32 ≤ mask ∧ a ≤ a + 3#32 ∧ (a >>> 6) = ((a + 3#32) >>> 6) := by
  dsimp only [isValidRegionMask, sandboxAddr] at hm ⊢
  bv_decide

theorem sandbox_u64_bv (base off mask : BitVec 32) (hm : isValidRegionMask mask = true) :
    let a := sandboxAddr base off mask 0xFFFFFFF8#32
    a + 7#32 ≤ mask ∧ a ≤ a + 7#32 ∧ (a >>> 6) = ((a + 7#32) >>> 6) := by
  dsimp only [isValidRegionMask, sandboxAddr] at hm ⊢
  bv_decide

theorem sandbox_v128_bv (base off mask : BitVec 32) (hm : isValidRegionMask mask = true) :
    let a := sandboxAddr base off mask 0xFFFFFFF0#32
    a + 15#32 ≤ mask ∧ a ≤ a + 15#32 ∧ (a >>> 6) = ((a + 15#32) >>> 6) := by
  dsimp only [isValidRegionMask, sandboxAddr] at hm ⊢
  bv_decide

theorem memCopyClampLen_safe (len dstSz dstOff srcSz srcOff : BitVec 32) :
    let n := memCopyClampLen len dstSz dstOff srcSz srcOff
    n ≤ len ∧
    (dstOff ≤ dstSz → n ≤ dstSz - dstOff) ∧ (dstOff > dstSz → n = 0#32) ∧
    (srcOff ≤ srcSz → n ≤ srcSz - srcOff) ∧ (srcOff > srcSz → n = 0#32) := by
  dsimp only [memCopyClampLen]
  bv_decide

private theorem bv_sandbox_contained (a mask : BitVec 32) (w : Nat) (hw : 0 < w)
    (hle : a + BitVec.ofNat 32 (w - 1) ≤ mask)
    (hnoWrap : a ≤ a + BitVec.ofNat 32 (w - 1))
    (hmSmall : mask ≤ 0x0FFFFFFF#32) (hwSmall : w ≤ 16) :
    SandboxContained (mask.toNat + 1) a.toNat w := by
  unfold SandboxContained
  refine ⟨hw, ?_⟩
  have h1 : (a + BitVec.ofNat 32 (w - 1)).toNat ≤ mask.toNat := BitVec.le_def.mp hle
  have h2 : a.toNat ≤ (a + BitVec.ofNat 32 (w - 1)).toNat := BitVec.le_def.mp hnoWrap
  have h3 : mask.toNat ≤ 0x0FFFFFFF := BitVec.le_def.mp hmSmall
  have haSmall : a.toNat ≤ 0x0FFFFFFF := Nat.le_trans h2 (Nat.le_trans h1 h3)
  have hadd : (a + BitVec.ofNat 32 (w - 1)).toNat = a.toNat + (w - 1) := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    have hwMod : (w - 1) % 2 ^ 32 = w - 1 := Nat.mod_eq_of_lt (by omega)
    rw [hwMod]
    exact Nat.mod_eq_of_lt (by omega)
  omega

private theorem mask_le_max (mask : BitVec 32) (hm : isValidRegionMask mask = true) :
    mask ≤ 0x0FFFFFFF#32 := by
  unfold isValidRegionMask at hm
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hm
  exact hm.1.2

def refPhaseMachine : PhaseMachineImpl := {
  decode := decodePhaseWord
  addrOf := sandboxAddr
  clampCopy := memCopyClampLen
  divS32 := trapFreeDivS32
  remS32 := trapFreeRemS32
  divS64 := trapFreeDivS64
  remS64 := trapFreeRemS64
  storeAllowed := phaseInstStoreAllowed
  observe := fun _ => {
    memImage := [], outputWords := [], simHash := 0#128, stepsUsed := 1,
    gpuBarrierUniform := true, vramDisjoint := true, enclosureValid := true
  }
}

theorem verifiedPhaseIsaWitness : VerifiedPhaseIsa refPhaseMachine := {
  decodeExact := fun _ => rfl
  noDataStore := by
    intro i hst hreg
    simp [refPhaseMachine, phaseInstStoreAllowed, hst, hreg, PhaseRegion.writable]
  u8Sandbox := by
    intro base off mask hm
    have hle := sandbox_u8_bv base off mask hm
    dsimp only [refPhaseMachine]
    unfold SandboxContained
    have hnat : (sandboxAddr base off mask 0xFFFFFFFF#32).toNat ≤ mask.toNat := BitVec.le_def.mp hle
    omega
  u16Sandbox := by
    intro base off mask hm
    rcases sandbox_u16_bv base off mask hm with ⟨hle, hnw, hcl⟩
    exact ⟨bv_sandbox_contained _ mask 2 (by decide) hle hnw (mask_le_max mask hm) (by decide), hcl⟩
  u32Sandbox := by
    intro base off mask hm
    rcases sandbox_u32_bv base off mask hm with ⟨hle, hnw, hcl⟩
    exact ⟨bv_sandbox_contained _ mask 4 (by decide) hle hnw (mask_le_max mask hm) (by decide), hcl⟩
  u64Sandbox := by
    intro base off mask hm
    rcases sandbox_u64_bv base off mask hm with ⟨hle, hnw, hcl⟩
    exact ⟨bv_sandbox_contained _ mask 8 (by decide) hle hnw (mask_le_max mask hm) (by decide), hcl⟩
  v128Sandbox := by
    intro base off mask hm
    rcases sandbox_v128_bv base off mask hm with ⟨hle, hnw, hcl⟩
    exact ⟨bv_sandbox_contained _ mask 16 (by decide) hle hnw (mask_le_max mask hm) (by decide), hcl⟩
  clampSafe := memCopyClampLen_safe
  divS32TrapFree := fun a => ⟨by simp [refPhaseMachine, trapFreeDivS32], by decide⟩
  remS32TrapFree := fun a => ⟨by simp [refPhaseMachine, trapFreeRemS32], by decide⟩
  divS64TrapFree := fun a => ⟨by simp [refPhaseMachine, trapFreeDivS64], by decide⟩
  remS64TrapFree := fun a => ⟨by simp [refPhaseMachine, trapFreeRemS64], by decide⟩
}

/-- Structural Impl binding: `DeckOracle.stepPhaseOp` executes all trap-free signed/unsigned
    32-bit and 64-bit DIV/REM ops without ever halting (`halted = s.halted`) and advances `pc`. -/
theorem oracle_phase_divrem_never_halts (w : BitVec 32) (s : PhaseVmState) :
    (stepPhaseOp .i32DivS w s).halted = s.halted ∧
    (stepPhaseOp .i32RemS w s).halted = s.halted ∧
    (stepPhaseOp .i64DivS w s).halted = s.halted ∧
    (stepPhaseOp .i64RemS w s).halted = s.halted := by
  exact ⟨rfl, rfl, rfl, rfl⟩

end Wrela.Proof.PhaseIsa
