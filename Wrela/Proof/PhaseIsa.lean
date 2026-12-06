/-
PHASE ISA Natural-Alignment Bitmask Sandbox & Underflow-Safe Clamp Proofs
(`Wrela.Proof.PhaseIsa`).

Verified-SAT Tier (`bv_decide` re-evaluated directly by `wrela-audit`).
Constructs `VerifiedPhaseIsa` proving zero region escape and single-cacheline containment
for all `W ∈ {1, 2, 4, 8, 16}` (`LD_VEC3`/`ST_VEC3` deleted per Rule 10) plus branchless
`MEM_COPY_R` clamp safety for all `BitVec 32` inputs.
-/

import Std.Tactic.BVDecide
import Wrela.Spec.PhaseIsa

namespace Wrela.Proof.PhaseIsa

open Wrela.Spec.PhaseIsa

theorem sandbox_u8_safe (base off mask : BitVec 32) (hm : isValidRegionMask mask = true) :
    sandboxAddr base off mask 0xFFFFFFFF#32 ≤ mask := by
  dsimp only [isValidRegionMask, sandboxAddr] at hm ⊢
  bv_decide

theorem sandbox_u16_safe (base off mask : BitVec 32) (hm : isValidRegionMask mask = true) :
    let a := sandboxAddr base off mask 0xFFFFFFFE#32
    a + 1#32 ≤ mask ∧ (a >>> 6) = ((a + 1#32) >>> 6) := by
  dsimp only [isValidRegionMask, sandboxAddr] at hm ⊢
  bv_decide

theorem sandbox_u32_safe (base off mask : BitVec 32) (hm : isValidRegionMask mask = true) :
    let a := sandboxAddr base off mask 0xFFFFFFFC#32
    a + 3#32 ≤ mask ∧ (a >>> 6) = ((a + 3#32) >>> 6) := by
  dsimp only [isValidRegionMask, sandboxAddr] at hm ⊢
  bv_decide

theorem sandbox_u64_safe (base off mask : BitVec 32) (hm : isValidRegionMask mask = true) :
    let a := sandboxAddr base off mask 0xFFFFFFF8#32
    a + 7#32 ≤ mask ∧ (a >>> 6) = ((a + 7#32) >>> 6) := by
  dsimp only [isValidRegionMask, sandboxAddr] at hm ⊢
  bv_decide

theorem sandbox_v128_safe (base off mask : BitVec 32) (hm : isValidRegionMask mask = true) :
    let a := sandboxAddr base off mask 0xFFFFFFF0#32
    a + 15#32 ≤ mask ∧ (a >>> 6) = ((a + 15#32) >>> 6) := by
  dsimp only [isValidRegionMask, sandboxAddr] at hm ⊢
  bv_decide

theorem memCopyClampLen_safe (len dstSz dstOff srcSz srcOff : BitVec 32) :
    let n := memCopyClampLen len dstSz dstOff srcSz srcOff
    n ≤ len ∧ (dstOff ≤ dstSz → n ≤ dstSz - dstOff) ∧ (srcOff ≤ srcSz → n ≤ srcSz - srcOff) := by
  dsimp only [memCopyClampLen]
  bv_decide

theorem verifiedPhaseIsaWitness : VerifiedPhaseIsa := {
  u8Safe := sandbox_u8_safe
  u16Safe := sandbox_u16_safe
  u32Safe := sandbox_u32_safe
  u64Safe := sandbox_u64_safe
  v128Safe := sandbox_v128_safe
  clampSafe := memCopyClampLen_safe
}

end Wrela.Proof.PhaseIsa
