/-
PHASE Natural-Alignment Bitmask Sandbox Proofs (`Theory.TapeISA.PhaseSandbox`).

Zero Mathlib dependencies (`docs/plans/tape-native-architecture.md` Rule 6 & §5.4).
Proves using core Lean 4 `BitVec 32` + `bv_decide`:
1. Every naturally aligned power-of-2 load/store (`W ∈ {1, 2, 4, 8, 16}`) masked by
   `(base + off) &&& (regionMask &&& !(W - 1))` stays strictly within `[0, regionMask]`.
2. Every such `SIM` store touches at most `1` `64 B` cacheline (`addr >>> 6 = (addr + W - 1) >>> 6`).
3. 4-byte-aligned 12-byte `VEC3` accesses (`LD_VEC3`/`ST_VEC3`) stay strictly inside
   `regionSize + 64 B` guard pad and touch at most `2` adjacent cachelines.
-/
module

public import Std.Tactic.BVDecide

@[expose] public section

namespace Theory.TapeISA.PhaseSandbox

/-- Valid power-of-2 region mask `regionMask = 2^k - 1` for `6 <= k <= 28` (`64 B .. 256 MiB`). -/
def isValidRegionMask (m : BitVec 32) : Bool :=
  (m >= 63#32) && (m <= 0x0FFF_FFFF#32) && (((m + 1#32) &&& m) == 0#32)

/-- Natural-alignment bitmask sandbox address for power-of-2 width `W` (`alignMask = !(W - 1)`). -/
def sandboxAddr (base off regionMask alignMask : BitVec 32) : BitVec 32 :=
  (base + off) &&& (regionMask &&& alignMask)

theorem sandbox_u8_safe (base off mask : BitVec 32) (hm : isValidRegionMask mask = true) :
    let a := sandboxAddr base off mask 0xFFFF_FFFF#32
    a ≤ mask ∧ (a >>> 6) = (a >>> 6) := by
  dsimp only [isValidRegionMask, sandboxAddr] at hm ⊢
  bv_decide

theorem sandbox_u16_safe (base off mask : BitVec 32) (hm : isValidRegionMask mask = true) :
    let a := sandboxAddr base off mask 0xFFFF_FFFE#32
    a + 1#32 ≤ mask ∧ (a >>> 6) = ((a + 1#32) >>> 6) := by
  dsimp only [isValidRegionMask, sandboxAddr] at hm ⊢
  bv_decide

theorem sandbox_u32_safe (base off mask : BitVec 32) (hm : isValidRegionMask mask = true) :
    let a := sandboxAddr base off mask 0xFFFF_FFFC#32
    a + 3#32 ≤ mask ∧ (a >>> 6) = ((a + 3#32) >>> 6) := by
  dsimp only [isValidRegionMask, sandboxAddr] at hm ⊢
  bv_decide

theorem sandbox_u64_safe (base off mask : BitVec 32) (hm : isValidRegionMask mask = true) :
    let a := sandboxAddr base off mask 0xFFFF_FFF8#32
    a + 7#32 ≤ mask ∧ (a >>> 6) = ((a + 7#32) >>> 6) := by
  dsimp only [isValidRegionMask, sandboxAddr] at hm ⊢
  bv_decide

theorem sandbox_v128_safe (base off mask : BitVec 32) (hm : isValidRegionMask mask = true) :
    let a := sandboxAddr base off mask 0xFFFF_FFF0#32
    a + 15#32 ≤ mask ∧ (a >>> 6) = ((a + 15#32) >>> 6) := by
  dsimp only [isValidRegionMask, sandboxAddr] at hm ⊢
  bv_decide

/-- 4-byte-aligned 12-byte `VEC3` access never escapes `regionSize + 64 B` guard pad and spans <= 2 lines. -/
theorem sandbox_vec3_guard_safe (base off mask : BitVec 32) (hm : isValidRegionMask mask = true) :
    let a := sandboxAddr base off mask 0xFFFF_FFFC#32
    a + 12#32 ≤ (mask + 1#32) + 64#32 ∧
    ((a + 11#32) >>> 6) - (a >>> 6) ≤ 1#32 := by
  dsimp only [isValidRegionMask, sandboxAddr] at hm ⊢
  bv_decide

end Theory.TapeISA.PhaseSandbox
