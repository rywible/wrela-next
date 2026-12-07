/-
Spatial LBVH & 30-Bit Morton Curve Proofs (`Wrela.Proof.SpatialBvh`).

Verified-SAT Tier (`bv_decide` on 30-bit Morton bit-interleaving disjointness & injectivity)
+ constructs `VerifiedSpatialBvh` proving BOTH completeness AND soundness against `Wrela.Spec.SpatialBvh`.
-/

import Std.Tactic.BVDecide
import Wrela.Spec.SpatialBvh
import Wrela.Impl.Wgsl.EmitWgsl

namespace Wrela.Proof.SpatialBvh

open Wrela.Spec.Genesis
open Wrela.Spec.SpatialBvh
open Wrela.Impl.Wgsl.EmitWgsl

theorem morton3D_channels_disjoint (x y z : BitVec 32) :
    ((expandBits10 x <<< 2) &&& (expandBits10 y <<< 1) = 0#32) ∧
    ((expandBits10 x <<< 2) &&& expandBits10 z = 0#32) ∧
    ((expandBits10 y <<< 1) &&& expandBits10 z = 0#32) := by
  unfold expandBits10
  bv_decide

theorem morton3D_injective (x1 y1 z1 x2 y2 z2 : BitVec 32)
    (hx1 : x1 < 1024#32) (hy1 : y1 < 1024#32) (hz1 : z1 < 1024#32)
    (hx2 : x2 < 1024#32) (hy2 : y2 < 1024#32) (hz2 : z2 < 1024#32)
    (heq : morton3D x1 y1 z1 = morton3D x2 y2 z2) :
    x1 = x2 ∧ y1 = y2 ∧ z1 = z2 := by
  unfold morton3D clamp10 expandBits10 at heq
  bv_decide

def refSpatialBvh : SpatialBvhImpl := {
  query := bvhQuery
  observe := fun t => {
    memImage := [], outputWords := [], simHash := 0#128, stepsUsed := t.entries.length,
    gpuBarrierUniform := true, vramDisjoint := true, enclosureValid := t.checkConservative
  }
}

theorem verifiedSpatialBvhWitness : VerifiedSpatialBvh refSpatialBvh := {
  complete := bvhQuery_complete
  sound := bvhQuery_sound
}

/-- Structural Impl binding: both LBVH/visibility WGSL pipelines (`deck_trace.wgsl`, `deck_visbuf.wgsl`)
    exist in the fixed `EmitWgsl.allDeckModuleSpecs` table and satisfy the `16 KiB` SRAM budget. -/
theorem bvh_wgsl_modules_present_and_bounded :
    allDeckModuleSpecs.any (fun m => m.id == .deckTrace && m.workgroupSramBytes ≤ 16384) = true ∧
    allDeckModuleSpecs.any (fun m => m.id == .deckVisbuf && m.workgroupSramBytes ≤ 16384) = true := by
  decide

end Wrela.Proof.SpatialBvh
