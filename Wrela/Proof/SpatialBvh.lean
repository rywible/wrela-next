/-
Spatial LBVH & 30-Bit Morton Curve Proofs (`Wrela.Proof.SpatialBvh`).

Verified-SAT Tier (`bv_decide` on 30-bit Morton bit-interleaving disjointness & injectivity)
+ constructs `VerifiedSpatialBvh` proving BOTH completeness AND soundness against `Wrela.Spec.SpatialBvh`.
-/

import Std.Tactic.BVDecide
import Wrela.Spec.SpatialBvh
import Wrela.Impl.Wgsl.EmitFluxVm

namespace Wrela.Proof.SpatialBvh

open Wrela.Spec.Genesis
open Wrela.Spec.SpatialBvh
open Wrela.Impl.Wgsl.EmitFluxVm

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

theorem verifiedSpatialBvhWitness : VerifiedSpatialBvh runtimeSpatialBvhImpl := {
  complete := bvhQuery_complete
  sound := bvhQuery_sound
}

/-- Structural Impl binding: both LBVH/visibility Epoch 2 WGSL pipelines (`deck_trace_vm.wgsl`, `deck_visbuf.wgsl`)
    exist in the fixed `EmitFluxVm.allEpoch2PassDescs` table and satisfy the SRAM budget. -/
theorem bvh_wgsl_modules_present_and_bounded :
    allEpoch2PassDescs.any (fun m => m.pass == .traceVm && m.workgroupSramBytes ≤ 4096) = true ∧
    allEpoch2PassDescs.any (fun m => m.pass == .visbuf && m.workgroupSramBytes == 0) = true := by
  decide

end Wrela.Proof.SpatialBvh
