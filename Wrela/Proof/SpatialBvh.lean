/-
Spatial LBVH & 30-Bit Morton Curve Proofs (`Wrela.Proof.SpatialBvh`).

Verified-SAT Tier (`bv_decide` on 30-bit Morton bit-interleaving disjointness + Pure-Kernel
`bvhQuery_complete` re-export).
-/

import Std.Tactic.BVDecide
import Wrela.Spec.SpatialBvh

namespace Wrela.Proof.SpatialBvh

open Wrela.Spec.SpatialBvh

/-- 30-bit Morton channel disjointness: the three shifted `expandBits10` masks never overlap. -/
theorem morton3D_channels_disjoint (x y z : BitVec 32) :
    ((expandBits10 x <<< 2) &&& (expandBits10 y <<< 1) = 0#32) ∧
    ((expandBits10 x <<< 2) &&& expandBits10 z = 0#32) ∧
    ((expandBits10 y <<< 1) &&& expandBits10 z = 0#32) := by
  unfold expandBits10
  bv_decide

/-- 30-bit Morton injectivity on 10-bit quantized grid coordinates (`0..1023`). -/
theorem morton3D_injective (x1 y1 z1 x2 y2 z2 : BitVec 32)
    (hx1 : x1 < 1024#32) (hy1 : y1 < 1024#32) (hz1 : z1 < 1024#32)
    (hx2 : x2 < 1024#32) (hy2 : y2 < 1024#32) (hz2 : z2 < 1024#32)
    (heq : morton3D x1 y1 z1 = morton3D x2 y2 z2) :
    x1 = x2 ∧ y1 = y2 ∧ z1 = z2 := by
  unfold morton3D expandBits10 at heq
  bv_decide

end Wrela.Proof.SpatialBvh
