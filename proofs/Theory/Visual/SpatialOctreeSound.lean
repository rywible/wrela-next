/-
Leaf Mathlib Real-Analysis Soundness for Epoch 3 Track C3 `SpatialCert`
(`Theory.Visual.SpatialOctreeSound`).

Proves over `ℝ` with zero `sorry` and zero custom axioms:
1. `octree_leaf_separation_sound`: leaf-level lower bounds `jA.lo ≤ fA(p)` and `jB.lo ≤ fB(p)`
   satisfying `checkOctreeSeparation`'s disjunction prove `fA(p) + fB(p) ≥ minSum ∨ fA(p) ≥ max 0 minSum ∨ fB(p) ≥ max 0 minSum`
   (proving non-interpenetration for `minSum = -tol` and clearance for `minSum = clearance`!).
2. `octant_split_covers_box`: exact 8-octant midpoint partition covers every point `p ∈ box` over `ℝ³`.
3. `lipschitz_corridor_segment_sound`: for any `L`-Lipschitz world SDF `d_world : ℝ³ → ℝ`,
   if `d_world(mid) ≥ L * (r_caps + halfLen)` and `dist3R(p, mid) ≤ halfLen`, then EVERY point `x`
   inside the capsule ball `dist3R(x, p) ≤ r_caps` satisfies `d_world(x) ≥ 0` (100% collision-free!).
-/

import Theory.Visual.FieldAdSound
import Wrela.Spec.Epoch2.ApproxConst
import Wrela.Spec.Epoch3.VisualCert

namespace Theory.Visual.SpatialOctreeSound

open Theory.Visual.FieldAdSound
open Wrela.Spec.Epoch2.ApproxConst
open Wrela.Spec.Epoch3.VisualCert

/-- **Octree Leaf Separation & Non-Interpenetration Soundness Over `ℝ`:**
    If `loA ≤ fA`, `loB ≤ fB`, and `loA + loB ≥ minSum ∨ loA ≥ max 0 minSum ∨ loB ≥ max 0 minSum`,
    then `fA + fB ≥ minSum ∨ fA ≥ max 0 minSum ∨ fB ≥ max 0 minSum` (proving zero interpenetration
    beyond `tol` when `minSum = -tol`, and at least `clearance` separation when `minSum = clearance`!). -/
theorem octree_leaf_separation_sound (loA loB fA fB minSum : ℝ)
    (hA : loA ≤ fA) (hB : loB ≤ fB)
    (hLeaf : loA + loB ≥ minSum ∨ loA ≥ max 0 minSum ∨ loB ≥ max 0 minSum) :
    fA + fB ≥ minSum ∨ fA ≥ max 0 minSum ∨ fB ≥ max 0 minSum := by
  rcases hLeaf with hSum | hLoA | hLoB
  · left; linarith
  · right; left; linarith
  · right; right; linarith

/-- **Exact 8-Octant Midpoint Cover Theorem Over `ℝ³`:**
    For any real box `[x0, x1] × [y0, y1] × [z0, z1]` and any midpoint `(mx, my, mz)`,
    every point `(x, y, z)` in the box lies in one of the 8 half-space octants split at `(mx, my, mz)`. -/
theorem octant_split_covers_box (x0 x1 y0 y1 z0 z1 mx my mz x y z : ℝ)
    (hx0 : x0 ≤ x) (hx1 : x ≤ x1)
    (hy0 : y0 ≤ y) (hy1 : y ≤ y1)
    (hz0 : z0 ≤ z) (hz1 : z ≤ z1) :
    ((x0 ≤ x ∧ x ≤ mx) ∨ (mx ≤ x ∧ x ≤ x1)) ∧
    ((y0 ≤ y ∧ y ≤ my) ∨ (my ≤ y ∧ y ≤ y1)) ∧
    ((z0 ≤ z ∧ z ≤ mz) ∨ (mz ≤ z ∧ z ≤ z1)) := by
  refine ⟨?_, ?_, ?_⟩
  · rcases le_total x mx with h | h
    · exact Or.inl ⟨hx0, h⟩
    · exact Or.inr ⟨h, hx1⟩
  · rcases le_total y my with h | h
    · exact Or.inl ⟨hy0, h⟩
    · exact Or.inr ⟨h, hy1⟩
  · rcases le_total z mz with h | h
    · exact Or.inl ⟨hz0, h⟩
    · exact Or.inr ⟨h, hz1⟩

/-- Triangle inequality for `dist3R` over `ℝ³`. -/
theorem dist3R_triangle (a b c : ℝ × ℝ × ℝ) :
    dist3R a c ≤ dist3R a b + dist3R b c := by
  unfold dist3R
  set ux := a.1 - b.1; set uy := a.2.1 - b.2.1; set uz := a.2.2 - b.2.2
  set vx := b.1 - c.1; set vy := b.2.1 - c.2.1; set vz := b.2.2 - c.2.2
  have hu : 0 ≤ ux ^ 2 + uy ^ 2 + uz ^ 2 := by positivity
  have hv : 0 ≤ vx ^ 2 + vy ^ 2 + vz ^ 2 := by positivity
  have hRhs : 0 ≤ Real.sqrt (ux ^ 2 + uy ^ 2 + uz ^ 2) + Real.sqrt (vx ^ 2 + vy ^ 2 + vz ^ 2) := by positivity
  rw [← Real.sqrt_sq hRhs]
  apply Real.sqrt_le_sqrt
  rw [add_sq, Real.sq_sqrt hu, Real.sq_sqrt hv]
  have hCS : (ux * vx + uy * vy + uz * vz) ^ 2 ≤
      (ux ^ 2 + uy ^ 2 + uz ^ 2) * (vx ^ 2 + vy ^ 2 + vz ^ 2) := by
    have hLag :
        (ux ^ 2 + uy ^ 2 + uz ^ 2) * (vx ^ 2 + vy ^ 2 + vz ^ 2) - (ux * vx + uy * vy + uz * vz) ^ 2 =
        (ux * vy - uy * vx) ^ 2 + (ux * vz - uz * vx) ^ 2 + (uy * vz - uz * vy) ^ 2 := by ring
    nlinarith [sq_nonneg (ux * vy - uy * vx), sq_nonneg (ux * vz - uz * vx), sq_nonneg (uy * vz - uz * vy)]
  have hDot : ux * vx + uy * vy + uz * vz ≤
      Real.sqrt (ux ^ 2 + uy ^ 2 + uz ^ 2) * Real.sqrt (vx ^ 2 + vy ^ 2 + vz ^ 2) := by
    rw [← Real.sqrt_mul hu]
    calc ux * vx + uy * vy + uz * vz
        ≤ |ux * vx + uy * vy + uz * vz| := le_abs_self _
      _ = Real.sqrt ((ux * vx + uy * vy + uz * vz) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
      _ ≤ Real.sqrt ((ux ^ 2 + uy ^ 2 + uz ^ 2) * (vx ^ 2 + vy ^ 2 + vz ^ 2)) := Real.sqrt_le_sqrt hCS
  have hId : (a.1 - c.1) ^ 2 + (a.2.1 - c.2.1) ^ 2 + (a.2.2 - c.2.2) ^ 2 =
      (ux ^ 2 + uy ^ 2 + uz ^ 2) + 2 * (ux * vx + uy * vy + uz * vz) + (vx ^ 2 + vy ^ 2 + vz ^ 2) := by
    simp only [ux, uy, uz, vx, vy, vz]; ring
  linarith

/-- **1D Lipschitz Capsule-Corridor Collision-Free Soundness Theorem Over `ℝ³`:**
    For any `L`-Lipschitz world SDF `dWorld : ℝ³ → ℝ` over the Minkowski-inflated capsule volume,
    if the midpoint clearance satisfies `dWorld mid ≥ L * (rCaps + halfLen)`, then for EVERY point
    `p` on the centerline segment (`dist3R mid p ≤ halfLen`) and EVERY point `x` inside the
    swept capsule ball (`dist3R p x ≤ rCaps`), we have `dWorld x ≥ 0` (100% collision-free!). -/
theorem lipschitz_corridor_segment_sound
    (dWorld : ℝ × ℝ × ℝ → ℝ) (L rCaps halfLen : ℝ) (mid p x : ℝ × ℝ × ℝ)
    (hLip : ∀ a b, |dWorld a - dWorld b| ≤ L * dist3R a b)
    (hL : 0 ≤ L)
    (hClear : L * (rCaps + halfLen) ≤ dWorld mid)
    (hSeg : dist3R mid p ≤ halfLen)
    (hCaps : dist3R p x ≤ rCaps) :
    0 ≤ dWorld x := by
  have hTri : dist3R mid x ≤ dist3R mid p + dist3R p x := dist3R_triangle mid p x
  have hDist : dist3R mid x ≤ rCaps + halfLen := by linarith
  have hDiff : dWorld mid - dWorld x ≤ L * dist3R mid x := (abs_le.mp (hLip mid x)).2
  have hBound : L * dist3R mid x ≤ L * (rCaps + halfLen) := mul_le_mul_of_nonneg_left hDist hL
  linarith

end Theory.Visual.SpatialOctreeSound
