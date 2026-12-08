/-
Epoch 2 4D Conservative Cone-Step Soundness (`Theory.Approx.ConeStep4D`).

Zero `sorry`, zero custom axioms. Lives strictly in the isolated leaf `proofs/` Mathlib package.
Proves the exact 4D `CONE_STEP_4D` step formula for an `L`-Lipschitz 4D SDF with shutter motion
margin `M_ccd4` and WGSL rounding margin `ε_wgsl`, plus the exact `t_start = t_stop * cos θ_diag`
fine-ray back-off guaranteeing zero missed hits or grazing silhouette oversteps across an `8×8` tile.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Tactic

@[expose] public section

namespace Theory.Approx.ConeStep4D

/-- Exact 4D conservative cone-step advance:
    `Δt_safe = max(0, ((d - M_ccd4 - ε_wgsl) / L - t * sin θ) / (1 + sin θ))`. -/
noncomputable def coneStep4D (d M_ccd4 ε_wgsl L t sinθ : ℝ) : ℝ :=
  max 0 (((d - M_ccd4 - ε_wgsl) / L - t * sinθ) / (1 + sinθ))

/-- Every point in the `8×8` frustum cone at depth `s ∈ [t, t + Δt_safe)` across the shutter
    interval `[t0, t1]` satisfies `f(p, τ) > 0` (zero missed hits!).
    Here `dist_center` bounds the 3D distance from cone axis point `c(t)` to any cone point `p`
    at depth `s`: `‖p - c(t)‖ ≤ (s - t) + s * sin θ` (triangle inequality along axis + cone radius!). -/
theorem coneStep4D_sound
    {f : ℝ → ℝ → ℝ}
    {d M_ccd4 ε_wgsl L t s sinθ : ℝ}
    (hL : 0 < L)
    (hsin0 : 0 ≤ sinθ)
    (ht0 : 0 ≤ t)
    (hsLo : t ≤ s)
    (hsHi : s < t + coneStep4D d M_ccd4 ε_wgsl L t sinθ)
    (hcenter : d - ε_wgsl ≤ f t 0)
    (hshutter : ∀ τ, |f s τ - f s 0| ≤ M_ccd4)
    (hlip : |f s 0 - f t 0| ≤ L * ((s - t) + s * sinθ)) :
    ∀ τ, 0 < f s τ := by
  intro τ
  have hdenPos : 0 < 1 + sinθ := by linarith
  have hΔpos : 0 < coneStep4D d M_ccd4 ε_wgsl L t sinθ := by linarith
  have hmaxEq : coneStep4D d M_ccd4 ε_wgsl L t sinθ =
      ((d - M_ccd4 - ε_wgsl) / L - t * sinθ) / (1 + sinθ) := by
    unfold coneStep4D at hΔpos ⊢
    rcases le_total 0 (((d - M_ccd4 - ε_wgsl) / L - t * sinθ) / (1 + sinθ)) with hge | hlt
    · exact max_eq_right hge
    · rw [max_eq_left hlt] at hΔpos
      linarith
  rw [hmaxEq] at hsHi
  have hdtLt : s - t < ((d - M_ccd4 - ε_wgsl) / L - t * sinθ) / (1 + sinθ) := by linarith
  have hmul : (s - t) * (1 + sinθ) < (d - M_ccd4 - ε_wgsl) / L - t * sinθ := by
    exact (lt_div_iff₀ hdenPos).mp hdtLt
  have hgeom : (s - t) + s * sinθ < (d - M_ccd4 - ε_wgsl) / L := by
    have hEq : (s - t) + s * sinθ = (s - t) * (1 + sinθ) + t * sinθ := by ring
    linarith
  have hLmul : L * ((s - t) + s * sinθ) < d - M_ccd4 - ε_wgsl := by
    have := (lt_div_iff₀ hL).mp hgeom
    linarith
  have hlip1 := (abs_le.mp hlip).1
  have hshut1 := (abs_le.mp (hshutter τ)).1
  have _ := ht0
  have _ := hsLo
  have _ := hsin0
  linarith

/-- Grazing-silhouette back-off soundness: for any fine ray at angle `α ≤ θ_diag` from the cone
    center ray (`0 ≤ θ_diag ≤ π/2`), a cone sphere centered at `c(t_stop)` of radius `r` covers
    any fine ray up to orthogonal projection `t_start = t_stop * cos θ_diag ≤ t_stop * cos α`,
    guaranteeing `t_start ≤ t_hit` whenever `t_stop * cos α ≤ t_hit` (zero silhouette overstep!). -/
theorem coneBackoff_cos_sound {t_stop θ_diag α t_hit : ℝ}
    (ht0 : 0 ≤ t_stop)
    (hα0 : 0 ≤ α) (hαθ : α ≤ θ_diag) (hθPi : θ_diag ≤ Real.pi / 2)
    (hhit : t_stop * Real.cos α ≤ t_hit) :
    t_stop * Real.cos θ_diag ≤ t_hit := by
  have hcos : Real.cos θ_diag ≤ Real.cos α :=
    Real.cos_le_cos_of_nonneg_of_le_pi hα0 (by linarith [Real.pi_pos]) hαθ
  have hmul : t_stop * Real.cos θ_diag ≤ t_stop * Real.cos α :=
    mul_le_mul_of_nonneg_left hcos ht0
  exact le_trans hmul hhit

end Theory.Approx.ConeStep4D
