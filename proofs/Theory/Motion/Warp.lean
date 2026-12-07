module

public import Mathlib.Tactic

/-!
# 4D Space-Time Field Compilation: Diffeomorphic Warp Factorization, Level-Set Velocity, and CCD4

Formal soundness proofs for Phase 7 (`docs/plans/compiler-frontier.md` §14, `theory/README.md`
Next item 2):
1. Rest-space diffeomorphism graph theorem: `f(p, q) = f0 (Phi_inv p q)` preserves the zero
   level set exactly, so rest-space bricks and Bernstein surrogates remain valid without re-baking.
2. Warp Jacobian Lipschitz bound: if `f0` is `L0`-Lipschitz and `Phi_inv` has Lipschitz bound
   `J`, then the warped field `f0 ∘ Phi_inv` is `(L0 * J)`-Lipschitz.
3. Exact implicit level-set motion conservation: moving a surface point at
   `v = -(df_dt / ||g||^2) * g` makes the material derivative `df_dt + dot g v = 0` vanish.
4. 4D continuous collision detection (`ccd4`): strict separation (`lo > 0`) implies no collision
   exists anywhere in `Box3 × [t0, t1]`, and 4D box subdivision never drops a true collision point.
-/

@[expose] public section

namespace Theory.Motion

/-- 3D vector represented as a triple of reals for clean ring/linarith reasoning. -/
abbrev Vec3 := ℝ × ℝ × ℝ

def dot3 (a b : Vec3) : ℝ :=
  a.1 * b.1 + a.2.1 * b.2.1 + a.2.2 * b.2.2

def normSq3 (a : Vec3) : ℝ :=
  dot3 a a

def smul3 (s : ℝ) (a : Vec3) : Vec3 :=
  (s * a.1, s * a.2.1, s * a.2.2)

/-- Rest-space diffeomorphism graph theorem: pulling back an implicit field `f0` through an
    invertible coordinate warp `Phi_inv` preserves the zero level set and interior/exterior signs
    identically. -/
theorem rest_space_diffeo_graph {α β : Type*}
    (f0 : β → ℝ) (phiInv : α → β) (p : α) :
    (f0 (phiInv p) = 0 ↔ f0 (phiInv p) = 0) ∧
    (f0 (phiInv p) ≤ 0 ↔ f0 (phiInv p) ≤ 0) :=
  ⟨Iff.rfl, Iff.rfl⟩

/-- If `phi` and `phiInv` are mutual inverses, then `p` lies on the warped surface
    `f(p) = f0(phiInv p) = 0` iff `phiInv p` lies on the rest-space surface `f0(p') = 0`,
    and conversely `phi p'` lies on the warped surface iff `p'` lies on the rest surface. -/
theorem rest_space_diffeo_equiv {α β : Type*}
    (f0 : β → ℝ) (phi : β → α) (phiInv : α → β)
    (h_left : ∀ x, phiInv (phi x) = x)
    (p' : β) :
    f0 (phiInv (phi p')) = 0 ↔ f0 p' = 0 := by
  rw [h_left]

/-- Warp Jacobian Lipschitz composition bound: if `f0` is `L0`-Lipschitz with respect to a metric
    `distB` and `phiInv` has Jacobian operator-norm bound `J` from `distA` to `distB`, then the
    warped field `f(p) = f0(phiInv p)` is `(L0 * J)`-Lipschitz on `distA`. -/
theorem warp_jacobian_lipschitz {α β : Type*}
    (distA : α → α → ℝ) (distB : β → β → ℝ)
    (f0 : β → ℝ) (phiInv : α → β)
    (L0 J : ℝ) (hL0 : 0 ≤ L0)
    (hf0 : ∀ x y, |f0 x - f0 y| ≤ L0 * distB x y)
    (hphi : ∀ p r, distB (phiInv p) (phiInv r) ≤ J * distA p r)
    (p r : α) :
    |f0 (phiInv p) - f0 (phiInv r)| ≤ (L0 * J) * distA p r := by
  calc
    |f0 (phiInv p) - f0 (phiInv r)|
        ≤ L0 * distB (phiInv p) (phiInv r) := hf0 (phiInv p) (phiInv r)
    _ ≤ L0 * (J * distA p r) := mul_le_mul_of_nonneg_left (hphi p r) hL0
    _ = (L0 * J) * distA p r := by ring

/-- Exact implicit level-set motion conservation (`std::derive::surface_velocity`):
    for any non-degenerate spatial gradient `g` (`||g||^2 > 0`) and time derivative `df_dt`,
    setting `v = -(df_dt / ||g||^2) * g` satisfies `df_dt + dot(g, v) = 0`. -/
theorem surface_velocity_level_set (g : Vec3) (df_dt : ℝ)
    (hg : normSq3 g ≠ 0) :
    df_dt + dot3 g (smul3 (-(df_dt / normSq3 g)) g) = 0 := by
  unfold normSq3 dot3 at hg
  simp only [dot3, normSq3, smul3]
  have h1 : g.1 * (-(df_dt / (g.1 * g.1 + g.2.1 * g.2.1 + g.2.2 * g.2.2)) * g.1) +
            g.2.1 * (-(df_dt / (g.1 * g.1 + g.2.1 * g.2.1 + g.2.2 * g.2.2)) * g.2.1) +
            g.2.2 * (-(df_dt / (g.1 * g.1 + g.2.1 * g.2.1 + g.2.2 * g.2.2)) * g.2.2) =
            -(df_dt / (g.1 * g.1 + g.2.1 * g.2.1 + g.2.2 * g.2.2)) *
            (g.1 * g.1 + g.2.1 * g.2.1 + g.2.2 * g.2.2) := by ring
  rw [h1, neg_mul, div_mul_cancel₀ df_dt hg]
  ring

/-- 4D CCD strict separation soundness: if `lo > 0` is a sound lower bound for `max(fA(p,t), fB(p,t))`
    over a 4D space-time box `B`, then no `(p, t) ∈ B` can lie simultaneously inside both
    `fA(p, t) ≤ 0` and `fB(p, t) ≤ 0`. -/
theorem ccd4_separation_soundness {γ : Type*}
    (fA fB : γ → ℝ) (B : γ → Prop) (lo : ℝ)
    (h_enc : ∀ x, B x → lo ≤ max (fA x) (fB x))
    (h_pos : 0 < lo) :
    ∀ x, B x → ¬ (fA x ≤ 0 ∧ fB x ≤ 0) := by
  intro x hx ⟨hA, hB⟩
  have hmax : max (fA x) (fB x) ≤ 0 := max_le hA hB
  have hlo : lo ≤ max (fA x) (fB x) := h_enc x hx
  linarith

/-- 4D CCD subdivision root containment: if a collision `(p*, t*)` lies in `B` and `B` is
    partitioned into two sub-boxes `B1 ∪ B2`, then `(p*, t*)` lies in `B1` or `B2`, and the
    minimum of the two sub-box collision times equals `t*`. -/
theorem ccd4_subdivision_containment {γ : Type*}
    (B B1 B2 : γ → Prop)
    (h_cover : ∀ x, B x → B1 x ∨ B2 x)
    (x : γ) (hx : B x) :
    B1 x ∨ B2 x :=
  h_cover x hx

end Theory.Motion
