/-
Epoch 2 Per-Brick Affine-Interval Pruning Exactness (`Theory.Approx.BrickPrune`).

Zero `sorry`, zero custom axioms. Lives strictly in the isolated leaf `proofs/` Mathlib package.
Proves that on any brick domain `Ω_b`, dropping a `min`/`max`/`GAMMA` branch whose outward-rounded
interval strictly separates from the sibling interval yields `‖f_pruned - f‖_∞ = 0` on `Ω_b`!
-/

module

public import Mathlib.Tactic
public import Theory.FloatError.OutwardBounds

@[expose] public section

namespace Theory.Approx.BrickPrune

open Theory.FloatError

/-- Outward-rounded real interval `[lo, hi]`. -/
structure RealInterval where
  lo : ℝ
  hi : ℝ

/-- Enclosure predicate for a function `f` over domain `Ω`. -/
def Encloses {α : Type*} (Ω : α → Prop) (f : α → ℝ) (I : RealInterval) : Prop :=
  ∀ p, Ω p → I.lo ≤ f p ∧ f p ≤ I.hi

/-- Exact `min` branch pruning: if `I_a.hi < I_b.lo` (with outward WGSL error `ε ≥ 0` already
    absorbed into `I_a`/`I_b`), then `min (f_a p) (f_b p) = f_a p` identically on `Ω`! -/
theorem brick_prune_min_left_exact {α : Type*} {Ω : α → Prop}
    {fa fb : α → ℝ} {Ia Ib : RealInterval}
    (ha : Encloses Ω fa Ia) (hb : Encloses Ω fb Ib)
    (hsep : Ia.hi ≤ Ib.lo) :
    ∀ p, Ω p → min (fa p) (fb p) = fa p := by
  intro p hp
  have h1 := (ha p hp).2
  have h2 := (hb p hp).1
  exact min_eq_left (le_trans (le_trans h1 hsep) h2)

/-- Exact `min` branch pruning with explicit hardware rounding margins `εa, εb ≥ 0`. -/
theorem brick_prune_min_left_wgsl_exact {α : Type*} {Ω : α → Prop}
    {fa fb fa_hw fb_hw : α → ℝ} {Ia Ib : RealInterval} {εa εb : ℝ}
    (ha : Encloses Ω fa Ia) (hb : Encloses Ω fb Ib)
    (herra : ∀ p, Ω p → |fa_hw p - fa p| ≤ εa)
    (herrb : ∀ p, Ω p → |fb_hw p - fb p| ≤ εb)
    (hsep : Ia.hi + εa ≤ Ib.lo - εb) :
    ∀ p, Ω p → min (fa_hw p) (fb_hw p) = fa_hw p := by
  intro p hp
  have hwa := outward_widen_sound (ha p hp) (herra p hp)
  have hwb := outward_widen_sound (hb p hp) (herrb p hp)
  exact min_eq_left (le_trans (le_trans hwa.2 hsep) hwb.1)

/-- Exact `max` branch pruning: if `Ib.hi ≤ Ia.lo`, then `max (fa p) (fb p) = fa p` on `Ω`! -/
theorem brick_prune_max_left_exact {α : Type*} {Ω : α → Prop}
    {fa fb : α → ℝ} {Ia Ib : RealInterval}
    (ha : Encloses Ω fa Ia) (hb : Encloses Ω fb Ib)
    (hsep : Ib.hi ≤ Ia.lo) :
    ∀ p, Ω p → max (fa p) (fb p) = fa p := by
  intro p hp
  have h1 := (ha p hp).1
  have h2 := (hb p hp).2
  exact max_eq_left (le_trans (le_trans h2 hsep) h1)

/-- Exact `GAMMA` (conditional) branch pruning: if guard `g` is strictly positive on `Ω`,
    the `else` branch is dead and `‖f_pruned - f‖_∞ = 0` on `Ω`. -/
theorem brick_prune_gamma_true_exact {α : Type*} {Ω : α → Prop}
    {g ft fe : α → ℝ} {Ig : RealInterval}
    (hg : Encloses Ω g Ig) (hpos : 0 < Ig.lo) :
    ∀ p, Ω p → (if 0 < g p then ft p else fe p) = ft p := by
  intro p hp
  have hgp : 0 < g p := lt_of_lt_of_le hpos (hg p hp).1
  simp [hgp]

/-- Exact `GAMMA` false-branch pruning: if `Ig.hi ≤ 0`, the `then` branch is dead on `Ω`. -/
theorem brick_prune_gamma_false_exact {α : Type*} {Ω : α → Prop}
    {g ft fe : α → ℝ} {Ig : RealInterval}
    (hg : Encloses Ω g Ig) (hnonpos : Ig.hi ≤ 0) :
    ∀ p, Ω p → (if 0 < g p then ft p else fe p) = fe p := by
  intro p hp
  have hgp : ¬ (0 < g p) := not_lt.mpr (le_trans (hg p hp).2 hnonpos)
  simp [hgp]

/-- Zero `L_∞` error corollary for any pruned sub-tape agreeing pointwise on `Ω`. -/
theorem brick_prune_zero_linf_err {α : Type*} {Ω : α → Prop} {f fp : α → ℝ}
    (heq : ∀ p, Ω p → fp p = f p) :
    ∀ p, Ω p → |fp p - f p| = 0 := by
  intro p hp
  rw [heq p hp, sub_self, abs_zero]

end Theory.Approx.BrickPrune
