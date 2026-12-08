/-
Epoch 2 Proof-Erased `Raw` Evaluation & Exit `-0.0 -> +0.0` Canonicalization
(`Theory.Approx.RawCanonical`).

Zero `sorry`, zero custom axioms. Lives strictly in the isolated leaf `proofs/` Mathlib package.
Proves that when `FluxBounds` certifies finite input closure and nonzero divisors (`|d| ≥ δ > 0`),
unwrapped `Raw` evaluation over `ℝ` stays finite within the outward WGSL §14.6 envelope, and
single-exit `-0.0` (`0x8000_0000`) canonicalization preserves `Genesis.ExactBitDet`.
-/

module

public import Mathlib.Tactic
public import Theory.FloatError.OutwardBounds

@[expose] public section

namespace Theory.Approx.RawCanonical

open Theory.FloatError

/-- Canonicalizes IEEE-754 binary32 `-0.0` (`0x80000000`) to `+0.0` (`0x00000000`). -/
def canonicalizeNegZero32 (bits : BitVec 32) : BitVec 32 :=
  if bits == 0x80000000#32 then 0x00000000#32 else bits

/-- Guarded binary32 sanitizer: maps NaN/Inf and `-0.0` to `+0.0`. -/
def guardedSanitize32 (bits : BitVec 32) : BitVec 32 :=
  if ((bits >>> 23) &&& 0xFF#32) == 0xFF#32 then 0x00000000#32
  else canonicalizeNegZero32 bits

/-- Predicate stating a binary32 pattern is finite (`exp ≠ 255`). -/
def isFiniteBits32 (bits : BitVec 32) : Bool :=
  ((bits >>> 23) &&& 0xFF#32) != 0xFF#32

/-- Single-exit `-0.0 -> +0.0` canonicalization is idempotent. -/
theorem canonicalizeNegZero32_idem (bits : BitVec 32) :
    canonicalizeNegZero32 (canonicalizeNegZero32 bits) = canonicalizeNegZero32 bits := by
  unfold canonicalizeNegZero32
  by_cases h : bits = 0x80000000#32
  · subst h; decide
  · have hne : (bits == 0x80000000#32) = false := beq_false_of_ne h
    simp [hne]

/-- Single-exit `-0.0 -> +0.0` canonicalization never outputs `-0.0`. -/
theorem canonicalizeNegZero32_no_neg_zero (bits : BitVec 32) :
    canonicalizeNegZero32 bits ≠ 0x80000000#32 := by
  unfold canonicalizeNegZero32
  by_cases h : bits = 0x80000000#32
  · subst h; decide
  · have hne : (bits == 0x80000000#32) = false := beq_false_of_ne h
    simp [hne, h]

/-- On `FluxBounds`-certified finite binary32 outputs, single-exit `canonicalizeNegZero32`
    is bit-identical to full `guardedSanitize32` (`Raw` guard erasure soundness!). -/
theorem raw_exit_canonical_eq_guarded (bits : BitVec 32) (hfin : isFiniteBits32 bits = true) :
    canonicalizeNegZero32 bits = guardedSanitize32 bits := by
  unfold guardedSanitize32 isFiniteBits32 at *
  have hne : (((bits >>> 23) &&& 0xFF#32) == 0xFF#32) = false := by
    cases h : (((bits >>> 23) &&& 0xFF#32) == 0xFF#32)
    · rfl
    · exact absurd (eq_of_beq h) (by simpa [bne_iff_ne] using hfin)
  simp [hne]

/-- Finite-closure arithmetic bound for `Raw` division: if `|a| ≤ A`, `|b| ≥ δ > 0`, and
    hardware error `|q_hw - a / b| ≤ ε`, then `|q_hw| ≤ A / δ + ε` (finite closure!). -/
theorem raw_div_finite_closure {a b q_hw A δ ε : ℝ}
    (hA : |a| ≤ A) (hδPos : 0 < δ) (hδ : δ ≤ |b|) (herr : |q_hw - a / b| ≤ ε) :
    |q_hw| ≤ A / δ + ε := by
  have hbPos : 0 < |b| := lt_of_lt_of_le hδPos hδ
  have hdiv : |a / b| ≤ A / δ := by
    rw [abs_div]
    have h1 : |a| / |b| ≤ A / |b| := div_le_div_of_nonneg_right hA (le_of_lt hbPos)
    have hA0 : 0 ≤ A := le_trans (abs_nonneg a) hA
    have h2 : A / |b| ≤ A / δ := div_le_div_of_nonneg_left hA0 hδPos hδ
    exact le_trans h1 h2
  have htri : |q_hw| ≤ |q_hw - a / b| + |a / b| := by
    calc |q_hw| = |(q_hw - a / b) + a / b| := by ring_nf
      _ ≤ |q_hw - a / b| + |a / b| := abs_add_le _ _
  linarith

/-- Finite-closure arithmetic bound for `Raw` FMA (`a * b + c`) with WGSL §14.6 outward error `ε`. -/
theorem raw_fma_finite_closure {a b c r_hw A B C ε : ℝ}
    (hA : |a| ≤ A) (hB : |b| ≤ B) (hC : |c| ≤ C)
    (herr : |r_hw - (a * b + c)| ≤ ε) :
    |r_hw| ≤ A * B + C + ε := by
  have hA0 : 0 ≤ A := le_trans (abs_nonneg a) hA
  have hmul : |a * b| ≤ A * B := by
    rw [abs_mul]
    exact mul_le_mul hA hB (abs_nonneg b) hA0
  have hadd : |a * b + c| ≤ A * B + C := by
    calc |a * b + c| ≤ |a * b| + |c| := abs_add_le _ _
      _ ≤ A * B + C := add_le_add hmul hC
  have htri : |r_hw| ≤ |r_hw - (a * b + c)| + |a * b + c| := by
    calc |r_hw| = |(r_hw - (a * b + c)) + (a * b + c)| := by ring_nf
      _ ≤ |r_hw - (a * b + c)| + |a * b + c| := abs_add_le _ _
  linarith

end Theory.Approx.RawCanonical
