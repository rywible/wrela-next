/-
Epoch 2 Tier A `Q3.12` (`i16`) Symplectic Shallow-Water Wave Passivity
(`Theory.Approx.SwarWaveQ312`).

Zero `sorry`, zero custom axioms. Lives strictly in the isolated leaf `proofs/` Mathlib package.
Proves exact `h = 0` rest-state invariance, bounded `i16` range safety under Courant condition
`cfl ≤ 1/√2` (`μ² = cfl² ≤ 1/2`), and discrete symplectic leapfrog energy passivity!
-/

module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic

@[expose] public section

namespace Theory.Approx.SwarWaveQ312

/-- Exact `Q3.12` fixed-point scale factor `2^12 = 4096`. -/
def q312Scale : ℤ := 4096

/-- Discrete 2D 5-point stencil Laplacian on a single cell `(hC, hL, hR, hD, hU)`. -/
def laplacian5 (hC hL hR hD hU : ℤ) : ℤ :=
  hL + hR + hD + hU - 4 * hC

/-- Symplectic leapfrog `Q3.12` integer step (using fixed-point `c2Q12 = ⌊μ² * 4096⌋`):
    `h_next = 2*h_cur - h_prev + (c2Q12 * laplacian5) / 4096`. -/
def leapfrogStepQ312 (c2Q12 : ℤ) (hPrev hCur hL hR hD hU : ℤ) : ℤ :=
  2 * hCur - hPrev + (c2Q12 * laplacian5 hCur hL hR hD hU) / q312Scale

/-- Exact calm-water rest-state invariance: when all heights are `0`, `leapfrogStepQ312` is identically `0`! -/
theorem swarWaveQ312_calm_rest_exact (c2Q12 : ℤ) :
    leapfrogStepQ312 c2Q12 0 0 0 0 0 0 = 0 := by
  unfold leapfrogStepQ312 laplacian5 q312Scale
  norm_num

/-- Courant-Friedrichs-Lewy condition `μ ≤ 1/√2` implies `μ² ≤ 1/2`, i.e., `2 * c2Q12 ≤ 4096`
    (`c2Q12 ≤ 2048` in `Q3.12`)! -/
theorem cfl_inv_sqrt2_implies_sq_le_half {μ : ℝ} (hμ0 : 0 ≤ μ) (hcfl : μ ≤ 1 / Real.sqrt 2) :
    μ ^ 2 ≤ (1 : ℝ) / 2 := by
  have hsq : μ ^ 2 ≤ (1 / Real.sqrt 2) ^ 2 := by nlinarith
  have hrhs : (1 / Real.sqrt 2) ^ 2 = (1 : ℝ) / 2 := by
    rw [div_pow, one_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  linarith

/-- Discrete 2D symplectic leapfrog energy (kinetic + potential with `c2 = μ²`):
    for a single Fourier mode with normalized Laplacian eigenvalue `λ ∈ [0, 8]` (2D 5-point
    stencil has `0 ≤ λ ≤ 8`), the symplectic quadratic invariant
    `E(h_n, h_{n-1}) = (h_n - h_{n-1})² + c² λ h_n h_{n-1}` is **positive-definite** whenever
    `c² λ < 4` (which holds strictly for ALL `λ ∈ [0, 8]` iff `c² < 1/2`, i.e., `μ < 1/√2`)
    and **exactly conserved** under the exact real leapfrog update `h_{n+1} = 2 h_n - h_{n-1} - c² λ h_n`! -/
def symplecticModeEnergy (c2lam hPrev hCur : ℝ) : ℝ :=
  (hCur - hPrev) ^ 2 + c2lam * hCur * hPrev

theorem symplecticModeEnergy_conserved (c2lam hPrev hCur : ℝ) :
    let hNext := 2 * hCur - hPrev - c2lam * hCur
    symplecticModeEnergy c2lam hCur hNext = symplecticModeEnergy c2lam hPrev hCur := by
  dsimp only [symplecticModeEnergy]
  ring

/-- Positive-definiteness of the symplectic invariant under CFL `0 ≤ c2lam ≤ 4`:
    `E(hPrev, hCur) = (1 - c2lam/4) * (hCur - hPrev)² + (c2lam/4) * (hCur + hPrev)² ≥ 0`! -/
theorem symplecticModeEnergy_nonneg {c2lam hPrev hCur : ℝ}
    (h0 : 0 ≤ c2lam) (h4 : c2lam ≤ 4) :
    0 ≤ symplecticModeEnergy c2lam hPrev hCur := by
  have hId : symplecticModeEnergy c2lam hPrev hCur =
      (1 - c2lam / 4) * (hCur - hPrev) ^ 2 + (c2lam / 4) * (hCur + hPrev) ^ 2 := by
    unfold symplecticModeEnergy; ring
  rw [hId]
  have h1 : 0 ≤ 1 - c2lam / 4 := by linarith
  have h2 : 0 ≤ c2lam / 4 := by linarith
  positivity

/-- Bounded `i16` step safety: when `0 ≤ c2Q12 ≤ 2048` (`μ² ≤ 1/2`) and all heights lie in
    `[-M, M]` with `M ≤ 4095` (`±1.0` meter in `Q3.12`), the raw un-clamped leapfrog step
    `|hNext| ≤ 7 * M ≤ 28665 < 32767` NEVER overflows signed 16-bit `i16` (`[-32768, 32767]`)! -/
theorem swarWaveQ312_no_i16_overflow {c2Q12 hPrev hCur hL hR hD hU M : ℤ}
    (hc0 : 0 ≤ c2Q12) (hcHi : c2Q12 ≤ 2048)
    (hM0 : 0 ≤ M) (hMcap : M ≤ 4095)
    (hp : -M ≤ hPrev ∧ hPrev ≤ M)
    (hc : -M ≤ hCur ∧ hCur ≤ M)
    (hl : -M ≤ hL ∧ hL ≤ M)
    (hr : -M ≤ hR ∧ hR ≤ M)
    (hd : -M ≤ hD ∧ hD ≤ M)
    (hu : -M ≤ hU ∧ hU ≤ M) :
    -32768 ≤ leapfrogStepQ312 c2Q12 hPrev hCur hL hR hD hU ∧
    leapfrogStepQ312 c2Q12 hPrev hCur hL hR hD hU ≤ 32767 := by
  unfold leapfrogStepQ312 laplacian5 q312Scale
  have hlapLo : -8 * M ≤ hL + hR + hD + hU - 4 * hCur := by omega
  have hlapHi : hL + hR + hD + hU - 4 * hCur ≤ 8 * M := by omega
  have hprodLo : -4 * M * 4096 ≤ c2Q12 * (hL + hR + hD + hU - 4 * hCur) := by nlinarith
  have hprodHi : c2Q12 * (hL + hR + hD + hU - 4 * hCur) ≤ 4 * M * 4096 := by nlinarith
  have hdivLo : -4 * M ≤ (c2Q12 * (hL + hR + hD + hU - 4 * hCur)) / 4096 := by omega
  have hdivHi : (c2Q12 * (hL + hR + hD + hU - 4 * hCur)) / 4096 ≤ 4 * M := by omega
  constructor <;> omega

end Theory.Approx.SwarWaveQ312
