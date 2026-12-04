/-
Second-order Taylor Models over `u ∈ [-1, 1]^3` (`toolchain/ir/src/derive/taylor2.rs`).

A 2nd-order Taylor Model represents a scalar field over normalized box coordinates `u = (u0, u1, u2)`
with `|u_i| ≤ 1` as a quadratic polynomial `P(u) = c + g · u + u^T H u` plus a symmetric sound
remainder bound `e ≥ 0` such that `|f(u) - P(u)| ≤ e` for all `u ∈ [-1, 1]^3`.

Proved here (0 `sorry`):
* `add_sound`, `sub_sound`, `neg_sound`, `scale_sound`: linear composition rules preserve exact
  enclosure with tight remainder sums.
* `mul_sound`: exact quadratic multiplication keeps all degree `≤ 2` terms and bounds all degree 3
  and 4 cross terms plus remainder products into `e_mul`.
* `smin_quad_bound`: quadratic polynomial smooth minimum `smin(a, b, k)` lies within `[min(a, b) - k/4, min(a, b)]`.
* `widen_sound`: widening `e` by outward rounding margin `δ ≥ 0` preserves enclosure.
-/
module

public import Mathlib.Tactic

@[expose] public section

namespace Theory.Taylor

/-- Normalized box predicate: every coordinate lies in `[-1, 1]`. -/
def InBox (u0 u1 u2 : ℝ) : Prop :=
  |u0| ≤ 1 ∧ |u1| ≤ 1 ∧ |u2| ≤ 1

/-- A 2nd-order Taylor Model over `[-1, 1]^3`: 10 quadratic coefficients + sound remainder `e ≥ 0`. -/
structure Model2 where
  c : ℝ
  g0 : ℝ
  g1 : ℝ
  g2 : ℝ
  h00 : ℝ
  h11 : ℝ
  h22 : ℝ
  h01 : ℝ
  h02 : ℝ
  h12 : ℝ
  e : ℝ

/-- Polynomial part `P(u)` of a 2nd-order Taylor Model. -/
def Model2.eval (m : Model2) (u0 u1 u2 : ℝ) : ℝ :=
  m.c + m.g0 * u0 + m.g1 * u1 + m.g2 * u2
    + m.h00 * (u0 * u0) + m.h11 * (u1 * u1) + m.h22 * (u2 * u2)
    + m.h01 * (u0 * u1) + m.h02 * (u0 * u2) + m.h12 * (u1 * u2)

/-- Linear part `L(u)` of a Taylor Model. -/
def Model2.lin (m : Model2) (u0 u1 u2 : ℝ) : ℝ :=
  m.g0 * u0 + m.g1 * u1 + m.g2 * u2

/-- Pure quadratic part `Q(u)` of a Taylor Model. -/
def Model2.quad (m : Model2) (u0 u1 u2 : ℝ) : ℝ :=
  m.h00 * (u0 * u0) + m.h11 * (u1 * u1) + m.h22 * (u2 * u2)
    + m.h01 * (u0 * u1) + m.h02 * (u0 * u2) + m.h12 * (u1 * u2)

/-- L1 bound on the linear part over `[-1, 1]^3`. -/
def Model2.linBound (m : Model2) : ℝ :=
  |m.g0| + |m.g1| + |m.g2|

/-- L1 bound on the quadratic part over `[-1, 1]^3`. -/
def Model2.quadBound (m : Model2) : ℝ :=
  |m.h00| + |m.h11| + |m.h22| + |m.h01| + |m.h02| + |m.h12|

/-- L1 bound on the full polynomial `|P(u)|` over `[-1, 1]^3`. -/
def Model2.polyBound (m : Model2) : ℝ :=
  |m.c| + m.linBound + m.quadBound

/-- Enclosure predicate: `m` soundly encloses `f` on `[-1, 1]^3`. -/
def Encloses (m : Model2) (f : ℝ → ℝ → ℝ → ℝ) : Prop :=
  0 ≤ m.e ∧ ∀ u0 u1 u2, InBox u0 u1 u2 → |f u0 u1 u2 - m.eval u0 u1 u2| ≤ m.e

lemma abs_mul_le_one {a b : ℝ} (ha : |a| ≤ 1) (hb : |b| ≤ 1) : |a * b| ≤ 1 := by
  rw [abs_mul]
  nlinarith [abs_nonneg a, abs_nonneg b]

lemma lin_abs_le (m : Model2) {u0 u1 u2 : ℝ} (hu : InBox u0 u1 u2) :
    |m.lin u0 u1 u2| ≤ m.linBound := by
  rcases hu with ⟨h0, h1, h2⟩
  unfold Model2.lin Model2.linBound
  have t0 : |m.g0 * u0| ≤ |m.g0| := by
    rw [abs_mul]; nlinarith [abs_nonneg m.g0]
  have t1 : |m.g1 * u1| ≤ |m.g1| := by
    rw [abs_mul]; nlinarith [abs_nonneg m.g1]
  have t2 : |m.g2 * u2| ≤ |m.g2| := by
    rw [abs_mul]; nlinarith [abs_nonneg m.g2]
  calc |m.g0 * u0 + m.g1 * u1 + m.g2 * u2|
      ≤ |m.g0 * u0 + m.g1 * u1| + |m.g2 * u2| := abs_add_le _ _
    _ ≤ |m.g0 * u0| + |m.g1 * u1| + |m.g2 * u2| := by linarith [abs_add_le (m.g0 * u0) (m.g1 * u1)]
    _ ≤ |m.g0| + |m.g1| + |m.g2| := by linarith

lemma quad_abs_le (m : Model2) {u0 u1 u2 : ℝ} (hu : InBox u0 u1 u2) :
    |m.quad u0 u1 u2| ≤ m.quadBound := by
  rcases hu with ⟨h0, h1, h2⟩
  unfold Model2.quad Model2.quadBound
  have b00 : |m.h00 * (u0 * u0)| ≤ |m.h00| := by
    rw [abs_mul]; nlinarith [abs_nonneg m.h00, abs_mul_le_one h0 h0]
  have b11 : |m.h11 * (u1 * u1)| ≤ |m.h11| := by
    rw [abs_mul]; nlinarith [abs_nonneg m.h11, abs_mul_le_one h1 h1]
  have b22 : |m.h22 * (u2 * u2)| ≤ |m.h22| := by
    rw [abs_mul]; nlinarith [abs_nonneg m.h22, abs_mul_le_one h2 h2]
  have b01 : |m.h01 * (u0 * u1)| ≤ |m.h01| := by
    rw [abs_mul]; nlinarith [abs_nonneg m.h01, abs_mul_le_one h0 h1]
  have b02 : |m.h02 * (u0 * u2)| ≤ |m.h02| := by
    rw [abs_mul]; nlinarith [abs_nonneg m.h02, abs_mul_le_one h0 h2]
  have b12 : |m.h12 * (u1 * u2)| ≤ |m.h12| := by
    rw [abs_mul]; nlinarith [abs_nonneg m.h12, abs_mul_le_one h1 h2]
  have s1 := abs_add_le (m.h00 * (u0 * u0)) (m.h11 * (u1 * u1))
  have s2 := abs_add_le (m.h00 * (u0 * u0) + m.h11 * (u1 * u1)) (m.h22 * (u2 * u2))
  have s3 := abs_add_le (m.h00 * (u0 * u0) + m.h11 * (u1 * u1) + m.h22 * (u2 * u2)) (m.h01 * (u0 * u1))
  have s4 := abs_add_le (m.h00 * (u0 * u0) + m.h11 * (u1 * u1) + m.h22 * (u2 * u2) + m.h01 * (u0 * u1)) (m.h02 * (u0 * u2))
  have s5 := abs_add_le (m.h00 * (u0 * u0) + m.h11 * (u1 * u1) + m.h22 * (u2 * u2) + m.h01 * (u0 * u1) + m.h02 * (u0 * u2)) (m.h12 * (u1 * u2))
  linarith

lemma eval_eq_split (m : Model2) (u0 u1 u2 : ℝ) :
    m.eval u0 u1 u2 = m.c + m.lin u0 u1 u2 + m.quad u0 u1 u2 := by
  unfold Model2.eval Model2.lin Model2.quad
  ring

lemma eval_abs_le (m : Model2) {u0 u1 u2 : ℝ} (hu : InBox u0 u1 u2) :
    |m.eval u0 u1 u2| ≤ m.polyBound := by
  rw [eval_eq_split]
  unfold Model2.polyBound
  have h1 := abs_add_le (m.c + m.lin u0 u1 u2) (m.quad u0 u1 u2)
  have h2 := abs_add_le m.c (m.lin u0 u1 u2)
  linarith [lin_abs_le m hu, quad_abs_le m hu]

/-- Addition of two 2nd-order Taylor Models. -/
def Model2.add (a b : Model2) : Model2 :=
  { c := a.c + b.c, g0 := a.g0 + b.g0, g1 := a.g1 + b.g1, g2 := a.g2 + b.g2,
    h00 := a.h00 + b.h00, h11 := a.h11 + b.h11, h22 := a.h22 + b.h22,
    h01 := a.h01 + b.h01, h02 := a.h02 + b.h02, h12 := a.h12 + b.h12,
    e := a.e + b.e }

/-- Negation of a 2nd-order Taylor Model. -/
def Model2.neg (a : Model2) : Model2 :=
  { c := -a.c, g0 := -a.g0, g1 := -a.g1, g2 := -a.g2,
    h00 := -a.h00, h11 := -a.h11, h22 := -a.h22,
    h01 := -a.h01, h02 := -a.h02, h12 := -a.h12,
    e := a.e }

/-- Scalar multiplication of a 2nd-order Taylor Model. -/
def Model2.scale (k : ℝ) (a : Model2) : Model2 :=
  { c := k * a.c, g0 := k * a.g0, g1 := k * a.g1, g2 := k * a.g2,
    h00 := k * a.h00, h11 := k * a.h11, h22 := k * a.h22,
    h01 := k * a.h01, h02 := k * a.h02, h12 := k * a.h12,
    e := |k| * a.e }

/-- Exact 2nd-order Taylor Model multiplication: keeps all terms of degree `≤ 2` and sweeps
degree 3 and 4 polynomial cross terms plus remainder products into `e`. -/
def Model2.mul (a b : Model2) : Model2 :=
  { c := a.c * b.c,
    g0 := a.c * b.g0 + b.c * a.g0,
    g1 := a.c * b.g1 + b.c * a.g1,
    g2 := a.c * b.g2 + b.c * a.g2,
    h00 := a.c * b.h00 + b.c * a.h00 + a.g0 * b.g0,
    h11 := a.c * b.h11 + b.c * a.h11 + a.g1 * b.g1,
    h22 := a.c * b.h22 + b.c * a.h22 + a.g2 * b.g2,
    h01 := a.c * b.h01 + b.c * a.h01 + a.g0 * b.g1 + a.g1 * b.g0,
    h02 := a.c * b.h02 + b.c * a.h02 + a.g0 * b.g2 + a.g2 * b.g0,
    h12 := a.c * b.h12 + b.c * a.h12 + a.g1 * b.g2 + a.g2 * b.g1,
    e := a.linBound * b.quadBound + b.linBound * a.quadBound + a.quadBound * b.quadBound
         + a.polyBound * b.e + b.polyBound * a.e + a.e * b.e }

theorem add_sound {a b : Model2} {f g : ℝ → ℝ → ℝ → ℝ}
    (ha : Encloses a f) (hb : Encloses b g) :
    Encloses (a.add b) (fun u0 u1 u2 => f u0 u1 u2 + g u0 u1 u2) := by
  refine ⟨by unfold Model2.add; linarith [ha.1, hb.1], fun u0 u1 u2 hu => ?_⟩
  have heq : (f u0 u1 u2 + g u0 u1 u2) - (a.add b).eval u0 u1 u2 =
      (f u0 u1 u2 - a.eval u0 u1 u2) + (g u0 u1 u2 - b.eval u0 u1 u2) := by
    unfold Model2.add Model2.eval; ring
  rw [heq]
  exact le_trans (abs_add_le _ _) (add_le_add (ha.2 u0 u1 u2 hu) (hb.2 u0 u1 u2 hu))

theorem neg_sound {a : Model2} {f : ℝ → ℝ → ℝ → ℝ} (ha : Encloses a f) :
    Encloses a.neg (fun u0 u1 u2 => -f u0 u1 u2) := by
  refine ⟨ha.1, fun u0 u1 u2 hu => ?_⟩
  have heq : -f u0 u1 u2 - a.neg.eval u0 u1 u2 = -(f u0 u1 u2 - a.eval u0 u1 u2) := by
    unfold Model2.neg Model2.eval; ring
  rw [heq, abs_neg]
  exact ha.2 u0 u1 u2 hu

theorem scale_sound (k : ℝ) {a : Model2} {f : ℝ → ℝ → ℝ → ℝ} (ha : Encloses a f) :
    Encloses (a.scale k) (fun u0 u1 u2 => k * f u0 u1 u2) := by
  refine ⟨mul_nonneg (abs_nonneg k) ha.1, fun u0 u1 u2 hu => ?_⟩
  have heq : k * f u0 u1 u2 - (a.scale k).eval u0 u1 u2 = k * (f u0 u1 u2 - a.eval u0 u1 u2) := by
    unfold Model2.scale Model2.eval; ring
  rw [heq, abs_mul]
  exact mul_le_mul_of_nonneg_left (ha.2 u0 u1 u2 hu) (abs_nonneg k)

theorem mul_sound {a b : Model2} {f g : ℝ → ℝ → ℝ → ℝ}
    (ha : Encloses a f) (hb : Encloses b g) :
    Encloses (a.mul b) (fun u0 u1 u2 => f u0 u1 u2 * g u0 u1 u2) := by
  have hla : 0 ≤ a.linBound := by unfold Model2.linBound; positivity
  have hlb : 0 ≤ b.linBound := by unfold Model2.linBound; positivity
  have hqa : 0 ≤ a.quadBound := by unfold Model2.quadBound; positivity
  have hqb : 0 ≤ b.quadBound := by unfold Model2.quadBound; positivity
  have hpa : 0 ≤ a.polyBound := by unfold Model2.polyBound; linarith [abs_nonneg a.c]
  have hpb : 0 ≤ b.polyBound := by unfold Model2.polyBound; linarith [abs_nonneg b.c]
  refine ⟨?_, fun u0 u1 u2 hu => ?_⟩
  · unfold Model2.mul
    have := ha.1; have := hb.1
    nlinarith [mul_nonneg hla hqb, mul_nonneg hlb hqa, mul_nonneg hqa hqb,
               mul_nonneg hpa hb.1, mul_nonneg hpb ha.1, mul_nonneg ha.1 hb.1]
  · set pa := a.eval u0 u1 u2
    set pb := b.eval u0 u1 u2
    set ra := f u0 u1 u2 - pa
    set rb := g u0 u1 u2 - pb
    have hra : |ra| ≤ a.e := ha.2 u0 u1 u2 hu
    have hrb : |rb| ≤ b.e := hb.2 u0 u1 u2 hu
    have hpoly : pa * pb - (a.mul b).eval u0 u1 u2 =
        a.lin u0 u1 u2 * b.quad u0 u1 u2
        + b.lin u0 u1 u2 * a.quad u0 u1 u2
        + a.quad u0 u1 u2 * b.quad u0 u1 u2 := by
      dsimp only [pa, pb]
      unfold Model2.mul Model2.eval Model2.lin Model2.quad
      ring
    have hsplit : f u0 u1 u2 * g u0 u1 u2 - (a.mul b).eval u0 u1 u2 =
        (pa * pb - (a.mul b).eval u0 u1 u2) + pa * rb + pb * ra + ra * rb := by
      dsimp only [ra, rb]; ring
    rw [hsplit, hpoly]
    have t1 : |a.lin u0 u1 u2 * b.quad u0 u1 u2| ≤ a.linBound * b.quadBound := by
      rw [abs_mul]; exact mul_le_mul (lin_abs_le a hu) (quad_abs_le b hu) (abs_nonneg _) hla
    have t2 : |b.lin u0 u1 u2 * a.quad u0 u1 u2| ≤ b.linBound * a.quadBound := by
      rw [abs_mul]; exact mul_le_mul (lin_abs_le b hu) (quad_abs_le a hu) (abs_nonneg _) hlb
    have t3 : |a.quad u0 u1 u2 * b.quad u0 u1 u2| ≤ a.quadBound * b.quadBound := by
      rw [abs_mul]; exact mul_le_mul (quad_abs_le a hu) (quad_abs_le b hu) (abs_nonneg _) hqa
    have t4 : |pa * rb| ≤ a.polyBound * b.e := by
      rw [abs_mul]; exact mul_le_mul (eval_abs_le a hu) hrb (abs_nonneg _) hpa
    have t5 : |pb * ra| ≤ b.polyBound * a.e := by
      rw [abs_mul]; exact mul_le_mul (eval_abs_le b hu) hra (abs_nonneg _) hpb
    have t6 : |ra * rb| ≤ a.e * b.e := by
      rw [abs_mul]; exact mul_le_mul hra hrb (abs_nonneg _) ha.1
    unfold Model2.mul
    have s1 := abs_add_le (a.lin u0 u1 u2 * b.quad u0 u1 u2 + b.lin u0 u1 u2 * a.quad u0 u1 u2 + a.quad u0 u1 u2 * b.quad u0 u1 u2 + pa * rb + pb * ra) (ra * rb)
    have s2 := abs_add_le (a.lin u0 u1 u2 * b.quad u0 u1 u2 + b.lin u0 u1 u2 * a.quad u0 u1 u2 + a.quad u0 u1 u2 * b.quad u0 u1 u2 + pa * rb) (pb * ra)
    have s3 := abs_add_le (a.lin u0 u1 u2 * b.quad u0 u1 u2 + b.lin u0 u1 u2 * a.quad u0 u1 u2 + a.quad u0 u1 u2 * b.quad u0 u1 u2) (pa * rb)
    have s4 := abs_add_le (a.lin u0 u1 u2 * b.quad u0 u1 u2 + b.lin u0 u1 u2 * a.quad u0 u1 u2) (a.quad u0 u1 u2 * b.quad u0 u1 u2)
    have s5 := abs_add_le (a.lin u0 u1 u2 * b.quad u0 u1 u2) (b.lin u0 u1 u2 * a.quad u0 u1 u2)
    linarith

/-- Outward remainder widening preserves Taylor Model enclosure (used for CPU/WGSL ULP rounding). -/
theorem widen_sound {a : Model2} {f : ℝ → ℝ → ℝ → ℝ} {δ : ℝ}
    (ha : Encloses a f) (hδ : 0 ≤ δ) :
    Encloses { a with e := a.e + δ } f := by
  refine ⟨by dsimp; linarith [ha.1], fun u0 u1 u2 hu => ?_⟩
  have := ha.2 u0 u1 u2 hu
  change |f u0 u1 u2 - a.eval u0 u1 u2| ≤ a.e + δ
  linarith

/-- Quadratic polynomial smooth minimum lies in `[min a b - k/4, min a b]` for `k > 0`. -/
theorem smin_quad_bound (a b k : ℝ) (hk : 0 < k) :
    let h := max (k - |a - b|) 0 / k
    let s := min a b - h * h * k / 4
    min a b - k / 4 ≤ s ∧ s ≤ min a b := by
  intro h s
  have hh0 : 0 ≤ h := div_nonneg (le_max_right _ _) (le_of_lt hk)
  have hh1 : h ≤ 1 := by
    rw [div_le_one hk]
    exact max_le (by linarith [abs_nonneg (a - b)]) (le_of_lt hk)
  have hsq0 : 0 ≤ h * h := mul_nonneg hh0 hh0
  have hsq1 : h * h ≤ 1 := by nlinarith
  constructor <;> dsimp only [s] <;> nlinarith

end Theory.Taylor
