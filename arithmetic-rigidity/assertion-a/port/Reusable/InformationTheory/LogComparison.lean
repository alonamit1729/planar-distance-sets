module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Comparison of a log score with two reference densities

The variational bound is stated using an integrable majorant. It allows the
score to be combined with other scores before checking integrability, and
requires no differential entropy assumptions on intermediate densities.
-/

public section

open MeasureTheory Real

namespace InformationTheory

/-- A rescaled supporting line for the logarithm, including zero weight.
Only positive weights require a positive reference. -/
theorem mul_log_sub_log_le {p b D : ℝ} (hp : 0 ≤ p) (hb : 0 ≤ b) (hD : 0 < D)
    (hs : 0 < p → 0 < b) :
    p * (log b - log p) ≤ (log D - 1) * p + D⁻¹ * b := by
  rcases hp.eq_or_lt with h | h
  · simpa [← h] using (mul_nonneg (inv_nonneg.mpr hD.le) hb)
  have ht := mul_le_mul_of_nonneg_left
    (log_le_sub_one_of_pos (div_pos (hs h) (mul_pos hD h))) h.le
  rw [log_div (hs h).ne' (by positivity), log_mul hD.ne' h.ne', mul_sub p (_ / _),
    show p * (b / (D * p)) = D⁻¹ * b by field_simp] at ht
  linarith only [ht]

private theorem score_le {p q t v m r D f : ℝ}
    (hp : 0 ≤ p) (ht : 0 ≤ t) (hv : 0 ≤ v) (hm : 0 < m) (hr : 0 < r) (hD : 0 < D)
    (h : 0 < p → 0 < q ∧ 0 < t ∧ 0 < v ∧ f ≤ log v - 2 * log q + log t) :
    m * (p * f) ≤ (m * log (m / r) + m * (log D - 2)) * p +
      (2 * m) * (p * log (p / q)) + m * v + (D⁻¹ * r) * t := by
  rcases hp.eq_or_lt with e | e
  · simp only [← e, zero_mul, mul_zero, zero_add]
    positivity
  obtain ⟨hq,ht',hv',hf⟩ := h e
  have h₁ := mul_log_sub_log_le hp hv one_pos (fun _ => hv')
  rw [log_one, inv_one] at h₁
  have h₂ := mul_log_sub_log_le (mul_pos hm e).le (mul_nonneg hr.le ht) hD
    (fun _ => mul_pos hr ht')
  rw [log_mul hr.ne' ht'.ne', log_mul hm.ne' e.ne'] at h₂
  rw [log_div hm.ne' hr.ne', log_div e.ne' hq.ne']
  linarith only [mul_le_mul_of_nonneg_left h₁ hm.le, h₂,
    mul_le_mul_of_nonneg_left hf (mul_pos hm e).le]

/-- Compare a score bounded by the logarithm of a product of two references
relative to the square of a common density. The first test density `v` has
mass at most one, while `t` can be unnormalized. The positive numbers `m`
and `r` are weights, and `D` is a common scale for a family of such tests.
The unnormalized reference contributes its actual integral divided by `D`.
The conclusion supplies a majorant even if the score is unbounded below. -/
theorem exists_integrable_log_majorant {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {p q t v f : Ω → ℝ} {m r D : ℝ}
    (hm : 0 < m) (hr : 0 < r) (hD : 0 < D)
    (hp : ∀ x, 0 ≤ p x) (hp₁ : (∫ x, p x ∂μ) = 1)
    (hk : Integrable (fun x => p x * log (p x / q x)) μ)
    (ht : ∀ x, 0 ≤ t x) (hti : Integrable t μ)
    (hv : ∀ x, 0 ≤ v x) (hvi : Integrable v μ) (hv₁ : (∫ x, v x ∂μ) ≤ 1)
    (h : ∀ x, 0 < p x → 0 < q x ∧ 0 < t x ∧ 0 < v x ∧
      f x ≤ log (v x) - 2 * log (q x) + log (t x)) :
    ∃ H : Ω → ℝ, Integrable H μ ∧ (∀ x, m * (p x * f x) ≤ H x) ∧
      (∫ x, H x ∂μ) ≤ m * log (m / r) + 2 * m * (∫ x, p x * log (p x / q x) ∂μ)
        + m * (log D - 1) + D⁻¹ * (r * ∫ x, t x ∂μ) := by
  have hpi := Integrable.of_integral_ne_zero (hp₁.trans_ne one_ne_zero)
  have ha := hpi.const_mul (m * log (m / r) + m * (log D - 2))
  have hb := hk.const_mul (2 * m)
  have hc := hvi.const_mul m
  have hd := hti.const_mul (D⁻¹ * r)
  refine ⟨_, ((ha.add hb).add hc).add hd, fun x =>
    score_le (hp x) (ht x) (hv x) hm hr hD (h x), ?_⟩
  rw [integral_add' ((ha.add hb).add hc) hd, integral_add' (ha.add hb) hc,
    integral_add' ha hb, integral_const_mul, integral_const_mul, integral_const_mul,
    integral_const_mul, hp₁]
  linarith only [mul_le_mul_of_nonneg_left hv₁ hm.le]

end InformationTheory
