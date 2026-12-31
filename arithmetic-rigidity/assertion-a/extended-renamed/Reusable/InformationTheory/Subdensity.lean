module

public import Reusable.InformationTheory.PairStability
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Relative entropy bounds for subdensities

Apply the logarithmic tangent estimate on a part of a density without
renormalizing it. A quadratic penalty for bounded tests retains the
Pinsker constant on integration against two probability densities.
-/

public section

open Real

namespace InformationTheory

/-- A log likelihood ratio evaluated against only part of its denominator
density. This formulation needs no lower bound on the fraction retained. -/
theorem subdensity_mul_log_le {l p q : ℝ} (hl : 0 ≤ l) (hlp : l ≤ p)
    (hp : 0 < p) (hq : 0 < q) : l * log (q / p) ≤ q - l := by
  have h := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (div_pos hq hp)) hl
  rw [mul_sub, mul_one] at h
  refine h.trans (sub_le_sub ?_ le_rfl)
  exact (mul_le_mul_of_nonneg_right hlp (div_pos hq hp).le).trans_eq
    (mul_div_cancel₀ q hp.ne')

/-- A pointwise Pinsker estimate in dual form. The linear combination of the
two masses in the quadratic term is useful when the masses differ. -/
theorem test_mul_sub_le_relEntropy {p q h : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hac : 0 < p → 0 < q) (hh : |h| ≤ 1) (t : ℝ) :
    t * (p * h) - p * log (p / q) ≤
      q * (1 + t ^ 2 / 3 + t * h) + (t ^ 2 / 6 - 1) * p := by
  let a := 2 / 3 * p + 4 / 3 * q
  have ha : 0 ≤ a := by unfold a; positivity
  rcases ha.eq_or_lt with hz|ha
  · unfold a at hz
    have hp0 : p = 0 := by linarith
    have hq0 : q = 0 := by linarith
    simp [hp0,hq0]
  have h1 : (h * (p - q))^2 ≤ a * (p * log (p / q) + q - p) := by
    rw [mul_pow]
    have hsq : h^2 ≤ 1 := by simpa using (sq_le_sq.mpr (by simpa using hh : |h| ≤ |(1:ℝ)|))
    exact (mul_le_of_le_one_left (sq_nonneg _) hsq).trans (sq_sub_le_mul_relEntropy hp hac)
  apply le_of_mul_le_mul_left _ ha
  have h2 := sq_nonneg (t * a / 2 - h * (p - q))
  unfold a at *
  linarith only [h1,h2]

/-- Positivity of the quadratic tilt used to bound the test, including
where the first law has zero density. -/
theorem test_tilt_nonneg {h : ℝ} (hh : |h| ≤ 1) (t : ℝ) :
    0 ≤ 1 + t ^ 2 / 3 + t * h := by
  have hsq : h^2 ≤ 1 := by simpa using (sq_le_sq.mpr (by simpa using hh : |h| ≤ |(1:ℝ)|))
  linarith only [sq_nonneg (2*t + 3*h),hsq]

end InformationTheory
