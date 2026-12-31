module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Incidences at a restricted multiplicity scale

For an event with at most `n²` lines, count incidences with the points
having at least `r` hits in that event. Keep the event size in the leading
term and allow translations in the additive error.
-/

public section

namespace PriceEntropy

/-- Convert the incidence bound to a first moment tail on the restricted
degrees. The estimate uses `r * m ≤ I` for the same incidence total `I`,
and is valid for every threshold above or equal to `8 * C`. -/
theorem event_scale {C n r m M I : ℝ} (hC : 1 ≤ C) (hn : 0 < n) (hr : 8 * C ≤ r)
    (hm : 0 ≤ m) (hM : 0 ≤ M) (hMn : M ≤ n ^ 2) (hl : r * m ≤ I)
    (hi : I ≤ C * (m ^ (1 / 2 : ℝ) * M ^ (3 / 4 : ℝ) +
      m ^ (2 / 3 : ℝ) * M ^ (1 / 3 : ℝ) * n ^ (1 / 3 : ℝ) + m + M) + n ^ 2) :
    I ≤ (8 * C) ^ 2 * M ^ (3 / 2 : ℝ) / r + (8 * C) ^ 3 * n ^ 3 / r ^ 2 + 8 * C * n ^ 2 := by
  have hc := zero_lt_one.trans_le hC
  have hp : 0 < r := (show 0 < 8 * C by positivity).trans_le hr
  rcases ((mul_nonneg hp.le hm).trans hl).eq_or_lt with he | hpos
  · rw [← he]; positivity
  by_cases h₁ : I ≤ 8 * C * (m ^ (1 / 2 : ℝ) * M ^ (3 / 4 : ℝ))
  · have hs := pow_le_pow_left₀ hpos.le h₁ 2
    have ha : (M ^ (3 / 4 : ℝ)) ^ 2 = M ^ (3 / 2 : ℝ) := by
      rw [← Real.rpow_mul_natCast hM]
      norm_num
    have hb : (m ^ (1 / 2 : ℝ)) ^ 2 = m := by
      rw [← Real.rpow_mul_natCast hm]
      norm_num
    simp only [mul_pow, ha, hb] at hs
    refine le_add_of_le_of_nonneg (le_add_of_le_of_nonneg ?_ (by positivity)) (by positivity)
    rw [le_div_iff₀ hp]
    apply le_of_mul_le_mul_left _ hpos
    have hle := mul_le_mul_of_nonneg_right hl
      (show 0 ≤ (8 * C) ^ 2 * M ^ (3 / 2 : ℝ) by positivity)
    linarith only [mul_le_mul_of_nonneg_right hs hp.le, hle]
  by_cases h₂ : I ≤ 8 * C * (m ^ (2 / 3 : ℝ) * M ^ (1 / 3 : ℝ) * n ^ (1 / 3 : ℝ))
  · have hs := pow_le_pow_left₀ hpos.le h₂ 3
    have ha : (m ^ (2 / 3 : ℝ)) ^ 3 = m ^ 2 := by
      rw [← Real.rpow_mul_natCast hm]
      norm_num
    have hb : (M ^ (1 / 3 : ℝ)) ^ 3 = M := by
      rw [← Real.rpow_mul_natCast hM]
      norm_num
    have hg : (n ^ (1 / 3 : ℝ)) ^ 3 = n := by
      rw [← Real.rpow_mul_natCast hn.le]
      norm_num
    simp only [mul_pow, ha, hb, hg] at hs
    refine le_add_of_le_of_nonneg (le_add_of_nonneg_of_le (by positivity) ?_) (by positivity)
    rw [le_div_iff₀ (sq_pos_of_pos hp)]
    apply le_of_mul_le_mul_left _ (sq_pos_of_pos hpos)
    have hle := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (mul_nonneg hp.le hm) hl 2)
      (show 0 ≤ (8 * C) ^ 3 * M * n by positivity)
    have hle' := mul_le_mul_of_nonneg_right hMn
      (show 0 ≤ (8 * C) ^ 3 * I ^ 2 * n by positivity)
    linarith only [mul_le_mul_of_nonneg_right hs (sq_nonneg r), hle, hle']
  refine le_add_of_nonneg_of_le (by positivity) ?_
  have hmr := (mul_le_mul_of_nonneg_right hr hm).trans hl
  have hnc := mul_le_mul_of_nonneg_right hC (sq_nonneg n)
  linarith only [hi, lt_of_not_ge h₁, lt_of_not_ge h₂, hmr, hnc, mul_pos hc (pow_pos hn 2),
    mul_le_mul_of_nonneg_left hMn hc.le]

end PriceEntropy
