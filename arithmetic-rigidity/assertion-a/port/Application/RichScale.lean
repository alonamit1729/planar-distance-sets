module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A rich-motion estimate from point-line incidence

Above a fixed threshold the linear count of points is absorbed on the
left. The extra `n²` in the incidence bound permits the translations.
-/

public section

namespace PriceEntropy

/-- The full-set incidence bound implies a rich-motion tail estimate
without a separate rich-motion theorem, for thresholds at least `8 * C`. -/
theorem rich_scale {C n r m : ℝ} (hC : 1 ≤ C) (hn : 0 < n) (hr : 8 * C ≤ r)
    (hrn : r ≤ n) (hm : 0 ≤ m)
    (hi : r * m ≤ C * (m ^ (1 / 2 : ℝ) * (n ^ 2) ^ (3 / 4 : ℝ) +
      m ^ (2 / 3 : ℝ) * (n ^ 2) ^ (1 / 3 : ℝ) * n ^ (1 / 3 : ℝ) + m + n ^ 2) + n ^ 2) :
    m ≤ (8 * C) ^ 2 * n ^ 3 / r ^ 2 := by
  have hc := zero_lt_one.trans_le hC
  have hp : 0 < r := (show 0 < 8 * C by positivity).trans_le hr
  rcases hm.eq_or_lt with he | hpos
  · rw [← he]; positivity
  rw [le_div_iff₀ (by positivity : 0 < r ^ 2)]
  by_cases h₁ : r * m ≤ 8 * C * (m ^ (1 / 2 : ℝ) * (n ^ 2) ^ (3 / 4 : ℝ))
  · have hs := pow_le_pow_left₀ (mul_pos hp hpos).le h₁ 2
    have ha : ((n ^ 2) ^ (3 / 4 : ℝ)) ^ 2 = n ^ 3 := by
      rw [← Real.rpow_natCast_mul hn.le, ← Real.rpow_mul_natCast hn.le]
      norm_num
    have hb : (m ^ (1 / 2 : ℝ)) ^ 2 = m := by
      rw [← Real.rpow_mul_natCast hm]
      norm_num
    simp only [mul_pow, ha, hb] at hs
    apply le_of_mul_le_mul_left _ hpos
    linarith only [hs]
  by_cases h₂ : r * m ≤ 8 * C * (m ^ (2 / 3 : ℝ) * (n ^ 2) ^ (1 / 3 : ℝ) * n ^ (1 / 3 : ℝ))
  · have hs := pow_le_pow_left₀ (mul_pos hp hpos).le h₂ 3
    have ha : (m ^ (2 / 3 : ℝ)) ^ 3 = m ^ 2 := by
      rw [← Real.rpow_mul_natCast hm]
      norm_num
    have hb : ((n ^ 2) ^ (1 / 3 : ℝ)) ^ 3 = n ^ 2 := by
      rw [← Real.rpow_mul_natCast (sq_nonneg n)]
      norm_num
    have hg : (n ^ (1 / 3 : ℝ)) ^ 3 = n := by
      rw [← Real.rpow_mul_natCast hn.le]
      norm_num
    simp only [mul_pow, ha, hb, hg] at hs
    apply le_of_mul_le_mul_left _ (show 0 < r * m ^ 2 by positivity)
    have hle := mul_le_mul_of_nonneg_right hr
      (show 0 ≤ (8 * C) ^ 2 * m ^ 2 * n ^ 3 by positivity)
    linarith only [hs, hle]
  have h₃ : r * m ≤ 8 * C * n ^ 2 := by
    have hmr := mul_le_mul_of_nonneg_right hr hm
    have hnc := mul_le_mul_of_nonneg_right hC (sq_nonneg n)
    linarith only [hi, lt_of_not_ge h₁, lt_of_not_ge h₂, hmr, hnc, mul_pos hc (pow_pos hn 2)]
  have hnn : r ≤ (8 * C) * n := hrn.trans (le_mul_of_one_le_left hn.le (by linarith))
  calc
    _ = r * m * r := by ring
    _ ≤ 8 * C * n ^ 2 * r := mul_le_mul_of_nonneg_right h₃ hp.le
    _ ≤ 8 * C * n ^ 2 * (8 * C * n) := mul_le_mul_of_nonneg_left hnn (by positivity)
    _ = _ := by ring

end PriceEntropy
