module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Restricted incidence tails with a linear error in the number of lines -/
public section
open Real
namespace PriceEntropy
set_option maxHeartbeats 850000

/-- Bound incidences on the points incident to at least `t` lines from
a family of size `M`. The final summand permits translations. -/
theorem restricted_scale {C n M t H m I : ℝ}
    (hC : 1 ≤ C) (hn : 0 < n) (hM : 0 ≤ M) (hm : 0 ≤ m)
    (hH : 8*C ≤ H) (ht : H ≤ t) (htu : t ≤ n/H) (hlo : t * m ≤ I)
    (hi : I ≤ C * (m ^ (1 / 2 : ℝ) * M ^ (3 / 4 : ℝ) +
      m ^ (2 / 3 : ℝ) * M ^ (1 / 3 : ℝ) * n ^ (1 / 3 : ℝ) + m + M) + M) :
    t * I ≤ (8*C)^3 * (M * √M + n * M / H) := by
  have hc := zero_lt_one.trans_le hC
  have hp : 0 < H := (show 0 < 8*C by positivity).trans_le hH
  have htp := hp.trans_le ht
  have hD : 1 ≤ 8*C := by linarith only [hC]
  rcases ((mul_nonneg htp.le hm).trans hlo).eq_or_lt with he | hI
  · rw [← he,mul_zero]; positivity
  by_cases h₁ : I ≤ 8*C * (m ^ (1/2 : ℝ) * M ^ (3/4 : ℝ))
  · have hs := pow_le_pow_left₀ hI.le h₁ 2
    have ha : (M ^ (3 / 4 : ℝ)) ^ 2 = M * √M := by
      rw [← Real.rpow_mul_natCast hM,sqrt_eq_rpow,
        show (3/4 : ℝ) * ((2:ℕ):ℝ) = 1 + 1/2 by norm_num, Real.rpow_add_of_nonneg hM
          (by norm_num) (by norm_num), Real.rpow_one]
    have hb : (m ^ (1 / 2 : ℝ)) ^ 2 = m := by
      rw [← Real.rpow_mul_natCast hm]
      norm_num
    simp only [mul_pow, ha, hb] at hs
    refine le_trans (b:=(8*C)^2 * (M * √M)) ?_
      (mul_le_mul (pow_le_pow_right₀ hD (by decide)) (le_add_of_nonneg_right (by positivity))
        (by positivity) (by positivity))
    apply le_of_mul_le_mul_right _ hI
    linarith only [mul_le_mul_of_nonneg_left hs htp.le,
      mul_le_mul_of_nonneg_left hlo (by positivity : 0 ≤ (8*C)^2 * (M * √M))]
  refine le_trans (b:=(8*C)^3 * (n*M/H)) ?_
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by positivity)) (by positivity))
  by_cases h₂ : I ≤ 8*C * (m ^ (2/3 : ℝ) * M ^ (1/3 : ℝ) * n ^ (1/3 : ℝ))
  · have hs := pow_le_pow_left₀ hI.le h₂ 3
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
    rw [← mul_div_assoc, le_div_iff₀ hp]
    apply (mul_le_mul_of_nonneg_left ht (mul_pos htp hI).le).trans
    apply le_of_mul_le_mul_right _ (pow_pos hI 2)
    have hq := pow_le_pow_left₀ (mul_nonneg htp.le hm) hlo 2
    linarith only [mul_le_mul_of_nonneg_left hs (sq_nonneg t),
      mul_le_mul_of_nonneg_left hq (by positivity : 0 ≤ (8*C)^3 * n * M)]
  have h₃ : I ≤ 8*C*M := by
    linarith only [hi,lt_of_not_ge h₁,lt_of_not_ge h₂,hlo,
      mul_le_mul_of_nonneg_right (hH.trans ht) hm,mul_le_mul_of_nonneg_right hC hM,hM]
  refine (mul_le_mul htu h₃ hI.le (by positivity)).trans ?_
  rw [show n/H * (8*C*M) = 8*C * (n*M/H) by ring]
  exact mul_le_mul_of_nonneg_right (le_self_pow₀ hD (by decide)) (by positivity)

end PriceEntropy
