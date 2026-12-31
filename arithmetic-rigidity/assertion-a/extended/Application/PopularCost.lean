module

public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A uniform comparison budget for popular sums

We allow a length-energy constant as large as the square of the logarithmic
scale. The fourth root of the popularity threshold is denoted by `t`.
-/

public section

open Real
namespace PriceEntropy

/-- At the threshold of §5.3, the cost of removing singular and
unbalanced cells and then rare sums is at most `(8*C + 1)*n^3`. -/
theorem popular_comparison_cost {n C K K₀ L b R B t : ℝ}
    (hn : 0 < n) (hC : 0 ≤ C) (hK : 0 ≤ K) (hL : 1 ≤ L) (hK' : K ≤ L^2)
    (h₀ : 0 < K₀) (hb : 1 ≤ b) (hR : 0 ≤ R) (hB : 1 ≤ B) (hsize : b*R ≤ K₀)
    (ht : (10*L*B*b)^25 ≤ t) :
    4 * (b * R * (2*C*n^3/K₀) + √(2*b+1) / t * (√(2*K*n^3) * √(2*K*B*n^3))) +
      (t^2 * b * √b / (t^4)^3) * (2*K*B*n^3) ≤ (8*C + 1)*n^3 := by
  have hb' := zero_lt_one.trans_le hb
  have hB' := zero_lt_one.trans_le hB
  have ha := one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
      (show (1:ℝ) ≤ 10 by norm_num) hL) hB) hb
  have ht₁ : 1 ≤ t := (one_le_pow₀ ha).trans ht
  have ht₀ := zero_lt_one.trans_le ht₁
  have hbb : b ≤ b^2 := by rw [sq]; exact le_mul_of_one_le_right hb'.le hb
  have hlim : 100 * K * B * b^2 ≤ t := by
    calc
      _ ≤ 100 * L^2 * B^2 * b^2 := by
        have hBB : B ≤ B^2 := by rw [sq]; exact le_mul_of_one_le_right hB'.le hB
        exact mul_le_mul_of_nonneg_right (mul_le_mul
          (mul_le_mul_of_nonneg_left hK' (by norm_num)) hBB hB'.le (by positivity)) (sq_nonneg _)
      _ = (10*L*B*b)^2 := by ring
      _ ≤ _ := (pow_le_pow_right₀ ha (by decide : 2 ≤ 25)).trans ht
  have hsingle : b * R * (2*C*n^3/K₀) ≤ 2*C*n^3 := by
    rw [mul_comm]
    exact (mul_le_mul le_rfl hsize (mul_nonneg hb'.le hR) (by positivity)).trans_eq
      (div_mul_cancel₀ _ h₀.ne')
  have hs : √(2*b+1) ≤ 3*b^2 := by
    refine (sqrt_le_iff.mpr ⟨by positivity, ?_⟩ : √(2*b+1) ≤ 3*b).trans
      (mul_le_mul_of_nonneg_left hbb (by norm_num))
    linarith only [hb,hbb]
  have hp : √(2*K*n^3) * √(2*K*B*n^3) ≤ 2*K*B*n^3 := by
    have he := mul_le_mul_of_nonneg_right
      (le_mul_of_one_le_right (show 0 ≤ 2*K by positivity) hB) (pow_pos hn 3).le
    rw [← sqrt_mul (by positivity)]
    exact sqrt_le_iff.mpr ⟨by positivity, by
      rw [sq]
      exact mul_le_mul_of_nonneg_right he (by positivity)⟩
  have hsmall : (b^2 / t) * (2*K*B*n^3) ≤ n^3 / 50 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ ht₀]
    linarith only [mul_le_mul_of_nonneg_right hlim (pow_pos hn 3).le]
  have hmid : √(2*b+1) / t * (√(2*K*n^3) * √(2*K*B*n^3)) ≤ 3*(n^3/50) := by
    refine (mul_le_mul (div_le_div_of_nonneg_right hs ht₀.le) hp
      (by positivity) (by positivity)).trans ?_
    rw [mul_div_assoc, mul_assoc]
    exact mul_le_mul_of_nonneg_left hsmall (by norm_num)
  have hlast : (t^2 * b * √b / (t^4)^3) * (2*K*B*n^3) ≤ n^3 / 50 := by
    refine le_trans (mul_le_mul_of_nonneg_right ?_ (by positivity)) hsmall
    rw [div_le_div_iff₀ (by positivity) ht₀]
    calc
      _ ≤ t^2 * b * b * t := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (sqrt_le_iff.mpr ⟨hb'.le,hbb⟩) (by positivity)) ht₀.le
      _ = b^2 * t^3 := by ring
      _ ≤ b^2 * (t^4)^3 := by
        rw [← pow_mul]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ ht₁ (by decide)) (sq_nonneg _)
  linarith only [hsingle,hmid,hlast,pow_pos hn 3]

end PriceEntropy
