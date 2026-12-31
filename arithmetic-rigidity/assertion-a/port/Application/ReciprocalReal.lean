module

public import Application.ReciprocalDirection
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Nearly real reciprocal pairs

Control the error in passing from a nearly real complex multiplier
to its real part and from the inverse to the inverse real part.
-/

public section

open Real

namespace PriceEntropy
namespace Reciprocal

/-- Bounds for the real multiplier and both errors of §8.2.
Here B controls the logarithm of the modulus, while H is the
scale called Q₀ in the paper. The conclusion is uniform for all
such multipliers and uses no upper bound on the size of a
change of basis. -/
theorem near_real {z : ℂ} {B H : ℝ} (hB : 0 ≤ B) (hH : 4 * B + 2 ≤ H)
    (h₁ : exp (-B) ≤ ‖z‖) (h₂ : ‖z‖ ≤ exp B) (hi : |z.im| ≤ exp (-H)) :
    z.re ≠ 0 ∧ |log ‖z.re‖| ≤ B + 1 ∧
    ‖z - (z.re : ℂ)‖ ≤ exp (-H) ∧ ‖z⁻¹ - ((z.re)⁻¹ : ℝ)‖ ≤ exp (-H/2) := by
  have he : ‖z - (z.re : ℂ)‖ ≤ exp (-H) := by
    rw [show z - (z.re : ℂ) = (z.im : ℂ) * Complex.I from
      sub_eq_iff_eq_add'.mpr z.re_add_im.symm,
      norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs]
    exact hi
  have he₁ : exp (-H) ≤ exp (-(B+1)) := exp_le_exp.mpr (by linarith only [hB,hH])
  have he₂ : exp (-(B+1)) + exp (-(B+1)) ≤ exp (-B) := by
    have hh : log 2 + -(B+1) ≤ -B := by
      linarith only [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
    simpa only [exp_add,exp_log (by norm_num : (0:ℝ) < 2),two_mul] using exp_le_exp.mpr hh
  have hl : exp (-(B+1)) ≤ ‖z.re‖ := by
    have h := norm_le_norm_sub_add z (z.re : ℂ)
    rw [Complex.norm_real] at h
    linarith only [h,h₁,he,he₁,he₂]
  have hp := (exp_pos _).trans_le hl
  have hr := norm_pos_iff.mp hp
  have hr' : (z.re : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr
  have hz := norm_pos_iff.mp ((exp_pos _).trans_le h₁)
  refine ⟨hr,abs_le.mpr ⟨(le_log_iff_exp_le hp).mpr hl, (log_le_iff_le_exp hp).mpr ?_⟩,
    he, ?_⟩
  · rw [Real.norm_eq_abs]
    exact z.abs_re_le_norm.trans (h₂.trans (exp_le_exp.mpr (by linarith)))
  · rw [Complex.ofReal_inv, inv_sub_inv hz hr',norm_div,norm_mul,
      Complex.norm_real,norm_sub_rev, div_le_iff₀ (mul_pos (norm_pos_iff.mpr hz) hp)]
    apply he.trans
    apply le_trans _ (mul_le_mul_of_nonneg_left
      (mul_le_mul h₁ hl (exp_pos _).le (norm_nonneg _)) (exp_pos _).le)
    rw [←exp_add, ←exp_add, exp_le_exp]
    linarith only [hH]

/-- The real diagonal error and the two imaginary parts are bounded
at scale H/2. In the orthonormal plane coordinates of §8.2 this also
controls both upper entries, independently of the two stretch factors. -/
theorem near_real_entries {z : ℂ} {B H : ℝ} (hB : 0 ≤ B) (hH : 4 * B + 2 ≤ H)
    (h₁ : exp (-B) ≤ ‖z‖) (h₂ : ‖z‖ ≤ exp B) (hi : |z.im| ≤ exp (-H))
    {a b : ℝ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    |(z⁻¹).re - z.re⁻¹| ≤ exp (-H/2) ∧ |z.im / a| ≤ exp (-H/2) ∧
    |(z⁻¹).im / b| ≤ exp (-H/2) := by
  have he := (near_real hB hH h₁ h₂ hi).2.2.2
  have hr := (Complex.abs_re_le_norm _).trans he
  have hk := (Complex.abs_im_le_norm _).trans he
  rw [Complex.sub_re,Complex.ofReal_re] at hr
  rw [Complex.sub_im,Complex.ofReal_im,sub_zero] at hk
  refine ⟨hr,?_,?_⟩
  · rw [abs_div,abs_of_pos (zero_lt_one.trans_le ha)]
    exact (div_le_self (abs_nonneg _) ha).trans
      (hi.trans (exp_le_exp.mpr (by linarith only [hB,hH])))
  · rw [abs_div,abs_of_pos (zero_lt_one.trans_le hb)]
    exact (div_le_self (abs_nonneg _) hb).trans hk

end Reciprocal
end PriceEntropy

