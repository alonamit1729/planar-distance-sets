module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Scalar witness separation in §8.2

The lower bounds on the distances of the two conjugate pairs require
no lower bound within a pair. All arguments below are scalar.
-/

public section
open Real

namespace PriceEntropy
namespace Reciprocal

private theorem norm_sq_sub_one (z : ℂ) :
    ‖z ^ 2 - 1‖ ≤ |‖z‖ - 1| * (‖z‖ + 1) + ‖z‖ * (2 * |z.im|) := by
  have h : z ^ 2 - 1 = (((‖z‖ - 1) * (‖z‖ + 1) : ℝ) : ℂ) +
      z * (z - (starRingEnd ℂ) z) := by
    rw [mul_comm (‖z‖ - 1),←sq_sub_sq,one_pow,Complex.ofReal_sub,Complex.ofReal_one,
      ←Complex.normSq_eq_norm_sq,←Complex.mul_conj]
    ring
  rw [h]
  apply (norm_add_le _ _).trans
  rw [Complex.norm_real, Real.norm_eq_abs,abs_mul,
    abs_of_nonneg (by positivity : 0 ≤ ‖z‖ + 1), norm_mul, Complex.sub_conj,
    norm_mul, Complex.norm_I, mul_one, Complex.norm_real,Real.norm_eq_abs,
    abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]

/-- A witness away from the two real roots of unity has either a
radial gap or an imaginary gap. Thus a nearly compact witness has
the latter, and a nearly real witness has the former, if the cutoff
exceeds twice J. Here J is W to the power 500. -/
theorem witness_gap {J : ℝ} (hJ : 7 ≤ J) {z : ℂ} (hz : exp (-J) ≤ ‖z ^ 2 - 1‖) :
    exp (-(2*J)) < |‖z‖ - 1| ∨ exp (-(2*J)) < |z.im| := by
  by_contra! hh
  have h₀ : exp (-(2*J)) ≤ 1 := exp_le_one_iff.mpr (by linarith only [hJ])
  have h₁ : ‖z‖ ≤ 2 := by linarith only [h₀,(abs_le.mp hh.1).2]
  have h₂ := mul_le_mul hh.1 (show ‖z‖ + 1 ≤ 3 by linarith only [h₁])
    (by positivity) (exp_pos _).le
  have h₃ := mul_le_mul h₁ (mul_le_mul_of_nonneg_left hh.2 (by norm_num : (0:ℝ) ≤ 2))
    (by positivity) (by norm_num)
  have h₄ := mul_le_mul_of_nonneg_right
    (show 8 ≤ exp J by linarith only [hJ,add_one_le_exp J]) (exp_pos (-(2*J))).le
  rw [← exp_add, show J + -(2*J) = -J by ring] at h₄
  linarith only [hz,norm_sq_sub_one z,h₂,h₃,h₄,exp_pos (-(2*J))]

/-- A radial gap separates every pair of opposite-modulus eigenvalues,
including all choices of conjugates, even if a root is repeated. -/
theorem cross_gap {z w : ℂ} (hz : z ≠ 0) (hw : ‖w‖ = ‖z‖⁻¹) :
    |‖z‖ - 1| ≤ ‖z - w‖ := by
  apply le_trans _ (abs_norm_sub_norm_le z w)
  rw [hw]
  rcases le_total 1 ‖z‖ with h|h
  · have hi := inv_le_one_of_one_le₀ h
    rw [abs_of_nonneg (sub_nonneg.mpr h), abs_of_nonneg (sub_nonneg.mpr (hi.trans h))]
    exact sub_le_sub_left hi _
  · have hi := one_le_inv₀ (norm_pos_iff.mpr hz) |>.mpr h
    rw [abs_of_nonpos (sub_nonpos.mpr h), abs_of_nonpos (sub_nonpos.mpr (h.trans hi))]
    exact neg_le_neg (sub_le_sub_left hi _)

/-- Separation in the imaginary part passes to the reciprocal witness,
with the exponent doubled if the squared modulus is at most exp R. -/
theorem inverse_im_gap {z : ℂ} (hz : z ≠ 0) {R : ℝ}
    (h : exp (-R) ≤ |z.im|) (hu : ‖z‖ ^ 2 ≤ exp R) :
    exp (-(2*R)) ≤ |(z⁻¹).im| := by
  have hp := sq_pos_of_pos (norm_pos_iff.mpr hz)
  rw [Complex.inv_im,Complex.normSq_eq_norm_sq,abs_div,abs_neg,abs_of_pos hp,le_div_iff₀ hp]
  apply (mul_le_mul_of_nonneg_left hu (exp_pos _).le).trans
  rw [← exp_add,show -(2*R) + R = -R by ring]
  exact h

end Reciprocal
end PriceEntropy

