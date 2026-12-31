module

public import Application.ReciprocalBasis
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Determinant bounds for reciprocal real and complex directions

The sufficient condition is symmetric under swapping the multiplier
with its inverse. The determinant is a real determinant in both cases.
-/

@[expose] public section
open Matrix Real
namespace PriceEntropy
namespace Reciprocal

set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 120000
set_option maxHeartbeats 2000000

variable {k : Type} [RCLike k]
local notation "V" => BlockCol k
local notation "E" => WithLp 2 (BlockPair k)

/-- The unit vector representing the projective point (1,a). -/
noncomputable def direction (a : k) : V :=
  ((‖(!₂[1,a] : V)‖ : ℝ) : k)⁻¹ • (!₂[1,a] : V)

private theorem norm_pair (a : k) : ‖(!₂[1,a] : V)‖ ^ 2 = 1 + ‖a‖ ^ 2 := by
  simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]

private theorem norm_pair_pos (a : k) : 0 < ‖(!₂[1,a] : V)‖ := by
  refine norm_pos_iff.mpr fun h => ?_
  exact one_ne_zero (α := k) (congrArg (fun v : V => v 0) h)

/-- Unit length holds also for the horizontal direction. -/
theorem direction_unit (a : k) : ‖direction a‖ = 1 := by
  rw [direction,norm_smul,norm_inv,RCLike.norm_ofReal,abs_of_pos (norm_pair_pos a),
    inv_mul_cancel₀ (norm_pair_pos a).ne']

/-- Both real tangent Jacobians for multiplication by a reciprocal pair. -/
theorem direction_det (a : k) :
    |LinearMap.det (endpointAlong (direction a) (matrixLeft (basis k)))| =
      (‖a‖ / (1 + ‖a‖ ^ 2)) ^ Module.finrank ℝ k ∧
    |LinearMap.det (endpointAlong (direction a) (matrixRight (basis k)))| =
      (‖a‖ / (1 + ‖a‖ ^ 2)) ^ Module.finrank ℝ k := by
  have h : ‖direction a 0‖ * ‖direction a 1‖ = ‖a‖ / (1 + ‖a‖ ^ 2) := by
    change ‖((‖(!₂[1,a] : V)‖ : ℝ) : k)⁻¹ * 1‖ * ‖((‖(!₂[1,a] : V)‖ : ℝ) : k)⁻¹ * a‖ = _
    rw [mul_one,norm_mul,norm_inv,RCLike.norm_ofReal,abs_of_pos (norm_pair_pos a),
      ← mul_assoc,← sq,inv_pow,norm_pair,div_eq_mul_inv,mul_comm]
  rw [← h]
  exact endpoint_det _

/-- This inverse-symmetric bound on a nonzero multiplier suffices for
both endpoint projections, uniformly over real and complex blocks. -/
theorem det_lower {a : k} {Q : ℝ} (ha : a ≠ 0)
    (hb : ‖a‖ + ‖a⁻¹‖ ≤ exp (Q ^ 4 / 2)) :
    exp (-(Q ^ 4)) ≤ (‖a‖ / (1 + ‖a‖ ^ 2)) ^ Module.finrank ℝ k := by
  have hp := norm_pos_iff.mpr ha
  have hinv : ‖a‖ / (1 + ‖a‖ ^ 2) = (‖a‖ + ‖a⁻¹‖)⁻¹ := by
    rw [norm_inv]
    have hh : 0 < ‖a‖ + ‖a‖⁻¹ := by positivity
    field_simp
    ring
  have hc : exp (-(Q ^ 4 / 2)) ≤ ‖a‖ / (1 + ‖a‖ ^ 2) := by
    rw [hinv,exp_neg]
    exact (inv_le_inv₀ (exp_pos _) (by positivity)).mpr hb
  calc
    _ = exp (-(Q ^ 4 / 2)) ^ 2 := by
      rw [sq,← exp_add]
      congr 1
      ring
    _ ≤ exp (-(Q ^ 4 / 2)) ^ Module.finrank ℝ k :=
      pow_le_pow_of_le_one (exp_pos _).le (exp_le_one_iff.mpr (by
        exact neg_nonpos.mpr (by positivity))) (RCLike.finrank_le_two k)
    _ ≤ _ := pow_le_pow_left₀ (exp_pos _).le hc _

/-- A finite cutoff for the multiplier bound used in Sections 8 and 29.
The absolute logarithm controls the multiplier and its inverse together. -/
theorem multiplier_bound {a : k} {C Q : ℝ} (ha : a ≠ 0)
    (hQ : 2 ≤ Q) (hC : 4 * C ≤ Q) (h : |log ‖a‖| ≤ C * Q ^ 3) :
    ‖a‖ + ‖a⁻¹‖ ≤ exp (Q ^ 4 / 2) := by
  have hp := norm_pos_iff.mpr ha
  have h₁ : ‖a‖ ≤ exp (C * Q ^ 3) :=
    (log_le_iff_le_exp hp).mp ((le_abs_self _).trans h)
  have h₂ : ‖a⁻¹‖ ≤ exp (C * Q ^ 3) := by
    rw [norm_inv,← log_le_iff_le_exp (inv_pos.mpr hp), log_inv]
    exact (neg_le_abs _).trans h
  have hQ₀ : 0 ≤ Q := by linarith
  have h₃ : log 2 + C * Q ^ 3 ≤ Q ^ 4 / 2 := by
    have hb := pow_le_pow_left₀ (show (0 : ℝ) ≤ 2 by norm_num) hQ 4
    linarith only [mul_le_mul_of_nonneg_right hC (pow_nonneg hQ₀ 3), hb,
      log_le_self (show (0 : ℝ) ≤ 2 by norm_num)]
  refine (add_le_add h₁ h₂).trans ?_
  simpa only [exp_add,exp_log (by norm_num : (0 : ℝ) < 2),two_mul] using exp_le_exp.mpr h₃

end Reciprocal
end PriceEntropy

