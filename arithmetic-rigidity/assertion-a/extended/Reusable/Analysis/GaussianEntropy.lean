module

public import Reusable.Analysis.GaussianMomentBound
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exact second moment and entropy of isotropic Gaussian noise

Compare the density at scale `σ` with the density at scale `σ / t` by the
supporting line inequality for the logarithm. The resulting scalar function of
`t` has a maximum at one. Its derivative identifies the second moment without
a differentiation under the integral sign.
-/

public section

open MeasureTheory Filter Topology

namespace Real

private theorem eq_of_gaussian_scale_max {D M : ℝ}
    (h : ∀ t : ℝ, 0 < t → D * log t + M * ((1 - t ^ 2) / 2) ≤ 0) : M = D := by
  have hm : IsLocalMax (fun t => D * log t + M * ((1 - t ^ 2) / 2)) (1 : ℝ) := by
    filter_upwards [lt_mem_nhds (zero_lt_one : (0 : ℝ) < 1)] with t ht
    simpa using h t ht
  have hd := hm.hasDerivAt_eq_zero (((hasDerivAt_log one_ne_zero).const_mul D).add
    (((((hasDerivAt_id' (1 : ℝ)).pow 2).const_sub 1).div_const 2).const_mul M))
  norm_num at hd
  linarith only [hd]

/-- The logarithm of the normalized Gaussian kernel, expressed in
standardized coordinates. -/
theorem log_radialGaussian (D : ℕ) {σ : ℝ} (hs : 0 < σ) (r : ℝ) :
    log (radialGaussian D ((2 * π) ^ (-(D : ℝ) / 2)) σ r) =
      -(D : ℝ) / 2 * log (2 * π) - D * log σ - (r / σ) ^ 2 / 2 := by
  have hc : 0 < (2 * π) ^ (-(D : ℝ) / 2) := by positivity
  rw [radialGaussian, log_mul (div_pos hc (pow_pos hs D)).ne' (exp_pos _).ne',
    log_div hc.ne' (pow_pos hs D).ne', log_rpow (by positivity), log_pow, log_exp,
    div_pow, neg_div (2 * σ ^ 2), div_mul_eq_div_div_swap, ← sub_eq_add_neg]

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]

/-- The expected squared distance from the center, in units of the scale,
equals the real dimension. -/
theorem integral_radialGaussian_sq_div (z : X) {σ : ℝ} (hs : 0 < σ) :
    let D := Module.finrank ℝ X
    let φ := fun x : X => radialGaussian D ((2 * π) ^ (-(D : ℝ) / 2)) σ ‖x - z‖
    Integrable (fun x => φ x * (‖x - z‖ / σ) ^ 2) volume ∧
      (∫ x, φ x * (‖x - z‖ / σ) ^ 2) = (D : ℝ) := by
  intro D φ
  let T := fun x => (‖x - z‖ / σ) ^ 2
  have h1 : (∫ x, φ x) = 1 := integral_radialGaussian_sub z hs
  have hi := Integrable.of_integral_ne_zero (h1.trans_ne one_ne_zero)
  have hq : Integrable (fun x => φ x * (1 + T x)) volume :=
    (integral_radialGaussian_quadratic z hs).1
  have hT : Integrable (fun x => φ x * T x) volume := by
    simpa only [mul_add, mul_one, add_sub_cancel_left] using! hq.sub' hi
  refine ⟨hT, eq_of_gaussian_scale_max ?_⟩
  intro t ht
  let ψ := fun x : X => radialGaussian D ((2 * π) ^ (-(D : ℝ) / 2)) (σ / t) ‖x - z‖
  let a := (D : ℝ) * log t
  let b := (1 - t ^ 2) / 2
  have hψ : (∫ x, ψ x) = 1 := integral_radialGaussian_sub z (div_pos hs ht)
  have hj := Integrable.of_integral_ne_zero (hψ.trans_ne one_ne_zero)
  have hle (x : X) : φ x * a + φ x * T x * b ≤ ψ x - φ x := by
    have hp : 0 < φ x := by unfold φ radialGaussian; positivity
    have hq' : 0 < ψ x := by unfold ψ radialGaussian; positivity
    have hlog : log (ψ x / φ x) = a + T x * b := by
      rw [log_div hq'.ne' hp.ne']
      unfold ψ φ a T b
      rw [log_radialGaussian D (div_pos hs ht), log_radialGaussian D hs,
        log_div hs.ne' ht.ne', div_div_eq_mul_div]
      ring
    have h := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (div_pos hq' hp)) hp.le
    rw [hlog, mul_sub, mul_div_cancel₀ _ hp.ne', mul_one, mul_add, ← mul_assoc (φ x) (T x) b] at h
    exact h
  have h := integral_mono ((hi.mul_const a).add (hT.mul_const b)) (hj.sub hi) hle
  change (∫ x, φ x * a + φ x * T x * b) ≤ ∫ x, ψ x - φ x at h
  rw [integral_add (hi.mul_const a) (hT.mul_const b), integral_mul_const, integral_mul_const,
    integral_sub hj hi, hψ, h1, one_mul, sub_self] at h
  exact h

/-- Exact integral of the isotropic Gaussian density times its logarithm.
The negative of this integral is the differential entropy. -/
theorem integral_radialGaussian_mul_log (z : X) {σ : ℝ} (hs : 0 < σ) :
    let D := Module.finrank ℝ X
    let φ := fun x : X => radialGaussian D ((2 * π) ^ (-(D : ℝ) / 2)) σ ‖x - z‖
    Integrable (fun x => φ x * log (φ x)) volume ∧
      (∫ x, φ x * log (φ x)) = -((D : ℝ) / 2 * (log (2 * π) + 2 * log σ + 1)) := by
  intro D φ
  let a := -(D : ℝ) / 2 * log (2 * π) - D * log σ
  let T := fun x => (‖x - z‖ / σ) ^ 2
  have h1 : (∫ x, φ x) = 1 := integral_radialGaussian_sub z hs
  have hi := Integrable.of_integral_ne_zero (h1.trans_ne one_ne_zero)
  have hT : Integrable (fun x => φ x * T x) volume ∧ (∫ x, φ x * T x) = (D : ℝ) :=
    integral_radialGaussian_sq_div z hs
  have he (x : X) : φ x * log (φ x) = φ x * a - φ x * T x / 2 := by
    unfold φ a T
    rw [log_radialGaussian D hs, mul_sub, mul_div_assoc]
  simp_rw [he]
  refine ⟨(hi.mul_const a).sub' (hT.1.div_const 2), ?_⟩
  rw [integral_sub (hi.mul_const a) (hT.1.div_const 2), integral_mul_const,
    integral_div, h1, hT.2]
  unfold a
  ring

end Real
