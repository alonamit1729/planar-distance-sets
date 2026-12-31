module

public import Reusable.Analysis.GaussianEntropy
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Cross entropy for Gaussian translates

Reflection and the parallelogram identity avoid coordinatewise integration.
-/

public section

open MeasureTheory

namespace Real

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]

/-- A displacement contributes the squared standardized bias to the
second moment about the new center. -/
theorem integral_radialGaussian_sq_div_shift (z b : X) {σ : ℝ} (hs : 0 < σ) :
    let D := Module.finrank ℝ X
    let φ := fun x : X => radialGaussian D ((2 * π) ^ (-(D : ℝ) / 2)) σ ‖x - z‖
    Integrable (fun x => φ x * (‖x - b‖ / σ) ^ 2) volume ∧
      (∫ x, φ x * (‖x - b‖ / σ) ^ 2) = (D : ℝ) + (‖z - b‖ / σ) ^ 2 := by
  intro D φ
  let F := fun x : X => φ x * (‖x - b‖ / σ) ^ 2
  let G := fun x : X => φ x * (‖x - z‖ / σ) ^ 2
  let c := (‖z - b‖ / σ) ^ 2
  have h1 : (∫ x, φ x) = 1 := integral_radialGaussian_sub z hs
  have hi := Integrable.of_integral_ne_zero (h1.trans_ne one_ne_zero)
  obtain ⟨hG,hD⟩ : Integrable G volume ∧ (∫ x, G x) = (D : ℝ) :=
    integral_radialGaussian_sq_div z hs
  have he (x : X) : F x + F (z + z - x) = 2 * (G x + φ x * c) := by
    have hφ : φ (z + z - x) = φ x := by
      unfold φ
      rw [show z + z - x - z = z - x by abel, norm_sub_rev]
    have hp := parallelogram_law_with_norm ℝ (z - b) (x - z)
    rw [show z - b + (x - z) = x - b by abel, show z - b - (x - z) = z + z - x - b by abel] at hp
    unfold F G c
    rw [hφ, div_pow, div_pow, div_pow, div_pow, ← mul_add, ← add_div, hp]
    ring
  have hn (x : X) : 0 ≤ F x := by unfold F φ radialGaussian; positivity
  have hsum : Integrable (fun x => F x + F (z + z - x)) volume := by
    simp_rw [he]
    exact (hG.add (hi.mul_const c)).const_mul 2
  have hm : Continuous F := by unfold F φ radialGaussian; fun_prop
  have hf : Integrable F volume :=
    hsum.mono_nonneg hm.aestronglyMeasurable (ae_of_all _ hn)
      (ae_of_all _ fun x => le_add_of_nonneg_right (hn _))
  have hf' : Integrable (fun x => F (z + z - x)) volume := by
    simpa only [add_sub_cancel_left] using hsum.sub' hf
  refine ⟨hf, ?_⟩
  have h := integral_add hf hf'
  simp_rw [he] at h
  rw [integral_sub_left_eq_self, integral_const_mul, integral_add hG (hi.mul_const c),
    integral_mul_const, h1, hD] at h
  change (∫ x, F x) = (D : ℝ) + c
  linarith only [h]

/-- Cross log score of equal-scale Gaussian translates. The loss relative
to the self score is half the squared standardized displacement. -/
theorem integral_radialGaussian_mul_log_shift (z b : X) {σ : ℝ} (hs : 0 < σ) :
    let D := Module.finrank ℝ X
    let φ := fun z x : X => radialGaussian D ((2 * π) ^ (-(D : ℝ) / 2)) σ ‖x - z‖
    Integrable (fun x => φ z x * log (φ b x)) volume ∧
      (∫ x, φ z x * log (φ b x)) = -((D : ℝ) / 2 * (log (2 * π) + 2 * log σ + 1)) - (‖z - b‖ / σ) ^ 2 / 2 := by
  intro D φ
  let a := -(D : ℝ) / 2 * log (2 * π) - D * log σ
  let T := fun x => (‖x - b‖ / σ) ^ 2
  have h1 : (∫ x, φ z x) = 1 := integral_radialGaussian_sub z hs
  have hi := Integrable.of_integral_ne_zero (h1.trans_ne one_ne_zero)
  have hT : Integrable (fun x => φ z x * T x) volume ∧ (∫ x, φ z x * T x) = (D : ℝ) + (‖z - b‖ / σ) ^ 2 :=
    integral_radialGaussian_sq_div_shift z b hs
  have he (x : X) : φ z x * log (φ b x) = φ z x * a - φ z x * T x / 2 := by
    unfold φ a T
    rw [log_radialGaussian D hs, mul_sub, mul_div_assoc]
  simp_rw [he]
  refine ⟨(hi.mul_const a).sub' (hT.1.div_const 2), ?_⟩
  rw [integral_sub (hi.mul_const a) (hT.1.div_const 2), integral_mul_const,
    integral_div, h1, hT.2]
  unfold a
  ring

end Real
