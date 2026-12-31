module

public import Reusable.Analysis.GaussianCrossEntropy
import Reusable.InformationTheory.LogComparison
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Entropy of finite Gaussian mixtures about an arbitrary predictor

The mass need not be one. A shift of the predictor contributes exactly
the mixture average of the Gaussian divergence penalties.
-/

public section

open MeasureTheory Real Finset

namespace InformationTheory

variable {X α : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]

/-- A mixture entropy bound that preserves the entropy of the component
Gaussian and charges only the squared displacement of its centers from
the proposed center. No separation of the centers is required. -/
theorem gaussian_mixture_entropy_le {σ : ℝ} (hs : 0 < σ)
    {s : Finset α} {w : α → ℝ} {z : α → X} (b : X)
    {p : X → ℝ} (hp : ∀ x, 0 ≤ p x) (hm : 0 < ∑ i ∈ s, w i)
    (he : ∀ x, p x = ∑ i ∈ s, w i * radialGaussian (Module.finrank ℝ X)
      ((2 * π) ^ (-(Module.finrank ℝ X : ℝ) / 2)) σ ‖x - z i‖)
    (hi : Integrable (fun x => p x * log (p x)) volume) :
    let H := (Module.finrank ℝ X : ℝ) / 2 * (log (2 * π) + 2 * log σ + 1)
    let m := ∑ i ∈ s, w i
    m * (log m - H) - (∑ i ∈ s, w i * ((‖z i - b‖ / σ) ^ 2 / 2)) ≤
      ∫ x, p x * log (p x) := by
  intro H m
  let D := Module.finrank ℝ X
  let φ := fun v x : X => radialGaussian D ((2 * π) ^ (-(D : ℝ) / 2)) σ ‖x - v‖
  have h1 (v : X) : (∫ x, φ v x) = 1 := integral_radialGaussian_sub v hs
  have hφ (v : X) := Integrable.of_integral_ne_zero ((h1 v).trans_ne one_ne_zero)
  have hw (i : α) (_ : i ∈ s) := (hφ (z i)).const_mul (w i)
  have hm' : (∫ x, p x) = m := by
    rw [funext he, integral_finsetSum _ hw]
    exact sum_congr rfl fun i _ => by rw [integral_const_mul, integral_radialGaussian_sub _ hs, mul_one]
  have hpi := Integrable.of_integral_ne_zero (hm'.trans_ne hm.ne')
  have hc (i : α) : Integrable (fun x => φ (z i) x * log (φ b x)) volume ∧
      (∫ x, φ (z i) x * log (φ b x)) = -H - (‖z i - b‖ / σ) ^ 2 / 2 :=
    integral_radialGaussian_mul_log_shift (z i) b hs
  have hq : Integrable (fun x => p x * log (φ b x)) volume ∧
      (∫ x, p x * log (φ b x)) =
        m * (-H) - (∑ i ∈ s, w i * ((‖z i - b‖ / σ) ^ 2 / 2)) := by
    have hx (x : X) : p x * log (φ b x) = ∑ i ∈ s, w i * (φ (z i) x * log (φ b x)) := by
      rw [he, sum_mul]
      simp only [mul_assoc]
      rfl
    have hw' (i : α) (_ : i ∈ s) := (hc i).1.const_mul (w i)
    simp_rw [hx]
    refine ⟨integrable_finsetSum _ hw', ?_⟩
    rw [integral_finsetSum _ hw']
    simp_rw [integral_const_mul, (hc _).2, mul_sub, sum_sub_distrib, ← sum_mul]
    rfl
  have hb (x : X) : 0 < φ b x := by unfold φ radialGaussian; positivity
  have hle (x : X) :
      p x * log m + p x * log (φ b x) - p x * log (p x) ≤ m * φ b x - p x := by
    have ht := mul_log_sub_log_le (hp x) (mul_pos hm (hb x)).le one_pos
      (fun _ => mul_pos hm (hb x))
    rw [log_one, inv_one, log_mul hm.ne' (hb x).ne'] at ht
    linarith only [ht]
  have hl := integral_mono (((hpi.mul_const (log m)).add hq.1).sub hi)
    (((hφ b).const_mul m).sub hpi) hle
  simp only [Pi.sub_apply, Pi.add_apply] at hl
  erw [integral_sub ((hpi.mul_const (log m)).add hq.1) hi,
    integral_add (hpi.mul_const (log m)) hq.1, integral_sub ((hφ b).const_mul m) hpi,
    integral_const_mul, integral_mul_const, hm', h1, hq.2] at hl
  linarith only [hl]

end InformationTheory
