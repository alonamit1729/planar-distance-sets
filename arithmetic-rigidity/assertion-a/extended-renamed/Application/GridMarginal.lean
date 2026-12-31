module

public import Application.GaussianTest
import Reusable.Analysis.GaussianMomentBound
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The first coordinate of a finite adaptive Gaussian channel

The first density only depends on the original centers and weights. To
control the negative part of its entropy, bound the log density from below
separately on each summand by the log of that summand. This only uses
Gaussian moments about each center.
-/

public section

open MeasureTheory Real Finset

namespace PriceEntropy

/-- Integrating out the second coordinate of an adaptive channel leaves a
Gaussian mixture of finite absolute entropy. We allow zero weights and do
not require the weights to sum to one. Only integrals of vertical sections
are needed, with no measurability hypothesis in the first coordinate. -/
theorem integrable_grid_marginal {A X : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]
    {s : Finset A} {p : A → ℝ} {Z : A → X} {k : A → X × X → ℝ} {σ : ℝ}
    (hs : 0 < σ) (hp : ∀ i ∈ s, 0 ≤ p i) (hk₁ : ∀ i ∈ s, ∀ x, (∫ y, k i (x,y)) = 1) :
    let L := fun u : X × X => ∑ i ∈ s, p i * (gaussianDifference σ (u.1, Z i) * k i u)
    let Y := fun x => ∫ y, L (x,y)
    (∀ x, Y x = ∑ i ∈ s, p i * gaussianDifference σ (x, Z i)) ∧
      Integrable (fun x => Y x * log (Y x)) volume := by
  intro L Y
  let φ := fun i (x : X) => gaussianDifference σ (x, Z i)
  let f := fun i x => p i * φ i x
  have he (x : X) : Y x = ∑ i ∈ s, f i x := by
    have hi : ∀ i ∈ s, Integrable (fun y => p i * (φ i x * k i (x,y))) volume :=
      fun i hi => ((integrable_of_integral_eq_one (hk₁ i hi x)).const_mul (φ i x)).const_mul _
    refine (integral_finsetSum _ hi).trans (sum_congr rfl fun i hi => ?_)
    rw [integral_const_mul, integral_const_mul, hk₁ i hi x, mul_one]
  refine ⟨he, ?_⟩
  let D := Module.finrank ℝ X
  let B := (2 * π) ^ (-(D : ℝ) / 2) / σ ^ D
  have hB : 0 < B := by unfold B; positivity
  have hi (i) : Integrable (φ i) volume :=
    integrable_of_integral_eq_one (integral_radialGaussian_sub (Z i) hs)
  have hI (i) : Integrable (f i) volume := (hi i).const_mul (p i)
  have hy : Integrable Y volume := by
    simp_rw [show Y = fun x => ∑ i ∈ s, f i x from funext he]
    exact integrable_finsetSum _ fun i _ => hI i
  have hn (x i) (hi : i ∈ s) : 0 ≤ f i x := mul_nonneg (hp i hi) (gaussianDifference_nonneg hs _)
  have hb (x) : Y x ≤ ∑ i ∈ s, p i * B := by
    rw [he]
    refine sum_le_sum fun i hi => mul_le_mul_of_nonneg_left ?_ (hp i hi)
    change B * exp (-(‖x - Z i‖ ^ 2) / (2 * σ ^ 2)) ≤ B
    exact mul_le_of_le_one_right hB.le
      (exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _))
        (by positivity)))
  have hsum : Integrable (fun x => ∑ i ∈ s, f i x * log (f i x)) volume := by
    refine integrable_finsetSum _ fun i h => ?_
    rcases (hp i h).eq_or_lt with hz | hp'
    · simp [f, ← hz]
    let t := fun x => (‖x - Z i‖ / σ) ^ 2
    have hq : Integrable (fun x => φ i x * (1 + t x)) volume :=
      (integral_radialGaussian_quadratic (Z i) hs).1
    have hq' : Integrable (fun x => f i x * t x) volume := by
      simpa only [f, mul_add, mul_one, add_sub_cancel_left, mul_assoc] using!
        (hq.sub' (hi i)).const_mul (p i)
    refine (((hI i).mul_const (log (p i * B))).sub' (hq'.mul_const (1 / 2))).congr ?_
    refine ae_of_all _ fun x => ?_
    have hlog : log (f i x) = log (p i * B) - t x / 2 := by
      change log (p i * (B * exp (-(‖x - Z i‖ ^ 2) / (2 * σ ^ 2)))) = _
      rw [← mul_assoc, log_mul (mul_pos hp' hB).ne' (exp_pos _).ne', log_exp]
      unfold t
      rw [div_pow, neg_div, div_mul_eq_div_div_swap, ← sub_eq_add_neg]
    simp only [hlog]
    ring
  refine integrable_of_le_of_le
    (hy.aemeasurable.mul hy.aemeasurable.log).aestronglyMeasurable ?_ ?_
    hsum (hy.mul_const (log (∑ i ∈ s, p i * B)))
  · refine ae_of_all _ fun x => ?_
    change ∑ i ∈ s, f i x * log (f i x) ≤ Y x * log (Y x)
    rw [he, sum_mul]
    refine sum_le_sum fun i hi => ?_
    rcases (hn x i hi).eq_or_lt with hz | hp'
    · rw [← hz, zero_mul, zero_mul]
    exact mul_le_mul_of_nonneg_left (log_le_log hp' (single_le_sum (hn x) hi)) hp'.le
  refine ae_of_all _ fun x => ?_
  change Y x * log (Y x) ≤ Y x * log (∑ i ∈ s, p i * B)
  have hY : 0 ≤ Y x := (sum_nonneg (hn x)).trans_eq (he x).symm
  rcases hY.eq_or_lt with hz | hp'
  · rw [← hz, zero_mul, zero_mul]
  exact mul_le_mul_of_nonneg_left (log_le_log hp' (hb x)) hY

end PriceEntropy
