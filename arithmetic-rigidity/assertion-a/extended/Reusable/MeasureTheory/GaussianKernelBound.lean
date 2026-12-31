module

public import Reusable.MeasureTheory.FiniteMajorant
public import Reusable.Analysis.GaussianEnvelope
public import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.Tactic.Positivity

/-!
# Integrating a Gaussian against localized probability densities

A wider Gaussian bounds the cost of shifting the second argument. Only
normalization at the wider scale is needed.
-/

public section

open Real

namespace MeasureTheory

variable {X : Type*} [NormedAddCommGroup X] [MeasurableSpace X] [BorelSpace X]
  [SecondCountableTopology X] {μ : Measure X} [SFinite μ]
  {D : ℕ} {c σ R ε : ℝ}

/-- A probability density in the second coordinate can depend on the first.
If all second-coordinate supports lie in a fixed ball, the displaced Gaussian
integral is controlled by the cost of dilating and shifting the profile. -/
theorem integrable_mul_radialGaussian_of_support {p : X × X → ℝ} {z : X}
    (hc : 0 ≤ c) (hs : 0 < σ) (he : 0 < ε) (hr : 0 ≤ R)
    (hm : Measurable p) (hp : ∀ u, 0 ≤ p u)
    (hsupp : ∀ u, p u ≠ 0 → ‖u.2 - z‖ ≤ R)
    (h₁ : ∀ x, (∫ y, p (x,y) ∂μ) = 1)
    (hg : (∫ x, radialGaussian D c ((1 + ε) * σ) ‖x - z‖ ∂μ) = 1) :
    let f (u : X × X) := p u * radialGaussian D c σ ‖u.1 - u.2‖
    Integrable f (μ.prod μ) ∧
      (∫ u, f u ∂μ.prod μ) ≤ (1 + ε) ^ D * exp (R ^ 2 / (2 * ε * σ ^ 2)) := by
  intro f
  let g (x : X) := radialGaussian D c ((1 + ε) * σ) ‖x - z‖
  let A := (1 + ε) ^ D * exp (R ^ 2 / (2 * ε * σ ^ 2))
  have gi : Integrable g μ := by
    by_contra h
    exact zero_ne_one ((integral_undef h).symm.trans hg)
  have hfm : Measurable f := by
    have h : Measurable (fun u : X × X => ‖u.1 - u.2‖) := (measurable_fst.sub measurable_snd).norm
    exact hm.mul (measurable_const.mul (((h.pow_const 2).neg.div_const _).exp))
  have hfn (u) : 0 ≤ f u := by
    have := hp u
    unfold f radialGaussian
    positivity
  have hb (u : X × X) : f u ≤ A * g u.1 * p u := by
    unfold f
    by_cases h : p u = 0
    · simp [h]
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (radialGaussian_le_dilate hc hs he hr (norm_nonneg _)
      ((norm_sub_le_norm_sub_add_norm_sub u.1 u.2 z).trans
        (add_le_add_right (hsupp u h) _)) (norm_nonneg _)) (hp u)
  have ha := integrable_prod_of_kernel_majorant (k := fun x y => p (x,y)) (c := A)
    hfm.aestronglyMeasurable (ae_of_all _ hfn) gi (ae_of_all _ h₁) (ae_of_all _ hb)
  exact ⟨ha.1, ha.2.trans_eq (by
    change A * (∫ x, g x ∂μ) = A
    rw [show (∫ x, g x ∂μ) = 1 from hg, mul_one])⟩

end MeasureTheory
