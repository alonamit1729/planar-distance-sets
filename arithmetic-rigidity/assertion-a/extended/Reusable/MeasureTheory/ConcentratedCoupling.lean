module

public import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
public import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-!
# Couplings concentrated near the diagonal

A continuous bistochastic density gives a comparison between continuous
test integrals. If the density can be made uniformly small off arbitrarily
thin neighborhoods of the diagonal, the measures coincide.
-/

public section

open MeasureTheory

namespace MeasureTheory.Measure

variable {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
  {μ ν : Measure X} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

/-- Integrating an oscillation bound against a coupling density with
both marginals normalized gives a bound for the difference of means. -/
theorem norm_integral_sub_le_of_coupling {k : X × X → ℝ} (hk : Continuous k)
    (hx : ∀ x, (∫ y, k (x,y) ∂ν) = 1) (hy : ∀ y, (∫ x, k (x,y) ∂μ) = 1)
    {f : X → ℝ} (hf : Continuous f) {a b : ℝ}
    (h : ∀ x y, ‖k (x,y) * (f x - f y)‖ ≤ a * k (x,y) + b) :
    ‖(∫ x, f x ∂μ) - ∫ x, f x ∂ν‖ ≤ a + b := by
  have hi : Integrable k (μ.prod ν) :=
    hk.integrable_of_hasCompactSupport (.of_compactSpace _)
  have h₁ : Integrable (fun z => k z * f z.1) (μ.prod ν) :=
    (hk.mul (hf.comp continuous_fst)).integrable_of_hasCompactSupport (.of_compactSpace _)
  have h₂ : Integrable (fun z => k z * f z.2) (μ.prod ν) :=
    (hk.mul (hf.comp continuous_snd)).integrable_of_hasCompactSupport (.of_compactSpace _)
  have h₃ := integral_mono (h₁.sub h₂).norm ((hi.const_mul a).add (integrable_const b))
    (fun z => by simpa only [Pi.sub_apply,Pi.add_apply,mul_sub] using h z.1 z.2)
  have h₄ := (norm_integral_le_integral_norm _).trans h₃
  rw [integral_sub' h₁ h₂,integral_add' (hi.const_mul a) (integrable_const b),
    integral_const_mul,integral_prod _ h₁,integral_prod_symm _ h₂,integral_prod _ hi] at h₄
  simpa only [integral_mul_const,hx,hy,one_mul,integral_const,probReal_univ,one_smul,mul_one] using h₄

/-- A criterion for equality of probability measures using continuous
coupling densities which concentrate on the diagonal. -/
theorem ext_of_concentrated_couplings
    (h : ∀ δ ε : ℝ, 0 < δ → 0 < ε → ∃ k : X × X → ℝ, Continuous k ∧
      (∀ z, 0 ≤ k z) ∧ (∀ x, (∫ y, k (x,y) ∂ν) = 1) ∧
      (∀ y, (∫ x, k (x,y) ∂μ) = 1) ∧ (∀ x y, δ ≤ dist x y → k (x,y) ≤ ε)) :
    μ = ν := by
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro f
  apply sub_eq_zero.mp
  apply norm_le_zero_iff.mp
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨δ,hδ,hu⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous f.continuous) (ε/2) (by positivity)
  let B := 2 * ‖f‖ + 1
  have hB : 0 < B := by unfold B; positivity
  obtain ⟨k,hk,hn,hx,hy,ht⟩ := h δ (ε / 2 / B) hδ (by positivity)
  rw [zero_add, ← add_halves ε]
  refine norm_integral_sub_le_of_coupling hk hx hy f.continuous (fun x y => ?_)
  rw [norm_mul,Real.norm_eq_abs,abs_of_nonneg (hn _)]
  rcases lt_or_ge (dist x y) δ with hd|hd
  · have hxy := hu hd
    rw [dist_eq_norm] at hxy
    exact (mul_le_mul_of_nonneg_left hxy.le (hn _)).trans
      ((mul_comm _ _).le.trans (le_add_of_nonneg_right (by positivity)))
  have hxy : ‖f x - f y‖ ≤ B := (norm_sub_le _ _).trans
    ((add_le_add (f.norm_coe_le_norm x) (f.norm_coe_le_norm y)).trans (by unfold B; linarith))
  apply le_add_of_nonneg_of_le (mul_nonneg (by positivity) (hn _))
  exact (mul_le_mul_of_nonneg_left hxy (hn _)).trans ((le_div_iff₀ hB).mp (ht x y hd))

end MeasureTheory.Measure
