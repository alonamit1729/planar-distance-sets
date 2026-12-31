module

public import Mathlib.MeasureTheory.Integral.Prod

/-!
# Comparing integrals through normalized sections

Control of an observable on the support of each conditional density gives an
integrated error bound. The base measure need not be s-finite. We therefore
use Tonelli separately for the two parts of a real integral.
-/

public section

namespace MeasureTheory

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  {μ : Measure X} {ν : Measure Y} [SFinite ν] {a b : X → ℝ} {k f : X × Y → ℝ}

private theorem integral_mul_normalized_section (ha : Integrable a μ)
    (hk : Measurable k) (hn : ∀ u, 0 ≤ k u) (hk₁ : ∀ x, (∫ y, k (x,y) ∂ν) = 1) :
    Integrable (fun u ↦ a u.1 * k u) (μ.prod ν) ∧
    (∫ u, a u.1 * k u ∂μ.prod ν) = ∫ x, a x ∂μ := by
  have hi (x : X) : Integrable (fun y ↦ k (x,y)) ν :=
    Integrable.of_integral_ne_zero ((hk₁ x).trans_ne one_ne_zero)
  have hmul : Integrable (fun u ↦ a u.1 * k u) (μ.prod ν) := by
    refine (integrable_prod_iff
      (ha.aestronglyMeasurable.comp_fst.mul hk.aestronglyMeasurable)).mpr ?_
    refine ⟨ae_of_all μ fun x ↦ (hi x).const_mul (a x), ha.norm.congr ?_⟩
    refine ae_of_all μ fun x ↦ ?_
    simp only [Pi.mul_apply, norm_mul, Real.norm_of_nonneg (hn _), integral_const_mul, hk₁,
      mul_one]
  have hlin (g : X → ℝ) (hg : Integrable g μ) :
      (∫⁻ u, ENNReal.ofReal (g u.1 * k u) ∂μ.prod ν) = ∫⁻ x, ENNReal.ofReal (g x) ∂μ := by
    rw [lintegral_prod (fun u : X × Y ↦ ENNReal.ofReal (g u.1 * k u))
      (hg.aestronglyMeasurable.comp_fst.mul hk.aestronglyMeasurable).aemeasurable.ennreal_ofReal]
    refine lintegral_congr fun x ↦ ?_
    have he := ofReal_integral_eq_lintegral_ofReal (hi x) (ae_of_all ν fun y ↦ hn (x,y))
    rw [hk₁ x, ENNReal.ofReal_one] at he
    simp only [ENNReal.ofReal_mul' (hn _)]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← he, mul_one]
  refine ⟨hmul, ?_⟩
  rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part hmul,
    integral_eq_lintegral_pos_part_sub_lintegral_neg_part ha, hlin a ha]
  simp_rw [← neg_mul]
  rw [hlin (fun x ↦ -a x) ha.neg]

/-- If an observable differs from a base function by at most a base error on
the support of a family of conditional densities, then its integral against
the densities differs from the base integral by at most the integrated error.
Only the second measure must be s-finite. -/
theorem integral_prod_mul_sub_bound (ha : Integrable a μ) (hb : Integrable b μ)
    (hk : Measurable k) (hn : ∀ u, 0 ≤ k u) (hk₁ : ∀ x, (∫ y, k (x,y) ∂ν) = 1)
    (hf : Measurable f) (h : ∀ u, k u ≠ 0 → |f u - a u.1| ≤ b u.1) :
    Integrable (fun u ↦ f u * k u) (μ.prod ν) ∧
      |(∫ u, f u * k u ∂μ.prod ν) - (∫ x, a x ∂μ)| ≤ ∫ x, b x ∂μ := by
  obtain ⟨ha', ea⟩ := integral_mul_normalized_section ha hk hn hk₁
  obtain ⟨hb', eb⟩ := integral_mul_normalized_section hb hk hn hk₁
  have bound : ∀ᵐ u ∂μ.prod ν, ‖f u * k u - a u.1 * k u‖ ≤ b u.1 * k u := by
    refine ae_of_all _ fun u ↦ ?_
    rw [← sub_mul, norm_mul, Real.norm_of_nonneg (hn u), Real.norm_eq_abs]
    by_cases hu : k u = 0
    · simp [hu]
    exact mul_le_mul_of_nonneg_right (h u hu) (hn u)
  have hi : Integrable (fun u ↦ f u * k u) (μ.prod ν) := by
    have hi' := hb'.mono' ((hf.mul hk).aestronglyMeasurable.sub ha'.aestronglyMeasurable) bound
    change Integrable (f * k) (μ.prod ν)
    simpa only [sub_add_cancel] using hi'.add ha'
  refine ⟨hi, ?_⟩
  rw [← ea, ← eb, ← integral_sub hi ha', ← Real.norm_eq_abs]
  exact norm_integral_le_of_norm_le hb' bound

end MeasureTheory
