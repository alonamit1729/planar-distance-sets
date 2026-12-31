module

public import Mathlib.MeasureTheory.Integral.Prod

/-!
# Integrability from nonnegative majorization

For a nonnegative finite sum, an integrable majorant of the sum controls every
summand. On a product space the majorant can itself be given by a family of
normalized sections, without any joint measurability assumption on that family.
-/

public section

namespace MeasureTheory

/-- If a nonnegative sum is bounded by an integrable function then each term
is integrable, and the sum of the integrals obeys the corresponding bound. -/
theorem integrable_finsetSum_of_majorant {G Ω : Type*} [Fintype G] [MeasurableSpace Ω]
    {μ : Measure Ω} {f : G → Ω → ℝ} {h : Ω → ℝ}
    (hf : ∀ g, AEStronglyMeasurable (f g) μ) (hn : ∀ g, ∀ᵐ x ∂μ, 0 ≤ f g x)
    (hh : Integrable h μ) (hb : ∀ᵐ x ∂μ, ∑ g, f g x ≤ h x) :
    (∀ g, Integrable (f g) μ) ∧ (∑ g, ∫ x, f g x ∂μ) ≤ ∫ x, h x ∂μ := by
  have hi (g : G) : Integrable (f g) μ := by
    apply hh.mono_nonneg (hf g) (hn g)
    filter_upwards [hb, ae_all_iff.mpr hn] with x hx hnx
    exact (Finset.single_le_sum (f := fun i => f i x) (fun i _ => hnx i)
      (Finset.mem_univ g)).trans hx
  refine ⟨hi, ?_⟩
  rw [← integral_finsetSum _ (fun i _ => hi i)]
  exact integral_mono_ae (integrable_finsetSum _ (fun i _ => hi i)) hh hb

/-- Bound a nonnegative integral by integrating a normalized section at each
base point. Normalization implies integrability of almost every section of
`k`. Neither joint measurability of `k` nor s-finiteness of the base is needed. -/
theorem integrable_prod_of_kernel_majorant {X Y : Type*} [MeasurableSpace X]
    [MeasurableSpace Y] {μ : Measure X} {ν : Measure Y} [SFinite ν]
    {f : X × Y → ℝ} {g : X → ℝ} {k : X → Y → ℝ} {c : ℝ}
    (hf : AEStronglyMeasurable f (μ.prod ν)) (hn : ∀ᵐ z ∂μ.prod ν, 0 ≤ f z)
    (hg : Integrable g μ) (hk : ∀ᵐ x ∂μ, (∫ y, k x y ∂ν) = 1)
    (hb : ∀ᵐ z ∂μ.prod ν, f z ≤ c * g z.1 * k z.1 z.2) :
    Integrable f (μ.prod ν) ∧ (∫ z, f z ∂μ.prod ν) ≤ c * ∫ x, g x ∂μ := by
  have hsec : ∀ᵐ x ∂μ, 0 ≤ c * g x ∧
      (∫⁻ y, ENNReal.ofReal (f (x, y)) ∂ν) ≤ ENNReal.ofReal (c * g x) := by
    filter_upwards [hf.prodMk_left, Measure.ae_ae_of_ae_prod hn,
      Measure.ae_ae_of_ae_prod hb, hk] with x hfx hnx hbx hx
    have hi : Integrable (k x) ν := by
      by_contra h
      rw [integral_undef h] at hx
      exact zero_ne_one hx
    have hi' := hi.const_mul (c * g x)
    have hif : Integrable (fun y => f (x, y)) ν := hi'.mono_nonneg hfx hnx hbx
    have hle := integral_mono_ae hif hi' hbx
    rw [integral_const_mul, hx, mul_one] at hle
    refine ⟨(integral_nonneg_of_ae hnx).trans hle, ?_⟩
    have h := ENNReal.ofReal_le_ofReal hle
    rwa [integral_eq_lintegral_of_nonneg_ae hnx hfx,
      ENNReal.ofReal_toReal hif.lintegral_lt_top.ne] at h
  have hle : (∫⁻ z, ENNReal.ofReal (f z) ∂μ.prod ν) ≤
      ∫⁻ x, ENNReal.ofReal (c * g x) ∂μ := by
    rw [lintegral_prod _ hf.aemeasurable.ennreal_ofReal]
    exact lintegral_mono_ae (hsec.mono fun _ h => h.2)
  have hi := (hg.const_mul c).lintegral_lt_top
  refine ⟨⟨hf, (hasFiniteIntegral_iff_ofReal hn).mpr (hle.trans_lt hi)⟩, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae hn hf, ← integral_const_mul,
    integral_eq_lintegral_of_nonneg_ae (hsec.mono fun _ h => h.1) (hg.const_mul c).aestronglyMeasurable]
  exact ENNReal.toReal_mono hi.ne hle

end MeasureTheory
