module

public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Change of reference measure under a map of constant Jacobian

A map sending one measure to an inverse multiple of another admits
a direct formula for the integral and integrability of a scaled pullback.
When that map is a measurable equivalence, the pushforward of a measure
with density has the inverse-scaled transported density.
-/

public section

open MeasureTheory

variable {α β E : Type*} [MeasurableSpace α] [MeasurableSpace β]
  {μ : Measure α} {ν : Measure β}

namespace MeasureTheory

/-- Scaled pullback under a constant-Jacobian map preserves integrability
and the integral. Bijectivity is unnecessary for this direction. -/
theorem Integrable.smul_comp_of_map_eq_smul [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : α → β} {c : ℝ} {w : β → E} (hw : Integrable w ν)
    (hg : AEMeasurable g μ) (hc : 0 < c) (hm : μ.map g = ENNReal.ofReal c⁻¹ • ν) :
    Integrable (fun x => c • w (g x)) μ ∧ (∫ x, c • w (g x) ∂μ) = ∫ y, w y ∂ν := by
  have hw' : Integrable w (μ.map g) := by
    rw [hm]
    exact hw.smul_measure ENNReal.ofReal_ne_top
  refine ⟨Integrable.smul c (hw'.comp_aemeasurable hg), ?_⟩
  rw [MeasureTheory.integral_smul, ← integral_map hg hw'.aestronglyMeasurable, hm,
    integral_smul_measure, ENNReal.toReal_ofReal (inv_nonneg.mpr hc.le),
    smul_inv_smul₀ hc.ne']

end MeasureTheory

namespace MeasurableEquiv

/-- Transport of a density under a measurable equivalence. -/
theorem map_withDensity (e : α ≃ᵐ β) (w : α → ENNReal) :
    (μ.withDensity w).map e = (μ.map e).withDensity (w ∘ e.symm) := by
  ext s hs
  rw [Measure.map_apply e.measurable hs, withDensity_apply _ (e.measurable hs),
    withDensity_apply _ hs, ← lintegral_indicator hs, lintegral_map_equiv,
    ← lintegral_indicator (e.measurable hs)]
  refine lintegral_congr (fun x => ?_)
  by_cases hx : e x ∈ s <;> simp [Set.indicator, hx]

/-- For a measurable equivalence with a fixed scale factor on reference
measures, transport a real-valued density with the same factor. -/
theorem map_withDensity_of_map_eq_smul (e : α ≃ᵐ β) {c : ℝ} (hc : 0 ≤ c)
    (hm : μ.map e = ENNReal.ofReal c • ν) (w : α → ℝ) :
    (μ.withDensity (fun x => ENNReal.ofReal (w x))).map e =
      ν.withDensity (fun y => ENNReal.ofReal (c * w (e.symm y))) := by
  rw [e.map_withDensity, hm, withDensity_smul_measure]
  ext s hs
  simp only [_root_.smul_apply, smul_eq_mul, withDensity_apply _ hs, ENNReal.ofReal_mul hc,
    Function.comp_apply, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]

/-- A test may itself depend on the transformed density. For example,
one can test a log-likelihood ratio in the target variables. Both tests
are integrable together, and the integral identity also holds under
the zero-by-convention definition of the Bochner integral. -/
theorem integral_density_test_of_map_eq_smul (e : α ≃ᵐ β) {c : ℝ} (hc : 0 < c)
    (hm : μ.map e = ENNReal.ofReal c⁻¹ • ν) (w : α → ℝ) (T : β → ℝ → ℝ) :
    let f := fun y => w (e.symm y) / c
    let h := fun y => f y * T y (f y)
    let g := fun x => w x * T (e x) (w x / c)
    (Integrable h ν ↔ Integrable g μ) ∧ (∫ y, h y ∂ν) = ∫ x, g x ∂μ := by
  intro f h g
  have he : h ∘ e = fun x => c⁻¹ * g x := by
    funext x
    dsimp only [h, f, g, Function.comp_apply]
    rw [e.symm_apply_apply, ← mul_assoc, ← div_eq_inv_mul]
  have hi := e.measurableEmbedding.integrable_map_iff (μ := μ) (g := h)
  rw [he, hm, integrable_smul_measure (ENNReal.ofReal_pos.mpr (inv_pos.mpr hc)).ne'
    ENNReal.ofReal_ne_top] at hi
  have hj := integral_map_equiv (μ := μ) e h
  change _ = ∫ x, (h ∘ e) x ∂μ at hj
  rw [hm, integral_smul_measure, ENNReal.toReal_ofReal (inv_nonneg.mpr hc.le),
    he, integral_const_mul, smul_eq_mul] at hj
  refine ⟨hi.trans ⟨fun h' => ?_, fun h' => h'.const_mul _⟩,
    mul_left_cancel₀ (inv_ne_zero hc.ne') hj⟩
  simpa only [mul_inv_cancel_left₀ hc.ne'] using h'.const_mul c

end MeasurableEquiv
