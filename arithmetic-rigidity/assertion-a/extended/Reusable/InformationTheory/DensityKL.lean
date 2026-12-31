module

public import Mathlib.InformationTheory.KullbackLeibler.Basic

/-!
# Relative entropy in terms of real densities

The density in the numerator may vanish and the two densities may be
unnormalized. Equal mass removes the linear correction to relative entropy.
-/

public section

open MeasureTheory Real

/-- An integrable real density, nonnegative almost everywhere with unit
integral, defines a probability measure. -/
theorem MeasureTheory.Integrable.isProbabilityMeasure_withDensity_ofReal
    {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → ℝ} (hf : Integrable f μ) (hn : ∀ᵐ x ∂μ, 0 ≤ f x)
    (hm : (∫ x, f x ∂μ) = 1) :
    IsProbabilityMeasure (μ.withDensity fun x => ENNReal.ofReal (f x)) := by
  constructor
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hf hn, hm, ENNReal.ofReal_one]

namespace InformationTheory

/-- The relative entropy of two equal-mass real densities against a common
σ-finite reference, with strictly positive denominator almost everywhere.
The weighted logarithm need only be integrable against the reference.
The real integral is nonnegative and its coercion loses no information. -/
theorem klDiv_withDensity_ofReal {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [SigmaFinite μ] {f g : α → ℝ} (hf : Integrable f μ) (hg : Integrable g μ)
    (hf₀ : ∀ᵐ x ∂μ, 0 ≤ f x) (hg₀ : ∀ᵐ x ∂μ, 0 < g x)
    (hm : (∫ x, f x ∂μ) = ∫ x, g x ∂μ)
    (hi : Integrable (fun x => f x * log (f x / g x)) μ) :
    let I := ∫ x, f x * log (f x / g x) ∂μ
    0 ≤ I ∧ klDiv (μ.withDensity (fun x => ENNReal.ofReal (f x)))
      (μ.withDensity (fun x => ENNReal.ofReal (g x))) = ENNReal.ofReal I := by
  intro I
  let P := μ.withDensity (fun x => ENNReal.ofReal (f x))
  let Q := μ.withDensity (fun x => ENNReal.ofReal (g x))
  have hp : P Set.univ = ENNReal.ofReal (∫ x, f x ∂μ) := by
    unfold P
    rw [ofReal_integral_eq_lintegral_ofReal hf hf₀, withDensity_apply _ MeasurableSet.univ,
      Measure.restrict_univ]
  have hq : Q Set.univ = ENNReal.ofReal (∫ x, f x ∂μ) := by
    unfold Q
    rw [hm, ofReal_integral_eq_lintegral_ofReal hg (hg₀.mono fun _ h => h.le),
      withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  have : IsFiniteMeasure P := ⟨hp.trans_lt ENNReal.ofReal_lt_top⟩
  have : IsFiniteMeasure Q := ⟨hq.trans_lt ENNReal.ofReal_lt_top⟩
  have hpμ : P ≪ μ := withDensity_absolutelyContinuous _ _
  have hg' := hg.aemeasurable.ennreal_ofReal
  have hn := hg₀.mono fun _ h => (ENNReal.ofReal_pos.mpr h).ne'
  have hac : P ≪ Q := hpμ.trans (withDensity_absolutelyContinuous' hg' hn)
  have hf' := hf.aemeasurable.ennreal_ofReal
  have he : (fun x => (ENNReal.ofReal (f x)).toReal • llr P Q x) =ᵐ[μ]
      (fun x => f x * log (f x / g x)) := by
    filter_upwards [Measure.rnDeriv_withDensity_right P μ hg' hn
      (ae_of_all _ fun _ => ENNReal.ofReal_ne_top), μ.rnDeriv_withDensity₀ hf', hf₀, hg₀]
        with x hx hx' hfx hgx
    change P.rnDeriv Q x = (ENNReal.ofReal (g x))⁻¹ * P.rnDeriv μ x at hx
    change P.rnDeriv μ x = ENNReal.ofReal (f x) at hx'
    rw [llr, hx, hx', mul_comm, ← div_eq_mul_inv, ENNReal.toReal_div,
      ENNReal.toReal_ofReal hfx, ENNReal.toReal_ofReal hgx.le, smul_eq_mul]
  have hl : Integrable (llr P Q) P :=
    (integrable_withDensity_iff_integrable_smul₀' hf'
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)).mpr (hi.congr he.symm)
  have hv : (∫ x, llr P Q x ∂P) + Q.real Set.univ - P.real Set.univ = I := by
    rw [measureReal_def, measureReal_def, hq, hp, add_sub_cancel_right]
    exact (integral_withDensity_eq_integral_toReal_smul₀ hf'
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top) _).trans (integral_congr_ae he)
  exact ⟨(integral_llr_add_sub_measure_univ_nonneg hac hl).trans_eq hv,
    (klDiv_of_ac_of_integrable hac hl).trans (congrArg ENNReal.ofReal hv)⟩

end InformationTheory
