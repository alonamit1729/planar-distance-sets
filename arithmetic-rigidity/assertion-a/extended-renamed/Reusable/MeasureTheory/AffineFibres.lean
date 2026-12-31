module

public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import Mathlib.MeasureTheory.Measure.Prod

/-!
# Affine changes of variables over a measurable base

The translation may depend on the base point without changing the
Jacobian. The fibre measure may be any additive Haar measure.
-/

public section

namespace MeasureTheory

variable {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
  [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]

/-- The skew product of the identity and an invertible affine map with
measurably varying translation scales the fibre measure by the reciprocal
of the absolute determinant of the linear part. -/
theorem measurePreserving_affineFibres (μ : Measure α) (ν : Measure E)
    [SFinite μ] [SFinite ν] [ν.IsAddHaarMeasure]
    {L : E →ₗ[ℝ] E} (hL : LinearMap.det L ≠ 0) {b : α → E} (hb : Measurable b) :
    MeasurePreserving (fun z : α × E => (z.1, L z.2 + b z.1)) (μ.prod ν)
      (μ.prod (ENNReal.ofReal |(LinearMap.det L)⁻¹| • ν)) := by
  have h : MeasurePreserving L ν (ENNReal.ofReal |(LinearMap.det L)⁻¹| • ν) :=
    ⟨L.continuous_of_finiteDimensional.measurable,
      Measure.map_linearMap_addHaar_eq_smul_addHaar ν hL⟩
  refine (MeasurePreserving.id μ).skew_product (g := fun s t => L t + b s) ?_ ?_
  · exact (h.measurable.comp measurable_snd).add (hb.comp measurable_fst)
  · exact ae_of_all μ fun s =>
      (((measurePreserving_add_right ν (b s)).smul_measure
        (ENNReal.ofReal |(LinearMap.det L)⁻¹|)).comp h).map_eq

end MeasureTheory
