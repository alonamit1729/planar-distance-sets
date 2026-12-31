module

public import Mathlib.MeasureTheory.Measure.Portmanteau

/-!
# Continuous mapping at almost every point of the limiting law

For a measurable map, continuity almost everywhere with respect to the
weak limit is enough to pass pushforwards to that limit. The individual
measures need not give the discontinuity set measure zero.
-/

public section

open Filter Set Topology

namespace MeasureTheory

variable {X Y ι : Type*} [MeasurableSpace X] [TopologicalSpace X]
  [OpensMeasurableSpace X] [HasOuterApproxClosed X] [MeasurableSpace Y]
  [TopologicalSpace Y] [OpensMeasurableSpace Y] {L : Filter ι} [L.IsCountablyGenerated]
  {g : X → Y}

/-- The continuous mapping theorem for probability laws, assuming continuity
only almost everywhere under the limiting law. -/
theorem ProbabilityMeasure.tendsto_map_of_ae_continuousAt
    {μ : ι → ProbabilityMeasure X} {ν : ProbabilityMeasure X}
    (ht : Tendsto μ L (𝓝 ν)) (hg : Measurable g)
    (hc : ∀ᵐ x ∂(ν : Measure X), ContinuousAt g x) :
    Tendsto (fun i => (μ i).map g) L (𝓝 (ν.map g)) := by
  refine tendsto_of_forall_isClosed_limsup_le' fun F hF => ?_
  rw [ν.map_apply' hg.aemeasurable hF.measurableSet]
  have hsub : (ν : Measure X) (closure (g ⁻¹' F)) ≤ (ν : Measure X) (g ⁻¹' F) := by
    apply measure_mono_ae
    filter_upwards [hc] with x hx
    intro h
    show g x ∈ F
    rw [← hF.closure_eq]
    exact closure_mono (image_preimage_subset g F) (mem_closure_image hx h)
  refine le_trans ?_ ((limsup_measure_closed_le_of_tendsto ht isClosed_closure).trans hsub)
  refine limsup_le_limsup (Eventually.of_forall fun i => ?_)
  rw [(μ i).map_apply' hg.aemeasurable hF.measurableSet]
  exact measure_mono subset_closure

/-- The continuous mapping theorem for finite laws, with no lower mass
bound and only almost everywhere continuity under the limit. -/
theorem FiniteMeasure.tendsto_map_of_ae_continuousAt
    {μ : ι → FiniteMeasure X} {ν : FiniteMeasure X}
    (ht : Tendsto μ L (𝓝 ν)) (hg : Measurable g)
    (hc : ∀ᵐ x ∂(ν : Measure X), ContinuousAt g x) :
    Tendsto (fun i => (μ i).map g) L (𝓝 (ν.map g)) := by
  by_cases hν : ν = 0
  · subst ν
    have hz : (0 : FiniteMeasure X).map g = 0 := toMeasure_injective (Measure.map_zero g)
    rw [hz]
    apply tendsto_zero_of_tendsto_zero_mass
    have hm (m : FiniteMeasure X) : (m.map g).mass = m.mass := by
      unfold mass
      rw [m.map_apply_of_aemeasurable hg.aemeasurable MeasurableSet.univ, preimage_univ]
    simp only [hm]
    simpa [mass] using ht.mass
  have : Nonempty X := by
    by_contra! he
    exact hν (toMeasure_injective (Subsingleton.elim _ _))
  have hcn : ∀ᵐ x ∂(ν.normalize : Measure X), ContinuousAt g x := by
    rw [ν.toMeasure_normalize_eq_of_ne_zero hν]
    exact Measure.ae_smul_measure hc _
  have hp := ProbabilityMeasure.tendsto_map_of_ae_continuousAt
    (tendsto_normalize_of_tendsto ht hν) hg hcn
  have hn := (ProbabilityMeasure.toFiniteMeasure_isEmbedding Y).continuous.continuousAt.tendsto.comp hp
  have he (m : FiniteMeasure X) :
      m.map g = m.mass • (m.normalize.map g).toFiniteMeasure := by
    calc
      m.map g = (m.mass • m.normalize.toFiniteMeasure).map g :=
        congrArg (fun v : FiniteMeasure X => v.map g) m.self_eq_mass_smul_normalize
      _ = _ := map_smul _ hg.aemeasurable
  rw [he ν]
  exact (ht.mass.smul hn).congr' (Eventually.of_forall fun i => (he (μ i)).symm)

end MeasureTheory
