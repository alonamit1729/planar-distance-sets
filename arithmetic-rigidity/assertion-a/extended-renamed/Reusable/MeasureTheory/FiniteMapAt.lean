module

public import Reusable.MeasureTheory.RadialLimit
public import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric

/-!
# Almost everywhere continuous pushforward along arbitrary filters

The probability pushforward is continuous at the normalized limit.
Rescaling then handles finite laws, including vanishing total mass.
The indexing filter need not be countably generated.
-/

public section

open Filter Set Topology

namespace MeasureTheory

variable {X Y ι : Type*} [MeasurableSpace X] [MetricSpace X]
  [BorelSpace X] [SecondCountableTopology X]
  [MeasurableSpace Y] [TopologicalSpace Y] [OpensMeasurableSpace Y]
  {L : Filter ι} {g : X → Y}

/-- Almost everywhere continuity under the weak limit lets one push
finite laws forward along any convergence filter. -/
theorem FiniteMeasure.tendsto_map_of_limit_ae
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
  have hp := (ProbabilityMeasure.continuousAt_map_of_ae_continuousAt hg hcn).tendsto.comp
    (tendsto_normalize_of_tendsto ht hν)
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
