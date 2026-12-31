module

public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Recording a variable together with a finite family of weighted atoms

Each atom location and weight may depend measurably on the sample. The
joint law is the sum of the pushforwards of the weighted source measures.
The formula allows vanishing weights and missing mass.
-/

public section

open BoundedContinuousFunction

namespace MeasureTheory

/-- Record a measurable observation together with a random atom drawn from
a finite family of sample-dependent weighted points. The total weight may
be below one. The same finite measure realizes all mixed test integrals. -/
theorem exists_recorded_atoms {Ω ι T Z : Type*} [MeasurableSpace Ω] [Fintype ι]
    [TopologicalSpace T] [MeasurableSpace T] [OpensMeasurableSpace T]
    [TopologicalSpace Z] [MeasurableSpace Z] [OpensMeasurableSpace Z]
    (μ : ProbabilityMeasure Ω) {t : Ω → T} {z : Ω → ι → Z} {w : Ω → ι → ℝ}
    (ht : Measurable t) (hz : ∀ i, Measurable fun y => z y i)
    (hw : ∀ i, Measurable fun y => w y i) (hp : ∀ y i, 0 ≤ w y i)
    (h1 : ∀ y, ∑ i, w y i ≤ 1) :
    ∃ ξ : FiniteMeasure (T × Z), ∀ (f : T →ᵇ ℝ) (g : Z →ᵇ ℝ),
      (∫ p, f p.1 * g p.2 ∂(ξ : Measure (T × Z))) =
        ∫ y, f (t y) * (∑ i, w y i * g (z y i)) ∂(μ : Measure Ω) := by
  have hwi (i : ι) : Integrable (fun y => w y i) (μ : Measure Ω) := by
    refine Integrable.of_bound (hw i).aestronglyMeasurable 1 (ae_of_all _ fun y => ?_)
    rw [Real.norm_of_nonneg (hp y i)]
    exact (Finset.single_le_sum (fun j _ => hp y j) (Finset.mem_univ i)).trans (h1 y)
  let ν := fun i => (μ : Measure Ω).withDensity fun y => ENNReal.ofReal (w y i)
  have hν (i : ι) : IsFiniteMeasure (ν i) := isFiniteMeasure_withDensity_ofReal (hwi i).2
  let κ := fun i => (ν i).map fun y => (t y, z y i)
  have hκ (i : ι) : IsFiniteMeasure (κ i) := by unfold κ; infer_instance
  refine ⟨⟨∑ i, κ i, by infer_instance⟩, fun f g => ?_⟩
  have hfg (i : ι) : Integrable (fun p => f p.1 * g p.2) (κ i) := by
    have hf : Integrable (fun p => f p.1) (κ i) :=
      (f.integrable ((κ i).map Prod.fst)).comp_measurable measurable_fst
    exact hf.mul_bdd (g.continuous.measurable.comp measurable_snd).aestronglyMeasurable
      (ae_of_all _ fun p => g.norm_coe_le_norm p.2)
  have hi (i : ι) :
      Integrable (fun y => f (t y) * (w y i * g (z y i))) (μ : Measure Ω) := by
    have h := (hfg i).comp_measurable (ht.prodMk (hz i))
    rw [integrable_withDensity_iff_integrable_smul₀' (hw i).aemeasurable.ennreal_ofReal
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)] at h
    simpa only [Function.comp_apply, ENNReal.toReal_ofReal (hp _ _), smul_eq_mul,
      mul_left_comm (w _ i)] using h
  rw [FiniteMeasure.toMeasure_mk, integral_finsetSum_measure (fun i _ => hfg i)]
  simp_rw [Finset.mul_sum]
  rw [integral_finsetSum _ (fun i _ => hi i)]
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold κ ν
  rw [integral_map (ht.prodMk (hz i)).aemeasurable (hfg i).aestronglyMeasurable,
    integral_withDensity_eq_integral_toReal_smul (hw i).ennreal_ofReal
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (hp _ _), smul_eq_mul, mul_left_comm (w _ i)]

end MeasureTheory
