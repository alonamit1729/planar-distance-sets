module

public import Mathlib.MeasureTheory.Measure.FiniteMeasure

/-!
# Stability of weak neighborhoods under integral errors

A family of continuous scalar predictions for integrals may represent
a measure only at the base point. One common error tolerance in the
sup norm still suffices to enter a prescribed joint weak neighborhood.
-/

public section

open Filter Topology

namespace MeasureTheory.FiniteMeasure

variable {A Ω : Type*} [TopologicalSpace A] [TopologicalSpace Ω]
  [MeasurableSpace Ω] [OpensMeasurableSpace Ω]

/-- If integral predictions are exact at `a` and continuous there for
each bounded continuous test separately, approximate agreement near `a`
forces the parameter and measure jointly into any given neighborhood.
There is no positivity or normalization requirement on the predictions. -/
theorem exists_nhds_integral_error {a : A} {μ : FiniteMeasure Ω}
    (P : BoundedContinuousFunction Ω ℝ → A → ℝ)
    (hc : ∀ g, ContinuousAt (P g) a)
    (he : ∀ g, P g a = ∫ x, g x ∂(μ : Measure Ω))
    {U : Set (A × FiniteMeasure Ω)} (hU : U ∈ 𝓝 (a, μ)) :
    ∃ V ∈ 𝓝 a, ∃ ε : ℝ, 0 < ε ∧ ∀ b ∈ V, ∀ ν : FiniteMeasure Ω,
      (∀ g : BoundedContinuousFunction Ω ℝ,
        |(∫ x, g x ∂(ν : Measure Ω)) - P g b| ≤ ε * ‖g‖) → (b, ν) ∈ U := by
  let J := {p : (A × ℝ) × FiniteMeasure Ω // ∀ g : BoundedContinuousFunction Ω ℝ,
    |(∫ x, g x ∂(p.2 : Measure Ω)) - P g p.1.1| ≤ p.1.2 * ‖g‖}
  let L := Filter.comap (fun p : J => p.val.1) (𝓝 a ×ˢ 𝓝 (0 : ℝ))
  have ht : Tendsto (fun p : J => p.val.1) L (𝓝 a ×ˢ 𝓝 (0 : ℝ)) := tendsto_comap
  have hν : Tendsto (fun p : J => p.val.2) L (𝓝 μ) := by
    apply tendsto_iff_forall_integral_tendsto.mpr
    intro g
    have hp := (hc g).tendsto.comp ht.fst
    rw [he] at hp
    have hz : Tendsto (fun p : J => p.val.1.2 * ‖g‖) L (𝓝 0) := by
      simpa only [zero_mul] using ht.snd.mul_const ‖g‖
    have hsub : Tendsto (fun p : J => (∫ x, g x ∂(p.val.2 : Measure Ω)) -
        P g p.val.1.1) L (𝓝 0) := by
      apply (tendsto_zero_iff_abs_tendsto_zero _).mpr
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hz
        (fun _ => abs_nonneg _) (fun p => p.property g)
    simpa only [Function.comp_def, sub_add_cancel, zero_add] using hsub.add hp
  obtain ⟨s,hs,hsub⟩ := mem_comap.mp ((ht.fst.prodMk_nhds hν) hU)
  obtain ⟨V,hV,t,ht',hst⟩ := mem_prod_iff.mp hs
  obtain ⟨r,hr,hball⟩ := Metric.mem_nhds_iff.mp ht'
  refine ⟨V,hV,r / 2,half_pos hr,fun b hb ν h => ?_⟩
  have ht₂ : r / 2 ∈ t := hball (by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (half_pos hr)]
    exact half_lt_self hr)
  exact @hsub ⟨((b,r / 2),ν),h⟩ (hst ⟨hb,ht₂⟩)

end MeasureTheory.FiniteMeasure
