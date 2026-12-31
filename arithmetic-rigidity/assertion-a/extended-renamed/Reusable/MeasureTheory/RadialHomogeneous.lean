module

public import Reusable.MeasureTheory.RadialUniqueness
import Mathlib.MeasureTheory.Measure.Support

/-!
# Uniqueness from homogeneous distance laws

On a compact space with a transitive group of measure-preserving isometries,
a probability law is determined by requiring that its distances to all
fixed centers have the same distribution. There is no need to compute
this distribution.
-/

public section

namespace MeasureTheory.Measure

variable {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
  {μ ν : Measure X} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

/-- A probability measure whose continuous radial averages are independent
of the center coincides with any homogeneous reference probability measure.
We normalize tent functions at a point of the support. -/
theorem eq_of_radial_integral_const
    (hi : ∀ x y : X, ∃ e : X → X, Isometry e ∧ MeasurePreserving e ν ν ∧ e x = y)
    (h : ∀ k : ℝ → ℝ, Continuous k → ∀ y z : X,
      (∫ x, k (dist x y) ∂μ) = ∫ x, k (dist x z) ∂μ) : μ = ν := by
  apply eq_of_radial_mass_one hi
  intro δ ε hδ hε
  let k := fun r : ℝ => max (δ - r) 0
  have hc : Continuous k := (continuous_const.sub continuous_id).max continuous_const
  obtain ⟨z, hz⟩ := nonempty_support (NeZero.ne μ)
  let A := ∫ x, k (dist x z) ∂μ
  have ha : 0 < A := by
    have hf : Continuous (fun x => k (dist x z)) := hc.comp (continuous_id.dist continuous_const)
    apply (integral_pos_iff_support_of_nonneg (fun x => le_max_right _ _)
      (hf.integrable_of_hasCompactSupport (.of_compactSpace _))).mpr
    refine lt_of_lt_of_le ((mem_support_iff_forall z).mp hz _ (Metric.ball_mem_nhds z hδ))
      (measure_mono ?_)
    intro x hx
    exact ne_of_gt (lt_of_lt_of_le (sub_pos.mpr (Metric.mem_ball.mp hx)) (le_max_left _ _))
  refine ⟨fun r => k r / A, hc.div_const _, fun _ => div_nonneg (le_max_right _ _) ha.le,
    fun y => ?_, fun r hr => ?_⟩
  · rw [integral_div, h k hc y z, div_self ha.ne']
  · simpa [k, max_eq_right (sub_nonpos.mpr hr)] using hε.le

end MeasureTheory.Measure
