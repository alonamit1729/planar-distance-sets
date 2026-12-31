module

public import Application.ProjectiveLists
import Reusable.MeasureTheory.SphereSingleton
import Reusable.Analysis.HopfChord

/-!
# The exceptional input direction in §3.4 has zero probability
-/

public section

open EuclideanGeometry MeasureTheory Metric

namespace PriceEntropy

/-- In either projective model, the limiting input law vanishes on every singleton.
This applies also after conditioning on auxiliary variables with a product law. -/
theorem nullSingletonClass_uniformDirections (K : Type*) [RCLike K] :
    NullSingletonClass (uniformDirections K :
      Measure (sphere (0 : WithLp 2 (ℝ × K)) 1)) := by
  have hd : 1 < Module.finrank ℝ (WithLp 2 (ℝ × K)) := by
    rw [finrank_hopf]
    exact Nat.succ_lt_succ Module.finrank_pos
  have := Measure.nullSingletonClass_toSphere volume hd
  change NullSingletonClass (Measure.unitSphereProbability (WithLp 2 (ℝ × K)))
  unfold Measure.unitSphereProbability
  dsimp only
  refine ⟨fun x => ?_⟩
  rw [smul_apply, measure_singleton, smul_zero]

end PriceEntropy
