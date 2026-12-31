module

public import Application.ProjectiveLists
public import Reusable.MeasureTheory.HopfVolume

/-!
# Uniform representatives for the projective direction law

In the notation of §3, a uniform unit vector gives precisely the target
direction law under the projective quotient.
-/

public section

open MeasureTheory Metric

namespace PriceEntropy

/-- The pushforward of normalized spherical volume on unit columns is
the uniform projective law used in the finite-list criterion. -/
theorem map_hopfProjection (K : Type*) [RCLike K] :
    (Measure.unitSphereProbability (EuclideanSpace K (Fin 2))).map (hopfProjection K) =
      (uniformDirections K : Measure (sphere (0 : WithLp 2 (ℝ × K)) 1)) :=
  (EuclideanGeometry.measurePreserving_hopfCoords (f := hopfProjection K) (fun _ => rfl)).map_eq

end PriceEntropy
