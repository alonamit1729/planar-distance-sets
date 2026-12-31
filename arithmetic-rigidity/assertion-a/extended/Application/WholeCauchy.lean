module

public import Application.TwoOrientationsData
import Reusable.InformationTheory.FiberCauchy

/-!
# Weighted collision estimate for ordered segments in Price §28

Each nondegenerate ordered segment has one key, its length. The two
orientations are labels of the same comparison and cause no factor of two.
-/

public section

open Finset InformationTheory

namespace PriceEntropy

/-- The square of the total segment weight is bounded by the number of
occupied lengths times the product mass of equal-length comparisons. -/
theorem whole_cauchy {Y : Type*} [Fintype Y] (x : Y → ℂ) (w : Y × Y → ℝ) :
    (∑ s ∈ orderedSegments Y, w s)^2 ≤ ((segmentLengths x).card:ℝ) *
      ∑ p : ↥(wholePairs x), w p.val.1 * w p.val.2 := by
  rw [sum_coe_sort (wholePairs x) (fun p => w p.1 * w p.2)]
  exact sum_sq_le_card_image_mul_sameFiberPairs (orderedSegments Y) (segmentLength x) w

end PriceEntropy
