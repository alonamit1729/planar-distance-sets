module

public import Application.GramIdentification
public import Application.CompactVariation
import Reusable.Analysis.StationaryIntegral
import Mathlib.Tactic.Positivity

/-!
# Projective uniformity from compact slice tests

This is the identification argument for a limiting law of unit representatives.
The estimates apply also to laws that need not be discrete.
-/

@[expose] public section

open MeasureTheory Real Filter Topology

namespace PriceEntropy

variable {K : Type*} [RCLike K]
local notation "V" => EuclideanSpace K (Fin 2)
local notation "Y" => V × V
local notation "β" => (Module.finrank ℝ K : ℝ)
open scoped ContDiff

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {U : Ω → EuclideanSpace K (Fin 2)}

/-- At gain at most κ, the directional component of the variational
equation has error at most κ/(2r) + 6r at every radius up to 1/8. -/
theorem mean_variation_bound (hm : Measurable U) (hu : ∀ x, ‖U x‖ = 1)
    {κ r : ℝ} (hr : 0 < r) (hr' : r ≤ 1/8)
    (h : ∀ w : Y → ℝ, SmoothSliceTest w →
      (∫ x, log (sliceC (U x) w) ∂μ) ≤ log (β + 1) / 2 + κ)
    {φ : Y → ℝ} (hd : ContDiff ℝ ∞ φ) (hs : HasCompactSupport φ)
    (hb : ∀ y, |φ y| ≤ gramTest y) :
    |∫ x, sliceLinear (U x) φ - powerLinear φ ∂μ| ≤ (κ + 12 * r ^ 2) / (2 * r) := by
  apply abs_integral_le_of_quadratic_tests (a := log (β + 1) / 2)
    (integrable_sliceLinear_sub_powerLinear hm hu hd.continuous hs) hr
  intro t ht ε hε
  obtain ⟨w,hw,he⟩ := exists_variation_test hd hs hb (ht.le.trans hr') hε
  exact ⟨_,hw.toIsSliceTest.integrable_log hm hu,h w hw,fun x => he _ (hu x)⟩

/-- A law whose expected logarithm of every smooth compact normalized
slice is at most the reference value projects to normalized spherical volume.
There is no stationarity assumption. -/
theorem uniform_of_log_slice_tests (hm : Measurable U) (hu : ∀ x, ‖U x‖ = 1)
    (h : ∀ w : Y → ℝ, SmoothSliceTest w →
      (∫ x, log (sliceC (U x) w) ∂μ) ≤ log (β + 1) / 2) :
    μ.map (sphereDirection hu) = Measure.unitSphereProbability (WithLp 2 (ℝ × K)) := by
  apply uniform_of_sliceLinear_eq hm hu
  intro φ hd hs hb
  apply integral_eq_zero_of_quadratic_tests (a := log (β + 1) / 2) (C := 12)
    (integrable_sliceLinear_sub_powerLinear hm hu hd.continuous hs) (by positivity)
  intro t ht ε hε
  obtain ⟨w,hw,he⟩ := exists_variation_test hd hs hb ht hε
  exact ⟨_,hw.toIsSliceTest.integrable_log hm hu,h w hw,fun x => he _ (hu x)⟩

end PriceEntropy
