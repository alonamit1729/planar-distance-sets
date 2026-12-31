module

public import Mathlib.MeasureTheory.Group.Prod

/-!
# Quasi-invariance determines the Haar measure class

It suffices for the translated measure to be absolutely continuous for
almost every translation parameter. We compare the two families of
sections of the preimage of a null set under group multiplication.
-/

public section

namespace MeasureTheory.Measure

variable {G : Type*} [MeasurableSpace G] [Group G] [MeasurableMul₂ G] [MeasurableInv G]
  (ν μ : Measure G) [SFinite ν] [NeZero ν] [SFinite μ] [NeZero μ] [μ.IsMulLeftInvariant]

/-- If almost all left translates are absolutely continuous relative to
a measure, then it has the same null sets as the nonzero left-invariant
reference measure. Both measures need only be s-finite. -/
@[to_additive
/-- If almost all left translates are absolutely continuous relative to
a measure, then it has the same null sets as the nonzero left-invariant
reference measure. Both measures need only be s-finite. -/]
theorem absolutelyContinuous_haar_of_ae_map_mul_left
    (h : ∀ᵐ t ∂μ, ν.map (fun x => t * x) ≪ ν) : ν ≪ μ ∧ μ ≪ ν := by
  have equiv {s : Set G} (hs : MeasurableSet s) :
      (∀ᵐ t ∂μ, ν ((fun x => t * x) ⁻¹' s) = 0) ↔
      (∀ᵐ x ∂ν, μ ((fun t => t * x) ⁻¹' s) = 0) := by
    have hm := (measurable_fst.mul measurable_snd) hs
    have he := measure_prod_null (μ := μ) (ν := ν) hm
    rw [prod_apply_symm hm, lintegral_eq_zero_iff (measurable_measure_prodMk_right hm)] at he
    exact he.symm
  constructor
  · refine AbsolutelyContinuous.mk fun s hs hμ => ?_
    have ht := (equiv hs).mpr (ae_of_all ν fun x => (measure_mul_right_null μ x).mpr hμ)
    obtain ⟨t, ht', hi⟩ := (ht.and ((quasiMeasurePreserving_inv μ).ae h)).exists
    have hz := hi ht'
    rw [map_apply (measurable_const_mul _) ((measurable_const_mul t) hs),
      Set.preimage_preimage] at hz
    simp only [mul_inv_cancel_left] at hz
    exact hz
  · refine AbsolutelyContinuous.mk fun s hs hν => ?_
    have ht : ∀ᵐ t ∂μ, ν ((fun x => t * x) ⁻¹' s) = 0 := by
      filter_upwards [h] with t ht
      rw [← map_apply (measurable_const_mul t) hs]
      exact ht hν
    obtain ⟨x, hx⟩ := ((equiv hs).mp ht).exists
    exact (measure_mul_right_null μ x).mp hx

/-- A nonzero s-finite measure quasi-invariant under all left translations
is equivalent to any nonzero s-finite left-invariant reference measure. -/
@[to_additive
/-- A nonzero s-finite measure quasi-invariant under all left translations
is equivalent to any nonzero s-finite left-invariant reference measure. -/]
theorem absolutelyContinuous_haar_of_map_mul_left
    (h : ∀ t : G, ν.map (fun x => t * x) ≪ ν) : ν ≪ μ ∧ μ ≪ ν :=
  absolutelyContinuous_haar_of_ae_map_mul_left ν μ (ae_of_all μ h)

end MeasureTheory.Measure
