module

public import Mathlib.MeasureTheory.Constructions.HaarToSphere

/-!
# From almost every ray to almost every point
-/

public section

namespace MeasureTheory.Measure

/-- If a property holds on the entire positive ray through almost every unit
vector with respect to angular Haar measure, it holds Haar-almost everywhere.
The predicate itself need not be measurable. -/
theorem ae_of_ae_toSphere_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E]
    {μ : Measure E} [μ.IsAddHaarMeasure] {p : E → Prop}
    (h : ∀ᵐ u ∂μ.toSphere, ∀ r : ℝ, 0 < r → p (r • u.val)) : ∀ᵐ x ∂μ, p x := by
  have hs : ∀ᵐ x ∂μ, x ∈ ({0}ᶜ : Set E) := μ.ae_ne 0
  rw [← restrict_eq_self_of_ae_mem hs, ae_restrict_iff_subtype (measurableSet_singleton _).compl]
  have hf := μ.measurePreserving_homeomorphUnitSphereProd.quasiMeasurePreserving
  filter_upwards [hf.ae (quasiMeasurePreserving_fst.ae h)] with x hx
  let y := homeomorphUnitSphereProd E x
  have hy := hx y.2 y.2.prop
  rw [← homeomorphUnitSphereProd_symm_apply_coe E y] at hy
  simpa only [y, Homeomorph.symm_apply_apply] using hy

end MeasureTheory.Measure
