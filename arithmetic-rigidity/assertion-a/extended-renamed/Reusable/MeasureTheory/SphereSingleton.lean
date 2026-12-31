module

public import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Null singletons for angular measure

Over a singleton the truncated cone lies in a line. This proves the
angular law is atomless as soon as the real dimension exceeds one.
-/

public section

open Metric Set
open scoped Pointwise

namespace MeasureTheory.Measure

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] [FiniteDimensional ℝ E]

/-- Haar angular measure in dimension greater than one vanishes on singletons. -/
theorem nullSingletonClass_toSphere (μ : Measure E) [IsAddHaarMeasure μ]
    (hd : 1 < Module.finrank ℝ E) : NullSingletonClass μ.toSphere := by
  refine ⟨fun x => ?_⟩
  have hv : (x : E) ≠ 0 := norm_ne_zero_iff.mp <| by
    rw [mem_sphere_zero_iff_norm.mp x.property]
    exact one_ne_zero
  have hs : (ℝ ∙ (x : E)) ≠ ⊤ := by
    intro he
    have h := finrank_span_singleton (K := ℝ) hv
    rw [he, finrank_top] at h
    exact hd.ne h.symm
  have hsub : Ioo (0 : ℝ) 1 • ((↑) '' ({x} : Set (sphere (0 : E) 1)) : Set E)
      ⊆ (ℝ ∙ (x : E) : Submodule ℝ E) := by
    rintro _ ⟨r, _, _, ⟨y, hy, rfl⟩, rfl⟩
    rw [mem_singleton_iff.mp hy]
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
  rw [toSphere_apply' μ (measurableSet_singleton x),
    measure_mono_null hsub (addHaar_submodule μ _ hs), mul_zero]

end MeasureTheory.Measure
