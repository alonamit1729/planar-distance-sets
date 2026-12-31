module

public import Mathlib.Algebra.Algebra.Rat
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Dimension.DivisionRing

/-!
# Real span of a rational image

A real ambient space may have far larger dimension than the rational source.
Use the real span of the image to bound the dimension needed for packing.
-/

public section

/-- The image of a rational linear map lies in a real subspace of
dimension at most the rational dimension of the source. -/
theorem LinearMap.exists_real_span_bound {K E : Type*} [AddCommGroup K]
    [Module ℚ K] [FiniteDimensional ℚ K] [AddCommGroup E] [Module ℚ E] [Module ℝ E]
    [IsScalarTower ℚ ℝ E] (f : K →ₗ[ℚ] E) :
    ∃ S : Submodule ℝ E, FiniteDimensional ℝ S ∧
      Module.finrank ℝ S ≤ Module.finrank ℚ K ∧ ∀ x, f x ∈ S := by
  have h : f.range.FG := Module.Finite.iff_fg.mp inferInstance
  exact ⟨Submodule.span ℝ (f.range : Set E), Module.Finite.of_fg h.span,
    (f.range.finrank_span_le_finrank h).trans f.finrank_range_le,
    fun x => Submodule.subset_span (LinearMap.mem_range_self f x)⟩
