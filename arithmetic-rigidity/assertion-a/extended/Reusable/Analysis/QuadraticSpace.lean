module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Topology.Algebra.Module.FiniteDimensionBilinear

/-!
# The space of quadratic representatives

An affine term plus the diagonal of a symmetric bilinear form gives a
submodule of real functions. In finite dimension these representatives
are differentiable, even when no regularity was imposed on the coefficients.
-/

@[expose] public section

namespace Function

/-- The real functions of degree at most two, presented as an affine function
plus the diagonal of a symmetric bilinear form. -/
def quadraticAffine (E : Type*) [AddCommGroup E] [Module ℝ E] : Submodule ℝ (E → ℝ) where
  carrier := {f | ∃ (D : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (l : E →ₗ[ℝ] ℝ) (b : ℝ),
    (∀ x z, D x z = D z x) ∧ ∀ y, f y = b + l y + D y y}
  zero_mem' := ⟨0, 0, 0, fun _ _ => rfl, fun _ => by simp⟩
  add_mem' := by
    rintro f g ⟨D, l, b, hD, hf⟩ ⟨D', l', b', hD', hg⟩
    refine ⟨D + D', l + l', b + b', ?_, ?_⟩
    · intro x z
      exact congrArg₂ (· + ·) (hD x z) (hD' x z)
    · intro y
      simp only [Pi.add_apply, LinearMap.add_apply, hf, hg]
      ac_rfl
  smul_mem' := by
    rintro c f ⟨D, l, b, hD, hf⟩
    refine ⟨c • D, c • l, c • b, ?_, ?_⟩
    · intro x z
      exact congrArg (c • ·) (hD x z)
    · intro y
      simp only [Pi.smul_apply, LinearMap.smul_apply, hf, smul_add]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {f : E → ℝ}

/-- Quadratic functions on a finite-dimensional real normed space are differentiable. -/
theorem differentiable_of_mem_quadraticAffine (hf : f ∈ quadraticAffine E) :
    Differentiable ℝ f := by
  obtain ⟨D, l, b, _, he⟩ := hf
  rw [funext he]
  exact ((differentiable_const b).add l.toContinuousLinearMap.differentiable).add
    (D.toContinuousBilinearMap.differentiable.clm_apply differentiable_id)

/-- Quadratic functions on a finite-dimensional real normed space are continuous. -/
theorem continuous_of_mem_quadraticAffine (hf : f ∈ quadraticAffine E) : Continuous f :=
  (differentiable_of_mem_quadraticAffine hf).continuous

end Function
