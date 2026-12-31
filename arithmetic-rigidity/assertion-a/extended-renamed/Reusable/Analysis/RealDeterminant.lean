module

public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.RingTheory.Norm.Transitivity

/-!
# Absolute determinant after restriction of scalars to the reals
-/

public section

variable {K : Type*} [RCLike K]

namespace RCLike

/-- For either real or complex scalars, the absolute value of the algebra
norm is the analytic norm raised to the real dimension. -/
theorem abs_algebraNorm_real (z : K) :
    |Algebra.norm ℝ z| = ‖z‖ ^ Module.finrank ℝ K := by
  refine (sq_eq_sq₀ (abs_nonneg _) (pow_nonneg (norm_nonneg _) _)).mp ?_
  rw [sq_abs, sq]
  calc
    _ = Algebra.norm ℝ (RCLike.conjAe z * z) := by
      rw [map_mul, Algebra.norm_eq_of_algEquiv]
    _ = Algebra.norm ℝ (algebraMap ℝ K (‖z‖ ^ 2)) := by
      apply congrArg (Algebra.norm ℝ)
      change (starRingEnd K) z * z = (↑(‖z‖ ^ 2) : K)
      rw [RCLike.conj_mul, RCLike.ofReal_pow]
    _ = _ := by rw [Algebra.norm_algebraMap, pow_right_comm]

end RCLike

namespace LinearMap

/-- Real absolute determinant of a linear endomorphism over a real or
complex scalar field. No invertibility hypothesis is needed. -/
theorem abs_det_restrictScalars_real {E : Type*} [AddCommGroup E] [Module ℝ E]
    [Module K E] [IsScalarTower ℝ K E] (f : E →ₗ[K] E) :
    |LinearMap.det (f.restrictScalars ℝ)| = ‖LinearMap.det f‖ ^ Module.finrank ℝ K := by
  rw [LinearMap.det_restrictScalars, RCLike.abs_algebraNorm_real]

end LinearMap

