module

public import Reusable.Analysis.ComplexPiGrid
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Complex operators in real Euclidean coordinates

Conjugation by `Complex.piRealify` transports an operator on a complex
product with the sup norm to a real operator with the Euclidean norm.
The same dimension factor works in both directions of a norm comparison.
-/

@[expose] public section

namespace Complex

variable {ι : Type*} [Fintype ι]

/-- The real operator on pairs of coordinates associated to a complex operator. -/
noncomputable def piRealAction (M : (ι → ℂ) →L[ℂ] (ι → ℂ)) :
    EuclideanSpace ℝ (ι × Bool) →L[ℝ] EuclideanSpace ℝ (ι × Bool) :=
  (piRealify.arrowCongr piRealify) (M.restrictScalars ℝ)

@[simp] theorem piRealAction_apply (M : (ι → ℂ) →L[ℂ] (ι → ℂ)) (x : ι → ℂ) :
    piRealAction M (piRealify x) = piRealify (M x) := by
  simp [piRealAction]

@[simp] theorem piRealAction_neg (M : (ι → ℂ) →L[ℂ] (ι → ℂ)) :
    piRealAction (-M) = -piRealAction M := by
  apply ContinuousLinearMap.ext
  intro v
  obtain ⟨x, rfl⟩ := piRealify.surjective v
  simp

/-- Two-sided bounds in the sup norm give two-sided Euclidean bounds
after splitting the coordinates. No inverse operator is required. -/
theorem piRealAction_bounds (M : (ι → ℂ) →L[ℂ] (ι → ℂ)) {u : ℝ} (hu : 0 ≤ u)
    (hM : ∀ x, ‖M x‖ ≤ 2*u*‖x‖ ∧ ‖x‖ ≤ 2*u*‖M x‖) :
    ‖piRealAction M‖ ≤ 8 * (Fintype.card ι : ℝ) * u ∧
    ∀ x, ‖x‖ ≤ 8 * (Fintype.card ι : ℝ) * u * ‖piRealAction M x‖ := by
  have h {x y : ι → ℂ} (hxy : ‖x‖ ≤ 2*u*‖y‖) :
      ‖piRealify x‖ ≤ 8 * (Fintype.card ι : ℝ) * u * ‖piRealify y‖ := by
    calc
      _ ≤ 2 * (Fintype.card ι : ℝ) * ‖x‖ := norm_piRealify_le x
      _ ≤ 2 * (Fintype.card ι : ℝ) * (2*u*(2 * ‖piRealify y‖)) :=
        mul_le_mul_of_nonneg_left (hxy.trans
          (mul_le_mul_of_nonneg_left (norm_le_piRealify y) (by positivity))) (by positivity)
      _ = _ := by ring
  refine ⟨ContinuousLinearMap.opNorm_le_bound _ (by positivity) ?_, ?_⟩
  · intro v
    obtain ⟨x, rfl⟩ := piRealify.surjective v
    rw [piRealAction_apply]
    exact h (hM x).1
  · intro v
    obtain ⟨x, rfl⟩ := piRealify.surjective v
    rw [piRealAction_apply]
    exact h (hM x).2

end Complex
