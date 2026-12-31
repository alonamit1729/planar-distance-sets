module

public import Application.ScaledFlag
public import Application.ScaledGrid

/-!
# Transport of a scaled action to a real Euclidean grid

An isometry preserves both bounds for the operator of a motion.
The original translation is transported by the composed equivalence.
-/

public section
open Real Finset
namespace PriceEntropy

/-- Pass from the operator provided by a scaled flag to the motion
hypothesis of `eventually_scaled_grid` for one motion. -/
theorem exists_scaled_matches {Y ι E H : Type*} [Fintype Y] [DecidableEq Y] [Fintype ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup H] [NormedSpace ℝ H]
    (z : Y → ℂ) (S : Finset Y) (w : Y → E) (g : ℂ × ℂ) (W : ℝ)
    (e : H ≃ₗᵢ[ℝ] EuclideanSpace ℝ ι) (R : E ≃L[ℝ] H)
    (N : E →L[ℝ] E) (M : H →L[ℝ] H) (t : E →ₗ[ℝ] (ι → ℂ)) (u : ι → ℂ) (b : E)
    (hRN : ∀ x, R (N x) = M (R x)) (hM : ‖M‖ ≤ exp (W^5))
    (hinv : ∀ x, ‖x‖ ≤ exp (W^5)*‖M x‖)
    (ht : ∀ x i, t (N x) i = u i * t x i)
    (hmatches : ∀ p ∈ directMatches z g.1 g.2, w p.2 = N (w p.1) + b) :
    let F := R.trans e.toContinuousLinearEquiv
    ∃ M' : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι,
      ‖M'‖ ≤ exp (W^5) ∧ (∀ x, ‖x‖ ≤ exp (W^5)*‖M' x‖) ∧
      (∀ x i, t (F.symm (M' (F x))) i = u i * t x i) ∧
      ∃ y, ∀ p ∈ directMatches z g.1 g.2 ∩ (S ×ˢ S), F (w p.2) = M' (F (w p.1)) + y := by
  intro F
  let f := e.toContinuousLinearEquiv
  let M' := f.toContinuousLinearMap.comp (M.comp f.symm.toContinuousLinearMap)
  have hconj (x) : M' (e x) = e (M x) := by
    change e (M (e.symm (e x))) = _
    rw [e.symm_apply_apply]
  have hF (x) : M' (F x) = F (N x) := (hconj (R x)).trans (congrArg e (hRN x).symm)
  refine ⟨M',?_,?_,?_,F b,?_⟩
  · apply M'.opNorm_le_bound (exp_pos _).le
    intro x
    obtain ⟨y,rfl⟩ := e.surjective x
    rw [hconj, e.norm_map, e.norm_map]
    exact (M.le_opNorm y).trans (mul_le_mul_of_nonneg_right hM (norm_nonneg _))
  · intro x
    obtain ⟨y,rfl⟩ := e.surjective x
    rw [hconj, e.norm_map, e.norm_map]
    exact hinv y
  · intro x i
    rw [hF, F.symm_apply_apply]
    exact ht x i
  · intro p hp
    rw [hmatches p (mem_inter.mp hp).1, map_add, hF]

end PriceEntropy
