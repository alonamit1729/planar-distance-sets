module

public import Reusable.Analysis.QuarticBound
public import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.Linarith

/-!
# Uniform upper bounds near zeros by quartic interpolation

For radii at most one, the coefficient of the symmetric difference at
radius two is nonpositive. Compactness controls the remaining term.
-/
public section

namespace Function

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A nonnegative continuous function satisfying the even quartic
interpolation identity grows at most quadratically at each zero, uniformly
over all directions in the open unit ball. -/
theorem HasQuarticSymmDiff.exists_bound_of_zero [FiniteDimensional ℝ E]
    {p : E → ℝ} (he : HasQuarticSymmDiff p) (hc : Continuous p)
    (hn : ∀ x, 0 ≤ p x) {x : E} (hx : p x = 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ v : E, ‖v‖ < 1 → ∀ t : ℝ, 0 < t → t ≤ 1 →
      p (x + t • v) ≤ C * t ^ 2 := by
  have hq : Continuous (fun v : E => p (x + v) + p (x - v)) :=
    (hc.comp (continuous_const.add continuous_id)).add
      (hc.comp (continuous_const.sub continuous_id))
  obtain ⟨M, hM⟩ := ((isCompact_closedBall (0 : E) 1).image hq).bddAbove
  have hpos : 0 < max M 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  refine ⟨2 * max M 1, mul_pos zero_lt_two hpos, ?_⟩
  intro v hv t ht ht'
  have hsum : p (x + v) + p (x - v) ≤ max M 1 :=
    (hM ⟨v, Metric.mem_closedBall.mpr (by simpa using hv.le), rfl⟩).trans (le_max_left _ _)
  have ht2 : t ^ 2 ≤ 1 := by nlinarith
  have hlast := mul_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg t) (sub_nonpos.mpr ht2))
    (add_nonneg (hn (x + (2 : ℝ) • v)) (hn (x - (2 : ℝ) • v)))
  have hfirst := mul_le_mul_of_nonneg_left hsum (sq_nonneg t)
  have hdrop := mul_nonneg (sq_nonneg (t ^ 2)) (add_nonneg (hn (x + v)) (hn (x - v)))
  have e := he x v t
  rw [hx, mul_zero, sub_zero, sub_zero, sub_zero] at e
  linarith only [e, hlast, hfirst, hdrop, hn (x - t • v), mul_nonneg (sq_nonneg t) hpos.le]

end Function
