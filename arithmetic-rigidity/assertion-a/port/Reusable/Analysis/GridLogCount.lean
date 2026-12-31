module

public import Reusable.Order.GridOverlap
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-!
# Logarithmic count for shifted coordinate grids

The estimate concerns an arbitrary finite set of observations, including
the empty set, and is uniform in the common shift. The scale and size are
specified in logarithmic units.
-/

public section
namespace Finset
open Real

/-- The logarithm of the occupied-cell count in dimension `d` is at most
`d (log 4 + B + T)` when every coordinate has absolute value at most
`exp B` and the grid side is `exp (-T) ≤ exp B`. -/
theorem log_card_image_gridIndex_le {I X : Type*} [Fintype I] [DecidableEq I]
    (s : Finset X) (z : X → I → ℝ) (a : I → ℝ) {B T : ℝ} (hBT : 0 ≤ B + T)
    (hz : ∀ x ∈ s, ∀ i, |z x i| ≤ exp B) :
    log ((s.image fun x => gridIndex a (exp (-T)) (z x)).card : ℝ) ≤
      Fintype.card I * (log 4 + (B + T)) := by
  have h₀ : 0 ≤ log 4 + (B + T) := add_nonneg (log_nonneg (by norm_num)) hBT
  by_cases h : s.Nonempty
  · have hc := card_image_gridIndex_le s z a (fun _ => -exp B)
      (exp_pos (-T)) (show 0 ≤ 2 * exp B by positivity) (by
        intro x hx i
        obtain ⟨hl,hu⟩ := abs_le.mp (hz x hx i)
        exact ⟨hl, by linarith only [hu]⟩)
    apply (log_le_iff_le_exp (Nat.cast_pos.mpr (card_pos.mpr (h.image _)))).mpr
    refine hc.trans ?_
    rw [exp_nat_mul, exp_add (log 4), exp_log (by norm_num : (0 : ℝ) < 4)]
    apply pow_le_pow_left₀ (by positivity)
    rw [mul_div_assoc, ← exp_sub, sub_neg_eq_add]
    linarith only [one_le_exp hBT]
  · simp only [not_nonempty_iff_eq_empty.mp h, image_empty, card_empty, Nat.cast_zero, log_zero]
    exact mul_nonneg (Nat.cast_nonneg _) h₀

end Finset

