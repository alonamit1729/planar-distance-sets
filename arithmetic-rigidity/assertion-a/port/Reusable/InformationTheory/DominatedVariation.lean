module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

/-!
# Distance to the uniform law under pointwise domination

If the uniform law contains a copy of mass `w` of a specified probability,
the two laws have total variation distance at most `1-w`. The same
quantity then controls the logarithmic part of the entropy continuity loss.
-/

public section

open Finset Real

namespace InformationTheory

variable {α : Type*} {s : Finset α} {p : α → ℝ} {w N : ℝ}

/-- The total variation distance, half the sum of the absolute differences,
is at most the mass discarded from the uniform law. Equality is possible
when conditioning on a subset. -/
theorem tv_le_one_sub_of_dominated
    (hp : ∀ i ∈ s, 0 ≤ p i) (hp₁ : ∑ i ∈ s, p i = 1)
    (hw : 0 < w) (hw₁ : w ≤ 1) (hdom : ∀ i ∈ s, w * p i ≤ (s.card : ℝ)⁻¹) :
    (∑ i ∈ s, |p i - (s.card : ℝ)⁻¹|) / 2 ≤ 1 - w := by
  have hmass : 0 < ∑ i ∈ s, w * p i := by rwa [← mul_sum, hp₁, mul_one]
  have hn : 0 < (s.card : ℝ) := by
    refine Nat.cast_pos.mpr (card_pos.mpr ?_)
    by_contra he
    simp [not_nonempty_iff_eq_empty.mp he] at hmass
  have h := sum_le_sum (s := s) (f := fun i => |p i - (s.card : ℝ)⁻¹|)
    (g := fun i => p i + (s.card : ℝ)⁻¹ - 2 * (w * p i)) (fun i hi => by
      have hl := mul_le_of_le_one_left (hp i hi) hw₁
      exact abs_le.mpr ⟨by linarith only [hl],by linarith only [hdom i hi]⟩)
  rw [sum_sub_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, hp₁,
    sum_const, nsmul_eq_mul, mul_inv_cancel₀ hn.ne'] at h
  linarith only [h]

private theorem neg_mul_log_le_one {x : ℝ} (hx : 0 ≤ x) : -(x * log x) ≤ 1 := by
  rcases hx.eq_or_lt with h | h
  · simp [← h]
  have he := mul_le_mul_of_nonneg_left (one_sub_inv_le_log_of_pos h) hx
  rw [mul_sub, mul_one, mul_inv_cancel₀ h.ne'] at he
  linarith only [he,hx]

/-- Apply the variation bound to binary entropy plus the label-count
term. No monotonicity of binary entropy beyond `1/2` is used. -/
theorem entropy_error_le_of_dominated
    (hp : ∀ i ∈ s, 0 ≤ p i) (hp₁ : ∑ i ∈ s, p i = 1)
    (hw : 0 < w) (hw₁ : w ≤ 1) (hdom : ∀ i ∈ s, w * p i ≤ (s.card : ℝ)⁻¹)
    (hN : 1 ≤ N) :
    let t := (∑ i ∈ s, |p i - (s.card : ℝ)⁻¹|) / 2
    (-(t * log t)) - (1-t) * log (1-t) + t * log N ≤ 2 + (1-w) * log N := by
  intro t
  have h : t ≤ 1 - w := tv_le_one_sub_of_dominated hp hp₁ hw hw₁ hdom
  have ht : 0 ≤ t := div_nonneg (sum_nonneg fun _ _ => abs_nonneg _) zero_le_two
  have ht' : 0 ≤ 1 - t := by linarith only [h,hw]
  exact add_le_add (by linarith only [neg_mul_log_le_one ht, neg_mul_log_le_one ht'])
    (mul_le_mul_of_nonneg_right h (log_nonneg hN))

end InformationTheory
