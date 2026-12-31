module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.BigOperators

/-!
# Separating the two orientations in Price §28

Charge a comparison with at least one large match count to a large-count
sum. On the remaining positive support one needs only the cardinality
bound for comparisons with two small match counts.
-/

public section

open Finset

namespace PriceEntropy

/-- A nonnegative mass is bounded by the two large-count tails and the
pointwise weight bound times the size of the small-count positive support. -/
theorem two_cover_sum {Ω : Type*} [Fintype Ω] (P : Ω → ℝ) (k : Bool → Ω → ℝ)
    {K B M H : ℝ} (hp : ∀ i, 0 ≤ P i) (hb : ∀ i, P i ≤ B) (hb0 : 0 ≤ B)
    (hs : ((univ.filter fun i => k false i < K ∧ k true i < K ∧ 0 < P i).card : ℝ) ≤ M)
    (hl : ∀ b, ∑ i with K ≤ k b i, P i ≤ H) : ∑ i, P i ≤ 2*H + M*B := by
  let S := univ.filter fun i => k false i < K ∧ k true i < K ∧ 0 < P i
  have hS : (∑ _i ∈ S, B) ≤ M*B := by
    rw [sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right hs hb0
  rw [two_mul]
  refine le_trans ?_ (add_le_add (add_le_add (hl false) (hl true)) hS)
  unfold S
  rw [sum_filter, sum_filter, sum_filter, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  by_cases hd : K ≤ k false i
  · have hne : ¬ (k false i < K ∧ k true i < K ∧ 0 < P i) := fun h => not_lt_of_ge hd h.1
    rw [ite_eq_left hd, ite_eq_right hne, add_zero]
    apply le_add_of_nonneg_right
    split <;> first | exact hp i | exact le_rfl
  rw [ite_eq_right hd, zero_add]
  by_cases hr : K ≤ k true i
  · rw [ite_eq_left hr, ite_eq_right (fun h => not_lt_of_ge hr h.2.1), add_zero]
  rw [ite_eq_right hr, zero_add]
  rcases (hp i).eq_or_lt with h|h
  · apply h.ge.trans
    split <;> first | exact hb0 | exact le_rfl
  · rw [ite_eq_left ⟨lt_of_not_ge hd, lt_of_not_ge hr, h⟩]
    exact hb i

end PriceEntropy
