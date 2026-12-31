module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Uniform reference probabilities on fibres of a finite partition

Redistribute each marginal mass over its entire fibre, including atoms of
weight zero. The relative entropy cost of this redistribution equals the
expected log fibre size minus the conditional entropy. All logarithms are
natural. The countable-space measure and entropy APIs are not needed.
-/

public section

open Real Finset

namespace InformationTheory

variable {ι G : Type*} [DecidableEq G] {s : Finset ι} {p : ι → ℝ}

/-- The fibrewise uniform reference has the same marginal as the original finite
measure. Its relative entropy cost is an exact entropy deficit. Neither the number
of elements nor the mass of a fibre has to be positive. -/
theorem uniform_fiber_cost (g : ι → G) (n : G → ℝ) (hp : ∀ i ∈ s, 0 ≤ p i)
    (hc : ∀ j, ((s.filter fun i => g i = j).card : ℝ) = n j) :
    let m := fun j => ∑ i ∈ s with g i = j, p i
    let q := fun i => m (g i) / n (g i)
    (∀ j, (∑ i ∈ s with g i = j, q i) = m j) ∧
      (∑ i ∈ s, p i * log (p i / q i)) =
        (∑ i ∈ s, p i * log (n (g i))) - (-(∑ i ∈ s, p i * log (p i / m (g i)))) := by
  intro m q
  constructor
  · intro j
    rw [sum_congr rfl (g := fun _ => m j / n j) (fun i hi => by
      unfold q
      rw [(mem_filter.mp hi).2]), sum_const, nsmul_eq_mul, hc]
    by_cases h : n j = 0
    · have hempty : (s.filter fun i => g i = j) = ∅ := by
        apply card_eq_zero.mp
        exact_mod_cast (hc j).trans h
      simp [m, hempty, h]
    exact mul_div_cancel₀ _ h
  · rw [sub_neg_eq_add, ← sum_add_distrib]
    refine sum_congr rfl fun i hi => ?_
    rcases (hp i hi).eq_or_lt with h | h
    · simp [← h]
    have hi' : i ∈ s.filter fun k => g k = g i := mem_filter.mpr ⟨hi, rfl⟩
    have h₁ : 0 < n (g i) := by
      rw [← hc]
      exact_mod_cast card_pos.mpr ⟨i, hi'⟩
    have h₂ : 0 < m (g i) := h.trans_le (single_le_sum
      (fun k hk => hp k (mem_filter.mp hk).1) hi')
    unfold q
    rw [div_div_eq_mul_div, ← div_mul_eq_mul_div, log_mul (div_pos h h₂).ne' h₁.ne',
      add_comm, mul_add]

/-- For a normalized law with positive marginal and common fibre cardinality
`N`, the reference gives positive mass even to unused elements of the fibres.
Its total mass is one, and its relative entropy cost is `log N` minus the
conditional entropy. -/
theorem uniform_fiber_reference [Fintype G] (g : ι → G) (N : ℝ) (hN : 0 < N)
    (hp : ∀ i ∈ s, 0 ≤ p i) (hp₁ : ∑ i ∈ s, p i = 1)
    (hm : ∀ j, 0 < ∑ i ∈ s with g i = j, p i)
    (hc : ∀ j, ((s.filter fun i => g i = j).card : ℝ) = N) :
    let m := fun j => ∑ i ∈ s with g i = j, p i
    let q := fun i => m (g i) / N
    (∀ i ∈ s, 0 < q i) ∧ (∑ i ∈ s, q i) = 1 ∧
      (∀ j, (∑ i ∈ s with g i = j, q i) = m j) ∧
      (∑ i ∈ s, p i * log (p i / q i)) = log N - (-(∑ i ∈ s, p i * log (p i / m (g i)))) := by
  intro m q
  obtain ⟨hproj, hcost⟩ := uniform_fiber_cost g (fun _ => N) hp hc
  refine ⟨fun i _ => div_pos (hm (g i)) hN, ?_, hproj, ?_⟩
  · have hg : ∀ i ∈ s, g i ∈ univ := fun _ _ => mem_univ _
    rw [← sum_fiberwise_of_maps_to hg q, ← hp₁, ← sum_fiberwise_of_maps_to hg p]
    exact sum_congr rfl fun j _ => hproj j
  · simpa only [← sum_mul, hp₁, one_mul] using hcost

end InformationTheory
