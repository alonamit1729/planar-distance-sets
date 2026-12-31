module

public import Application.TwoOrientationsData

/-!
# Summation over translations at fixed multiplier in Price §28.5

A pair of point indices determines the translation when the multiplier and
orientation are fixed. The sum is restricted to realized comparison labels,
so some matches may lie outside the sum.
-/

public section

open Finset

namespace PriceEntropy

variable {Y : Type*} [Fintype Y]

/-- At a fixed multiplier, the match sets of distinct realized labels are
disjoint. The bound holds without injectivity of the indexed points. -/
theorem sum_orientCount_of_slope_le (x : Y → ℂ) (b : Bool) (u : ℂ) :
    ∑ a ∈ orientLabels x b with a.1 = u, (orientCount x b a : ℝ) ≤
      (Fintype.card Y : ℝ)^2 := by
  classical
  let T := (orientLabels x b).filter fun a => a.1 = u
  have hd : (T : Set (ℂ × ℂ)).PairwiseDisjoint (orientMatches x b) := by
    intro a ha c hc hne
    refine disjoint_left.mpr fun p hpa hpc => ?_
    have h := (mem_filter.mp ha).2.trans (mem_filter.mp hc).2.symm
    have he := (mem_filter.mp hpa).2.symm.trans (mem_filter.mp hpc).2
    rw [h] at he
    exact hne (Prod.ext h (add_left_cancel he))
  unfold orientCount
  rw [← Nat.cast_sum, ← card_biUnion hd, sq, ← Nat.cast_mul, ← Fintype.card_prod]
  exact Nat.cast_le.mpr (card_le_univ _)

/-- A bound on one factor of the match count times a weight reduces the
weighted second moment to a sum over the distinct realized multipliers. -/
theorem sum_sq_orientCount_mul_le (x : Y → ℂ) (b : Bool) (L : ℂ → ℝ) (F : ℂ × ℂ → ℝ)
    (hL : ∀ u, 0 ≤ L u)
    (hF : ∀ a ∈ orientLabels x b, (orientCount x b a : ℝ) * F a ≤ L a.1) :
    ∑ a ∈ orientLabels x b, (orientCount x b a : ℝ)^2 * F a ≤
      (Fintype.card Y : ℝ)^2 * ∑ u ∈ (orientLabels x b).image Prod.fst, L u := by
  have hm : ∀ a ∈ orientLabels x b, Prod.fst a ∈ (orientLabels x b).image Prod.fst :=
    fun _ ha => mem_image_of_mem _ ha
  rw [← sum_fiberwise_of_maps_to hm (fun a => (orientCount x b a : ℝ)^2 * F a), mul_sum]
  refine sum_le_sum fun u _ => ?_
  calc
    _ ≤ ∑ a ∈ orientLabels x b with a.1 = u, (orientCount x b a : ℝ) * L u := by
      refine sum_le_sum fun a ha => ?_
      obtain ⟨ha, hu⟩ := mem_filter.mp ha
      rw [sq, mul_assoc, ← hu]
      exact mul_le_mul_of_nonneg_left (hF a ha) (Nat.cast_nonneg _)
    _ ≤ _ := by
      rw [← sum_mul]
      exact mul_le_mul_of_nonneg_right (sum_orientCount_of_slope_le x b u) (hL u)

end PriceEntropy
