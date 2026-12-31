module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# Splitting a labeled population into light and heavy classes

At most `R` labels occur more than `|E|/R` times. Any index meeting one
such label can be charged in full to its second moment. The remaining
indices see only the light classes, where the restricted bound applies.
-/

public section
namespace Finset

/-- Combine a product bound for a population with uniformly small fibers
and a second-moment bound for the indices hitting each fixed label. Both
estimates use the same map `f`. The intermediate sets `F g` can be smaller
than the ambient sets `M g` used in the restricted bound. -/
theorem sum_prod_le_of_light_heavy {X G I : Type*} [Fintype G]
    [DecidableEq X] [DecidableEq I] (E : Finset X) (M N F : G → Finset X) (f : X → I)
    {R B D : ℝ} (hR : 0 < R) (hD : 0 ≤ D) (hm : ∀ g, N g ⊆ M g ∩ E)
    (hf : ∀ g, N g ⊆ F g) (hfm : ∀ g, F g ⊆ M g)
    (hl : ∀ E' ⊆ E, (∀ i, ((E'.filter fun p => f p = i).card : ℝ) ≤ (E.card : ℝ)/R) →
      ∑ g, ((N g ∩ E').card : ℝ) * ((M g).card : ℝ) ≤ B)
    (hh : ∀ i ∈ E.image f, (∑ g with i ∈ (N g).image f, ((F g).card : ℝ)^2) ≤ D) :
    ∑ g, ((N g).card : ℝ) * ((F g).card : ℝ) ≤ B + R*D := by
  let H := (E.image f).filter fun i => (E.card : ℝ)/R < (E.filter fun p => f p = i).card
  let L := E.filter fun p => f p ∉ H
  have hH : (H.card : ℝ) ≤ R := by
    rcases E.eq_empty_or_nonempty with h|h
    · simpa [H,h] using hR.le
    have ht : (H.card : ℝ) * ((E.card : ℝ)/R) ≤ E.card := by
      rw [← nsmul_eq_mul, ← sum_const]
      refine (sum_le_sum (g := fun i => ((E.filter fun p => f p = i).card : ℝ))
        fun _ hi => (mem_filter.mp hi).2.le).trans ?_
      rw [← Nat.cast_sum, sum_card_fiberwise_eq_card_filter]
      exact Nat.cast_le.mpr (card_filter_le _ _)
    rw [← mul_div_assoc, div_le_iff₀ hR, mul_comm (E.card : ℝ)] at ht
    exact le_of_mul_le_mul_right ht (Nat.cast_pos.mpr (card_pos.mpr h))
  have hL : L ⊆ E := filter_subset _ _
  have hlight (i) : ((L.filter fun p => f p = i).card : ℝ) ≤ (E.card : ℝ)/R := by
    rcases (L.filter fun p => f p = i).eq_empty_or_nonempty with h|⟨p,hp⟩
    · rw [h,card_empty,Nat.cast_zero]
      exact div_nonneg (Nat.cast_nonneg _) hR.le
    obtain ⟨hp',rfl⟩ := mem_filter.mp hp
    refine (Nat.cast_le.mpr (card_le_card (filter_subset_filter _ hL))).trans
      (le_of_not_gt fun h => ?_)
    exact (mem_filter.mp hp').2 (mem_filter.mpr ⟨mem_image_of_mem _ (hL hp'),h⟩)
  let w (g : G) (i : I) := if i ∈ (N g).image f then ((F g).card : ℝ)^2 else 0
  have hw (g i) : 0 ≤ w g i := by
    unfold w
    split
    · exact sq_nonneg _
    · exact le_rfl
  have hheavy : ∑ g, ∑ i ∈ H, w g i ≤ R * D := by
    rw [sum_comm]
    refine (sum_le_sum (g := fun _ => D) fun i hi => ?_).trans ?_
    · unfold w
      rw [← sum_filter]
      exact hh i (mem_filter.mp hi).1
    · rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right hH hD
  refine le_trans ?_ (add_le_add (hl L hL hlight) hheavy)
  rw [← sum_add_distrib]
  refine sum_le_sum fun g _ => ?_
  by_cases h : N g ⊆ L
  · rw [inter_eq_left.mpr h]
    exact le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_left
      (Nat.cast_le.mpr (card_le_card (hfm g))) (Nat.cast_nonneg _))
      (sum_nonneg fun i _ => hw g i)
  obtain ⟨x,hx,hxl⟩ := not_subset.mp h
  have hxH : f x ∈ H := by
    by_contra he
    exact hxl (mem_filter.mpr ⟨(mem_inter.mp (hm g hx)).2,he⟩)
  refine le_add_of_nonneg_of_le (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) ?_
  refine le_trans ?_ (single_le_sum (f := w g) (fun i _ => hw g i) hxH)
  unfold w
  rw [ite_eq_left (mem_image_of_mem _ hx), sq]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card (hf g))) (Nat.cast_nonneg _)

end Finset
