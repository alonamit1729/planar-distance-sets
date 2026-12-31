module

public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.Field.Basic

/-!
# Restricted samples with bounded weighted fiber collisions

The ambient second moment may omit singleton fibers. A coarse label obtained
from the fine one needs only an upper bound on the number of fine labels
lying over it, irrespective of how the sample was restricted.
-/

public section

namespace Finset

variable {α β γ K : Type*} [DecidableEq β] [DecidableEq γ]
  [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- From the weighted second moment of nonsingleton fibers recover the full
second moment, paying the size of the ambient sample for the omitted terms. -/
theorem sum_sq_card_fiber_le_of_weight (s : Finset α) (f : α → β) (w : β → K)
    {M : K} (hw : ∀ i ∈ s.image f, 0 < w i ∧ w i ≤ M) :
    let l := fun i => (s.filter fun p => f p = i).card
    (∑ i ∈ s.image f, (l i : K)^2) ≤
      s.card + M * ∑ i ∈ s.image f with 2 ≤ l i, (l i : K)^2 / w i := by
  intro l
  have hsum : (s.card : K) = ∑ i ∈ s.image f, (l i : K) := by
    rw [card_eq_sum_card_fiberwise
      (show Set.MapsTo f (s : Set α) (s.image f) from fun _ hp => mem_image_of_mem _ hp),
      Nat.cast_sum]
  rw [hsum, sum_filter, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun i hi => ?_
  obtain ⟨hp, hM⟩ := hw i hi
  by_cases he : 2 ≤ l i
  · rw [ite_eq_left he]
    refine le_trans ?_ (le_add_of_nonneg_left (Nat.cast_nonneg _))
    exact (mul_div_cancel₀ ((l i : K)^2) hp.ne').symm.le.trans
      (mul_le_mul_of_nonneg_right hM (div_nonneg (sq_nonneg _) hp.le))
  · rw [ite_eq_right he, mul_zero, add_zero]
    rcases (show l i = 0 ∨ l i = 1 by omega) with h|h <;> simp [h]

/-- Any subsample occupies many coarse labels if the positive weighted second
moment of repeated fine labels is small and each coarse label has bounded
degree. The estimate uses only the ambient fibers for the moment and degree. -/
theorem card_sq_le_image_card_mul_of_fiber_weight {s t : Finset α}
    (hst : s ⊆ t) (f : α → β) (g : β → γ) (w : β → K)
    {M B : K} (hw : ∀ i ∈ t.image f, 0 < w i ∧ w i ≤ M)
    (hg : ∀ j ∈ (t.image f).image g, (((t.image f).filter fun i => g i = j).card : K) ≤ B) :
    let l := fun i => (t.filter fun p => f p = i).card
    (s.card : K)^2 ≤ ((s.image (g ∘ f)).card : K) * B *
      (t.card + M * ∑ i ∈ t.image f with 2 ≤ l i, (l i : K)^2 / w i) := by
  intro l
  have hd : ((s.image f).card : K) ≤ ((s.image (g ∘ f)).card : K) * B := by
    rw [← image_image, card_eq_sum_card_fiberwise
      (show Set.MapsTo g (s.image f : Set β) ((s.image f).image g)
        from fun _ hi => mem_image_of_mem _ hi), Nat.cast_sum]
    refine (sum_le_sum (g := fun _ => B) fun j hj => ?_).trans_eq (by rw [sum_const,nsmul_eq_mul])
    exact (Nat.cast_le.mpr (card_le_card (filter_subset_filter _ (image_subset_image hst)))).trans
      (hg j (image_subset_image (image_subset_image hst) hj))
  have hn : (s.card : K) ≤ ∑ i ∈ s.image f, (l i : K) := by
    rw [card_eq_sum_card_fiberwise
      (show Set.MapsTo f (s : Set α) (s.image f) from fun _ hp => mem_image_of_mem _ hp),
      Nat.cast_sum]
    exact sum_le_sum fun _ _ => Nat.cast_le.mpr (card_le_card (filter_subset_filter _ hst))
  refine (pow_le_pow_left₀ (Nat.cast_nonneg _) hn 2).trans ?_
  calc
    _ ≤ ((s.image f).card : K) * ∑ i ∈ s.image f, (l i : K)^2 := by
      simpa using sum_mul_sq_le_sq_mul_sq (s.image f) (fun _ => (1 : K)) (fun i => (l i : K))
    _ ≤ _ := mul_le_mul hd
      ((sum_le_sum_of_subset_of_nonneg (image_subset_image hst) (fun _ _ _ => sq_nonneg _)).trans
        (sum_sq_card_fiber_le_of_weight t f w hw)) (sum_nonneg fun _ _ => sq_nonneg _)
          ((Nat.cast_nonneg _).trans hd)

end Finset
