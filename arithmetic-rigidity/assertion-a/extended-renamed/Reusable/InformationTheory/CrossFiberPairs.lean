module

public import Reusable.InformationTheory.UniformFiberPairs

/-!
# Cauchy–Schwarz for pairs with a common label

A cross count is bounded by the two internal collision counts. The key
space can be infinite, and the two domains need not be disjoint.
-/

public section

namespace InformationTheory

open Finset

variable {α β : Type*} [DecidableEq β]

private theorem card_sameFiberPairs_of_mapsTo (s t : Finset α) (f : α → β) (B : Finset β)
    (h : ∀ a ∈ s, f a ∈ B) :
    (sameFiberPairs s t f).card =
      ∑ b ∈ B, (s.filter fun a => f a = b).card * (t.filter fun a => f a = b).card := by
  have hm : Set.MapsTo (fun q : α × α => f q.1) (sameFiberPairs s t f : Set (α × α)) B :=
    fun _ hq => h _ (mem_product.mp (mem_filter.mp hq).1).1
  rw [card_eq_sum_card_fiberwise hm]
  refine sum_congr rfl fun b _ => ?_
  rw [← card_product]
  apply congrArg Finset.card
  ext q
  simp only [sameFiberPairs, mem_filter, mem_product]
  exact ⟨fun ⟨⟨⟨a,c⟩,d⟩,e⟩ => ⟨⟨a,e⟩,c,d.symm.trans e⟩,
    fun ⟨⟨a,e⟩,c,d⟩ => ⟨⟨⟨a,c⟩,e.trans d.symm⟩,e⟩⟩

/-- A cross collision count is at most the geometric mean of the internal counts. -/
theorem card_sameFiberPairs_sq_le (s t : Finset α) (f : α → β) :
    (sameFiberPairs s t f).card^2 ≤
      (sameFiberPairs s s f).card * (sameFiberPairs t t f).card := by
  let B := s.image f ∪ t.image f
  have hs : ∀ a ∈ s, f a ∈ B := fun _ ha => mem_union_left _ (mem_image_of_mem _ ha)
  have ht : ∀ a ∈ t, f a ∈ B := fun _ ha => mem_union_right _ (mem_image_of_mem _ ha)
  rw [card_sameFiberPairs_of_mapsTo s t f B hs, card_sameFiberPairs_of_mapsTo s s f B hs,
    card_sameFiberPairs_of_mapsTo t t f B ht]
  simpa only [sq] using sum_mul_sq_le_sq_mul_sq B
    (fun b => (s.filter fun a => f a = b).card) (fun b => (t.filter fun a => f a = b).card)

end InformationTheory
