module

public import Reusable.InformationTheory.UniformFiberPairs

/-!
# Weighted collision sums

For arbitrary weights the sum over ordered pairs with a common key factors
fiber by fiber. The number of occupied keys therefore bounds the square of
the total weight relative to this collision sum.
-/

public section

open Finset

namespace InformationTheory

variable {α β R : Type*} [DecidableEq β]

/-- Decompose the product weight of equal-key pairs by their common key. -/
theorem sum_mul_sameFiberPairs [Semiring R] (s t : Finset α) (f : α → β) (u v : α → R) :
    ∑ p ∈ sameFiberPairs s t f, u p.1 * v p.2 =
      ∑ y ∈ s.image f, (∑ i ∈ s with f i = y, u i) * (∑ j ∈ t with f j = y, v j) := by
  have hm : ∀ q ∈ sameFiberPairs s t f, f q.1 ∈ s.image f :=
    fun _ h => mem_image_of_mem f (mem_product.mp (mem_filter.mp h).1).1
  rw [← sum_fiberwise_of_maps_to hm]
  refine sum_congr rfl fun y _ => ?_
  have he : (sameFiberPairs s t f).filter (fun q => f q.1 = y) =
      (s.filter fun x => f x = y) ×ˢ (t.filter fun x => f x = y) := by
    ext q
    simp only [sameFiberPairs, mem_filter, mem_product]
    exact ⟨fun ⟨⟨⟨a,b⟩,c⟩,d⟩ => ⟨⟨a,d⟩,b,c.symm.trans d⟩,
      fun ⟨⟨a,d⟩,b,e⟩ => ⟨⟨⟨a,b⟩,d.trans e.symm⟩,d⟩⟩
  rw [he, sum_product, sum_mul_sum]

/-- Cauchy–Schwarz for the weighted collision sum. No sign, normalization
or nonemptiness assumption on the weights or sample is required. -/
theorem sum_sq_le_card_image_mul_sameFiberPairs [CommSemiring R] [LinearOrder R]
    [IsStrictOrderedRing R] [ExistsAddOfLE R] (s : Finset α) (f : α → β) (w : α → R) :
    (∑ i ∈ s, w i)^2 ≤ ((s.image f).card : R) *
      ∑ p ∈ sameFiberPairs s s f, w p.1 * w p.2 := by
  have hm (i) (hi : i ∈ s) : f i ∈ s.image f := mem_image_of_mem f hi
  rw [sum_mul_sameFiberPairs, ← sum_fiberwise_of_maps_to hm w]
  simpa [sq] using sum_mul_sq_le_sq_mul_sq (s.image f) (fun _ => (1 : R))
    (fun y => ∑ i ∈ s with f i = y, w i)

end InformationTheory
