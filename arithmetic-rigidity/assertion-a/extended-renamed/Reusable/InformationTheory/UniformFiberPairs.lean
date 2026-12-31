module

public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Fintype.BigOperators

/-!
# A uniform draw followed by a uniform draw in the same fibre

A key function partitions a finite set. Draw uniformly from the whole set,
then redraw uniformly in the fibre of the observed key. Both draws are uniform.
The probability of two hits in a subset is at least the square of its density.
The collision sum depends only on the number of occupied fibres and the
population size.
-/

@[expose] public section

open Finset

namespace InformationTheory

variable {α β : Type*} [DecidableEq β]

/-- Ordered pairs with a shared key, restricted to the designated sets. -/
def sameFiberPairs (s t : Finset α) (f : α → β) : Finset (α × α) :=
  (s ×ˢ t).filter fun q => f q.1 = f q.2

variable (R : Type*) [Field R] [LinearOrder R] [IsStrictOrderedRing R]

/-- Weight on the support `sameFiberPairs s s f` for a uniform draw
from `s` and a uniform redraw in its fibre. -/
noncomputable def uniformFiberWeight (s : Finset α) (f : α → β) (q : α × α) : R :=
  1 / ((s.card : R) * (s.filter fun a => f a = f q.1).card)

variable {s t u : Finset α} (f : α → β)

private def sizeAt (s : Finset α) (y : β) : R := (s.filter fun a => f a = y).card

private theorem sizeAt_pos (y : β) (hy : y ∈ s.image f) :
    0 < sizeAt R f s y := by
  obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
  exact Nat.cast_pos.mpr (card_pos.mpr ⟨x, mem_filter.mpr ⟨hx, rfl⟩⟩)

omit [LinearOrder R] [IsStrictOrderedRing R] in
private theorem sum_sizeAt (ht : t ⊆ s) :
    ∑ y ∈ s.image f, sizeAt R f t y = (t.card : R) := by
  unfold sizeAt
  rw [← Nat.cast_sum]
  exact congrArg Nat.cast (card_eq_sum_card_fiberwise (f := f)
    (fun _ hx => mem_image_of_mem f (ht hx))).symm

omit [LinearOrder R] [IsStrictOrderedRing R] in
private theorem sum_by_fiber (ht : t ⊆ s) (F : R → R) :
    ∑ q ∈ sameFiberPairs t u f, F (uniformFiberWeight R s f q) =
      ∑ y ∈ s.image f, sizeAt R f t y * sizeAt R f u y * F (1 / (s.card * sizeAt R f s y)) := by
  have hm : ∀ q ∈ sameFiberPairs t u f, f q.1 ∈ s.image f :=
    fun _ h => mem_image_of_mem f (ht (mem_product.mp (mem_filter.mp h).1).1)
  rw [← sum_fiberwise_of_maps_to hm]
  refine sum_congr rfl fun y _ => ?_
  have he : (sameFiberPairs t u f).filter (fun q => f q.1 = y) =
      (t.filter fun x => f x = y) ×ˢ (u.filter fun x => f x = y) := by
    ext q
    simp only [sameFiberPairs, mem_filter, mem_product]
    exact ⟨fun ⟨⟨⟨a,b⟩,c⟩,d⟩ => ⟨⟨a,d⟩,b,c.symm.trans d⟩,
      fun ⟨⟨a,d⟩,b,e⟩ => ⟨⟨⟨a,b⟩,d.trans e.symm⟩,d⟩⟩
  rw [sum_congr rfl (g := fun _ => F (1 / (s.card * sizeAt R f s y)))
    (fun q hq => by unfold uniformFiberWeight; rw [(mem_filter.mp hq).2]; rfl),
    sum_const, nsmul_eq_mul, he, card_product, Nat.cast_mul]
  rfl

/-- Every pair in the common fibre support has strictly positive mass. -/
theorem uniformFiberWeight_pos {q : α × α} (hq : q ∈ sameFiberPairs s s f) :
    0 < uniformFiberWeight R s f q := by
  have hx := (mem_product.mp (mem_filter.mp hq).1).1
  exact div_pos one_pos (mul_pos (Nat.cast_pos.mpr (card_pos.mpr ⟨_,hx⟩))
    (sizeAt_pos R f _ (mem_image_of_mem f hx)))

/-- Both coordinates have the uniform law on the entire population. -/
theorem uniformFiberWeight_marginals (ht : t ⊆ s) :
    (∑ q ∈ sameFiberPairs t s f, uniformFiberWeight R s f q) = t.card / (s.card : R) ∧
    (∑ q ∈ sameFiberPairs s t f, uniformFiberWeight R s f q) = t.card / (s.card : R) := by
  have h (y : β) (hy : y ∈ s.image f) :
      sizeAt R f t y * sizeAt R f s y * (1 / (s.card * sizeAt R f s y)) =
        sizeAt R f t y / s.card := by
    rw [← mul_div_assoc, mul_one, mul_div_mul_right _ _ (sizeAt_pos R f y hy).ne']
  rw [sum_by_fiber R f ht (fun x => x), sum_by_fiber R f (Subset.refl s) (fun x => x),
    ← sum_sizeAt R f ht, sum_div]
  exact ⟨sum_congr rfl h, sum_congr rfl fun y hy => by
    rw [mul_comm (sizeAt R f s y)]
    exact h y hy⟩

/-- Normalization of the joint law on a nonempty population. -/
theorem sum_uniformFiberWeight (hs : s.Nonempty) :
    ∑ q ∈ sameFiberPairs s s f, uniformFiberWeight R s f q = 1 :=
  (uniformFiberWeight_marginals R f (Subset.refl s)).1.trans
    (div_self (Nat.cast_ne_zero.mpr (card_pos.mpr hs).ne'))

/-- Each occupied key contributes exactly the inverse squared population
size to the collision sum, regardless of its multiplicity. -/
theorem sum_sq_uniformFiberWeight (s : Finset α) :
    ∑ q ∈ sameFiberPairs s s f, uniformFiberWeight R s f q ^ 2 =
      (s.image f).card / (s.card : R) ^ 2 := by
  rw [sum_by_fiber R f (Subset.refl s) (fun x => x ^ 2)]
  calc
    _ = ∑ _ ∈ s.image f, 1 / (s.card : R) ^ 2 := by
      refine sum_congr rfl fun y hy => ?_
      rw [div_pow, one_pow, mul_pow, ← sq, ← mul_div_assoc, mul_comm ((s.card : R) ^ 2) _]
      exact mul_div_mul_left _ _ (pow_ne_zero 2 (sizeAt_pos R f y hy).ne')
    _ = _ := by rw [sum_const, nsmul_eq_mul, ← mul_div_assoc, mul_one]

/-- Positive correlation for the same subset on both draws. -/
theorem sq_density_le_uniformFiberWeight (ht : t ⊆ s) :
    ((t.card : R) / s.card) ^ 2 ≤
      ∑ q ∈ sameFiberPairs t t f, uniformFiberWeight R s f q := by
  have h := sq_sum_div_le_sum_sq_div (s.image f) (sizeAt R f t) (sizeAt_pos R f)
  rw [sum_sizeAt R f ht, sum_sizeAt R f (Subset.refl s)] at h
  rw [sum_by_fiber R f ht (fun x => x), div_pow, sq (s.card : R), ← div_div]
  apply (div_le_div_of_nonneg_right h (Nat.cast_nonneg _)).trans_eq
  rw [sum_div]
  refine sum_congr rfl fun y _ => ?_
  rw [div_div, mul_comm (sizeAt R f s y), sq, ← mul_div_assoc, mul_one]

variable {R}

omit [DecidableEq β] in
/-- Conditioning positive finite weights on an event of positive mass.
The square-sum bound uses the exact event mass, without requiring
normalization of the original weights. -/
theorem condition_positive_weights {p : α → R} (ht : t ⊆ s)
    (hp : ∀ a ∈ s, 0 < p a) (hm : 0 < ∑ a ∈ t, p a) :
    let m := ∑ a ∈ t, p a
    let w := fun a : ↥t => p a.val / m
    (∀ a, 0 < w a) ∧ (∑ a, w a) = 1 ∧
      (∑ a, w a ^ 2) = (∑ a ∈ t, p a ^ 2) / m ^ 2 ∧
      (∑ a, w a ^ 2) ≤ (∑ a ∈ s, p a ^ 2) / m ^ 2 := by
  intro m w
  have hs : (∑ a, w a ^ 2) = (∑ a ∈ t, p a ^ 2) / m ^ 2 := by
    simp only [w, div_pow, ← sum_div, sum_coe_sort t (fun a => p a ^ 2)]
  refine ⟨fun a => div_pos (hp _ (ht a.property)) hm, ?_, hs,
    hs.trans_le (div_le_div_of_nonneg_right
      (sum_le_sum_of_subset_of_nonneg ht (fun i _ _ => sq_nonneg (p i))) (sq_nonneg m))⟩
  simp only [w, ← sum_div, sum_coe_sort, m, div_self hm.ne']

end InformationTheory
