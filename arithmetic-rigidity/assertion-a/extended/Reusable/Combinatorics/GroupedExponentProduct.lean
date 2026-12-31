module

public import Reusable.Combinatorics.ExponentProduct

/-! # Geometric products with bounded total weight on each exponent vector -/

public section

namespace Finset

variable {X ι R : Type*} [Fintype ι] [Field R] [LinearOrder R] [IsStrictOrderedRing R]

/-- For geometric weights with an additive term over the support, repeated
exponent vectors cost at most a uniform upper bound on the total weight in
each fiber. The individual weights `w x` may have either sign. -/
theorem sum_grouped_exponent_product_mul_le (s : Finset X) (e : X → ι → ℕ) (A r h : ι → R)
    (δ : R) (w : X → R) (U : R)
    (hw : ∀ v ∈ s.image e, ∑ x ∈ s with e x = v, w x ≤ U) (hu : 0 ≤ U)
    (hA : ∀ i, 0 ≤ A i) (hr : ∀ i, 0 ≤ r i) (hr' : ∀ i, r i < 1)
    (hh : ∀ i, 0 ≤ h i) (hδ : 0 ≤ δ) :
    ∑ x ∈ s, w x * ((∏ i, if e x i = 0 then 1 else A i * r i ^ e x i) *
      (δ + ∑ i with e x i ≠ 0, h i)) ≤
      U * ((∏ i, (1 + A i * r i / (1 - r i))) *
        (δ + ∑ i, h i * A i * r i / (1 - r i))) := by
  let g (v : ι → ℕ) := (∏ i, if v i = 0 then 1 else A i * r i ^ v i) *
    (δ + ∑ i with v i ≠ 0, h i)
  have hg (v) : 0 ≤ g v := by
    refine mul_nonneg (prod_nonneg fun i _ => ?_) (add_nonneg hδ (sum_nonneg fun i _ => hh i))
    split
    · exact zero_le_one
    · exact mul_nonneg (hA i) (pow_nonneg (hr i) _)
  have hm : ∀ x ∈ s, e x ∈ s.image e := fun _ hx => mem_image_of_mem _ hx
  calc
    _ = ∑ v ∈ s.image e, (∑ x ∈ s with e x = v, w x) * g v := by
      rw [← sum_fiberwise_of_maps_to hm (fun x => w x * g (e x))]
      refine sum_congr rfl fun v _ => ?_
      rw [sum_mul]
      exact sum_congr rfl fun x hx => by rw [(mem_filter.mp hx).2]
    _ ≤ ∑ v ∈ s.image e, U * g v :=
      sum_le_sum fun v hv => mul_le_mul_of_nonneg_right (hw v hv) (hg v)
    _ ≤ _ := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (sum_exponent_product_mul_le (s.image e) id A r h δ
        (Set.injOn_id _) hA hr hr' hh hδ) hu

end Finset
