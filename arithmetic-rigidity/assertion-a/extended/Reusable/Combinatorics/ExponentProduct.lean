module

public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Data.Finset.Lattice.Fold

/-!
# Finite products of geometric weights on exponent vectors

Enlarging the image of an injection to a product of finite sets bounds
the total mass. Restricting to a positive exponent in one coordinate
bounds its contribution to a sum of weights over the support.
-/

public section

namespace Finset

variable {X ι R : Type*} [Fintype ι] [Field R] [LinearOrder R] [IsStrictOrderedRing R]

private theorem sum_prod_le_prod_sum_image (s : Finset X) (e : X → ι → ℕ)
    (he : Set.InjOn e (s : Set X)) (f : ι → ℕ → R) (hf : ∀ i n, 0 ≤ f i n) :
    ∑ x ∈ s, ∏ i, f i (e x i) ≤ ∏ i, ∑ n ∈ s.image (fun x => e x i), f i n := by
  classical
  have hsub : s.image e ⊆ Fintype.piFinset (fun i => s.image fun x => e x i) := by
    intro v hv
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hv
    exact Fintype.mem_piFinset.mpr fun i => mem_image_of_mem (fun x => e x i) hx
  rw [prod_univ_sum, ← sum_image (f := fun v => ∏ i, f i (v i)) he]
  exact sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => prod_nonneg fun i _ => hf i _

private theorem sum_positive_exponents_le {a r : R} (ha : 0 ≤ a) (hr : 0 ≤ r)
    (hr' : r < 1) (s : Finset ℕ) (hs : 0 ∉ s) :
    ∑ n ∈ s, (if n = 0 then 1 else a * r^n) ≤ a * r / (1-r) := by
  let N := s.sup id + 1
  have hsub : s ⊆ Ico 1 N := by
    intro n hn
    exact mem_Ico.mpr ⟨Nat.one_le_iff_ne_zero.mpr (fun h => hs (h ▸ hn)),
      Nat.lt_succ_of_le (le_sup (f := id) hn)⟩
  calc
    _ = ∑ n ∈ s, a * r^n := sum_congr rfl fun _ hn =>
      ite_eq_right (Nat.one_le_iff_ne_zero.mp (mem_Ico.mp (hsub hn)).1)
    _ ≤ ∑ n ∈ Ico 1 N, a * r^n :=
      sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => mul_nonneg ha (pow_nonneg hr _)
    _ ≤ _ := by
      rw [← mul_sum, geom_sum_Ico' hr'.ne (Nat.succ_le_succ (Nat.zero_le _)),
        pow_one, mul_div_assoc a]
      exact mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_right (sub_le_self _ (pow_nonneg hr _)) (sub_nonneg.mpr hr'.le)) ha

/-- Bound a finite sum of geometric weights on distinct exponent vectors,
with a nonnegative constant and a further weight for each nonzero coordinate.
The coefficient `A i` appears once for every positive exponent, independent of
its magnitude. Neither the exponents nor their supports need be uniformly
prescribed in advance. -/
theorem sum_exponent_product_mul_le (s : Finset X) (e : X → ι → ℕ) (A r h : ι → R)
    (δ : R) (he : Set.InjOn e (s : Set X)) (hA : ∀ i, 0 ≤ A i)
    (hr : ∀ i, 0 ≤ r i) (hr' : ∀ i, r i < 1) (hh : ∀ i, 0 ≤ h i) (hδ : 0 ≤ δ) :
    ∑ x ∈ s, (∏ i, if e x i = 0 then 1 else A i * r i ^ e x i) *
      (δ + ∑ i with e x i ≠ 0, h i) ≤
      (∏ i, (1 + A i * r i / (1 - r i))) *
        (δ + ∑ i, h i * A i * r i / (1 - r i)) := by
  classical
  let f (i) (n : ℕ) := if n = 0 then 1 else A i * r i ^ n
  let D (i) := A i * r i / (1 - r i)
  let w (x) := ∏ i, f i (e x i)
  let P := ∏ i, (1 + D i)
  have hf (i n) : 0 ≤ f i n := by
    unfold f
    split
    · exact zero_le_one
    · exact mul_nonneg (hA i) (pow_nonneg (hr i) _)
  have hD (i) : 0 ≤ D i :=
    div_nonneg (mul_nonneg (hA i) (hr i)) (sub_nonneg.mpr (hr' i).le)
  have hp (i) (t : Finset ℕ) (ht : 0 ∉ t) : ∑ n ∈ t, f i n ≤ D i :=
    sum_positive_exponents_le (hA i) (hr i) (hr' i) t ht
  have hall (i) (t : Finset ℕ) : ∑ n ∈ t, f i n ≤ 1 + D i := by
    by_cases ht : 0 ∈ t
    · rw [← add_sum_erase _ _ ht, show f i 0 = 1 by simp [f]]
      exact add_le_add_right (hp i _ (notMem_erase _ _)) _
    · exact (hp i t ht).trans (le_add_of_nonneg_left zero_le_one)
  have hmass : ∑ x ∈ s, w x ≤ P :=
    (sum_prod_le_prod_sum_image s e he f hf).trans
      (prod_le_prod₀ (fun i _ => sum_nonneg fun n _ => hf i n) (fun i _ => hall i _))
  have hevent (i) : ∑ x ∈ s with e x i ≠ 0, w x ≤ D i * P := by
    let t := s.filter fun x => e x i ≠ 0
    have hi : Set.InjOn e (t : Set X) := he.mono (coe_subset.mpr (filter_subset _ _))
    have hzero : 0 ∉ t.image (fun x => e x i) := by
      intro h0
      obtain ⟨x, hx, eq⟩ := mem_image.mp h0
      exact (mem_filter.mp hx).2 eq
    apply (sum_prod_le_prod_sum_image t e hi f hf).trans
    rw [← mul_prod_erase _ _ (mem_univ i)]
    refine mul_le_mul (hp i _ hzero) ?_ (prod_nonneg fun j _ => sum_nonneg fun n _ => hf j n)
      (hD i)
    exact prod_mono_of_subset_of_one_le₀ (erase_subset i univ)
      (fun j _ => sum_nonneg fun n _ => hf j n) (fun j _ => hall j _)
      (fun j _ _ => le_add_of_nonneg_right (hD j))
  have hswap : (∑ x ∈ s, w x * ∑ i with e x i ≠ 0, h i) =
      ∑ i, (∑ x ∈ s with e x i ≠ 0, w x) * h i := by
    simp only [sum_filter, mul_sum, sum_mul, mul_ite, ite_mul, mul_zero, zero_mul]
    exact sum_comm
  change ∑ x ∈ s, w x * (δ + ∑ i with e x i ≠ 0, h i) ≤
    P * (δ + ∑ i, h i * A i * r i / (1 - r i))
  simp only [mul_add, sum_add_distrib]
  rw [← sum_mul, hswap, mul_sum]
  refine add_le_add (mul_le_mul_of_nonneg_right hmass hδ) (sum_le_sum fun i _ => ?_)
  refine (mul_le_mul_of_nonneg_right (hevent i) (hh i)).trans_eq ?_
  simp only [D, div_eq_mul_inv]
  ac_rfl

end Finset
