module

public import Erdos89.Truncation

@[expose] public section

/-!
# Coefficients of a truncated block

For the majorant the coefficient of a fixed support is bounded by the
sum over *all* subsets of the remaining coordinates. The factor 2^(-k)
from the normalization then suffices, with no factorial estimates.
-/

noncomputable section
open Finset
open scoped Classical

namespace Erdos89.Sieve

variable {ι X : Type*} {B : Finset ι} {z : ι → X → ℝ} {t w : ι → ℝ}
    {C H : ℝ} {k : ℕ}

theorem weight_le (hh : 0 ≤ H) (hw : ∀ i ∈ B, w i ≤ H) {u : Finset ι}
    (hu : u ⊆ B) (hc : u.card ≤ k) :
    ∑ i ∈ u, w i ≤ (k : ℝ) * H := by
  calc
    _ ≤ ∑ _i ∈ u, H := sum_le_sum (fun i hi => hw i (hu hi))
    _ = u.card * H := by rw [sum_const,nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hc) hh

theorem partialPass_poly (hh : 0 ≤ H) (hw : ∀ i ∈ B, w i ≤ H) (hk : 0 < k) :
    Poly z w B (k * H) 1 1 (partialPass B k z) := by
  refine ⟨fun u => if u.card < k then (-1/2 : ℝ) ^ u.card else 0,by simp [hk],?_,?_,?_⟩
  · intro u _
    dsimp only
    split
    · rw [abs_pow]
      exact pow_le_one₀ (abs_nonneg _) (by norm_num)
    · norm_num
  · intro u hu h
    exact weight_le hh hw hu (le_of_lt (by by_contra he; simp [he] at h))
  · intro x
    unfold partialPass truncSum
    refine sum_congr rfl fun u _ => ?_
    simp only [term, prod_mul_distrib,prod_const,ite_mul,zero_mul]

section
variable [DecidableEq ι]

/-- Coefficient after specifying the nonconstant terms on u. -/
def completion (B : Finset ι) (k : ℕ) (t : ι → ℝ) (u : Finset ι) : ℝ :=
  ∑ s ∈ (B.powersetCard k).filter (u ⊆ ·), ∏ i ∈ s \ u, 4*t i

theorem completion_nonneg (ht : ∀ i, 0 ≤ t i) (u : Finset ι) :
    0 ≤ completion B k t u :=
  sum_nonneg (fun _ _ => prod_nonneg fun i _ => mul_nonneg (by norm_num) (ht i))

theorem completion_small (ht : ∀ i, 0 ≤ t i) (hs : ∑ i ∈ B, t i ≤ C)
    (u : Finset ι) : completion B k t u ≤ Real.exp (4*C) := by
  let S := (B.powersetCard k).filter (u ⊆ ·)
  have hi : Set.InjOn (fun s => s \ u) (S : Set (Finset ι)) := by
    intro a ha b hb e
    calc
      a = a \ u ∪ u := (sdiff_union_of_subset (mem_filter.mp ha).2).symm
      _ = b \ u ∪ u := congrArg (· ∪ u) e
      _ = b := sdiff_union_of_subset (mem_filter.mp hb).2
  have hsub : S.image (fun s => s \ u) ⊆ B.powerset := by
    intro s h
    obtain ⟨v,hv,rfl⟩ := mem_image.mp h
    exact mem_powerset.mpr (sdiff_subset.trans (mem_powersetCard.mp (mem_filter.mp hv).1).1)
  calc
    completion B k t u = ∑ s ∈ S.image (fun s => s \ u), ∏ i ∈ s, 4*t i :=
      by rw [sum_image hi]; rfl
    _ ≤ ∑ s ∈ B.powerset, ∏ i ∈ s, 4*t i := sum_le_sum_of_subset_of_nonneg hsub
      (fun _ _ _ => prod_nonneg (fun i _ => mul_nonneg (by norm_num) (ht i)))
    _ = ∏ i ∈ B, (1+4*t i) := (prod_one_add B).symm
    _ ≤ Real.exp (∑ i ∈ B, 4*t i) := Real.prod_one_add_le_exp_sum B
      (fun i => mul_nonneg (by norm_num) (ht i))
    _ ≤ _ := Real.exp_le_exp.mpr (by rw [← mul_sum]; linarith)

theorem completion_card {u : Finset ι} (h : completion B k t u ≠ 0) : u.card ≤ k := by
  by_contra hc
  apply h
  apply sum_eq_zero
  intro s h
  obtain ⟨hs,hus⟩ := mem_filter.mp h
  exact (hc ((card_le_card hus).trans_eq (mem_powersetCard.mp hs).2)).elim

theorem completion_expansion (B : Finset ι) (k : ℕ) (x : X) :
    layer B k (fun i => z i x + 4*t i) =
      ∑ u ∈ B.powerset, completion B k t u * term z u x := by
  have eq (s u : Finset ι) :
      s ∈ B.powersetCard k ∧ u ∈ s.powerset ↔
        s ∈ (B.powersetCard k).filter (u ⊆ ·) ∧ u ∈ B.powerset := by
    simp only [mem_powersetCard,mem_filter,mem_powerset]
    exact ⟨fun h => ⟨h,h.2.trans h.1.1⟩,fun h => h.1⟩
  calc
    _ = ∑ s ∈ B.powersetCard k, ∑ u ∈ s.powerset,
          (∏ i ∈ s \ u, 4*t i) * term z u x := by
      apply sum_congr rfl
      intro s _
      rw [prod_add]
      exact sum_congr rfl fun _ _ => mul_comm _ _
    _ = _ := by
      rw [sum_comm' eq]
      simp only [completion,sum_mul]

theorem excess_poly (ht : ∀ i, 0 ≤ t i) (hs : ∑ i ∈ B, t i ≤ C)
    (hh : 0 ≤ H) (hw : ∀ i ∈ B, w i ≤ H) (k : ℕ) :
    ∃ c : ℝ, 0 ≤ c ∧ Poly z w B (k*H) (Real.exp (5*C) * (1/2)^k) c
      (excess B k t C z) := by
  have hl : Poly z w B (k*H) (Real.exp (4*C)) (completion B k t ∅)
      (fun x => layer B k (fun i => z i x + 4*t i)) := by
    refine ⟨completion B k t,rfl,?_,?_,completion_expansion B k⟩
    · intro u _
      rw [abs_of_nonneg (completion_nonneg ht _)]
      exact completion_small ht hs _
    · exact fun _ hu h => weight_le hh hw hu (completion_card h)
  let r : ℝ := Real.exp C * (1/2)^k
  have h : 0 ≤ r := by unfold r; positivity
  have hm : |r| * Real.exp (4*C) = Real.exp (5*C) * (1/2)^k := by
    rw [abs_of_nonneg h,show 5*C = C + 4*C by ring,Real.exp_add]
    unfold r
    ring
  refine ⟨r * completion B k t ∅,mul_nonneg h (completion_nonneg ht _),?_⟩
  rw [← hm]
  exact hl.const_mul r

end
end Erdos89.Sieve
