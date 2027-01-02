module

public import Erdos89.MedianGrid

@[expose] public section

/-!
# Discarding very small cells at the median scale
-/

noncomputable section
open Finset
open scoped Classical

namespace Erdos89.Scale
open Motion Real

variable {P : Finset ℂ} {z : ℂ → ℂ} {ρ C H δ : ℝ}

variable {R T s v : ℝ}

theorem high_sub : high P z s v ⊆ P := filter_subset _ _

theorem low_sub : low P z s v ⊆ P := filter_subset _ _

theorem high_count : (((high P z s v).image (coarse z s)).card:ℝ) * v ≤ P.card := by
  let A := high P z s v
  let f := coarse z s
  rw [← nsmul_eq_mul,← sum_const]
  apply le_trans (b:= ∑ i ∈ A.image f, freq P f i)
  · apply sum_le_sum
    intro i hi
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
    exact (mem_filter.mp hx).2
  apply (sum_le_sum_of_subset_of_nonneg (image_mono f high_sub) (fun _ _ _ => freq_nonneg ..)).trans_eq
  exact freq_sum fun _ h => mem_image_of_mem _ h

theorem low_count (hv : 0 ≤ v) {U : Finset ℂ} (hu : U ⊆ P) :
    ((low P z s v ∩ U).card:ℝ) ≤ ((U.image (coarse z s)).card:ℝ)*v := by
  let A := low P z s v ∩ U
  let f := coarse z s
  have hi : ∀ x ∈ A, f x ∈ U.image f := fun _ hx => mem_image_of_mem _ (mem_inter.mp hx).2
  have hp : A ⊆ P := inter_subset_right.trans hu
  rw [← freq_sum hi,← nsmul_eq_mul,← sum_const]
  apply sum_le_sum
  intro i _
  by_cases he : i ∈ A.image f
  · obtain ⟨x,hx,rfl⟩ := mem_image.mp he
    exact (Nat.cast_le.mpr (card_le_card (filter_subset_filter _ hp))).trans
      (mem_filter.mp (mem_inter.mp hx).1).2.le
  have he' : A.filter (fun x => f x = i) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro x hx
    exact he (mem_image.mpr ⟨x,(mem_filter.mp hx).1,(mem_filter.mp hx).2⟩)
  change ((A.filter _).card:ℝ) ≤ _
  rw [he',card_empty,Nat.cast_zero]
  exact hv

theorem Budget.cut (h : Budget P z H T R) (ht : 1 ≤ T)
    (hv : P.card * T^5 ≤ H^2 * v)
    (hc : (P.card:ℝ)/4 ≤ (high P z s v).card) :
    ((P \ high P z s (v/T^8)).card:ℝ) * P.card ≤ 4 * R := by
  let A := high P z s v
  let B := P \ high P z s (v/T^8)
  have hs : A ×ˢ B ⊆ (planeCells P z s).unequalPairs P H T := by
    intro p hp
    obtain ⟨hx,hy⟩ := mem_product.mp hp
    obtain ⟨hx',hh⟩ := mem_filter.mp hx
    obtain ⟨hy',he⟩ := mem_sdiff.mp hy
    refine mem_filter.mpr ⟨mem_product.mpr ⟨hx',hy'⟩,hv.trans
      (mul_le_mul_of_nonneg_left hh (sq_nonneg _)),?_⟩
    have hl : freq P (coarse z s) (coarse z s p.2) < v/T^8 :=
      lt_of_not_ge fun e => he (mem_filter.mpr ⟨hy',e⟩)
    have ht' : 0 < T := by linarith
    rw [lt_div_iff₀ (by positivity),mul_comm] at hl
    exact hl.trans_le hh
  have he := (Nat.cast_le.mpr (card_le_card hs)).trans (h.unequal s)
  rw [card_product,Nat.cast_mul] at he
  change _ ≤ (A.card:ℝ) at hc
  change (B.card:ℝ) * P.card ≤ _
  linarith [mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg B.card)]

end Erdos89.Scale
