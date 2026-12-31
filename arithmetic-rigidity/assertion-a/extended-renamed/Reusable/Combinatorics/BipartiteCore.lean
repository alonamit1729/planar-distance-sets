module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! # Pruning a bipartite relation with separate degree thresholds

Keep a smallest pair of subsets retaining the initial surplus of edge
weight over vertex costs. Erasing any remaining vertex strictly decreases
the surplus, so its incident weight exceeds its own cost.
-/

public section
namespace Finset

variable {ι κ : Type*}

/-- A bipartite array with positive surplus has a nonempty subarray retaining
at least the original surplus, where each row and column sum strictly exceeds
its individual nonnegative cost. Entries may have either sign. -/
theorem exists_weighted_bipartite_core {G : Type*}
    [AddCommGroup G] [LinearOrder G] [IsOrderedAddMonoid G]
    (P : Finset ι) (L : Finset κ) (w : ι → κ → G) (r : ι → G) (s : κ → G)
    (hr : ∀ i ∈ P, 0 ≤ r i) (hs : ∀ l ∈ L, 0 ≤ s l)
    (h : (∑ i ∈ P, r i) + (∑ l ∈ L, s l) < ∑ l ∈ L, ∑ i ∈ P, w i l) :
    ∃ A ⊆ P, ∃ B ⊆ L, A.Nonempty ∧ B.Nonempty ∧
      (∀ i ∈ A, r i < ∑ l ∈ B, w i l) ∧ (∀ l ∈ B, s l < ∑ i ∈ A, w i l) ∧
      (∑ l ∈ L, ∑ i ∈ P, w i l) - ((∑ i ∈ P, r i) + (∑ l ∈ L, s l)) ≤
        (∑ l ∈ B, ∑ i ∈ A, w i l) - ((∑ i ∈ A, r i) + (∑ l ∈ B, s l)) := by
  classical
  let gain (A : Finset ι) (B : Finset κ) :=
    (∑ l ∈ B, ∑ i ∈ A, w i l) - ((∑ i ∈ A, r i) + (∑ l ∈ B, s l))
  let good := (P.powerset ×ˢ L.powerset).filter fun t => gain P L ≤ gain t.1 t.2
  have mem (A : Finset ι) (B : Finset κ) :
      (A,B) ∈ good ↔ (A ⊆ P ∧ B ⊆ L) ∧ gain P L ≤ gain A B := by
    simp only [good, mem_filter, mem_product, mem_powerset]
  have ne : good.Nonempty := ⟨(P,L), (mem P L).mpr ⟨⟨Subset.rfl,Subset.rfl⟩,le_rfl⟩⟩
  obtain ⟨⟨A,B⟩,hm,hmin⟩ := good.exists_min_image (fun t => t.1.card + t.2.card) ne
  obtain ⟨⟨ha,hb⟩,hg⟩ := (mem A B).mp hm
  have small {C : Finset ι} {D : Finset κ} (hc : C ⊆ P) (hd : D ⊆ L)
      (hlt : C.card + D.card < A.card + B.card) : gain C D < gain A B := by
    apply lt_of_not_ge
    intro hge
    exact hlt.not_ge (hmin (C,D) ((mem C D).mpr ⟨⟨hc,hd⟩, hg.trans hge⟩))
  have pos : 0 < gain A B := (show 0 < gain P L from sub_pos.mpr h).trans_le hg
  have cost := add_nonneg (sum_nonneg (s := A) fun i hi => hr i (ha hi))
    (sum_nonneg (s := B) fun l hl => hs l (hb hl))
  have hsum : 0 < ∑ l ∈ B, ∑ i ∈ A, w i l := cost.trans_lt (sub_pos.mp pos)
  refine ⟨A,ha,B,hb,?_,?_,?_,?_,hg⟩
  · apply nonempty_iff_ne_empty.mpr
    rintro rfl
    simp at hsum
  · apply nonempty_iff_ne_empty.mpr
    rintro rfl
    simp at hsum
  · intro i hi
    have ht := small ((erase_subset i A).trans ha) hb
      (Nat.add_lt_add_right (card_erase_lt_of_mem hi) _)
    have swap (C : Finset ι) :
        (∑ l ∈ B, ∑ j ∈ C, w j l) = ∑ j ∈ C, ∑ l ∈ B, w j l := sum_comm
    simp only [gain, swap] at ht
    rw [← sum_erase_add A (fun j => ∑ l ∈ B, w j l) hi, ← sum_erase_add A r hi,
      add_right_comm _ (r i), add_sub_add_comm, lt_add_iff_pos_right, sub_pos] at ht
    exact ht
  · intro l hl
    have ht := small ha ((erase_subset l B).trans hb)
      (Nat.add_lt_add_left (card_erase_lt_of_mem hl) _)
    dsimp only [gain] at ht
    rw [← sum_erase_add B (fun k => ∑ i ∈ A, w i k) hl, ← sum_erase_add B s hl,
      ← add_assoc _ _ (s l), add_sub_add_comm, lt_add_iff_pos_right, sub_pos] at ht
    exact ht

/-- Separate thresholds for the two sides of a finite bipartite relation.
A strict excess in the total incidence count forces a nonempty induced
subrelation with both strict minimum-degree bounds simultaneously. -/
theorem exists_bipartite_core {K : Type*} [CommRing K] [LinearOrder K] [IsOrderedAddMonoid K]
    (P : Finset ι) (L : Finset κ) (R : ι → κ → Prop) [DecidableRel R]
    {r s : K} (hr : 0 ≤ r) (hs : 0 ≤ s)
    (h : r * P.card + s * L.card < ∑ l ∈ L, ((P.filter fun i => R i l).card : K)) :
    ∃ A ⊆ P, ∃ B ⊆ L, A.Nonempty ∧ B.Nonempty ∧
      (∀ i ∈ A, r < ((B.filter fun l => R i l).card : K)) ∧
      (∀ l ∈ B, s < ((A.filter fun i => R i l).card : K)) := by
  obtain ⟨A,ha,B,hb,hA,hB,h₁,h₂,_⟩ :=
    P.exists_weighted_bipartite_core L (fun i l => if R i l then 1 else 0)
      (fun _ => r) (fun _ => s) (fun _ _ => hr) (fun _ _ => hs)
      (by simpa only [sum_const, nsmul_eq_mul, mul_comm r, mul_comm s, sum_boole] using h)
  exact ⟨A,ha,B,hb,hA,hB,by simpa only [sum_boole] using h₁,
    by simpa only [sum_boole] using h₂⟩

end Finset
