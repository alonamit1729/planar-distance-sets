module

public import Erdos89.MotionCosts
public import Erdos89.Partition

@[expose] public section

/-!
# A bounded list of marks at each motion
-/
noncomputable section
open Finset
open scoped Classical

namespace Erdos89.Motion

variable {ι : Type*} [DecidableEq ι] {C H δ D : ℝ}
    {P : Finset ℂ} {G : Finset Motion} {E : Finset Segment} {g : Motion}


omit [DecidableEq ι] in
theorem enumerate_marks [Nonempty ι] {m : ℕ} (I : Finset ι) (hi : I.card ≤ m) :
    ∃ f : Fin m → ι, ∀ i ∈ I, ∃ j, f j = i := by
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card I ≤ Fintype.card (Fin m) by simpa)
  by_cases hn : I.Nonempty
  · have : Nonempty I := hn.to_subtype
    exact ⟨fun j => (Function.invFun e j).val,fun i h =>
      ⟨e ⟨i,h⟩,congrArg Subtype.val (Function.leftInverse_invFun e.injective ⟨i,h⟩)⟩⟩
  exact ⟨fun _ => Classical.arbitrary _,fun i h => (hn ⟨i,h⟩).elim⟩

variable {S : Finset Comparison}
def seen (S : Finset Comparison) (f : Segment → ι) (g : Motion) :=
  (S.filter fun x => ofPair x = g).image (f ∘ left)

theorem SparseCount.many_marks [Nonempty ι] (hC : SparseCount C) (hc : 0 ≤ C)
    (hH : 2 ≤ H) (hs : S ⊆ all P) (hg : ∀ z ∈ S, Middle P H (ofPair z))
    (f : Segment → ι) {m : ℕ} (hm : ∀ g, (seen S f g).card ≤ m)
    (hd : 1/H ≤ δ^2) (hd' : 0 ≤ δ)
    (he : ∀ x ∈ S, ((part (P ×ˢ P) f (f (left x))).card:ℝ) ≤ (δ^2*P.card)^2) :
    (S.card:ℝ) ≤ m * (32*δ*C*P.card^3*L P.card) := by
  choose F hF using fun g => enumerate_marks (seen S f g) (hm g)
  let R := fun j => S.filter fun x => F (ofPair x) j = f (left x)
  let E := part (P ×ˢ P) f
  let I := S.image (f ∘ left)
  have hi : ∑ i ∈ I, (E i).card ≤ P.card^2 := by
    have hh : I ⊆ (P ×ˢ P).image f := by
      intro i hi
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
      exact mem_image_of_mem f (mem_matchesOf.mp (left_mem (hs hx))).1
    apply (sum_le_sum_of_subset_of_nonneg hh (fun _ _ _ => Nat.zero_le _)).trans
    unfold E part
    rw [← card_eq_sum_card_fiberwise (fun _ hx => mem_image_of_mem _ hx),card_product,sq]
  have hr (j : Fin m) : ((R j).card:ℝ) ≤ 32*δ*C*P.card^3*L P.card := by
    refine hC.marked hc hH ((filter_subset _ _).trans hs) (fun _ hx => hg _ (mem_filter.mp hx).1)
      E (fun _ _ => filter_subset _ _) (fun g => F g j) ?_ hi hd hd' ?_
    · intro x hx
      obtain ⟨hx',h⟩ := mem_filter.mp hx
      rw [h]
      exact ⟨mem_image_of_mem (f ∘ left) hx',mem_filter.mpr
        ⟨(mem_matchesOf.mp (left_mem (hs hx'))).1,rfl⟩⟩
    intro i hi
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
    exact he _ hx
  have ht : S ⊆ univ.biUnion R := by
    intro x hx
    have hi : f (left x) ∈ seen S f (ofPair x) :=
      mem_image_of_mem (f ∘ left) (mem_filter.mpr ⟨hx,rfl⟩)
    obtain ⟨j,hj⟩ := hF _ _ hi
    exact mem_biUnion.mpr ⟨j,mem_univ _,mem_filter.mpr ⟨hx,hj⟩⟩
  apply (Nat.cast_le.mpr ((card_le_card ht).trans card_biUnion_le)).trans
  rw [Nat.cast_sum]
  apply (sum_le_sum fun j _ => hr j).trans_eq
  rw [sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin]

end Erdos89.Motion
