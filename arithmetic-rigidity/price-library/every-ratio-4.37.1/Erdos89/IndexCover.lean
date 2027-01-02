module

public import Erdos89.PoorPairs

@[expose] public section

/-!
# Covers selected by the motion

Different target grid spacings may induce exactly the same labeling.
The compatibility of the index on each motion fiber lets us merge them.
-/

noncomputable section
open Finset
open scoped Classical

namespace Erdos89
open Motion

theorem end_cost {C H : ℝ} {P : Finset ℂ} (hC : SparseCount C)
    (hc : 0 ≤ C) (hH : 2 ≤ H) :
    ∃ F : Finset Comparison, (F.card:ℝ) ≤ 128*C*P.card^3*Real.log H ∧
      ∀ x ∈ all P, x ∉ F → Middle P H (ofPair x) ∧ Middle P H (ofPair (opposite x)) := by
  let E := (all P).filter fun x => ¬Middle P H (ofPair x)
  have he : (E.card:ℝ) ≤ 64*C*P.card^3*Real.log H :=
    hC.outside hc hH (filter_subset _ _) (fun x hx => (mem_filter.mp hx).2)
  refine ⟨E ∪ E.image opposite,?_,?_⟩
  · have ht := Nat.cast_le (α:=ℝ) |>.mpr
      ((card_union_le E (E.image opposite)).trans (Nat.add_le_add_left card_image_le _))
    rw [Nat.cast_add] at ht
    linarith
  intro x hx hn
  constructor
  · by_contra hm
    exact hn (mem_union_left _ (mem_filter.mpr ⟨hx,hm⟩))
  by_contra hm
  exact hn (mem_union_right _ (mem_image.mpr
    ⟨opposite x,mem_filter.mpr ⟨opposite_mem hx,hm⟩,rfl⟩))

namespace Cells

theorem Cover.by_index {ι κ α : Type*} [DecidableEq ι] [DecidableEq κ] [DecidableEq α] [Add ι]
    {d : Cells ι κ} {E : Finset Segment} {P : Finset ℂ} {b T B N : ℝ}
    {F : Finset Comparison} (hF : (F.card:ℝ) ≤ N)
    {J : Finset α} (hJ : (J.card:ℝ) ≤ B) (Y : α → ℂ → κ) (j : Motion → α)
    (hj : ∀ x ∈ comparisons (d.U.offDiag \ E) lengthOf \ F, j (ofPair x) ∈ J)
    (hq : ∀ i ∈ J, (Cells.mk d.U d.X (Y i)).Qualified P b T
      ((comparisons (d.U.offDiag \ E) lengthOf \ F).filter fun x => j (ofPair x) = i)) :
    d.Cover P b T E B N := by
  classical
  let S := comparisons (d.U.offDiag \ E) lengthOf \ F
  let A := fun y => S.filter fun x => Y (j (ofPair x)) = y
  have hh (y) (x) (hx : x ∈ A y) :
      (Cells.mk d.U d.X y).Qualified P b T (S.filter fun w => j (ofPair w) = j (ofPair x)) := by
    obtain ⟨hx',rfl⟩ := mem_filter.mp hx
    exact hq _ (hj _ hx')
  refine ⟨⟨J.image Y,A,F,(Nat.cast_le.mpr card_image_le).trans hJ,hF,?_,?_⟩⟩
  · intro y hy
    have hm (x) (hx : x ∈ A y) : x ∈ S.filter fun w => j (ofPair w) = j (ofPair x) :=
      mem_filter.mpr ⟨(mem_filter.mp hx).1,rfl⟩
    refine ⟨fun x hx => (hh _ _ hx).subset (hm _ hx),
      fun x hx => (hh _ _ hx).ready _ (hm _ hx),
      fun x hx => (hh _ _ hx).rev _ (hm _ hx),?_⟩
    intro g
    rcases eq_empty_or_nonempty ((A y).filter fun x => ofPair x = g) with he|⟨x,hx⟩
    · rw [he]
      obtain ⟨i,hi,rfl⟩ := mem_image.mp (show y ∈ J.image Y by assumption)
      exact ((hq _ hi).lists g).mono (empty_subset _)
    obtain ⟨hxa,rfl⟩ := mem_filter.mp hx
    apply ((hh _ _ hxa).lists _).mono
    intro w hw
    obtain ⟨hwa,he⟩ := mem_filter.mp hw
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨(mem_filter.mp hwa).1,congrArg j he⟩,he⟩
  intro x hx
  by_cases he : x ∈ F
  · exact mem_union_left _ he
  have hs := mem_sdiff.mpr ⟨hx,he⟩
  exact mem_union_right _ (mem_biUnion.mpr
    ⟨_,mem_image_of_mem Y (hj x hs),mem_filter.mpr ⟨hs,rfl⟩⟩)

end Cells
end Erdos89
