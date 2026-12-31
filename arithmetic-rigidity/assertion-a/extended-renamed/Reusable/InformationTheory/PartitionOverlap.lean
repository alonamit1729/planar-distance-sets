module

public import Reusable.InformationTheory.RefiningEntropy
import Mathlib.Data.Fintype.EquivFin

/-!
# Entropy comparison from bounded overlap of two partitions
-/

public section
open Finset Real
namespace InformationTheory

variable {α ι κ : Type*} [DecidableEq ι] [DecidableEq κ]

/-- If every cell of one partition meets at most exp B cells of the
second on a finite probability space, the entropy of the second exceeds
the entropy of the first by at most B. No nesting is required. -/
theorem finsetLabelEntropy_le_of_overlap {s : Finset α} {p : α → ℝ} {B : ℝ}
    (hp : ∀ a ∈ s, 0 ≤ p a) (hp₁ : ∑ a ∈ s, p a = 1) (f : α → ι) (g : α → κ)
    (h : ∀ j, (((s.filter fun x => f x = j).image g).card : ℝ) ≤ exp B) :
    finsetLabelEntropy s p g ≤ finsetLabelEntropy s p f + B := by
  let t (j : ι) := (s.filter fun x => f x = j).image g
  have hn : s.Nonempty := by
    by_contra he
    rw [not_nonempty_iff_eq_empty.mp he, sum_empty] at hp₁
    exact zero_ne_one hp₁
  obtain ⟨j,hj,hmax⟩ := exists_max_image (s.image f) (fun j => (t j).card) (hn.image f)
  have hpos : 0 < ((t j).card : ℝ) := by
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hj
    exact Nat.cast_pos.mpr (card_pos.mpr ⟨g a,mem_image_of_mem _ (mem_filter.mpr ⟨ha,rfl⟩)⟩)
  let idx (i : ι) (k : κ) : ℕ :=
    if hm : k ∈ t i then (Fintype.equivFin ↥(t i) ⟨k,hm⟩).val else 0
  let u a := idx (f a) (g a)
  have ht a (ha : a ∈ s) : g a ∈ t (f a) :=
    mem_image_of_mem _ (mem_filter.mpr ⟨ha,rfl⟩)
  have hu a (ha : a ∈ s) (_ : 0 < p a) : u a ∈ range (t j).card := by
    refine mem_range.mpr (lt_of_lt_of_le ?_ (hmax _ (mem_image_of_mem _ ha)))
    simp only [u, idx, dite_eq_left (ht a ha)]
    simpa only [Fintype.card_coe] using (Fintype.equivFin ↥(t (f a)) ⟨g a,ht a ha⟩).isLt
  have hin : finsetLabelEntropy s p g ≤ finsetLabelEntropy s p (fun a => (f a, u a)) := by
    apply finsetLabelEntropy_mono hp
    intro a ha _ b hb _ he
    obtain ⟨h₁,h₂⟩ := Prod.mk.inj he
    have hga := ht a ha
    rw [h₁] at hga
    change idx (f a) (g a) = idx (f b) (g b) at h₂
    rw [h₁] at h₂
    simp only [idx,dite_eq_left hga,dite_eq_left (ht b hb)] at h₂
    exact congrArg Subtype.val ((Fintype.equivFin ↥(t (f b))).injective (Fin.ext h₂))
  refine hin.trans ((finsetLabelEntropy_pair_le hp hp₁ f u).trans
    (add_le_add le_rfl ((finsetLabelEntropy_le_log_card hp hp₁ hu).trans ?_)))
  rw [card_range]
  exact (log_le_log hpos (h j)).trans_eq (log_exp B)

end InformationTheory

