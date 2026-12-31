module

public import Mathlib.Combinatorics.Additive.RuzsaCovering
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Abel

/-!
# A difference cover by centers in a labeled sample

Apply Ruzsa covering to the labels of a sample and the negatives of
the labels in a cluster. Choosing a representative of each center gives
a cover on the sample itself, allowing repeated labels throughout.
-/

public section
open scoped Pointwise
namespace Finset

/-- Every point has the same label difference from some cluster point
as a chosen center has from another cluster point. The number of centers
times the number of distinct cluster labels is bounded by the number of
label differences in the full sample. -/
theorem exists_cover_of_cluster {Y I : Type*} [DecidableEq Y] [AddCommGroup I] [DecidableEq I]
    (S T : Finset Y) (f : Y → I) (hT : T.Nonempty) (h : T ⊆ S) :
    ∃ A ⊆ S, A.card * (T.image f).card ≤ ((S.image f) - (S.image f)).card ∧
      ∀ x ∈ S, ∃ y ∈ A, ∃ a ∈ T, ∃ b ∈ T, f x - f a = f y - f b := by
  let X := S.image f
  let Z := T.image f
  have hz : 0 < (Z.card : ℝ) := Nat.cast_pos.mpr (card_pos.mpr (hT.image f))
  have hs : X + -Z ⊆ X - X := by
    intro u hu
    obtain ⟨v,hv,w,hw,rfl⟩ := mem_add.mp hu
    obtain ⟨w',hw',rfl⟩ := mem_neg.mp hw
    exact mem_sub.mpr ⟨v,hv,w',image_mono f h hw',sub_eq_add_neg _ _⟩
  have hc : ((X + -Z).card : ℝ) ≤ ((X-X).card : ℝ) / Z.card * (-Z).card := by
    rw [card_neg, div_mul_cancel₀ _ hz.ne']
    exact Nat.cast_le.mpr (card_le_card hs)
  obtain ⟨U,hu,hk,hcover⟩ := ruzsa_covering_add (hT.image f).neg hc
  let : Nonempty Y := hT.to_type
  choose! g hg he using (fun i (hi : i ∈ U) => mem_image.mp (hu hi))
  refine ⟨U.image g, image_subset_iff.mpr hg, ?_, ?_⟩
  · have hm := (le_div_iff₀ hz).mp hk
    refine le_trans (Nat.mul_le_mul_right _ card_image_le) ?_
    exact_mod_cast hm
  intro x hx
  obtain ⟨u,hu',w,hw,hx'⟩ := mem_add.mp (hcover (mem_image_of_mem f hx))
  obtain ⟨r,hr,t,ht,rfl⟩ := mem_sub.mp hw
  obtain ⟨b',hb',rfl⟩ := mem_neg.mp hr
  obtain ⟨a',ha',rfl⟩ := mem_neg.mp ht
  obtain ⟨b,hb,rfl⟩ := mem_image.mp hb'
  obtain ⟨a,ha,rfl⟩ := mem_image.mp ha'
  refine ⟨g u,mem_image_of_mem _ hu',a,ha,b,hb,?_⟩
  rw [← hx',he u hu']
  abel

end Finset
