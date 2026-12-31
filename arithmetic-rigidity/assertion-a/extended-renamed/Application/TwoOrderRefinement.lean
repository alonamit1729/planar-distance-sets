module

public import Application.RegularFamily
import Reusable.Combinatorics.PopularPairs

/-!
# Retaining both target orders after a restriction of the motion family

A refinement test can use the first match only. On removing its exceptions
and their target reversals we recover the two original witnesses on the
smaller point set. No symmetry of the discarded segment set is required.
-/

public section

open Finset

namespace PriceEntropy

/-- Joint coverage and the relation between the two multipliers survive
a first-match test, at a cost of at most twice its comparison exceptions. -/
theorem regular_two_order_refinement {Y ι : Type*} [Fintype Y] [DecidableEq Y]
    {z : Y → ℂ} {J : Finset (ℂ × ℂ)} {S P : Finset Y} {D : Finset (Y × Y)}
    {U B : Finset ((Y × Y) × (Y × Y))} {G G' : Finset ↥J} {r : ι → ↥J → ℂ}
    (hz : Function.Injective z) (hs : P ⊆ S)
    (hcov : ∀ q ∈ regularComparisons z S D U, ∃ j ∈ G, ∃ j' ∈ G,
      j.val = directMotion z q ∧
      j'.val = directMotion z ((q.1.1,q.2.2),(q.2.1,q.1.2)) ∧ ∀ i, r i j' = -r i j)
    (hret : ∀ q ∈ allComparisons z, q.1 ∈ P ×ˢ P → q ∉ B →
      ∀ j ∈ G, j.val = directMotion z q → j ∈ G') :
    ∃ U' : Finset ((Y × Y) × (Y × Y)), (U'.card : ℝ) ≤ (U.card : ℝ) + 2 * B.card ∧
      ∀ q ∈ regularComparisons z P D U', ∃ j ∈ G', ∃ j' ∈ G',
        j.val = directMotion z q ∧
        j'.val = directMotion z ((q.1.1,q.2.2),(q.2.1,q.1.2)) ∧ ∀ i, r i j' = -r i j := by
  let rev := MatchMass.reverseTargets (α := Y) (β := Y)
  refine ⟨U ∪ (B ∪ B.image rev), ?_, ?_⟩
  · have he : (B ∪ B.image rev).card ≤ B.card + B.card :=
      (card_union_le _ _).trans (Nat.add_le_add_left card_image_le _)
    rw [two_mul]
    exact_mod_cast (card_union_le U (B ∪ B.image rev)).trans (Nat.add_le_add_left he _)
  intro q hq
  obtain ⟨hc, h₁, h₂, hne⟩ := mem_filter.mp hq
  simp only [mem_union, not_or] at hne
  have hsub : (P ×ˢ P) \ D ⊆ (S ×ˢ S) \ D :=
    sdiff_subset_sdiff (product_subset_product hs hs) (Subset.refl _)
  obtain ⟨j, hj, j', hj', he, he', hr⟩ :=
    hcov q (mem_filter.mpr ⟨hc, hsub h₁, hsub h₂, hne.1⟩)
  have hc' : rev q ∈ allComparisons z := (mem_allComparisons hz).mpr
    (uniformSegmentWeight_symmetries hz ((mem_allComparisons hz).mp hc)).2.2.1
  have hb' : rev q ∉ B := fun h => hne.2.2 (mem_image.mpr ⟨rev q, h, rfl⟩)
  have hx := (mem_product.mp (mem_sdiff.mp h₁).1).1
  obtain ⟨ha, hb⟩ := mem_product.mp (mem_sdiff.mp h₂).1
  exact ⟨j, hret q hc (mem_product.mpr ⟨hx, ha⟩) hne.2.1 j hj he,
    j', hret (rev q) hc' (mem_product.mpr ⟨hx, hb⟩) hb' j' hj' he', he, he', hr⟩

end PriceEntropy
