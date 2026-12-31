module

public import Application.WallData
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Tactic.Ring

/-! # Charging exceptional heights to spatial lines -/

public section
namespace PriceEntropy.Wall

open Finset

/-- Delete at most three times the degree many heights per line.
The points losing at least half the richness threshold can be charged
to the deletions, and every other rich point retains half the threshold. -/
theorem exists_charged_points (L : Finset (ℂ × ℂ)) (P : Finset (ℂ × ℝ)) (d j : ℕ)
    (T : ℂ × ℂ → Finset ℝ) (ht : ∀ l, (T l).card ≤ 3 * d)
    (hr : ∀ p ∈ P, j ≤ through L p) :
    ∃ E : Finset (ℂ × ℝ), E.card * j ≤ 6 * d * L.card ∧
      ∀ p ∈ P, p ∉ E → j ≤ 2 * (L.filter (fun l => pt l p.2 = p ∧ p.2 ∉ T l)).card := by
  let bad (p : ℂ × ℝ) (l : ℂ × ℂ) := pt l p.2 = p ∧ p.2 ∈ T l
  let E := P.filter fun p => (j + 1) / 2 ≤ (L.bipartiteAbove bad p).card
  refine ⟨E, ?_, ?_⟩
  · have points (p) (hp : p ∈ E) : (j + 1) / 2 ≤ (L.bipartiteAbove bad p).card :=
      (mem_filter.mp hp).2
    have lines (l) (_hl : l ∈ L) : (E.bipartiteBelow bad l).card ≤ 3 * d := by
      have hsub : E.bipartiteBelow bad l ⊆ (T l).image (pt l) := by
        intro p hp
        obtain ⟨_, he, hmem⟩ := (mem_bipartiteBelow bad).mp hp
        exact mem_image.mpr ⟨p.2, hmem, he⟩
      exact (card_le_card hsub).trans (card_image_le.trans (ht l))
    calc
      _ ≤ E.card * (((j + 1) / 2) * 2) := Nat.mul_le_mul_left _ (by omega)
      _ = E.card * ((j + 1) / 2) * 2 := (Nat.mul_assoc _ _ _).symm
      _ ≤ L.card * (3 * d) * 2 := Nat.mul_le_mul_right _ (card_mul_le_card_mul bad points lines)
      _ = _ := by ring
  · intro p hp hne
    have hsmall : (L.bipartiteAbove bad p).card < (j + 1) / 2 :=
      lt_of_not_ge fun h => hne (mem_filter.mpr ⟨hp,h⟩)
    have hpart := card_filter_add_card_filter_not
      (s := L.filter fun l => pt l p.2 = p) (fun l => p.2 ∈ T l)
    simp only [filter_filter] at hpart
    have heq : through L p = (L.filter fun l => pt l p.2 = p).card := by
      unfold through
      congr 1
      ext l
      simp [pt, Prod.ext_iff, eq_comm]
    rw [← heq] at hpart
    have hrich := hr p hp
    unfold bipartiteAbove bad at hsmall
    omega

end PriceEntropy.Wall

