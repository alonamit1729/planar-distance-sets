module

public import Application.RichMotionEnergy
public import Application.MultiEnergyTail
import Mathlib.Tactic.Positivity

/-!
# Reducing the planar rich-motion input to the two-match case

For Price §2.1 the point-line estimate supplies the inverse-square tail above
a fixed absolute cutoff, even on subsets. Below that cutoff it suffices to
count distinct motions with at least two matches. This last input is planar,
as in the case k = 2 of Guth–Katz Proposition 2.5. A plane occupancy bound
alone for arbitrary spatial lines would not justify it.
-/

public section

open Finset

namespace PriceEntropy

variable {Y : Type*} [Fintype Y] [DecidableEq Y] {z : Y → ℂ} {C D r : ℝ}

/-- The two-match case of the planar motion count, on all subsets.
Each direct motion is counted once, regardless of its multiplicity.
The constant `D` absorbs the fixed denominator at threshold two. -/
@[expose] def TwoRichMotionBound (z : Y → ℂ) (D : ℝ) : Prop :=
  ∀ (A : Finset Y) (S : Finset (ℂ × ℂ)),
    (∀ m ∈ S, ‖m.1‖ = 1 ∧ 2 ≤ (directMatches z m.1 m.2 ∩ (A ×ˢ A)).card) →
      (S.card : ℝ) ≤ D * A.card^3

/-- Restricting the point type preserves exactly the matches in its square. -/
theorem card_directMatches_restrict (z : Y → ℂ) (A : Finset Y) (v w : ℂ) :
    (directMatches (fun p : ↥A => z p) v w).card =
      (directMatches z v w ∩ (A ×ˢ A)).card := by
  refine card_bij (fun p _ => (p.1.val,p.2.val)) ?_ ?_ ?_
  · intro p hp
    have h := mem_directMatches.mp hp
    exact mem_inter.mpr ⟨mem_directMatches.mpr h,
      mem_product.mpr ⟨p.1.property,p.2.property⟩⟩
  · intro p _ q _ he
    exact Prod.ext (Subtype.ext (congrArg Prod.fst he)) (Subtype.ext (congrArg Prod.snd he))
  · intro p hp
    obtain ⟨hm,ha⟩ := mem_inter.mp hp
    have h := mem_directMatches.mp hm
    obtain ⟨h₁,h₂⟩ := mem_product.mp ha
    exact ⟨(⟨p.1,h₁⟩,⟨p.2,h₂⟩),mem_directMatches.mpr h,rfl⟩

/-- Above the absolute spatial cutoff the entire tail on each subset follows
from the point-line theorem, with the actual size of the subset. -/
theorem directMatches_rich_on_subset (hz : Function.Injective z)
    (hC : 1 ≤ C) (hSS : SpatialBound C) (A : Finset Y) (S : Finset (ℂ × ℂ))
    (hr : 8 * C ≤ r)
    (hs : ∀ m ∈ S, ‖m.1‖ = 1 ∧ r ≤ ((directMatches z m.1 m.2 ∩ (A ×ˢ A)).card : ℝ)) :
    (S.card : ℝ) ≤ (8 * C)^2 * A.card^3 / r^2 := by
  let x := fun p : ↥A => z p
  have hx : Function.Injective x := hz.comp Subtype.val_injective
  have ht := directMatches_rich_tail (u := fun m : ↥S => m.val.1) (t := fun m => m.val.2)
    hx (fun m => (hs _ m.property).1) (fun _ _ e => Subtype.ext e) hC hSS r hr
  have hfilter (m : ↥S) (_ : m ∈ univ) :
      r ≤ ((directMatches x m.val.1 m.val.2).card : ℝ) := by
    unfold x
    rw [card_directMatches_restrict]
    exact (hs _ m.property).2
  rwa [filter_true_of_mem hfilter, card_univ, Fintype.card_coe, Fintype.card_coe] at ht

/-- The planar two-match count and the spatial point-line theorem imply the
full inverse-square tail, uniformly in all subsets and real thresholds. -/
theorem TwoRichMotionBound.richMotionBound (h : TwoRichMotionBound z D)
    (hz : Function.Injective z) (hC : 1 ≤ C) (hSS : SpatialBound C) :
    RichMotionBound z (max D 1 * (8 * C)^2) := by
  intro A S r hr hs
  rcases le_total (8 * C) r with hu | hl
  · apply (directMatches_rich_on_subset hz hC hSS A S hu hs).trans
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
      (le_mul_of_one_le_left (sq_nonneg _) (le_max_right D 1)) (by positivity)) (sq_nonneg _)
  have h₂ (m) (hm : m ∈ S) : ‖m.1‖ = 1 ∧ 2 ≤ (directMatches z m.1 m.2 ∩ (A ×ˢ A)).card := by
    refine ⟨(hs _ hm).1,?_⟩
    exact_mod_cast hr.trans (hs _ hm).2
  have hrp := zero_lt_two.trans_le hr
  refine (h A S h₂).trans ?_
  rw [le_div_iff₀ (sq_pos_of_pos hrp), mul_right_comm D]
  exact mul_le_mul_of_nonneg_right (mul_le_mul (le_max_left _ _)
    (pow_le_pow_left₀ hrp.le hl 2) (sq_nonneg _) (zero_le_one.trans (le_max_right _ _)))
      (by positivity)

end PriceEntropy
