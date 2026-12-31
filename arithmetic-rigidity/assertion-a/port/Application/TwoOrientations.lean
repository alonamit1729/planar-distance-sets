module

public import Application.TwoOrientationsFiber
import Application.PriceObstruction
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Rich comparisons in both orientations

For reversing motions, direct incidence geometry applies to the union of
the configuration and its conjugate. It is crucial to deduplicate the
points in that union. Replacing the population size by twice its original
value costs at most eight in the cubic estimate.
-/

public section

open Finset

namespace PriceEntropy

/-- A single absolute inverse-square bound applies to both choices of orientation,
including the threshold of two matches and allowing arbitrary fixed points. -/
theorem orient_tail :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {Y : Type*} [Fintype Y] (x : Y → ℂ), Function.Injective x →
      ∀ (b : Bool) (t : ℝ), 2 ≤ t →
        (((orientLabels x b).filter fun a => t ≤ (orientCount x b a : ℝ)).card : ℝ) ≤
          C * (Fintype.card Y : ℝ)^3 / t^2 := by
  obtain ⟨C,hC,spatial⟩ := exists_spatial_bound
  obtain ⟨D,hD,two⟩ := Wall.equal_cap_two_rich
  let R := max (D*18^3 + 1) 1 * (8*C)^2
  have hR : 0 ≤ R := by unfold R; positivity
  refine ⟨max (8*R) 1, le_max_right _ _, ?_⟩
  intro Y _ x hx b t ht
  classical
  let P := univ.image (orientSource b ∘ x) ∪ univ.image x
  let z : ↥P → ℂ := Subtype.val
  let s : Y → ↥P := fun i => ⟨orientSource b (x i),
    mem_union_left _ (mem_image_of_mem (orientSource b ∘ x) (mem_univ i))⟩
  let f : Y → ↥P := fun i => ⟨x i, mem_union_right _ (mem_image_of_mem x (mem_univ i))⟩
  have hs : Function.Injective s :=
    fun _ _ e => hx (orientSource_injective b (congrArg z e))
  have hf : Function.Injective f := fun _ _ e => hx (congrArg z e)
  have hp : P.card ≤ 2 * Fintype.card Y := by
    rw [two_mul, ← card_univ]
    exact (card_union_le _ _).trans (Nat.add_le_add card_image_le card_image_le)
  have hr : RichMotionBound z R :=
    (two.spatial hD).richMotionBound (z := z) Subtype.val_injective hC spatial
  let S := (orientLabels x b).filter fun a => t ≤ (orientCount x b a : ℝ)
  have h : (S.card : ℝ) ≤ R * (univ : Finset ↥P).card^3 / t^2 := by
    refine hr univ S t ht ?_
    intro a ha
    obtain ⟨ha',ht'⟩ := mem_filter.mp ha
    refine ⟨orientLabel_unit hx ha', ht'.trans (Nat.cast_le.mpr ?_)⟩
    refine card_le_card_of_injOn (Prod.map s f) ?_ (hs.prodMap hf).injOn
    intro p hq
    exact mem_inter.mpr ⟨mem_directMatches.mpr (mem_filter.mp hq).2.symm,
      mem_product.mpr ⟨mem_univ _,mem_univ _⟩⟩
  rw [card_univ,Fintype.card_coe] at h
  refine h.trans (div_le_div_of_nonneg_right ?_ (sq_nonneg _))
  calc
    R * (P.card:ℝ)^3 ≤ R * (2 * (Fintype.card Y : ℝ))^3 := by
      refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) ?_ 3) hR
      exact_mod_cast hp
    _ = 8*R * (Fintype.card Y:ℝ)^3 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)

end PriceEntropy
