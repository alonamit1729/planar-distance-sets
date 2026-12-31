module

public import Application.TwoOrientationsData
import Mathlib.Tactic.Ring

/-!
# Exact comparison fibers in either orientation

Transposition identifies the comparisons realizing a fixed motion with
ordered pairs of distinct matches. In particular the multiplicity is exact,
even if a comparison shares an endpoint or a motion fixes a point.
-/

@[expose] public noncomputable section

open Finset InformationTheory
open scoped ComplexConjugate

namespace PriceEntropy

variable {Y : Type*} [Fintype Y] {x : Y → ℂ} {b : Bool} {a : ℂ × ℂ}
local notation "flipPairs" => Equiv.prodProdProdComm Y Y Y Y

/-- The source transformation is injective in either orientation. -/
theorem orientSource_injective (b : Bool) : Function.Injective (orientSource b) := by
  cases b
  · exact Function.injective_id
  · exact (starRingEnd ℂ).injective

private theorem norm_orientSource_sub (b : Bool) (z w : ℂ) :
    ‖orientSource b z - orientSource b w‖ = ‖z - w‖ := by
  cases b
  · rfl
  · change ‖conj z - conj w‖ = _
    rw [← map_sub, Complex.norm_conj]

/-- The recovered motion has unit multiplier and both advertised matches. -/
theorem orientMotion_spec (hx : Function.Injective x) (q : ↥(wholePairs x)) :
    ‖(orientMotion x b q).1‖ = 1 ∧ flipPairs q.val ∈ (orientMatches x b (orientMotion x b q)).offDiag := by
  obtain ⟨hs,hd⟩ := mem_filter.mp q.property
  have hne := (mem_offDiag.mp (mem_product.mp hs).1).2.2
  have hn := sub_ne_zero.mpr (((orientSource_injective b).comp hx).ne hne.symm)
  simp only [Function.comp_apply] at hn
  change ‖x q.val.1.2 - x q.val.1.1‖ = ‖x q.val.2.2 - x q.val.2.1‖ at hd
  refine ⟨?_, mem_offDiag.mpr ⟨?_,?_, fun he => hne (congrArg Prod.fst he)⟩⟩
  · dsimp only [orientMotion]
    rw [norm_div, ← hd, ← norm_orientSource_sub b, div_self (norm_ne_zero_iff.mpr hn)]
  · exact mem_filter.mpr ⟨mem_univ _, (add_sub_cancel _ _).symm⟩
  · refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    have h := div_mul_cancel₀ (x q.val.2.2 - x q.val.2.1) hn
    change x q.val.2.2 = _ * orientSource b (x q.val.1.2) + _
    dsimp only [orientMotion]
    linear_combination -h

private theorem pair_of_matches (hx : Function.Injective x) (hu : ‖a.1‖ = 1)
    {p : (Y × Y) × (Y × Y)} (hp : p ∈ (orientMatches x b a).offDiag) :
    ∃ q : ↥(wholePairs x), orientMotion x b q = a ∧ flipPairs q.val = p := by
  obtain ⟨h₁,h₂,hne⟩ := mem_offDiag.mp hp
  have hi := (mem_filter.mp h₁).2
  have hj := (mem_filter.mp h₂).2
  have hs : p.1.1 ≠ p.2.1 := by
    intro he
    rw [he] at hi
    exact hne (Prod.ext he (hx (hi.trans hj.symm)))
  let d := orientSource b (x p.2.1) - orientSource b (x p.1.1)
  have hd : d ≠ 0 := sub_ne_zero.mpr (((orientSource_injective b).comp hx).ne hs.symm)
  have e : x p.2.2 - x p.1.2 = a.1 * d := by
    rw [hj, hi, add_sub_add_right_eq_sub, ← mul_sub]
  have hn : ‖x p.2.2 - x p.1.2‖ = ‖x p.2.1 - x p.1.1‖ := by
    rw [e, norm_mul, hu, one_mul, norm_orientSource_sub]
  have ht : p.1.2 ≠ p.2.2 := by
    intro he
    rw [he, sub_self, norm_zero, eq_comm, norm_eq_zero, sub_eq_zero] at hn
    exact hs (hx hn.symm)
  have hq : flipPairs p ∈ wholePairs x :=
    mem_filter.mpr ⟨mem_product.mpr
      ⟨mem_offDiag.mpr ⟨mem_univ _,mem_univ _,hs⟩,
        mem_offDiag.mpr ⟨mem_univ _,mem_univ _,ht⟩⟩,hn.symm⟩
  refine ⟨⟨_,hq⟩, ?_, rfl⟩
  change ((x p.2.2 - x p.1.2) / d,
    x p.1.2 - (x p.2.2 - x p.1.2) / d * orientSource b (x p.1.1)) = a
  rw [(div_eq_iff hd).mpr e, hi, add_sub_cancel_left]

/-- A realized label necessarily describes a unit multiplier. -/
theorem orientLabel_unit (hx : Function.Injective x) (ha : a ∈ orientLabels x b) :
    ‖a.1‖ = 1 := by
  obtain ⟨q,_,rfl⟩ := mem_image.mp ha
  exact (orientMotion_spec (b := b) hx q).1

/-- On the whole square, transposition of the middle indices realizes
the entire off-diagonal of the match set, for every unit multiplier. -/
theorem orientMotion_fiber_image [DecidableEq Y] (hx : Function.Injective x) (hu : ‖a.1‖ = 1) :
    ((univ.filter fun q => orientMotion x b q = a).image fun q => flipPairs q.val) =
      (orientMatches x b a).offDiag := by
  ext p
  constructor
  · intro hp
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hp
    rw [← (mem_filter.mp hq).2]
    exact (orientMotion_spec hx q).2
  · intro hp
    obtain ⟨q,he,rfl⟩ := pair_of_matches hx hu hp
    exact mem_image.mpr ⟨q,mem_filter.mpr ⟨mem_univ _,he⟩,rfl⟩

/-- Every label occurs with exactly `k(k-1)` comparisons, where `k` is
the number of matches in the configuration and lies between two and its size. -/
theorem orient_fiber (hx : Function.Injective x) {a : ℂ × ℂ} (ha : a ∈ orientLabels x b) :
    2 ≤ orientCount x b a ∧ orientCount x b a ≤ Fintype.card Y ∧
      ((univ.filter fun q => orientMotion x b q = a).card : ℝ) =
        (orientCount x b a : ℝ) * ((orientCount x b a : ℝ) - 1) := by
  classical
  unfold orientCount
  refine ⟨?_,?_,?_⟩
  · obtain ⟨q,_,rfl⟩ := mem_image.mp ha
    obtain ⟨hi,hj,hne⟩ := mem_offDiag.mp (orientMotion_spec (b := b) hx q).2
    exact one_lt_card.mpr ⟨_,hi,_,hj,hne⟩
  · rw [← card_univ]
    refine card_le_card_of_injOn Prod.fst (fun _ _ => mem_univ _) ?_
    intro p hp q hq he
    have eq := (mem_filter.mp hp).2
    rw [he] at eq
    exact Prod.ext he (hx (eq.trans (mem_filter.mp hq).2.symm))
  · have h := congrArg Finset.card (orientMotion_fiber_image (b := b) hx (orientLabel_unit hx ha))
    have hf : Function.Injective (fun q : ↥(wholePairs x) => flipPairs q.val) :=
      (flipPairs).injective.comp Subtype.val_injective
    rw [card_image_of_injective _ hf, offDiag_card] at h
    rw [h, Nat.cast_sub (Nat.le_mul_self _), Nat.cast_mul]
    ring

end PriceEntropy
