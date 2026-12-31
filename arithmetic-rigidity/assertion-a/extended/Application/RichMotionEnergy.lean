module

public import Application.UniformSegments
import Application.MultiEnergyTail
import Reusable.Combinatorics.LogTail

/-!
# Internal segment energy from the planar rich-motion estimate

The external geometric input is the inverse-square tail down to two
matches, on every subset. Every pair of ordered, equal-length segments
gives two distinct matches of the recovered motion. Grouping by this
motion gives the second-moment estimate, including translations and the
identity. A first-moment estimate applies to any list of rich motions.
-/

public section

open Finset InformationTheory

namespace PriceEntropy

variable {Y : Type*} [Fintype Y] [DecidableEq Y] {z : Y → ℂ} {C : ℝ}

/-- The Guth–Katz rich-motion input, stated for finite families of direct
Euclidean motions on subsets of the indexed planar configuration. -/
@[expose] def RichMotionBound (z : Y → ℂ) (C : ℝ) : Prop :=
  ∀ (A : Finset Y) (S : Finset (ℂ × ℂ)) (r : ℝ), 2 ≤ r →
    (∀ m ∈ S, ‖m.1‖ = 1 ∧ r ≤ ((directMatches z m.1 m.2 ∩ (A ×ˢ A)).card : ℝ)) →
      (S.card : ℝ) ≤ C * A.card^3 / r^2

/-- Sum of the full match counts of a finite list of distinct rich motions.
The richness threshold may be as small as two. -/
theorem RichMotionBound.sum_rich_le {γ : Type*} [Fintype γ] {u t : γ → ℂ} {K₀ : ℝ}
    (h : RichMotionBound z C) (hu : ∀ a, ‖u a‖ = 1)
    (hinj : Function.Injective fun a => (u a,t a)) (hK : 2 ≤ K₀)
    (hk : ∀ a, K₀ ≤ ((directMatches z (u a) (t a)).card : ℝ)) :
    ∑ a, ((directMatches z (u a) (t a)).card : ℝ) ≤
      2 * C * (Fintype.card Y : ℝ)^3 / K₀ := by
  refine sum_le_of_rich_tail (zero_lt_two.trans_le hK) hk ?_
  intro r hr
  rw [← card_image_of_injective _ hinj, ← card_univ]
  refine h univ _ r (hK.trans hr) ?_
  intro m hm
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hm
  rw [univ_product_univ, inter_univ]
  exact ⟨hu a, (mem_filter.mp ha).2⟩

local notation "flipPairs" => Equiv.prodProdProdComm Y Y Y Y

private theorem comparison_matches_on (hz : Function.Injective z) {A : Finset Y}
    {p : (Y × Y) × (Y × Y)} (hp : p ∈ sameFiberPairs A.offDiag A.offDiag (segmentLength z)) :
    let q := flipPairs p
    let m := directMotion z q
    let D := directMatches z m.1 m.2 ∩ (A ×ˢ A)
    ‖m.1‖ = 1 ∧ q.1 ∈ D ∧ q.2 ∈ D ∧ q.1 ≠ q.2 := by
  intro q m D
  obtain ⟨h₁,h₂⟩ := mem_product.mp (mem_filter.mp hp).1
  obtain ⟨ha,hb,hne⟩ := mem_offDiag.mp h₁
  obtain ⟨hc,hd,_⟩ := mem_offDiag.mp h₂
  have hq : IsComparison z q := ⟨hne, (mem_filter.mp hp).2⟩
  obtain ⟨hu,hx,hy⟩ := directMotion_spec hz hq
  exact ⟨hu, mem_inter.mpr ⟨hx,mem_product.mpr ⟨ha,hc⟩⟩,
    mem_inter.mpr ⟨hy,mem_product.mpr ⟨hb,hd⟩⟩, fun h => hne (congrArg Prod.fst h)⟩

private theorem card_matches_on_le (hz : Function.Injective z) (A : Finset Y) (m : ℂ × ℂ) :
    (directMatches z m.1 m.2 ∩ (A ×ˢ A)).card ≤ Fintype.card Y := by
  rw [← card_univ]
  refine card_le_card_of_injOn Prod.fst (fun _ _ => mem_univ _) ?_
  intro p hp q hq he
  have h := mem_directMatches.mp (mem_inter.mp hp).1
  rw [he] at h
  exact Prod.ext he (hz (h.symm.trans (mem_directMatches.mp (mem_inter.mp hq).1)))

/-- Internal ordered segment energy on every subset, with a common
logarithmic factor determined by the ambient population. The only
geometric input is the inverse-square rich-motion estimate. -/
theorem RichMotionBound.segment_energy (h : RichMotionBound z C)
    (hz : Function.Injective z) (hn : 2 ≤ (Fintype.card Y : ℝ)) (hC : 0 ≤ C)
    (A : Finset Y) :
    ((sameFiberPairs A.offDiag A.offDiag (segmentLength z)).card : ℝ) ≤
      C * (1 + 2 * Real.log ((Fintype.card Y : ℝ) / 2)) * A.card^3 := by
  let P := sameFiberPairs A.offDiag A.offDiag (segmentLength z)
  let f := fun p => directMotion z (flipPairs p)
  let S := P.image f
  let D := fun m : ℂ × ℂ => directMatches z m.1 m.2 ∩ (A ×ˢ A)
  have hs (m) (hm : m ∈ S) : ‖m.1‖ = 1 ∧ 2 ≤ (D m).card := by
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hm
    obtain ⟨hu,hx,hy,hne⟩ := comparison_matches_on hz hp
    exact ⟨hu, one_lt_card.mpr ⟨_,hx,_,hy,hne⟩⟩
  have hm : Set.MapsTo f (P : Set _) (S : Set _) := fun _ hp => mem_image_of_mem f hp
  calc
    (P.card : ℝ) ≤ ∑ m ∈ S, ((D m).card : ℝ)^2 := by
      rw [card_eq_sum_card_fiberwise hm, Nat.cast_sum]
      refine sum_le_sum fun m _ => ?_
      rw [sq, ← Nat.cast_mul, ← card_product]
      refine Nat.cast_le.mpr (card_le_card_of_injOn flipPairs ?_ (flipPairs).injective.injOn)
      intro p hp
      obtain ⟨hp',he⟩ := mem_filter.mp hp
      obtain ⟨_,hx,hy,_⟩ := comparison_matches_on hz hp'
      rw [← he]
      exact mem_product.mpr ⟨hx,hy⟩
    _ ≤ C * (A.card : ℝ)^3 * (1 + 2 * Real.log ((Fintype.card Y : ℝ) / 2)) := by
      refine sum_sq_le_of_inv_sq_tail (mul_nonneg hC (pow_nonneg (Nat.cast_nonneg _) _))
        zero_lt_two hn ?_ ?_
      · intro m hm'
        rw [← Nat.cast_two (R := ℝ)]
        exact ⟨Nat.cast_le.mpr (hs m hm').2, Nat.cast_le.mpr (card_matches_on_le hz A m)⟩
      · intro r hr
        refine h A _ r hr ?_
        intro m hm'
        exact ⟨(hs m (mem_filter.mp hm').1).1,(mem_filter.mp hm').2⟩
    _ = _ := mul_right_comm _ _ _

end PriceEntropy
