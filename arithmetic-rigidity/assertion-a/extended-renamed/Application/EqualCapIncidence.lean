module

public import Application.TwoRichQuadricBound
import Application.QuadricPadding
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Reduction to a two-rich bound with both caps equal to the square root

Add vertical lines while preserving the prescribed two-rich points. All
proper affine quadrics are tested, so the hypothesis applies in particular
under any incidence theorem testing only planes and reguli.
-/

@[expose] public section
open Finset
namespace PriceEntropy

/-- Restricted spatial Guth–Katz input with exactly the square-root cap.
Distinct points, rather than pairs of intersecting lines, are counted. -/
def EqualCapTwoRich (D : ℝ) : Prop :=
  ∀ (h : ℕ) (L : Finset (ℂ × ℂ)) (B : Finset (ℂ × ℝ)), 1 ≤ h → L.card = h^2 →
    PlaneCap L h → RealQuadricCap L h →
    (∀ p ∈ B, 2 ≤ through L p) → (B.card : ℝ) ≤ D * (h:ℝ)^3

/-- A fixed loss in the cap is harmless. The coefficient includes the
cost of the extra lines even at the smallest nonempty cardinality. -/
theorem EqualCapTwoRich.spatial {D : ℝ} (hd : 0 ≤ D) (h : EqualCapTwoRich D) :
    SpatialTwoRichBound (D*18^3) := by
  classical
  intro n L B hL _ hquad hthrough
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hnil : L = ∅ := card_eq_zero.mp (by simpa using hL)
    have he : B = ∅ := eq_empty_iff_forall_notMem.mpr fun p hp => by
      have hh := hthrough p hp
      simp [through,hnil] at hh
    simp [he]
  let H := 4*n+14
  have hnH : n ≤ H := by unfold H; omega
  have hcard : L.card ≤ H^2 := hL.le.trans (Nat.pow_le_pow_left hnH 2)
  obtain ⟨P,hP,hdis,hcap⟩ := exists_vertical_padding L (H^2-L.card)
  have hj : (L ∪ P).card = H^2 := by
    rw [card_union_of_disjoint hdis,hP,Nat.add_sub_of_le hcard]
  have hu : RealQuadricCap (L ∪ P) H := by
    intro q hq J hJ hh
    have hc : J.card ≤ (J ∩ L).card + (J ∩ P).card := by
      refine (card_le_card ?_).trans (card_union_le (J ∩ L) (J ∩ P))
      intro l hl
      rcases mem_union.mp (hJ hl) with h'|h'
      · exact mem_union_left _ (mem_inter.mpr ⟨hl,h'⟩)
      · exact mem_union_right _ (mem_inter.mpr ⟨hl,h'⟩)
    have h₁ := hquad q hq (J ∩ L) inter_subset_right fun l hl => hh l (mem_inter.mp hl).1
    have h₂ := hcap q hq (J ∩ P) inter_subset_right fun l hl => hh l (mem_inter.mp hl).1
    refine (Nat.cast_le (α := ℝ) |>.mpr hc).trans ?_
    rw [Nat.cast_add]
    unfold H
    push_cast
    exact add_le_add h₁ h₂
  have ht (p) (hp : p ∈ B) : 2 ≤ through (L ∪ P) p := by
    refine (hthrough p hp).trans (card_le_card ?_)
    intro l hl
    exact mem_filter.mpr ⟨mem_union_left _ (mem_filter.mp hl).1,(mem_filter.mp hl).2⟩
  refine (h H _ B (hn.trans_le hnH) hj hu.plane hu ht).trans ?_
  rw [mul_assoc,← mul_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _)
    (by exact_mod_cast (show H ≤ 18*n by unfold H; omega)) _) hd

end PriceEntropy
