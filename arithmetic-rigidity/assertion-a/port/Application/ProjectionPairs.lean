module

public import Reusable.Analysis.ApproximateSlope
public import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! # The inductive estimate on distant pairs of projected points in §7.2 -/

public section
open Finset
namespace PriceEntropy

/-- Projected differences at two matches of one motion obey a scalar
relation up to the diameter error `r` from the preceding level.
A short cover and a relative slope estimate then rule out `b` distant
ordered pairs. The internal comparison hypothesis counts distinct pairs
of matches, even if motions can realize the same comparison. -/
theorem few_far_pairs {Y γ : Type*} [Fintype Y] [DecidableEq Y]
    [Fintype γ] [DecidableEq γ] (S : Finset Y) (W : Finset ℂ) (Z : Y → ℂ)
    (M : γ → Finset (Y × Y)) (u : γ → ℂ) {r s ε b D : ℝ}
    (hs : 0 < s) (he : 0 < ε) (he' : ε ≤ 1) (hr : 2000*r ≤ ε*s)
    (hD : 0 ≤ D) (hg : (W.card : ℝ)^4 * D ≤ (Fintype.card Y : ℝ)^3)
    (hw : ∀ x ∈ S, ∃ w ∈ W, ‖Z x-w‖ ≤ 2*r)
    (ha : ∀ j, ∀ p ∈ M j, ∀ q ∈ M j, p ∈ S ×ˢ S → q ∈ S ×ˢ S →
      ‖(Z p.2-Z q.2) - u j*(Z p.1-Z q.1)‖ ≤ r)
    (hslope : ∀ c : ℂ, c ≠ 0 →
      (∑ j with ‖u j/c-1‖ ≤ ε, ((M j ∩ (S ×ˢ S)).card : ℝ)^2) ≤ D)
    (hm : ∀ T ⊆ S ×ˢ S, b ≤ (T.card : ℝ) → (Fintype.card Y : ℝ)^3 <
      (((univ.biUnion fun j => M j ×ˢ M j).filter fun q =>
        (q.1.1,q.2.1) ∈ T ∧ (q.1.2,q.2.2) ∈ T).card : ℝ)) :
    (((S ×ˢ S).filter fun p => s ≤ ‖Z p.1-Z p.2‖).card : ℝ) < b := by
  classical
  let T := (S ×ˢ S).filter fun p => s ≤ ‖Z p.1-Z p.2‖
  let f := fun q : (ℂ × ℂ) × (ℂ × ℂ) => (q.2.1 - q.2.2)/(q.1.1 - q.1.2)
  let R := (((W ×ˢ W) ×ˢ (W ×ˢ W)).image f).erase 0
  let F := fun j => M j ∩ (S ×ˢ S)
  let J := fun c : ℂ => univ.filter fun j => ‖u j/c-1‖ ≤ ε
  let B := fun c => (J c).biUnion fun j => F j ×ˢ F j
  have hB (c) (hc : c ∈ R) : ((B c).card : ℝ) ≤ D := by
    refine (Nat.cast_le.mpr (card_biUnion_le (s := J c) (t := fun j => F j ×ˢ F j))).trans ?_
    simpa only [J,F,card_product,Nat.cast_sum,Nat.cast_mul,sq] using hslope c (mem_erase.mp hc).1
  have hcover : ((R.biUnion B).card : ℝ) ≤ (Fintype.card Y : ℝ)^3 := by
    refine (Nat.cast_le.mpr (card_biUnion_le (s := R) (t := B))).trans ?_
    rw [Nat.cast_sum]
    refine (sum_le_card_nsmul _ _ D hB).trans ?_
    rw [nsmul_eq_mul]
    refine (mul_le_mul_of_nonneg_right ?_ hD).trans hg
    have hR : R.card ≤ ((W ×ˢ W) ×ˢ (W ×ˢ W)).card :=
      (card_le_card (erase_subset _ _)).trans card_image_le
    rw [card_product,card_product] at hR
    rw [show (4:ℕ) = 2+2 by decide,pow_add,sq]
    exact_mod_cast hR
  by_contra! hfar
  apply (hm T (filter_subset _ _) hfar).not_ge
  refine (Nat.cast_le.mpr (card_le_card ?_)).trans hcover
  intro q hq
  obtain ⟨hq,hxy,hzt⟩ := mem_filter.mp hq
  obtain ⟨j,_,hj⟩ := mem_biUnion.mp hq
  obtain ⟨hp,hp'⟩ := mem_product.mp hj
  obtain ⟨hxy,hd⟩ := mem_filter.mp hxy
  obtain ⟨hzt,hd'⟩ := mem_filter.mp hzt
  obtain ⟨hx,hy⟩ := mem_product.mp hxy
  obtain ⟨hz,ht⟩ := mem_product.mp hzt
  have h₁ : q.1 ∈ S ×ˢ S := mem_product.mpr ⟨hx,hz⟩
  have h₂ : q.2 ∈ S ×ˢ S := mem_product.mpr ⟨hy,ht⟩
  obtain ⟨a,ha₁,ha₂⟩ := hw _ hx
  obtain ⟨b,hb₁,hb₂⟩ := hw _ hy
  obtain ⟨a',ha₁',ha₂'⟩ := hw _ hz
  obtain ⟨b',hb₁',hb₂'⟩ := hw _ ht
  obtain ⟨h0,hu⟩ := Complex.norm_div_rounded_slope_le_of_approx hs he he' hr
    ha₂ hb₂ ha₂' hb₂' hd hd' (ha j _ hp _ hp' h₁ h₂)
  have hc : f ((a,b),(a',b')) ∈ R := mem_erase.mpr ⟨h0,
    mem_image_of_mem f (mem_product.mpr ⟨mem_product.mpr ⟨ha₁,hb₁⟩,
      mem_product.mpr ⟨ha₁',hb₁'⟩⟩)⟩
  exact mem_biUnion.mpr ⟨_,hc,mem_biUnion.mpr ⟨j,mem_filter.mpr ⟨mem_univ _,hu⟩,
    mem_product.mpr ⟨mem_inter.mpr ⟨hp,h₁⟩,mem_inter.mpr ⟨hp',h₂⟩⟩⟩⟩

end PriceEntropy
