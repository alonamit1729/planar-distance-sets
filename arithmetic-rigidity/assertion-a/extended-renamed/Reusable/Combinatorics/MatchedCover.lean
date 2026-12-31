module

public import Mathlib.Combinatorics.Additive.RuzsaCovering
public import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Tactic.Abel

/-!
# Approximate additive covering from matched points

A single translation need only match a dense subset. Taking differences
eliminates that translation before extending the cover to the whole set
by Ruzsa's covering lemma.
-/

public section
open scoped Pointwise

namespace Finset

/-- Suppose the difference set of X has size at most K times that of X.
If a translate of M maps a subset Y of relative size at least 1/J
within ε of X, then M maps all of X within 2ε of at most KJ translates
of X − X. There is no assumption on the operator norm or injectivity. -/
theorem exists_approx_image_cover {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [DecidableEq E] (X Y : Finset E) (M : E →ₗ[ℝ] E) (b : E) {K J ε : ℝ}
    (hY : Y.Nonempty) (hs : Y ⊆ X)
    (hK : (X - X).card ≤ K * (X.card : ℝ)) (hJ : (X.card : ℝ) ≤ J * Y.card)
    (hm : ∀ y ∈ Y, ∃ x ∈ X, ‖M y + b - x‖ ≤ ε) :
    ∃ F : Finset E, (F.card : ℝ) ≤ K * J ∧ ∀ x ∈ X, ∃ f ∈ F,
      ∃ a ∈ X - X, ‖M x - (f + a)‖ ≤ 2 * ε := by
  have hX : 0 < (X.card : ℝ) := Nat.cast_pos.mpr (card_pos.mpr (hY.mono hs))
  have hK₀ : 0 ≤ K := nonneg_of_mul_nonneg_left ((Nat.cast_nonneg _).trans hK) hX
  have hdiff : ((X + -Y).card : ℝ) ≤ K * J * (-Y).card := by
    rw [← sub_eq_add_neg, card_neg, mul_assoc]
    exact (Nat.cast_le.mpr (card_le_card (sub_subset_sub (Subset.refl X) hs))).trans
      (hK.trans (mul_le_mul_of_nonneg_left hJ hK₀))
  obtain ⟨F,_,hF,hcover⟩ := ruzsa_covering_add (A := X) (B := -Y) hY.neg hdiff
  refine ⟨F.image M, (Nat.cast_le.mpr card_image_le).trans hF, ?_⟩
  intro x hx
  obtain ⟨f,hf,d,hd,rfl⟩ := mem_add.mp (hcover hx)
  obtain ⟨u,hu,v,hv,rfl⟩ := mem_sub.mp hd
  obtain ⟨y,hy,rfl⟩ := mem_neg.mp hu
  obtain ⟨z,hz,rfl⟩ := mem_neg.mp hv
  obtain ⟨s,hs',he⟩ := hm y hy
  obtain ⟨t,ht,he'⟩ := hm z hz
  refine ⟨M f,mem_image_of_mem M hf,t - s,mem_sub.mpr ⟨t,ht,s,hs',rfl⟩,?_⟩
  have h : M (f + (-y - -z)) - (M f + (t - s)) = (M z + b - t) - (M y + b - s) := by
    rw [map_add,map_sub,map_neg,map_neg]
    abel
  rw [h,two_mul]
  exact (norm_sub_le _ _).trans (add_le_add he' he)

end Finset

