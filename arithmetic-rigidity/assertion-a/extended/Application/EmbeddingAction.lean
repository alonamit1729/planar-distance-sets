module

public import Application.ComparisonEnds
import Mathlib.Tactic.Choose

/-!
# Affine action in every embedding in §7

The secant formula places both coefficients in the point field. Applying
an arbitrary embedding to these same coefficients preserves the entire
match set. A unit complex multiplier in the original plane need not have
unit modulus after changing embeddings.
-/

public section

open Finset

namespace PriceEntropy

variable {F Y : Type*} [Field F] [Fintype Y]

/-- Changing embeddings preserves the full graph of a field-defined
affine map on the indexed points, including pairs of equal indices. -/
theorem directMatches_map_eq (ι σ : F →+* ℂ) (z₀ : Y → F) (u v : F) :
    directMatches (σ ∘ z₀) (σ u) (σ v) = directMatches (ι ∘ z₀) (ι u) (ι v) := by
  ext p
  simp only [mem_directMatches, Function.comp_apply, ← map_mul, ← map_add,
    ι.injective.eq_iff, σ.injective.eq_iff]

/-- Choose coefficients once in the point field, before selecting an
embedding or restricting to a subset. This requires no degree hypothesis
and works for every cutoff, since each listed label comes from a comparison. -/
theorem exists_embedding_action [DecidableEq Y] (ι : F →+* ℂ) (z₀ : Y → F)
    (hz : Function.Injective z₀) (K : ℝ) :
    let z := ι ∘ z₀
    let S := middleMotions z K
    ∃ u v : ↥S → F, (∀ j, ι (u j) = j.val.1 ∧ ι (v j) = j.val.2) ∧
      (∀ (σ : F →+* ℂ) (j : ↥S), ∀ p ∈ directMatches z j.val.1 j.val.2,
        σ (z₀ p.2) = σ (u j) * σ (z₀ p.1) + σ (v j)) := by
  intro z S
  have coeff (j : ↥S) : ∃ a b : F, ι a = j.val.1 ∧ ι b = j.val.2 := by
    obtain ⟨q,hq,he⟩ := mem_image.mp (mem_filter.mp j.property).1
    let a := (z₀ q.2.2 - z₀ q.1.2) / (z₀ q.2.1 - z₀ q.1.1)
    have ha : ι a = j.val.1 := by
      rw [← he]
      simp only [directMotion,a,z,Function.comp_apply,map_sub,map_div₀]
    have hi : Function.Injective z := ι.injective.comp hz
    have hm := mem_directMatches.mp (directMotion_spec hi ((mem_allComparisons hi).mp hq)).2.1
    rw [he] at hm
    refine ⟨a,z₀ q.1.2 - a * z₀ q.1.1,ha,?_⟩
    rw [map_sub,map_mul,ha]
    exact sub_eq_iff_eq_add'.mpr hm.symm
  choose u v huv using coeff
  refine ⟨u,v,huv,?_⟩
  intro σ j p hp
  rw [← (huv j).1, ← (huv j).2, ← directMatches_map_eq ι σ] at hp
  exact (mem_directMatches.mp hp).symm

omit [Fintype Y] in
/-- Reversing just the target order negates the recovered multiplier
simultaneously in every embedding of the point field. -/
theorem embedding_multiplier_reverse (ι σ : F →+* ℂ) {z : Y → ℂ}
    {q : (Y × Y) × (Y × Y)} {u u' : F} (hu : ι u = (directMotion z q).1)
    (hu' : ι u' = (directMotion z ((q.1.1,q.2.2),(q.2.1,q.1.2))).1) :
    σ u' = -σ u := by
  rw [← map_neg]
  apply congrArg σ
  apply ι.injective
  rw [hu',map_neg,hu]
  simp only [directMotion, ← neg_div, neg_sub]

end PriceEntropy
