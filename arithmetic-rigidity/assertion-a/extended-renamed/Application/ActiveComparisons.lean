module

public import Application.AnchorLevels
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Nonempty simultaneous anchor comparisons -/
public section
open Real Finset Filter AnchorScale
namespace PriceEntropy

/-- Common comparison and segment coefficient after the anchor step. -/
@[expose] noncomputable def anchorCost (C A : ℝ) :=
  max A (1+2*(A+1+√(A+(8*(10^6*C^3)+1))))

/-- Remove the exceptional segments in both orders. Nonemptiness allows
total assignments of motions to be made in the terminal grid step. -/
theorem eventually_active_comparisons {C A : ℝ} (hC : 1 ≤ C) (hA : 0 ≤ A) :
    ∀ᶠ L : ℝ in atTop, ∀ {Y γ : Type*} [Fintype Y] [DecidableEq Y]
      [Fintype γ] [DecidableEq γ] (z Z : Y → ℂ) (M : γ → Finset (Y × Y))
      (T : Finset γ) (u w : γ → ℂ) (Q U : Finset ((Y × Y) × (Y × Y))),
      let n := (Fintype.card Y : ℝ)
      L = log (2*n) → Function.Injective z → Function.Injective Z →
      ((segmentLengths z).card : ℝ) ≤ n / (L^(9/20:ℝ)) →
      MiddleGeometry M T n (exp (L^(3/20:ℝ))) C →
      (∀ g, ∀ p ∈ M g, Z p.2 = u g * Z p.1 + w g) →
      Q ⊆ allComparisons z → (∀ q ∈ Q, ∃ g, q.1 ∈ M g ∧ q.2 ∈ M g) →
      allComparisons z ⊆ Q ∪ U → (U.card : ℝ) ≤ A * L^(3/20:ℝ) * n^3 →
      ∃ (H : Finset ℤ) (D : Finset (Y × Y)) (V : Finset ((Y × Y) × (Y × Y))),
        ((scales H).card : ℝ) ≤ L^83 ∧
        (D.card : ℝ) ≤ anchorCost C A / L^(3/20:ℝ)*n^2 ∧
        (U.card : ℝ) ≤ anchorCost C A * L^(3/20:ℝ) * n^3 ∧
        V.Nonempty ∧ V ⊆ Q ∧
        (∀ q ∈ V, InLevels Z H q.1.1 q.2.1 ∧ InLevels Z H q.1.2 q.2.2) ∧
        (∀ q ∈ allComparisons z, (q.1.1,q.2.1) ∉ D →
          (q.1.2,q.2.2) ∉ D → q ∈ V ∪ U) := by
  have hF : A ≤ anchorCost C A := le_max_left _ _
  filter_upwards [eventually_anchor_levels hC hA,
    eventually_popular_count_threshold (le_refl (0:ℝ)) (hA.trans hF),
    eventually_ge_atTop (1:ℝ)] with L hlev hth hl
  intro Y γ _ _ _ _ z Z M T u w Q U n hL hz hZ hd hg ha hQ hQ' homit hU
  have hn := hg.size
  have hn' : 0 < n := zero_lt_two.trans_le hn
  have hp := zero_lt_one.trans_le hl
  obtain ⟨H,D,hH,hD,hseg⟩ := hlev z Z M T u w Q U hL hz hZ hd hg ha hQ hQ' homit hU
  have hD' : (D.card:ℝ) ≤ anchorCost C A / L^(3/20:ℝ)*n^2 :=
    hD.trans (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
      (le_max_right _ _) (by positivity)) (sq_nonneg _))
  have hU' : (U.card:ℝ) ≤ anchorCost C A * L^(3/20:ℝ) * n^3 := hU.trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hF (by positivity)) (by positivity))
  let V := Q.filter fun q => (q.1.1,q.2.1) ∉ D ∧ (q.1.2,q.2.2) ∉ D
  have hcov : ∀ q ∈ allComparisons z, (q.1.1,q.2.1) ∉ D →
      (q.1.2,q.2.2) ∉ D → q ∈ V ∪ U := by
    intro q hq h₁ h₂
    rcases mem_union.mp (homit hq) with h|h
    · exact mem_union_left _ (mem_filter.mpr ⟨h,h₁,h₂⟩)
    exact mem_union_right _ h
  refine ⟨H,D,V,hH,hD',hU',?_,filter_subset _ _,?_,hcov⟩
  · by_contra hempty
    have hc := popular_pair_count hz hn (by rw [← hL]; exact hd)
      (P := univ) (B := univ) (D := D) (U := U) (V := ∅) (C := 0)
      (by rw [univ_product_univ]) (by simp)
      (fun q hq h₁ h₂ => mem_union_left _ ((mem_union.mp
        (hcov q hq (mem_sdiff.mp h₁).2 (mem_sdiff.mp h₂).2)).resolve_left
          (fun h => hempty ⟨q,h⟩))) hD' hU' (by simp)
    rw [← hL, card_univ, Fintype.card_prod, Nat.cast_mul, ← sq] at hc
    obtain ⟨h₁,h₂⟩ := hth hn' hL
    have hc' : n^2 ≤ (1/32:ℝ)*n^2 :=
      hc.trans (mul_le_mul_of_nonneg_right (h₁.trans h₂) (sq_nonneg _))
    linarith only [hc', pow_pos hn' 2]
  · intro q hq
    obtain ⟨hv',h₁,h₂⟩ := mem_filter.mp hq
    have hc := (mem_allComparisons hz).mp (hQ hv')
    refine ⟨hseg _ _ hc.1 h₁,hseg _ _ ?_ h₂⟩
    intro e
    have he := hc.2
    rw [e,sub_self,norm_zero,norm_eq_zero,sub_eq_zero] at he
    exact hc.1 (hz he.symm)

end PriceEntropy
