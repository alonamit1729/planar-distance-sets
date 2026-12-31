module

public import Application.PopularPairCost
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Internal comparisons at the probability scale of §8.4 -/

public section
open Finset Real Filter
namespace PriceEntropy

/-- Test only segments internal to `E`. The probability charge may
come from an earlier, larger population. A further cubic count absorbs
the exceptional comparisons of the matched-label test. -/
theorem eventually_internal_of_probability :
    ∀ᶠ L : ℝ in atTop, ∀ {Y γ : Type*} [Fintype Y] [DecidableEq Y] [Fintype γ]
      (z : Y → ℂ) (E : Finset Y) (M : γ → Finset (Y × Y))
      (U B : Finset ((Y × Y) × (Y × Y))),
      let n : ℝ := Fintype.card Y
      L = log (2*n) → 2 ≤ n → Function.Injective z →
      ((segmentLengths z).card : ℝ) ≤ n/(L^(9/20:ℝ)) →
      (∑ q ∈ U, uniformSegmentWeight z q) ≤ 14/L^(1/200:ℝ) → (B.card:ℝ) ≤ n^3 →
      (∀ q ∈ allComparisons z, (q.1.1,q.2.1) ∈ E ×ˢ E → (q.1.2,q.2.2) ∈ E ×ˢ E →
        q ∉ U → q ∉ B → ∃ j, q.1 ∈ M j ∧ q.2 ∈ M j) →
      ∀ T ⊆ E ×ˢ E, (14*n/L^(1/400:ℝ))*n/2 ≤ (T.card : ℝ) → n^3 <
        (((univ.biUnion fun j => M j ×ˢ M j).filter fun q =>
          (q.1.1,q.2.1) ∈ T ∧ (q.1.2,q.2.2) ∈ T).card : ℝ) := by
  filter_upwards [eventually_popular_probability_threshold zero_le_one
    (by norm_num : (0:ℝ) ≤ 14), eventually_ge_atTop (1:ℝ)] with L hb hl
  intro Y γ _ _ _ z E M U B n hL hn hz hd hU hB hcov T hT hbig
  let Q := (univ.biUnion fun j => M j ×ˢ M j).filter fun q =>
    (q.1.1,q.2.1) ∈ T ∧ (q.1.2,q.2.2) ∈ T
  let V := allComparisons z ∩ (B ∪ Q)
  by_contra! hsmall
  have hV : (V.card : ℝ) ≤ (8*(1:ℝ)+1)*n^3 := by
    refine (Nat.cast_le.mpr (card_le_card inter_subset_right)).trans
      ((Nat.cast_le.mpr (card_union_le _ _)).trans ?_)
    rw [Nat.cast_add]
    refine (add_le_add hB hsmall).trans ?_
    linarith only [pow_nonneg (show 0 ≤ n from Nat.cast_nonneg _) 3]
  have hU' : (∑ q ∈ U, uniformSegmentWeight z q) ≤ 14/(log (2*n))^(1/200:ℝ) := by
    rw [← hL]
    exact hU
  have hcount := popular_pair_probability hz hn (by rw [← hL]; exact hd)
    hT (V:=V) (fun _ hq => (mem_allComparisons hz).mp (mem_inter.mp hq).1)
    (fun q hq hx hy => by
      by_cases hu : q ∈ U
      · exact mem_union_left _ hu
      refine mem_union_right _ (mem_inter.mpr ⟨hq,?_⟩)
      by_cases he : q ∈ B
      · exact mem_union_left _ he
      obtain ⟨j,hj,hj'⟩ := hcov q hq (hT hx) (hT hy) hu he
      exact mem_union_right _ (mem_filter.mpr
        ⟨mem_biUnion.mpr ⟨j,mem_univ _,mem_product.mpr ⟨hj,hj'⟩⟩,hx,hy⟩)) hU' hV
  rw [← hL] at hcount
  have hn₀ := zero_lt_two.trans_le hn
  have hl₀ := zero_lt_one.trans_le hl
  have h₁ : √(8*(1:ℝ)+1) ≤ 3 := sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩
  have h₂ : √(14 + 2*√(8*(1:ℝ)+1)) ≤ 5 :=
    sqrt_le_iff.mpr ⟨by norm_num,by linarith only [h₁]⟩
  have h₃ := (hb hn₀ hL).1.trans_lt
    (div_lt_div_of_pos_right (by linarith only [h₂] : 1+√(14+2*√(8*(1:ℝ)+1)) < 7)
      (by positivity))
  exact hbig.not_gt (hcount.trans_lt ((mul_lt_mul_of_pos_right h₃
    (pow_pos hn₀ 2)).trans_eq (by ring)))

end PriceEntropy
