module

public import Application.RatioTest
public import Application.PopularPairCost
import Reusable.Analysis.SeparatedRatio
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! # Excluding two populations separated by a large annulus in §6.4 -/

public section
open Real Filter Finset
namespace PriceEntropy

/-- Uniform product bound on the populations of the inner and outer sets. -/
theorem eventually_separated_disk {C A : ℝ} (hC : 1 ≤ C) (hA : 0 ≤ A) :
    ∀ᶠ L : ℝ in atTop, ∀ {Y γ : Type*} [Fintype Y] [DecidableEq Y]
      [Fintype γ] [DecidableEq γ] (z Z : Y → ℂ) (M : γ → Finset (Y × Y))
      (T : Finset γ) (u w : γ → ℂ) (U : Finset ((Y × Y) × (Y × Y)))
      (S : Finset Y) (ε : ℝ),
      let n := (Fintype.card Y : ℝ)
      let F := fun g => M g ∩ (S ×ˢ S)
      L = log (2*n) → Function.Injective z → 0 < ε → ε ≤ 1 →
      ((segmentLengths z).card : ℝ) ≤ n / (L^(9/20:ℝ)) →
      MiddleGeometry M T n (exp (L^(3/20:ℝ))) C →
      (∀ g, ∀ p ∈ M g, Z p.2 = u g * Z p.1 + w g) →
      (∀ q ∈ allComparisons z, q ∈ U ∨ ∃ g, q.1 ∈ M g ∧ q.2 ∈ M g) →
      (U.card : ℝ) ≤ A * L^(3/20:ℝ) * n^3 →
      (∀ c : ℂ, c ≠ 0 →
        (∑ g with ‖u g/c-1‖ ≤ ε, ((F g).card:ℝ)^2) ≤ n^3 * exp (-100*(log L)^3)) →
      ∀ (c : ℂ) (r : ℝ), 0 < r →
      ((S.filter fun x => 512*r ≤ ε * ‖Z x - c‖).card : ℝ) *
        ((S.filter fun y => ‖Z y - c‖ ≤ r).card : ℝ) ≤
        (A+1+√(A+(8*(10^6*C^3)+1))) / L^(3/20:ℝ)*n^2 := by
  let B := 10^6*C^3
  have hB : 0 ≤ B := by unfold B; have := zero_le_one.trans hC; positivity
  filter_upwards [eventually_ratio_test hC, eventually_popular_count_threshold hB hA]
    with L ht hb
  intro Y γ _ _ _ _ z Z M T u w U S ε n F hL hz he he' hd h ha homit hU hs c r hr
  have hn : 2 ≤ n := h.size
  have hn' := zero_lt_two.trans_le hn
  let R := fun p : Y × Y => (Z p.2-c)/(Z p.1-c)
  let N := fun g => (F g).filter fun p => u g ≠ 0 ∧ R p ≠ 0 ∧ ‖R p - u g‖ ≤ ε/128 * ‖u g‖
  have hnF := ht M F N T u R ε hL he he' h (fun _ => inter_subset_left)
    (fun _ => filter_subset _ _) (fun _ _ hp => (mem_filter.mp hp).2) hs
  let V := allComparisons z ∩ univ.biUnion (fun g => N g ×ˢ F g)
  have hv : (V.card : ℝ) ≤ (8*B+1)*n^3 := by
    refine (Nat.cast_le.mpr ((card_le_card inter_subset_right).trans card_biUnion_le)).trans ?_
    simp only [Nat.cast_sum,card_product,Nat.cast_mul]
    refine hnF.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
    change B+1 ≤ _
    linarith only [hB]
  let O := S.filter fun x => 512*r ≤ ε * ‖Z x - c‖
  let I := S.filter fun y => ‖Z y - c‖ ≤ r
  have hexc (q) (hq : q ∈ allComparisons z)
      (hx : (q.1.1,q.2.1) ∈ (O ×ˢ I) \ (∅ : Finset (Y × Y)))
      (hy : (q.1.2,q.2.2) ∈ (O ×ˢ I) \ (∅ : Finset (Y × Y))) : q ∈ U ∪ V := by
    rcases homit q hq with hh|⟨g,hp,hq'⟩
    · exact mem_union_left _ hh
    obtain ⟨ho,hi⟩ := mem_product.mp (mem_sdiff.mp hx).1
    obtain ⟨ho',hi'⟩ := mem_product.mp (mem_sdiff.mp hy).1
    obtain ⟨h₁,h₁'⟩ := mem_filter.mp ho
    obtain ⟨h₂,h₂'⟩ := mem_filter.mp hi
    obtain ⟨h₃,h₃'⟩ := mem_filter.mp ho'
    obtain ⟨h₄,h₄'⟩ := mem_filter.mp hi'
    refine mem_union_right _ (mem_inter.mpr ⟨hq, mem_biUnion.mpr ⟨g,mem_univ _,
      mem_product.mpr ⟨mem_filter.mpr ⟨mem_inter.mpr ⟨hp,mem_product.mpr ⟨h₁,h₃⟩⟩,?_⟩,
        mem_inter.mpr ⟨hq',mem_product.mpr ⟨h₂,h₄⟩⟩⟩⟩⟩)
    exact Complex.norm_ratio_sub_le_of_separated hr he he' h₁' h₂' h₃' h₄'
      (by rw [ha g _ hp,ha g _ hq',add_sub_add_right_eq_sub,mul_sub])
  have hcost := popular_pair_count hz hn (by rw [←hL]; exact hd)
    (P := univ) (B := O ×ˢ I) (D := ∅) (U := U) (V := V)
    (a := 0) (A := A*L^(3/20:ℝ)) (C := B)
    (by rw [univ_product_univ]; exact subset_univ _)
    (fun _ hq => (mem_allComparisons hz).mp (mem_inter.mp hq).1)
    hexc (by simp) hU hv
  rw [card_product,Nat.cast_mul,←hL] at hcost
  refine hcost.trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
  have hl : 0 < L := by rw [hL]; exact log_pos (by linarith only [hn])
  change _ ≤ (A+1+√(A+(8*B+1)))/_
  linarith only [(hb hn' hL).1, show 0 ≤ A/L^(3/20:ℝ) by positivity]

end PriceEntropy
