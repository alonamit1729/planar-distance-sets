module

public import Application.PopularPairCost
import Reusable.Analysis.RoundedSlope
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Rounding four endpoints to test slopes in §6.4 -/
public section
open Finset Filter Real
namespace PriceEntropy

/-- When many pairs in the retained set are far apart, a fine cover of
the set must have large fourth power relative to the slope concentration
bound. The cover centers need not belong to the retained set. -/
theorem eventually_no_short_cover {A : ℝ} (hA : 0 ≤ A) :
    ∀ᶠ L : ℝ in atTop, ∀ {Y γ : Type*} [Fintype Y] [DecidableEq Y]
      [Fintype γ] (z Z : Y → ℂ) (M : γ → Finset (Y × Y))
      (u w : γ → ℂ) (U : Finset ((Y × Y) × (Y × Y))) (P W : Finset Y)
      (s r ε D : ℝ),
      let n := (Fintype.card Y : ℝ)
      let F := fun g => M g ∩ (P ×ˢ P)
      L = log (2*n) → 2 ≤ n → Function.Injective z →
      ((segmentLengths z).card : ℝ) ≤ n / (L^(9/20:ℝ)) →
      (∀ g, ∀ p ∈ M g, Z p.2 = u g * Z p.1 + w g) →
      (∀ q ∈ allComparisons z, q ∈ U ∨ ∃ g, q.1 ∈ M g ∧ q.2 ∈ M g) →
      (U.card : ℝ) ≤ A * L^(3/20:ℝ) * n^3 →
      0 < s → 0 < ε → ε ≤ 1 → 1000*r ≤ ε*s →
      n^2 ≤ 8 * (((P ×ˢ P).filter fun p => s ≤ ‖Z p.1-Z p.2‖).card:ℝ) →
      (∀ x ∈ P, ∃ y ∈ W, ‖Z x-Z y‖ ≤ 10*r) →
      0 ≤ D → (∀ c : ℂ, c ≠ 0 →
        (∑ g with ‖u g/c-1‖ ≤ ε, ((F g).card:ℝ)^2) ≤ D) →
      n^3 < (W.card:ℝ)^4 * D := by
  filter_upwards [eventually_popular_count_threshold (le_refl (0:ℝ)) hA,
    eventually_ge_atTop (1:ℝ)] with L hb hl
  intro Y γ _ _ _ z Z M u w U P W s r ε D n F hL hn hz hd ha homit hU
    hs he he' hr hfar hw hD hslope
  have hn' := zero_lt_two.trans_le hn
  have hl' := zero_lt_one.trans_le hl
  by_contra! hshort
  let f := fun q : (Y × Y) × (Y × Y) => (Z q.2.1 - Z q.2.2)/(Z q.1.1 - Z q.1.2)
  let R := (((W ×ˢ W) ×ˢ (W ×ˢ W)).image f).erase 0
  let J := fun c : ℂ => univ.filter fun g => ‖u g/c-1‖ ≤ ε
  let B := fun c => (J c).biUnion fun g => F g ×ˢ F g
  let V := allComparisons z ∩ R.biUnion B
  have hB (c) (hc : c ∈ R) : ((B c).card : ℝ) ≤ D := by
    refine (Nat.cast_le.mpr (card_biUnion_le (s := J c) (t := fun g => F g ×ˢ F g))).trans ?_
    simpa only [J,card_product,Nat.cast_sum,Nat.cast_mul,sq] using hslope c (mem_erase.mp hc).1
  have hV : (V.card : ℝ) ≤ (8*(0:ℝ)+1)*n^3 := by
    rw [mul_zero,zero_add,one_mul]
    refine (Nat.cast_le.mpr ((card_le_card inter_subset_right).trans card_biUnion_le)).trans ?_
    rw [Nat.cast_sum]
    refine (sum_le_card_nsmul _ _ D hB).trans ?_
    rw [nsmul_eq_mul]
    refine (mul_le_mul_of_nonneg_right ?_ hD).trans hshort
    have hR : R.card ≤ ((W ×ˢ W) ×ˢ (W ×ˢ W)).card :=
      (card_le_card (erase_subset _ _)).trans card_image_le
    rw [card_product,card_product] at hR
    rw [show (4:ℕ) = 2+2 by decide, pow_add,sq]
    exact_mod_cast hR
  let I := (P ×ˢ P).filter fun p => s ≤ ‖Z p.1-Z p.2‖
  have hexc (q) (hq : q ∈ allComparisons z)
      (h₁ : (q.1.1,q.2.1) ∈ I \ (∅ : Finset (Y × Y)))
      (h₂ : (q.1.2,q.2.2) ∈ I \ (∅ : Finset (Y × Y))) : q ∈ U ∪ V := by
    rcases homit q hq with hh|⟨g,hp,hq'⟩
    · exact mem_union_left _ hh
    obtain ⟨hxy,hxy'⟩ := mem_filter.mp (mem_sdiff.mp h₁).1
    obtain ⟨hzt,hzt'⟩ := mem_filter.mp (mem_sdiff.mp h₂).1
    obtain ⟨hx,hy⟩ := mem_product.mp hxy
    obtain ⟨hz',ht⟩ := mem_product.mp hzt
    obtain ⟨a,ha₁,ha₂⟩ := hw _ hx
    obtain ⟨b,hb₁,hb₂⟩ := hw _ hy
    obtain ⟨a',ha₁',ha₂'⟩ := hw _ hz'
    obtain ⟨b',hb₁',hb₂'⟩ := hw _ ht
    have hdiff : Z q.1.2-Z q.2.2 = u g*(Z q.1.1-Z q.2.1) := by
      rw [ha g _ hp,ha g _ hq',add_sub_add_right_eq_sub,mul_sub]
    obtain ⟨h0,hm⟩ := Complex.norm_div_rounded_slope_le hs he he' hr
      ha₂ hb₂ ha₂' hb₂' hxy' hzt' hdiff
    have hc : f ((a,b),(a',b')) ∈ R := mem_erase.mpr ⟨h0,
      mem_image_of_mem f (mem_product.mpr ⟨mem_product.mpr ⟨ha₁,hb₁⟩,
        mem_product.mpr ⟨ha₁',hb₁'⟩⟩)⟩
    exact mem_union_right _ (mem_inter.mpr ⟨hq,mem_biUnion.mpr ⟨_,hc,
      mem_biUnion.mpr ⟨g,mem_filter.mpr ⟨mem_univ _,hm⟩,mem_product.mpr
        ⟨mem_inter.mpr ⟨hp,mem_product.mpr ⟨hx,hz'⟩⟩,
          mem_inter.mpr ⟨hq',mem_product.mpr ⟨hy,ht⟩⟩⟩⟩⟩⟩)
  have hcost := popular_pair_count hz hn (by rw [←hL]; exact hd)
    (P := P) (B := I) (D := ∅) (U := U) (V := V) (a := 0) (A := A*L^(3/20:ℝ)) (C := 0)
    (filter_subset _ _) (fun _ hq => (mem_allComparisons hz).mp (mem_inter.mp hq).1)
    hexc (by simp) hU hV
  rw [←hL] at hcost
  have hi : (I.card : ℝ) ≤ 1/32*n^2 := by
    refine hcost.trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
    linarith only [(hb hn' hL).1,(hb hn' hL).2,show 0 ≤ A/L^(3/20:ℝ) by positivity]
  change n^2 ≤ 8 * (I.card:ℝ) at hfar
  linarith only [hi,hfar,sq_pos_of_pos hn']

end PriceEntropy
