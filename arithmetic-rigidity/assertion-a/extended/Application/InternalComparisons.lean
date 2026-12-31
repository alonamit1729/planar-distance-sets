module

public import Application.RegularFamily
import Application.PopularPairCost
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Internal comparison counts for the projection diameter argument in §7.2 -/

public section
open Finset Real Filter
namespace PriceEntropy

private theorem eventually_internal_budget {A p q : ℝ} (hA : 0 ≤ A) (hp : p ≤ 2/25)
    (he : 1/50+q=p) :
    ∀ᶠ L : ℝ in atTop, ∀ {n : ℝ}, L = log (2*n) → 2 ≤ n →
      1/L^p + 1/n + √((A*L^(4/25:ℝ)+1)/(L^(9/20:ℝ))) < 1/L^q := by
  filter_upwards [eventually_ge_atTop (1:ℝ),
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/50)).eventually
      (eventually_gt_atTop (5+A))] with L hL ht
  intro n hlog hn
  have hl := zero_lt_one.trans_le hL
  have hn₀ := zero_lt_two.trans_le hn
  have hd : 1/n ≤ 2/L^p := by
    rw [div_le_div_iff₀ hn₀ (by positivity),one_mul]
    exact (rpow_le_self_of_one_le hL (by linarith only [hp])).trans
      (hlog.trans_le (log_le_self (by positivity)))
  have hs : √((A*L^(4/25:ℝ)+1)/(L^(9/20:ℝ))) ≤ 1/L^p := by
    have hh : A*L^(4/25:ℝ)+1 ≤ L^(1/50:ℝ)*L^(4/25:ℝ) := by
      refine le_trans ?_ (mul_le_mul_of_nonneg_right
        (show A+1 ≤ L^(1/50:ℝ) by linarith only [ht]) (by positivity))
      rw [add_mul,one_mul]
      exact add_le_add le_rfl (one_le_rpow hL (by norm_num))
    refine sqrt_le_iff.mpr ⟨by positivity,?_⟩
    rw [div_pow,one_pow,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
    apply (mul_le_mul_of_nonneg_right hh (sq_nonneg _)).trans
    rw [← rpow_mul_natCast hl.le,← rpow_add hl,← rpow_add hl]
    exact rpow_le_rpow_of_exponent_le hL (by norm_num; linarith only [hp])
  calc
    _ ≤ 4/L^p := by
      conv_rhs => rw [show (4:ℝ) = 1+2+1 by norm_num,add_div,add_div]
      exact add_le_add (add_le_add le_rfl hd) hs
    _ < _ := by
      rw [div_lt_div_iff₀ (by positivity) (by positivity),one_mul]
      refine (mul_lt_mul_of_pos_right (show 4 < L^(1/50:ℝ) by linarith only [ht,hA])
        (by positivity : 0 < L^q)).trans_eq ?_
      rw [← rpow_add hl]
      rw [he]

/-- Every sufficiently large set of directed segments has more than
`n³` internal comparisons realized by the retained motions. Both the
irregular segments and the comparison exceptions may be fixed before
the set of segments is chosen. Multiplicities of realizations do not count. -/
theorem eventually_internal_comparisons {A : ℝ} (hA : 0 ≤ A) :
    ∀ᶠ L : ℝ in atTop, ∀ {Y γ : Type*} [Fintype Y] [DecidableEq Y] [Fintype γ]
      (z : Y → ℂ) (E : Finset Y) (M : γ → Finset (Y × Y))
      (D : Finset (Y × Y)) (U : Finset ((Y × Y) × (Y × Y))),
      let n : ℝ := Fintype.card Y
      L = log (2*n) → 2 ≤ n → Function.Injective z →
      ((segmentLengths z).card : ℝ) ≤ n/(L^(9/20:ℝ)) →
      (D.card : ℝ) ≤ n^2/L^(1/20:ℝ) → (U.card : ℝ) ≤ A*L^(4/25:ℝ)*n^3 →
      (∀ q ∈ regularComparisons z E D U, ∃ j, q.1 ∈ M j ∧ q.2 ∈ M j) →
      ∀ T ⊆ E ×ˢ E, (2*n/L^(3/100:ℝ))*n/2 ≤ (T.card : ℝ) → n^3 <
        (((univ.biUnion fun j => M j ×ˢ M j).filter fun q =>
          (q.1.1,q.2.1) ∈ T ∧ (q.1.2,q.2.2) ∈ T).card : ℝ) := by
  filter_upwards [eventually_internal_budget hA (p:=1/20) (q:=3/100) (by norm_num) (by norm_num)] with L hb
  intro Y γ _ _ _ z E M D U n hL hn hz hd hD hU hm T hT hbig
  let Q := (univ.biUnion fun j => M j ×ˢ M j).filter fun q =>
    (q.1.1,q.2.1) ∈ T ∧ (q.1.2,q.2.2) ∈ T
  let V := allComparisons z ∩ Q
  by_contra! hsmall
  have hV : (V.card : ℝ) ≤ (8*(0:ℝ)+1)*n^3 := by
    rw [mul_zero,zero_add,one_mul]
    exact (Nat.cast_le.mpr (card_le_card inter_subset_right)).trans hsmall
  have hexc (q) (hq : q ∈ allComparisons z)
      (hx : (q.1.1,q.2.1) ∈ T \ D) (hy : (q.1.2,q.2.2) ∈ T \ D) : q ∈ U ∪ V := by
    by_cases hu : q ∈ U
    · exact mem_union_left _ hu
    obtain ⟨hx,hx'⟩ := mem_sdiff.mp hx
    obtain ⟨hy,hy'⟩ := mem_sdiff.mp hy
    obtain ⟨j,hp,hp'⟩ := hm q (mem_filter.mpr ⟨hq,mem_sdiff.mpr ⟨hT hx,hx'⟩,
      mem_sdiff.mpr ⟨hT hy,hy'⟩,hu⟩)
    exact mem_union_right _ (mem_inter.mpr ⟨hq,mem_filter.mpr
      ⟨mem_biUnion.mpr ⟨j,mem_univ _,mem_product.mpr ⟨hp,hp'⟩⟩,hx,hy⟩⟩)
  have hcount := popular_pair_count hz hn (by rw [← hL]; exact hd)
    hT (fun _ hq => (mem_allComparisons hz).mp (mem_inter.mp hq).1)
    hexc (a := 1/L^(1/20:ℝ)) (by rw [div_mul_eq_mul_div,one_mul]; exact hD) hU hV
  rw [← hL,mul_zero,zero_add] at hcount
  have hn₀ := zero_lt_two.trans_le hn
  apply hbig.not_gt
  exact hcount.trans_lt ((mul_lt_mul_of_pos_right (hb hL hn) (pow_pos hn₀ 2)).trans_eq (by ring))

/-- The smaller square of the width test in §7.4 still supports a
comparison after both a segment deletion and two comparison deletions. -/
theorem eventually_width_witness {A : ℝ} (hA : 0 ≤ A) :
    ∀ᶠ L : ℝ in atTop, ∀ {Y : Type*} [Fintype Y] [DecidableEq Y]
      (z : Y → ℂ) (S : Finset Y) (D : Finset (Y × Y)) (U B : Finset ((Y × Y) × (Y × Y))),
      let n : ℝ := Fintype.card Y
      L = log (2*n) → 2 ≤ n → Function.Injective z →
      ((segmentLengths z).card : ℝ) ≤ n/(L^(9/20:ℝ)) → n/L^(3/100:ℝ) ≤ S.card →
      (D.card : ℝ) ≤ n^2/L^(2/25:ℝ) → (U.card : ℝ) ≤ A*L^(4/25:ℝ)*n^3 →
      (B.card : ℝ) ≤ n^3 → ∃ q ∈ regularComparisons z S D U, q ∉ B := by
  filter_upwards [eventually_internal_budget hA (p:=2/25) (q:=3/50) le_rfl (by norm_num),
    eventually_ge_atTop (1:ℝ)] with L hb hl
  intro Y _ _ z S D U B n hL hn hz hd hs hD hU hB
  by_contra! h
  let V := allComparisons z ∩ B
  have hv : (V.card : ℝ) ≤ (8*(0:ℝ)+1)*n^3 := by
    rw [mul_zero,zero_add,one_mul]
    exact (Nat.cast_le.mpr (card_le_card inter_subset_right)).trans hB
  have ht := popular_pair_count hz hn (by rw [← hL]; exact hd)
    (Subset.refl (S ×ˢ S)) (fun _ hq => (mem_allComparisons hz).mp (mem_inter.mp hq).1)
    (D:=D) (fun q hq hx hy => by
      by_cases hu : q ∈ U
      · exact mem_union_left _ hu
      exact mem_union_right _ (mem_inter.mpr ⟨hq,h q (mem_filter.mpr ⟨hq,hx,hy,hu⟩)⟩))
    (a := 1/L^(2/25:ℝ)) (by rw [div_mul_eq_mul_div,one_mul]; exact hD) hU hv
  rw [← hL,mul_zero,zero_add,card_product,Nat.cast_mul] at ht
  have hn' := zero_lt_two.trans_le hn
  apply ((ht.trans_lt (mul_lt_mul_of_pos_right (hb hL hn) (pow_pos hn' 2)))).not_ge
  rw [div_mul_eq_mul_div,one_mul,show (3/50:ℝ) = 3/100+3/100 by norm_num,
    Real.rpow_add (zero_lt_one.trans_le hl),sq, ← div_mul_div_comm]
  exact mul_self_le_mul_self (by positivity) hs

end PriceEntropy
