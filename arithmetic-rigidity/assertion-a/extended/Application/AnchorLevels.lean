module

public import Reusable.Combinatorics.AnchorSample
public import Reusable.Analysis.AnchorScale
public import Reusable.Combinatorics.MarkedLevels
public import Application.MarkedPartition
public import Application.PopularPairCost
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Sampling anchors in place of the hierarchy in §6.1

A sample of at most L anchors sees almost every segment from one end at
the correct dyadic distance, to within a constant factor. Throwing away
rare anchor levels costs a mixed moment, with only one marked match.
-/

public section
open Real Filter Finset AnchorScale
namespace PriceEntropy

/-- The list needed to discretize affine multipliers in §6.1.
The exceptional ordered pairs are charged only once. The conclusion uses
the weaker exponent 3/20 sufficient for the counting application. -/
theorem eventually_anchor_levels {C A : ℝ} (hC : 1 ≤ C) (hA : 0 ≤ A) :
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
      ∃ (H : Finset ℤ) (D : Finset (Y × Y)), ((scales H).card : ℝ) ≤ L^83 ∧
        (D.card : ℝ) ≤ (1+2*(A+1+√(A+(8*(10^6*C^3)+1)))) / L^(3/20:ℝ)*n^2 ∧
        ∀ x y, x ≠ y → (x,y) ∉ D → InLevels Z H x y := by
  let B := 10^6*C^3
  have hB : 0 ≤ B := by unfold B; have := zero_le_one.trans hC; positivity
  filter_upwards [eventually_ge_atTop (6:ℝ), MiddleGeometry.eventually_marked_mixed_moment C hC,
    eventually_popular_count_threshold hB hA] with L hl hm hb
  intro Y γ _ _ _ _ z Z M T u w Q U n hL hz hZ hd h ha hQ hQ' hcov hU
  have h1 : 1 ≤ L := by linarith only [hl]
  have hp := zero_lt_one.trans_le h1
  have hn : 2 ≤ n := h.size
  have hn' : 0 < n := by linarith only [hn]
  let : Nonempty Y := Fintype.card_pos_iff.mp (Nat.cast_pos.mp hn')
  let d := fun x y => ‖Z x - Z y‖
  obtain ⟨S,hs,hmiss⟩ := exists_anchor_sample d ⌊L⌋₊
  have hs' : (S.card : ℝ) ≤ L := (Nat.cast_le.mpr hs).trans (Nat.floor_le hp.le)
  obtain ⟨H,P,hH,hP,hV⟩ := exists_levels_of_marked_estimate
    (R := L^40) (b := 6) (B := 10^6*C^3*n^3/L^9)
    S (level Z) (fun a p => Witness Z a p.1 p.2) M Q (by positivity) hQ'
    (fun a _ b _ g _ hN hw => card_image_level_sub_le a b hZ (ha g) hN hw)
    (fun E N f hf hN hs => hm n M N T E f hL h hN hf (fun g => (hs g).trans (by decide)))
  let V := Q.filter fun q => (q.1.1,q.2.1) ∈ P ∧ (q.1.2,q.2.2) ∈ P
  have hv : (V.card : ℝ) ≤ (8*B+1)*n^3 := by
    have hpow := (pow_le_pow_left₀ (Nat.cast_nonneg _) hs' 2).trans
      (pow_le_pow_right₀ h1 (by decide : 2 ≤ 9))
    refine hV.trans (le_trans (b := B*n^3) ?_ ?_)
    · rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
      change (S.card : ℝ)^2 * (B*n^3) ≤ _
      rw [mul_comm (B*n^3)]
      exact mul_le_mul_of_nonneg_right hpow (by positivity)
    · exact mul_le_mul_of_nonneg_right (by linarith only [hB]) (by positivity)
  have hcost := popular_pair_count hz hn (by rw [← hL]; exact hd)
    (P := univ) (B := P) (D := ∅) (U := U) (V := V) (a := 0) (A := A*L^(3/20:ℝ)) (C := B)
    (by rw [univ_product_univ]; exact subset_univ _)
    (fun q hq => (mem_allComparisons hz).mp (hQ (mem_filter.mp hq).1))
    (fun q hq hx hy => by
      rcases mem_union.mp (hcov hq) with hh|hh
      · exact mem_union_right _ (mem_filter.mpr ⟨hh,(mem_sdiff.mp hx).1,(mem_sdiff.mp hy).1⟩)
      · exact mem_union_left _ hh)
    (by simp) hU hv
  let W := univ.filter fun p : Y × Y => ∀ a ∈ S, d p.1 p.2 < d p.1 a
  refine ⟨H,W ∪ P ∪ P.image Prod.swap,?_,?_,?_⟩
  · calc
      _ ≤ 6 * (H.card : ℝ)^2 := by exact_mod_cast card_scales_le H
      _ ≤ L*(L*L^40)^2 := mul_le_mul hl (pow_le_pow_left₀ (by positivity)
        (hH.trans (mul_le_mul_of_nonneg_right hs' (by positivity))) 2) (by positivity) hp.le
      _ = _ := by ring
  · have hw : ((⌊L⌋₊ : ℝ)+1) * W.card ≤ n^2 := by unfold n; exact_mod_cast hmiss
    have hw' : (W.card : ℝ) ≤ 1/L^(3/20:ℝ) * n^2 := by
      rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ (by positivity), mul_comm]
      have hr : L^(3/20:ℝ) ≤ L := by
        simpa using rpow_le_rpow_of_exponent_le h1 (by norm_num : (3/20:ℝ) ≤ 1)
      exact (mul_le_mul_of_nonneg_right (hr.trans (Nat.lt_floor_add_one L).le)
        (Nat.cast_nonneg _)).trans hw
    have hc : (P.card : ℝ) ≤ (A+1+√(A+(8*B+1))) / L^(3/20:ℝ) * n^2 := by
      rw [← hL] at hcost
      refine hcost.trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
      linarith only [(hb hn' hL).1, show 0 ≤ A/L^(3/20:ℝ) by positivity]
    have hi : (W ∪ P ∪ P.image Prod.swap).card ≤ W.card + P.card + P.card :=
      (card_union_le _ _).trans (Nat.add_le_add (card_union_le _ _) card_image_le)
    calc
      _ ≤ (W.card : ℝ) + P.card + P.card := by exact_mod_cast hi
      _ ≤ _ := (add_le_add (add_le_add hw' hc) hc).trans (by unfold B; exact le_of_eq (by ring))
  · intro x y hxy hD
    have ha' : ∃ a ∈ S, d x a ≤ d x y := by
      by_contra! hm'
      exact hD (mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨mem_univ _,hm'⟩)))
    obtain ⟨a,has,had⟩ := ha'
    refine ⟨a,?_⟩
    rcases witness_or_reverse (Z := Z) hxy had with hh|hh
    · left
      refine ⟨hh,?_⟩
      by_contra hr
      exact hD (mem_union_left _ (mem_union_right _ ((hP _).mpr ⟨a,has,hh,hr⟩)))
    · right
      refine ⟨hh,?_⟩
      by_contra hr
      exact hD (mem_union_right _ (mem_image.mpr ⟨(y,x),(hP _).mpr ⟨a,has,hh,hr⟩,rfl⟩))

end PriceEntropy
