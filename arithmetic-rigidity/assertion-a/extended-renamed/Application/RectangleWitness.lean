module

public import Application.InternalComparisons
import all Application.InternalComparisons
import Application.PopularPairCost
import Mathlib.Tactic.Positivity

/-! # A regular comparison between two sets in §7.4 -/

public section
open Finset Real Filter
namespace PriceEntropy

/-- Apply the width-test budget to the rectangle of segments directed
from `S` to `T`. Both segments of the resulting comparison run from
`S` to `T`, so each match stays within a single specified set. No
disjointness or symmetry of the exceptions is required. -/
theorem eventually_rectangle_witness {A : ℝ} (hA : 0 ≤ A) :
    ∀ᶠ L : ℝ in atTop, ∀ {Y : Type*} [Fintype Y] [DecidableEq Y]
      (z : Y → ℂ) (P S T : Finset Y)
      (D : Finset (Y × Y)) (U : Finset ((Y × Y) × (Y × Y))),
      let n := (Fintype.card Y : ℝ)
      L = log (2*n) → 2 ≤ n → Function.Injective z →
      ((segmentLengths z).card:ℝ) ≤ n/(L^(9/20:ℝ)) → S ⊆ P → T ⊆ P →
      n/L^(3/100:ℝ) ≤ S.card → n/L^(3/100:ℝ) ≤ T.card →
      (D.card:ℝ) ≤ n^2/L^(2/25:ℝ) → (U.card:ℝ) ≤ A*L^(4/25:ℝ)*n^3 →
      ∃ q ∈ regularComparisons z P D U, q.1 ∈ S ×ˢ S ∧ q.2 ∈ T ×ˢ T := by
  filter_upwards [eventually_internal_budget hA (p := 2/25) (q := 3/50) le_rfl (by norm_num),
    eventually_ge_atTop (1:ℝ)] with L hb hl
  intro Y _ _ z P S T D U n hL hn hz hd hS hT hs ht hD hU
  have hrect : S ×ˢ T ⊆ P ×ˢ P := product_subset_product hS hT
  by_contra hnone
  have he (q) (hq : q ∈ allComparisons z)
      (hx : (q.1.1,q.2.1) ∈ (S ×ˢ T) \ D) (hy : (q.1.2,q.2.2) ∈ (S ×ˢ T) \ D) :
      q ∈ U ∪ ∅ := by
    by_cases hu : q ∈ U
    · exact mem_union_left _ hu
    have hreg : q ∈ regularComparisons z P D U := mem_filter.mpr
      ⟨hq,sdiff_le_sdiff_right hrect hx,sdiff_le_sdiff_right hrect hy,hu⟩
    obtain ⟨hx₁,hx₂⟩ := mem_product.mp (mem_sdiff.mp hx).1
    obtain ⟨hy₁,hy₂⟩ := mem_product.mp (mem_sdiff.mp hy).1
    exact (hnone ⟨q,hreg,mem_product.mpr ⟨hx₁,hy₁⟩,mem_product.mpr ⟨hx₂,hy₂⟩⟩).elim
  have hcount := popular_pair_count hz hn (by rw [← hL]; exact hd)
    hrect (by simp) he (a := 1/L^(2/25:ℝ)) (C := 0)
    (by rw [div_mul_eq_mul_div,one_mul]; exact hD) hU (by simp)
  rw [← hL,mul_zero,zero_add,card_product,Nat.cast_mul] at hcount
  have hn' := zero_lt_two.trans_le hn
  apply (hcount.trans_lt (mul_lt_mul_of_pos_right (hb hL hn) (pow_pos hn' 2))).not_ge
  rw [div_mul_eq_mul_div,one_mul,show (3/50:ℝ) = 3/100+3/100 by norm_num,
    Real.rpow_add (zero_lt_one.trans_le hl),sq,← div_mul_div_comm]
  exact mul_le_mul hs ht (by positivity) (Nat.cast_nonneg _)

end PriceEntropy
