module

public import Application.ComparisonEnds
import Application.RatioTest
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.NormNum

/-!
# Exceptional first matches for a prescribed ratio

The ratio test on actual middle motions controls every second match in the
retained set, including a repeated match. Its constant depends only on the
spatial incidence bound and is absorbed into the comparison budget.
-/

public section

open Finset Real Filter

namespace PriceEntropy

/-- A uniform concentration estimate for the multiplier excludes agreement
with a nonzero first-match label outside a small set of ordered pairs. -/
theorem eventually_ratio_exception {B : ℝ} (hB : 1 ≤ B) (hSS : SpatialBound B) :
    ∀ᶠ L : ℝ in atTop, ∀ {Y : Type*} [Fintype Y] [DecidableEq Y] (z : Y → ℂ) (P : Finset Y),
      let n := (Fintype.card Y : ℝ)
      let J := middleMotions z (exp (L^(3/20 : ℝ)))
      let M := fun j : ↥J => directMatches z j.val.1 j.val.2
      let F := fun j => M j ∩ (P ×ˢ P)
      let ε := exp (-1035 * (log L)^3)
      ∀ (u : ↥J → ℂ) (r : Y × Y → ℂ),
      L = log (2*n) → 2 ≤ n → Function.Injective z →
      (∀ c : ℂ, c ≠ 0 → (∑ j with ‖u j/c-1‖ ≤ ε, ((F j).card : ℝ)^2) ≤
        n^3 * exp (-100 * (log L)^3)) →
      ∃ U : Finset ((Y × Y) × (Y × Y)), (U.card : ℝ) ≤ L^(4/25 : ℝ) * n^3 ∧
        ∀ j, ∀ p ∈ F j, ∀ q ∈ F j, u j ≠ 0 → r p ≠ 0 →
          ‖r p - u j‖ ≤ ε/128 * ‖u j‖ → (p, q) ∈ U := by
  let C := (8 * B)^2
  have hC : 1 ≤ C := one_le_pow₀ (one_le_mul_of_one_le_of_one_le (by norm_num) hB)
  filter_upwards [eventually_ratio_test hC, eventually_ge_atTop (1 : ℝ),
    (tendsto_exp_atTop.comp (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 3/20))).eventually
      (eventually_ge_atTop (8 * B)),
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 4/25)).eventually
      (eventually_ge_atTop (10^6 * C^3 + 1))] with L ht hl hK hcost
  intro Y _ _ z P n J M F ε u r hL hn hz hs
  let T := univ.filter fun j : ↥J => j.val.1 = 1
  have hgeom : MiddleGeometry M T n (exp (L^(3/20 : ℝ))) C :=
    middleGeometry_of_planar (u := fun j : ↥J => j.val.1) (t := fun j => j.val.2)
      hz hn (fun j => (middleMotions_spec hz j).1) (fun _ _ he => Subtype.ext he)
      hK hB (fun j => (middleMotions_spec hz j).2.1)
      (fun j => (middleMotions_spec hz j).2.2) hSS
  have he : ε ≤ 1 := exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (pow_nonneg (log_nonneg hl) _))
  let N := fun j => (F j).filter fun p =>
    u j ≠ 0 ∧ r p ≠ 0 ∧ ‖r p - u j‖ ≤ ε/128 * ‖u j‖
  have hN := ht M F N T u r ε hL (exp_pos _) he hgeom (fun _ => inter_subset_left)
    (fun _ => filter_subset _ _) (fun _ _ hp => (mem_filter.mp hp).2) hs
  refine ⟨univ.biUnion (fun j => N j ×ˢ F j), ?_, ?_⟩
  · refine (Nat.cast_le.mpr card_biUnion_le).trans ?_
    simp only [Nat.cast_sum, card_product, Nat.cast_mul]
    exact hN.trans (mul_le_mul_of_nonneg_right hcost (pow_nonneg (Nat.cast_nonneg _) _))
  · intro j p hp q hq hu hr h
    exact mem_biUnion.mpr ⟨j, mem_univ _, mem_product.mpr
      ⟨mem_filter.mpr ⟨hp, hu, hr, h⟩, hq⟩⟩

end PriceEntropy
