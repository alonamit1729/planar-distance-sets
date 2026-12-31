module

public import Application.ProjectionDiameter
public import Application.TwoRichQuadricBound
import Application.MatchedRefinement
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! # From forward degree on a grid to the diameter conclusion of §7.2 -/
public section
open Finset Filter Real
open scoped Pointwise
namespace PriceEntropy

set_option maxHeartbeats 800000 in
/-- The source-cell lower bound can be dropped. A forward degree bound,
a population cap, a bound on grid size and the two spatial incidence
estimates suffice to recover it after discarding a controlled set of
comparisons. The word estimates on the original family restrict to
the new family. -/
theorem eventually_grid_projection {A B D₀ : ℝ} (hA : 0 ≤ A) (hB : 1 ≤ B)
    (hSS : SpatialBound B) (hTwo : SpatialTwoRichBound D₀) :
    ∀ᶠ L : ℝ in atTop, ∀ {Y ι τ Λ : Type*}
      [Fintype Y] [DecidableEq Y] [Fintype ι] [Fintype τ] [AddCommGroup Λ] [DecidableEq Λ]
      (z : Y → ℂ) (V : ι → Y → ℂ) (P E : Finset Y) (l : Y → Λ)
      (m : τ → ι) (a : τ → ℂ) (c : ℂ)
      (D : Finset (Y × Y)) (U : Finset ((Y × Y) × (Y × Y))),
      let n := (Fintype.card Y:ℝ)
      let W := log L
      let h := W^100
      let H := W^200
      let J := middleMotions z (exp (L^(3/20:ℝ)))
      ∀ (r : ι → ↥J → ℂ) (G : Finset ↥J),
      let u := fun j : ↥G => fun i => r (m i) j.val
      let Z := fun x i => V (m i) x
      let M := fun j : ↥G => directMatches z j.val.val.1 j.val.val.2
      L = log (2*n) → 2 ≤ n → Function.Injective z →
      ((segmentLengths z).card:ℝ) ≤ n/(L^(9/20:ℝ)) →
      1 ≤ Fintype.card τ → Fintype.card τ ≤ Fintype.card ι → (Fintype.card ι:ℝ) ≤ W^10 →
      CommonCoordinates z L J V r P → E ⊆ P → 3*n ≤ 4*(E.card:ℝ) →
      (D.card:ℝ) ≤ Fintype.card ι * n^2 * exp (-W^3) →
      (U.card:ℝ) ≤ A * L^(4/25:ℝ) * n^3 →
      (∀ q ∈ regularComparisons z E D U, ∃ j ∈ G, j.val = directMotion z q) →
      (∀ j ∈ G, ∀ i, |log ‖r i j‖| ≤ 2071*W^3) →
      ((E.image l - E.image l).card:ℝ) ≤ exp h*(E.image l).card →
      ((E.image l).card:ℝ) ≤ exp (L^(3/20:ℝ)) →
      (∀ i ∈ E.image l, ((E.filter fun y => l y = i).card:ℝ)*(E.image l).card ≤ n*exp (h/100)) →
      (∀ j, ∀ i ∈ E.image l,
        ((((M j ∩ (E ×ˢ E)).image fun p => (l p.1,l p.2)).filter
          fun v => v.1 = i).card:ℝ) ≤ exp (h/100)) →
      (∀ w ∈ diagonalWords u (Fintype.card τ),
        let f := fun x => (a*w) ⬝ᵥ Z x
        ∀ x ∈ E, ∀ y ∈ E, ∀ s ∈ E, ∀ t ∈ E, l x-l s = l y-l t →
          ‖(f x-f s)-(f y-f t)‖ ≤ 4) →
      n*exp (-H) ≤ ((E.filter fun x => ‖a ⬝ᵥ Z x-c‖ ≤ 1).card:ℝ) →
      ∃ S ⊆ E, (E.card:ℝ)-S.card ≤ n/L^(1/50:ℝ) ∧
        ∀ x ∈ S, ∀ y ∈ S, ‖a ⬝ᵥ Z x - a ⬝ᵥ Z y‖ ≤ exp (W^300) := by
  let C := max (D₀+1) 1 * (8*B)^2
  have hC : 0 ≤ C := mul_nonneg (zero_le_one.trans (le_max_right _ _)) (sq_nonneg _)
  filter_upwards [eventually_projection_diameter (A:=A+1) (by positivity),
    eventually_matched_source_refinement hC, eventually_ge_atTop (1:ℝ)] with L hproj href hl
  intro Y ι τ Λ _ _ _ _ _ _ z V P E l m a c D U n W h H J r G u Z M hL hn hz hd
    hd₁ hd₂ hcount hco hE hsize hD hU hcov hlog hdiff hX hpop hdeg herr hmass
  obtain ⟨G',hg,B',hB',hmatch,hret⟩ := href z E E l G hL hn hz
    (hTwo.richMotionBound hz hB hSS) (Subset.refl _) hX hpop (fun j hj => hdeg ⟨j,hj⟩)
  have hU' : ((U ∪ B').card:ℝ) ≤ (A+1)*L^(4/25:ℝ)*n^3 := by
    refine (Nat.cast_le.mpr (card_union_le U B')).trans ?_
    rw [Nat.cast_add,add_mul,one_mul,add_mul]
    exact add_le_add hU (hB'.trans (le_mul_of_one_le_left (by positivity)
      (one_le_rpow hl (by norm_num))))
  refine hproj z V P E l m a c D (U ∪ B') r G' hL hn hz hd hd₁ hd₂ hcount hco hE
    hsize hD hU' ?_ (fun j hj => hlog _ (hg hj)) hdiff ?_
    (fun j => hmatch j.val j.property) ?_ hmass
  · intro q hq
    obtain ⟨hc,h₁,h₂,he⟩ := mem_filter.mp hq
    obtain ⟨j,hj,ej⟩ := hcov q (mem_filter.mpr ⟨hc,h₁,h₂,fun h => he (mem_union_left _ h)⟩)
    exact ⟨j,hret q hc (mem_product.mpr ⟨(mem_product.mp (mem_sdiff.mp h₁).1).1,
      (mem_product.mp (mem_sdiff.mp h₂).1).1⟩) (fun h => he (mem_union_right _ h)) j hj ej,ej⟩
  · intro i hi
    have hh : 0 ≤ h := by unfold h; positivity
    exact (hpop i hi).trans (mul_le_mul_of_nonneg_left
      (exp_le_exp.mpr (by linarith only [hh] : h/100 ≤ h)) (by positivity))
  · intro w hw
    exact herr w (diagonalWords_comp_subset u (fun j : ↥G' => (⟨j.val,hg j.property⟩ : ↥G)) _ hw)

end PriceEntropy
