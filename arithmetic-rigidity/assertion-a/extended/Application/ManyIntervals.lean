module

public import Application.GridProjection
public import Application.IntervalEscape
public import Application.ProbabilityInternal
import Application.MatchedRefinement
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-!
# The many-interval projection obstruction of §8.4

The assumed real row has a scaled extension expressed on the original
diagonal coordinates. No bound on the coefficients of that extension
is imposed. The grid must control the four-point error on its orbit
of words. The mass hypothesis is on the earlier comparison event.
-/

public section
open Finset Filter Real
open scoped Pointwise
namespace PriceEntropy

set_option maxHeartbeats 2100000 in
/-- Derive (8.4) for one row from single-slab control. Under the
grid hypotheses only the in-order motion of each earlier retained
comparison is needed, even after extracting the smaller point set. -/
theorem eventually_many_intervals {C : ℝ} (hc : 0 ≤ C) :
    ∀ᶠ L : ℝ in atTop, ∀ {Y ι Λ : Type*} [Fintype Y] [DecidableEq Y]
      [Fintype ι] [AddCommGroup Λ] [DecidableEq Λ]
      (z : Y → ℂ) (V : ι → Y → ℂ) (P E : Finset Y) (l : Y → Λ)
      (Q : Finset ((Y × Y) × (Y × Y))),
      let n := (Fintype.card Y:ℝ)
      let W := log L
      let h := W^100
      let J := middleMotions z (exp (L^(3/20:ℝ)))
      ∀ (r : ι → ↥J → ℂ) (G : Finset ↥J),
      let u := fun j : ↥G => fun i => r i j.val
      let Z := fun x i => V i x
      let X := E.image l
      L = log (2*n) → 2 ≤ n → Function.Injective z → RichMotionBound z C →
      ((segmentLengths z).card:ℝ) ≤ n/(L^(9/20:ℝ)) →
      1 ≤ Fintype.card ι → (Fintype.card ι:ℝ) ≤ W^10 →
      CommonCoordinates z L J V r P → E ⊆ P → 3*n ≤ 4*(E.card:ℝ) →
      Q ⊆ allComparisons z → 1 - ∑ q ∈ Q, uniformSegmentWeight z q ≤ 14/L^(1/200:ℝ) →
      (∀ q ∈ Q, ∃ j ∈ G, j.val = directMotion z q) →
      (∀ j ∈ G, ∀ i, |log ‖r i j‖| ≤ 2071*W^3) →
      ((X-X).card:ℝ) ≤ exp h*X.card →
      (X.card:ℝ) ≤ exp (L^(3/20:ℝ)) →
      (∀ i ∈ X, ((E.filter fun y => l y = i).card:ℝ)*X.card ≤ n*exp (h/100)) →
      (∀ j ∈ G, ∀ i ∈ X,
        ((((directMatches z j.val.1 j.val.2 ∩ (E ×ˢ E)).image fun p =>
          (l p.1,l p.2)).filter fun v => v.1 = i).card:ℝ) ≤ exp (h/100)) →
      ∀ (f : Y → ℝ) (a : ι → ℂ) (b : ℂ),
      (∀ c : ℝ, ((E.filter fun x => |f x-c| ≤ exp (-(W^400))).card:ℝ)
        ≤ n*exp (-(W^200))) →
      (∀ x ∈ E, a ⬝ᵥ Z x = (exp (W^5000):ℂ) * (f x:ℂ) + b) →
      (∀ w ∈ diagonalWords u (Fintype.card ι),
        let g := fun x => (a*w) ⬝ᵥ Z x
        ∀ x ∈ E, ∀ y ∈ E, ∀ s ∈ E, ∀ t ∈ E, l x-l s = l y-l t →
          ‖(g x-g s)-(g y-g t)‖ ≤ 4) →
      ∀ U : Finset ℝ, (U.card:ℝ) ≤ exp (W^4000) →
        ∃ x ∈ E, ∀ t ∈ U, exp (-(W^5000))/2 < |f x-t| := by
  classical
  filter_upwards [eventually_interval_scales, eventually_internal_of_probability,
    eventually_matched_source_refinement hc, eventually_ge_atTop (1:ℝ)]
    with L hsc hint href hl
  intro Y ι Λ _ _ _ _ _ z V P E l Q n W h J r G u Z X hL hn hz hg hd hm hcount
    hco he hsize hQ hprob hcov hlog hdiff hX hpop hdeg f a b hslab hrow herr
  obtain ⟨G',hG',B,hB,hmatch,hret⟩ :=
    href z E E l G hL hn hz hg (Subset.refl _) hX hpop hdeg
  let M := fun j : ↥G' => directMatches z j.val.val.1 j.val.val.2
  let u' := fun j : ↥G' => fun i => r i j.val
  let U := allComparisons z \ Q
  have hU : (∑ q ∈ U, uniformSegmentWeight z q) ≤ 14/L^(1/200:ℝ) := by
    unfold U
    rw [sum_sdiff_eq_sub hQ,sum_uniformSegmentWeight z hn]
    exact hprob
  have htest := hint z E M U B hL hn hz hd hU hB (by
    intro q hq hx hy hu hb
    have hq' : q ∈ Q := Classical.byContradiction fun h => hu (mem_sdiff.mpr ⟨hq,h⟩)
    obtain ⟨j,hj,hj'⟩ := hcov q hq'
    have hj₀ := hret q hq (mem_product.mpr ⟨(mem_product.mp hx).1,(mem_product.mp hy).1⟩)
      hb j hj hj'
    refine ⟨⟨j,hj₀⟩,?_⟩
    have hm' := (directMotion_spec hz ((mem_allComparisons hz).mp hq)).2
    rw [← hj'] at hm'
    exact hm')
  have hn' := zero_lt_two.trans_le hn
  have hl' := zero_lt_one.trans_le hl
  obtain ⟨hh,hH,hdh,hH₁,hlog',hlo,hhi,hdia,hw,hw',hw'',hsmall⟩ := hsc hcount
  have hcut := hsmall n hn'.le
  let H₁ := W^4021
  let loss := 14*n/L^(1/400:ℝ)
  have hsize' : n/2 + (Fintype.card ι:ℝ)^2*loss ≤ E.card := by
    unfold loss
    linarith only [hcut,hsize]
  have hu (j : ↥G') (i : ι) : ‖u' j i‖ ≤ exp H₁ :=
    le_exp_of_log_le ((abs_le.mp (hlog _ (hG' j.property) i)).2.trans hlog')
  have ha (j : ↥G') : ∃ t : ι → ℂ, ∀ p ∈ M j, Z p.2 = u' j*Z p.1+t := by
    choose t ht using fun i => hco.action i j.val
    exact ⟨t,fun p hp => funext (fun i => ht i p hp)⟩
  have hs (i : ι) (d : ℂ) (hne : d ≠ 0) :
      (∑ j with ‖u' j i/d-1‖ ≤ exp (-1035*H₁), ((M j ∩ (E ×ˢ E)).card:ℝ)^2)
        ≤ n^3*exp (-100*H₁) := by
    refine le_trans ?_ (hco.slopes i E he H₁ hlo hhi d hne)
    rw [sum_filter,sum_filter]
    let v := fun j : ↥J => if ‖r i j/d-1‖ ≤ exp (-1035*H₁) then
      ((directMatches z j.val.1 j.val.2 ∩ (E ×ˢ E)).card:ℝ)^2 else 0
    exact (sum_coe_sort G' v).trans_le (sum_le_sum_of_subset_of_nonneg (subset_univ _)
      (fun j _ _ => by unfold v; split <;> positivity))
  refine interval_escape_of_diameter E f (fun x => a ⬝ᵥ Z x) b hn' hsize hrow hslab hw hw' hw'' ?_
  intro c hmass
  obtain ⟨S,hS,hsizeS,hdiam⟩ :=
    matched_projection_diameter E l Z M u' a hm hh hH hdh hH₁
      (by unfold loss; positivity) hn' hsize' hu ha hs htest hdiff
      (fun i hi => (hpop i hi).trans (mul_le_mul_of_nonneg_left
        (exp_le_exp.mpr (by linarith only [hh] : h/100 ≤ h)) hn'.le))
      (fun j => hmatch j.val j.property)
      (fun w hw₀ => herr w (diagonalWords_comp_subset u
        (fun j : ↥G' => (⟨j.val,hG' j.property⟩ : ↥G)) _ hw₀)) c hmass
  exact ⟨S,hS,by linarith only [hsizeS,hsize'],fun x hx y hy =>
    (hdiam x hx y hy).trans (exp_le_exp.mpr hdia)⟩

end PriceEntropy
