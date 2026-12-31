module

public import Application.RegularFamily
public import Application.MatchedProjection
import Application.InternalComparisons
import Application.ProjectionParameters
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Loss and diameter at the §7.2 parameters

The reference coordinate data can be retained on a larger set `P`.
One needs an actual label map on the current set `E` and coverage by
the current family `G`. No separation of the embedded slopes, no
coefficient bound on the row and no determinant hypothesis occur.
-/

public section
open Finset Filter Real
open scoped Pointwise
namespace PriceEntropy

set_option maxHeartbeats 800000 in
/-- A projection concentrated on a unit disk has diameter at most
`exp(W^300)` after discarding at most `n/L^0.02` points. Here `m` is
the choice of active coordinates among the original list. Error on
equal label differences is tested directly, with no corner convention.
The two loss budgets allow later steps to discard additional motions. -/
theorem eventually_projection_diameter {A : ℝ} (hA : 0 ≤ A) :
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
      (∀ i ∈ E.image l, ((E.filter fun y => l y = i).card:ℝ)*(E.image l).card ≤ n*exp h) →
      (∀ j, ((E.image l).card:ℝ) ≤ exp (5*h) *
        (((M j ∩ (E ×ˢ E)).image fun p => l p.1).card:ℝ)) →
      (∀ w ∈ diagonalWords u (Fintype.card τ),
        let f := fun x => (a*w) ⬝ᵥ Z x
        ∀ x ∈ E, ∀ y ∈ E, ∀ s ∈ E, ∀ t ∈ E, l x-l s = l y-l t →
          ‖(f x-f s)-(f y-f t)‖ ≤ 4) →
      n*exp (-H) ≤ ((E.filter fun x => ‖a ⬝ᵥ Z x-c‖ ≤ 1).card:ℝ) →
      ∃ S ⊆ E, (E.card:ℝ)-S.card ≤ n/L^(1/50:ℝ) ∧
        ∀ x ∈ S, ∀ y ∈ S, ‖a ⬝ᵥ Z x - a ⬝ᵥ Z y‖ ≤ exp (W^300) := by
  filter_upwards [eventually_projection_parameters, eventually_internal_comparisons hA,
    eventually_ge_atTop (1:ℝ)] with L hpar hint hl
  intro Y ι τ Λ _ _ _ _ _ _ z V P E l m a c D U n W h H J r G u Z M hL hn hz hd
    hd₁ hd₂ hcount hco hE hsize hD hU hcov hlog hdiff hpop hmatch herr hmass
  have hn' := zero_lt_two.trans_le hn
  have hl' := zero_lt_one.trans_le hl
  let H₁ := 1000*(Fintype.card ι:ℝ)^2*H
  let b := 2*n/L^(3/100:ℝ)
  obtain ⟨hh,hH,hdh,hH₁,hlog',hlo,hhi,hdia,hpair,hnum⟩ := hpar hd₁ hd₂ hcount
  obtain ⟨hcut,hcut'⟩ := hnum n hn'.le
  have hsize' : n/2 + (Fintype.card τ:ℝ)^2*b ≤ E.card := by
    linarith only [hcut,hcut',hsize]
  have hD' : (D.card:ℝ) ≤ n^2/L^(1/20:ℝ) := by
    refine hD.trans ?_
    rw [mul_right_comm]
    exact (mul_le_mul_of_nonneg_right hpair (sq_nonneg n)).trans_eq (by ring)
  have hm := hint z E M D U hL hn hz hd hD' hU (by
    intro q hq
    obtain ⟨j,hj,eq⟩ := hcov q hq
    refine ⟨⟨j,hj⟩,?_⟩
    have hp := (directMotion_spec hz ((mem_allComparisons hz).mp (mem_filter.mp hq).1)).2
    rw [← eq] at hp
    exact hp)
  have hu (j : ↥G) (i : τ) : ‖u j i‖ ≤ exp H₁ :=
    le_exp_of_log_le ((abs_le.mp (hlog _ j.property (m i))).2.trans hlog')
  have ha (j : ↥G) : ∃ t : τ → ℂ, ∀ p ∈ M j, Z p.2 = u j*Z p.1+t := by
    choose t ht using fun i => hco.action (m i) j.val
    exact ⟨t,fun p hp => funext (fun i => ht i p hp)⟩
  have hs (i : τ) (d : ℂ) (hne : d ≠ 0) :
      (∑ j with ‖u j i/d-1‖ ≤ exp (-1035*H₁), ((M j ∩ (E ×ˢ E)).card:ℝ)^2)
        ≤ n^3*exp (-100*H₁) := by
    refine le_trans ?_ (hco.slopes (m i) E hE H₁ hlo hhi d hne)
    rw [sum_filter,sum_filter]
    let f := fun j : ↥J => if ‖r (m i) j/d-1‖ ≤ exp (-1035*H₁) then
      ((directMatches z j.val.1 j.val.2 ∩ (E ×ˢ E)).card:ℝ)^2 else 0
    exact (sum_coe_sort G f).trans_le (sum_le_sum_of_subset_of_nonneg (subset_univ _)
      (fun j _ _ => by unfold f; split <;> positivity))
  obtain ⟨S,hS,hsizeS,hdiam⟩ := matched_projection_diameter E l Z M u a hd₁ hh hH hdh hH₁
    (by unfold b; positivity) hn' hsize' hu ha hs hm hdiff hpop hmatch herr c hmass
  exact ⟨S,hS,hsizeS.trans hcut,fun x hx y hy => (hdiam x hx y hy).trans (exp_le_exp.mpr hdia)⟩

end PriceEntropy
