module

public import Application.GridAndProjection
import Reusable.Analysis.EuclideanRechart
import Mathlib.Tactic.Choose

/-!
# Transporting the terminal grid argument through an expanding chart

The real form keeps its original conjugate coordinates and slab estimate.
The motions are given individually in the new coordinates. Their Euclidean
operators need only intertwine those old coordinates after pullback.
-/

public section
open Finset Filter Real
open scoped ComplexConjugate Pointwise
namespace PriceEntropy

set_option maxHeartbeats 1500000 in
/-- Transfer the real slab estimate and the complex direction tests through
an expanding change of coordinates. One subset of whole cells works for
both (8.3) and (8.4), for every choice of grid offset. -/
theorem eventually_scaled_grid {C : ℝ} (hc : 0 ≤ C) :
    ∀ᶠ L : ℝ in atTop, ∀ {Y ι : Type} {E : Type*} [Fintype Y] [DecidableEq Y]
      [Fintype ι] [DecidableEq ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
      (z : Y → ℂ) (V : ι → Y → ℂ) (P S : Finset Y) (w : Y → E)
      (F : E ≃L[ℝ] EuclideanSpace ℝ ι)
      (o : ι → ℝ) (T : ℝ)
      (Q : Finset ((Y × Y) × (Y × Y))),
      let n := (Fintype.card Y:ℝ)
      let W := log L
      let J := middleMotions z (exp (L^(3/20:ℝ)))
      ∀ (r : ι → ↥J → ℂ) (G : Finset ↥J),
      let Z := fun x i => V i x
      let l := fun x => gridIndex o (exp (-T)) (F (w x))
      L = log (2*n) → 2 ≤ n → Function.Injective z → RichMotionBound z C →
      ((segmentLengths z).card:ℝ) ≤ n/(L^(9/20:ℝ)) →
      1 ≤ Fintype.card ι → (Fintype.card ι:ℝ) ≤ W^10 →
      CommonCoordinates z L J V r P → S ⊆ P → n-S.card ≤ n/L^(1/100:ℝ) →
      Q ⊆ allComparisons z → 1 - ∑ q ∈ Q, uniformSegmentWeight z q ≤ 14/L^(1/200:ℝ) →
      (∀ q ∈ Q, (q.1.1,q.2.1) ∈ S ×ˢ S ∧ (q.1.2,q.2.2) ∈ S ×ˢ S) →
      (∀ q ∈ Q, ∃ j ∈ G, ∃ j' ∈ G, j.val = directMotion z q ∧
        j'.val = directMotion z ((q.1.1,q.2.2),(q.2.1,q.1.2)) ∧ ∀ i, r i j' = -r i j) →
      (∀ j ∈ G, ∀ i, |log ‖r i j‖| ≤ 2071*W^3) →
      W^5100 ≤ T → T ≤ L^(1/100:ℝ) → (∀ y ∈ S, ‖F (w y)‖ ≤ exp T) →
      ∀ (t : E →ₗ[ℝ] (ι → ℂ)) (d b : ι → ℂ),
      Function.Injective t → (∀ i, ∃ j, ∀ x, t x j = conj (t x i)) →
      (∀ x, t (w x) = d * Z x + b) → (∀ x, ‖x‖ ≤ ‖F x‖) →
      (∀ j ∈ G, ∃ M : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι,
        ‖M‖ ≤ exp (W^5) ∧ (∀ x, ‖x‖ ≤ exp (W^5)*‖M x‖) ∧
        (∀ x i, t (F.symm (M (F x))) i = r i j * t x i) ∧
        ∃ y, ∀ p ∈ directMatches z j.val.1 j.val.2 ∩ (S ×ˢ S),
          F (w p.2) = M (F (w p.1)) + y) →
      (∀ f : E →L[ℝ] ℝ, ‖f‖ = 1 → ∀ c : ℝ,
        ((S.filter fun x => |f (w x)-c| ≤ exp (-(W^400))).card:ℝ) ≤ n*exp (-(W^200))) →
      ∃ E ⊆ S, n-E.card ≤ (1+8*(1+√(14+2*√(8*C+1))))*(n/L^(1/400:ℝ)) ∧
        (∀ y ∈ S, l y ∈ E.image l → y ∈ E) ∧
        let X := E.image l
        ((X-X).card:ℝ) ≤ exp (W^100/100)*X.card ∧
        (X.card:ℝ) ≤ exp (L^(3/20:ℝ)) ∧
        (∀ i ∈ X, n ≤ exp (W^100/100)*((E.filter fun y => l y = i).card:ℝ)*X.card) ∧
        (∀ i ∈ X, ((E.filter fun y => l y = i).card:ℝ)*X.card ≤ n*exp (W^100/100)) ∧
        ∀ f : EuclideanSpace ℝ ι →L[ℝ] ℝ, ‖f‖ = 1 →
          ∀ U : Finset ℝ, (U.card:ℝ) ≤ exp (W^4000) →
            ∃ x ∈ E, ∀ t ∈ U, exp (-(W^5000))/2 < |f (F (w x))-t| := by
  filter_upwards [eventually_grid_and_projection hc] with L hgrid
  intro Y ι E _ _ _ _ _ _ z V P S w F o T Q n W J r G Z l hL hn hz hg hd hm hcount hco he
    hsize hQ hprob hends hcov hlog hlo hhi hv t d b hi hconj hw hF hact hslab
  choose M hM hinv hdiag hmoves using fun j : ↥G => hact j.val j.property
  let A := t.comp F.symm.toLinearEquiv.toLinearMap
  refine hgrid z V P S (fun x => F (w x)) o T Q r G hL hn hz hg hd hm hcount hco he
    hsize hQ hprob hends hcov hlog hlo hhi hv A d b M (hi.comp F.symm.injective)
    ?_ ?_ ?_ hM hinv hmoves ?_
  · intro i
    obtain ⟨j,hj⟩ := hconj i
    exact ⟨j,fun x => hj (F.symm x)⟩
  · intro x
    change t (F.symm (F (w x))) = _
    rw [F.symm_apply_apply]
    exact hw x
  · intro j x
    funext i
    have h := hdiag j (F.symm x) i
    rw [F.apply_symm_apply] at h
    exact h
  · have hF' (x) : ‖F.symm x‖ ≤ ‖x‖ :=
      (hF (F.symm x)).trans_eq (by rw [F.apply_symm_apply])
    intro f hf c
    refine le_trans ?_ (S.card_scalar_ball_le_of_expanding_equiv w F hF'
      (exp_pos (-(W^400))).le (K := n*exp (-(W^200))) ?_ f hf c)
    · refine Nat.cast_le.mpr (card_le_card (fun y hy => ?_))
      rw [mem_filter] at hy ⊢
      exact ⟨hy.1, by simpa only [Real.norm_eq_abs] using hy.2⟩
    · intro g hgc d'
      refine le_trans ?_ (hslab g hgc d')
      refine Nat.cast_le.mpr (card_le_card (fun y hy => ?_))
      rw [mem_filter] at hy ⊢
      exact ⟨hy.1, by simpa only [Real.norm_eq_abs] using hy.2⟩

end PriceEntropy
