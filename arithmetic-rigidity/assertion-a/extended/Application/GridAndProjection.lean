module

public import Application.RealIntervals
public import Application.ProbabilityGrid
import Application.TerminalGridRates
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Terminal cell extraction and projection at the same scale

The hypotheses concern the points and actions before extracting cells.
Use the high-probability event twice, once to get popular pairs on
the grid and once to prove the projection obstruction on the new set.
-/

public section
open Finset Filter Real
open scoped ComplexConjugate Pointwise
namespace PriceEntropy

set_option maxHeartbeats 2200000 in
/-- The joint conclusions (8.3) and (8.4), given a real chart with
the bounds of §8.3. Neither block shapes nor small lower entries are
needed at this step. The same sample serves all unit real rows. -/
theorem eventually_grid_and_projection {C : ℝ} (hc : 0 ≤ C) :
    ∀ᶠ L : ℝ in atTop, ∀ {Y ι : Type*} [Fintype Y] [DecidableEq Y]
      [Fintype ι] [DecidableEq ι]
      (z : Y → ℂ) (V : ι → Y → ℂ) (P S : Finset Y) (v : Y → EuclideanSpace ℝ ι)
      (o : ι → ℝ) (T : ℝ)
      (Q : Finset ((Y × Y) × (Y × Y))),
      let n := (Fintype.card Y:ℝ)
      let W := log L
      let J := middleMotions z (exp (L^(3/20:ℝ)))
      ∀ (r : ι → ↥J → ℂ) (G : Finset ↥J),
      let u := fun j : ↥G => fun i => r i j.val
      let Z := fun x i => V i x
      let l := fun x => gridIndex o (exp (-T)) (v x)
      L = log (2*n) → 2 ≤ n → Function.Injective z → RichMotionBound z C →
      ((segmentLengths z).card:ℝ) ≤ n/(L^(9/20:ℝ)) →
      1 ≤ Fintype.card ι → (Fintype.card ι:ℝ) ≤ W^10 →
      CommonCoordinates z L J V r P → S ⊆ P → n-S.card ≤ n/L^(1/100:ℝ) →
      Q ⊆ allComparisons z → 1 - ∑ q ∈ Q, uniformSegmentWeight z q ≤ 14/L^(1/200:ℝ) →
      (∀ q ∈ Q, (q.1.1,q.2.1) ∈ S ×ˢ S ∧ (q.1.2,q.2.2) ∈ S ×ˢ S) →
      (∀ q ∈ Q, ∃ j ∈ G, ∃ j' ∈ G, j.val = directMotion z q ∧
        j'.val = directMotion z ((q.1.1,q.2.2),(q.2.1,q.1.2)) ∧ ∀ i, r i j' = -r i j) →
      (∀ j ∈ G, ∀ i, |log ‖r i j‖| ≤ 2071*W^3) →
      W^5100 ≤ T → T ≤ L^(1/100:ℝ) → (∀ y ∈ S, ‖v y‖ ≤ exp T) →
      ∀ (A : EuclideanSpace ℝ ι →ₗ[ℝ] (ι → ℂ)) (d b : ι → ℂ)
        (M : ↥G → EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι),
      Function.Injective A → (∀ i, ∃ j, ∀ x, A x j = conj (A x i)) →
      (∀ x, A (v x) = d * Z x + b) →
      (∀ j x, A (M j x) = u j * A x) →
      (∀ j, ‖M j‖ ≤ exp (W^5)) → (∀ j x, ‖x‖ ≤ exp (W^5)*‖M j x‖) →
      (∀ j : ↥G, ∃ w, ∀ p ∈ directMatches z j.val.val.1 j.val.val.2 ∩ (S ×ˢ S),
        v p.2 = M j (v p.1) + w) →
      (∀ f : EuclideanSpace ℝ ι →L[ℝ] ℝ, ‖f‖ = 1 → ∀ c : ℝ,
        ((S.filter fun x => |f (v x)-c| ≤ exp (-(W^400))).card:ℝ) ≤ n*exp (-(W^200))) →
      ∃ E ⊆ S, n-E.card ≤ (1+8*(1+√(14+2*√(8*C+1))))*(n/L^(1/400:ℝ)) ∧
        (∀ y ∈ S, l y ∈ E.image l → y ∈ E) ∧
        let X := E.image l
        ((X-X).card:ℝ) ≤ exp (W^100/100)*X.card ∧
        (X.card:ℝ) ≤ exp (L^(3/20:ℝ)) ∧
        (∀ i ∈ X, n ≤ exp (W^100/100)*((E.filter fun y => l y = i).card:ℝ)*X.card) ∧
        (∀ i ∈ X, ((E.filter fun y => l y = i).card:ℝ)*X.card ≤ n*exp (W^100/100)) ∧
        ∀ f : EuclideanSpace ℝ ι →L[ℝ] ℝ, ‖f‖ = 1 →
          ∀ U : Finset ℝ, (U.card:ℝ) ≤ exp (W^4000) →
            ∃ x ∈ E, ∀ t ∈ U, exp (-(W^5000))/2 < |f (v x)-t| := by
  let p := 1+√(14+2*√(8*C+1))
  let K := 1+8*p
  have hp : 0 ≤ p := by unfold p; positivity
  have hk : 1 ≤ K := by unfold K; linarith only [hp]
  filter_upwards [eventually_terminal_grid_rates, eventually_probability_grid hc,
    eventually_real_grid_intervals hc, eventually_ge_atTop (1:ℝ),
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/400)).eventually
      (eventually_ge_atTop (4*K))] with L hr hex hproj hl ht
  intro Y ι _ _ _ _ z V P S v o T Q n W J r G u Z l hL hn hz hg hd hm hcount hco he
    hsize hQ hprob hends hcov hlog hlo hhi hv A d b M hi hconj hv' ha hM hinv hact hslab
  have hn' := zero_lt_two.trans_le hn
  have hl' := zero_lt_one.trans_le hl
  have hcost : K*(n/L^(1/400:ℝ)) ≤ n/4 := by
    rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith only [mul_le_mul_of_nonneg_right ht hn'.le]
  have hs : n-S.card ≤ n/L^(1/400:ℝ) := hsize.trans (div_le_div_of_nonneg_left hn'.le
    (by positivity) (rpow_le_rpow_of_exponent_le hl (by norm_num)))
  have hs' := hs.trans ((le_mul_of_one_le_left (by positivity) hk).trans hcost)
  obtain ⟨hb,hcells,hT,hV,hexp⟩ := hr S v o T hm hcount hlo hhi hv
  have hsign (q) (hq : q ∈ Q) : ∃ j j' : ↥G, j.val.val = directMotion z q ∧
      j'.val.val = directMotion z ((q.1.1,q.2.2),(q.2.1,q.1.2)) ∧ M j' = -M j := by
    obtain ⟨j,hj,j',hj',hf,hf',heq⟩ := hcov q hq
    refine ⟨⟨j,hj⟩,⟨j',hj'⟩,hf,hf',?_⟩
    apply ContinuousLinearMap.ext
    intro x
    apply hi
    rw [neg_apply,map_neg,ha,ha]
    funext i
    change r i j' * A x i = -(r i j * A x i)
    rw [heq,neg_mul]
  obtain ⟨E,hE,hlost,hfull,hdiff,hX,hlow,hpop,hdeg⟩ :=
    hex z v S Q o (exp (-T)) G M (exp (W^5)) hL hn hz hd (by linarith only [hs',hn]) hg
      (exp_pos _) hQ hprob hends hsign hact (exp_pos _).le hM hinv hb hcells hT
  have hnew : n-E.card ≤ K*(n/L^(1/400:ℝ)) := by
    calc
      _ ≤ n/L^(1/400:ℝ) + 8*(p/L^(1/400:ℝ))*n := by
        rw [show n-E.card = (n-S.card)+(S.card-(E.card:ℝ)) by ring]
        exact add_le_add hs hlost
      _ = _ := by unfold K; ring
  refine ⟨E,hE,hnew,hfull,hdiff,hX,hlow,hpop,?_⟩
  intro f hf
  refine hproj z V P E v o (exp (-T)) Q r G hL hn hz hg hd hm hcount hco (hE.trans he)
    (by linarith only [hnew.trans hcost]) hQ hprob ?_ hlog
    (hdiff.trans (mul_le_mul_of_nonneg_right hexp (Nat.cast_nonneg _))) hX hpop
    (fun j hj => hdeg ⟨j,hj⟩) (exp_pos _) (exp_le_exp.mpr (neg_le_neg hlo)) A d b M hi
    hconj hv' ha (fun j => (hM j).trans hV) f hf ?_
  · intro q hq
    obtain ⟨j,hj,_,_,hj',_⟩ := hcov q hq
    exact ⟨j,hj,hj'⟩
  · intro c
    exact (Nat.cast_le.mpr (card_le_card (filter_subset_filter _ hE))).trans (hslab f hf c)

end PriceEntropy
