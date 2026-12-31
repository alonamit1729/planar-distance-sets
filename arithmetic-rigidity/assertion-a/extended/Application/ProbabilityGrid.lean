module

public import Application.RegularFamily
public import Application.PopularGrid
import Application.PopularRemoval
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Whole-cell extraction on a probability event in §8.4

Here the admissible comparisons can be pruned by the orbit tests.
We need no cardinality estimate on the deleted comparisons. The
cell side and the shift may be arbitrary.
-/

public section
open Finset Filter Real
open scoped Pointwise
namespace PriceEntropy

private theorem prob_grid_cost {W : ℝ} (hw : 3000 ≤ W) :
    4 * exp (W^40)^22 ≤ exp (W^100/100) ∧ exp (W^20) ≤ exp (W^100/100) := by
  have h : 1 ≤ W := by linarith only [hw]
  have h₁ : 1 ≤ W^40 := one_le_pow₀ h
  have h₂ : 3000 * W^40 ≤ W^100 := by
    refine (mul_le_mul_of_nonneg_right hw (by positivity : 0 ≤ W^40)).trans ?_
    rw [← pow_succ']
    exact pow_le_pow_right₀ h (by decide)
  constructor
  · refine (mul_le_mul_of_nonneg_right (show 4 ≤ exp 3 by
      linarith only [add_one_le_exp 3]) (by positivity : 0 ≤ exp (W^40)^22)).trans ?_
    rw [← exp_nat_mul,← exp_add,exp_le_exp,Nat.cast_ofNat]
    linarith only [h₁,h₂]
  · rw [exp_le_exp]
    exact (pow_le_pow_right₀ h (by decide : 20 ≤ 40)).trans (by linarith only [h₁,h₂])

set_option maxHeartbeats 1200000 in
/-- The whole-cell conclusion of (8.3) and the forward degrees
from probability control of the two-order event. -/
theorem eventually_probability_grid {C : ℝ} (hC : 0 ≤ C) :
    ∀ᶠ L : ℝ in atTop, ∀ {Y ι : Type*}
      [Fintype Y] [DecidableEq Y] [Fintype ι] [DecidableEq ι]
      (z : Y → ℂ) (Z : Y → EuclideanSpace ℝ ι) (S : Finset Y)
      (Q : Finset ((Y × Y) × (Y × Y))) (o : ι → ℝ) (δ : ℝ),
      let n := (Fintype.card Y:ℝ)
      let W := log L
      let d := (Fintype.card ι:ℝ)
      let b := exp (W^20)
      let K₀ := exp (L^(3/20:ℝ))
      let J := middleMotions z K₀
      let f := fun y => gridIndex o δ (Z y)
      ∀ (G : Finset ↥J) (M : ↥G → EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι) (V : ℝ),
      L = log (2*n) → 2 ≤ n → Function.Injective z →
      ((segmentLengths z).card:ℝ) ≤ n/(L^(9/20:ℝ)) → n ≤ 2*S.card →
      RichMotionBound z C → 0 < δ →
      Q ⊆ allComparisons z → 1 - ∑ q ∈ Q, uniformSegmentWeight z q ≤ 14/L^(1/200:ℝ) →
      (∀ q ∈ Q, (q.1.1,q.2.1) ∈ S ×ˢ S ∧ (q.1.2,q.2.2) ∈ S ×ˢ S) →
      (∀ q ∈ Q, ∃ j j' : ↥G,
        j.val.val = directMotion z q ∧
        j'.val.val = directMotion z ((q.1.1,q.2.2),(q.2.1,q.1.2)) ∧ M j' = -M j) →
      (∀ j, ∃ w, ∀ p ∈ directMatches z j.val.val.1 j.val.val.2 ∩ (S ×ˢ S),
        Z p.2 = M j (Z p.1) + w) →
      0 ≤ V → (∀ j, ‖M j‖ ≤ V) → (∀ j x, ‖x‖ ≤ V*‖M j x‖) →
      (2*((V+1)*d+2)+2)^Fintype.card ι ≤ b →
      b*(S.image f).card ≤ K₀ → (10*L*1*b)^100 ≤ exp (W^40) →
      ∃ E ⊆ S, (S.card:ℝ)-E.card ≤ 8*((1+√(14+2*√(8*C+1)))/L^(1/400:ℝ))*n ∧
        (∀ y ∈ S, f y ∈ E.image f → y ∈ E) ∧
        let X := E.image f
        ((X-X).card:ℝ) ≤ exp (W^100/100)*X.card ∧
        (X.card:ℝ) ≤ K₀ ∧
        (∀ i ∈ X, n ≤ exp (W^100/100)*((E.filter fun y => f y = i).card:ℝ)*X.card) ∧
        (∀ i ∈ X, ((E.filter fun y => f y = i).card:ℝ)*X.card ≤ n*exp (W^100/100)) ∧
        (∀ j : ↥G, ∀ i ∈ X,
          ((((directMatches z j.val.val.1 j.val.val.2 ∩ (E ×ˢ E)).image
            fun p => (f p.1,f p.2)).filter fun v => v.1 = i).card:ℝ) ≤ exp (W^100/100)) := by
  classical
  filter_upwards [eventually_popular_removal_of_probability hC (F:=14) (by norm_num),
    eventually_ge_atTop (1:ℝ), eventually_ge_atTop (3*C),
    tendsto_log_atTop.eventually (eventually_ge_atTop (3000:ℝ))]
    with L hrem hl hc hw
  intro Y ι _ _ _ _ z Z S Q o δ n W d b K₀ J f G M V hL hn hz hd hhalf hGK hδ hQ
    hmass hends hcov hact hV hM hi hb hsize hcost
  have hK : 2 ≤ K₀ := by
    have h : 1 ≤ L^(3/20:ℝ) := one_le_rpow hl (by norm_num)
    exact le_trans (by linarith only [h] : 2 ≤ L^(3/20:ℝ) + 1) (add_one_le_exp _)
  let T := exp (W^40)
  let μ (i : ι → ℤ) := ((S.filter fun y => f y = i).card:ℝ) / n
  choose w ha using hact
  have hbad :
      ((Q.filter fun q => ¬ MatchMass.Popular (S.image f) μ T (f q.1.1) (f q.2.1)).card:ℝ)
        ≤ (8*C+1)*n^3 := by
    by_cases hne : Q.Nonempty
    case neg =>
      rw [not_nonempty_iff_eq_empty.mp hne,filter_empty,card_empty,Nat.cast_zero]
      positivity
    obtain ⟨q₀,hq₀⟩ := hne
    have : Nonempty ↥G := ⟨(hcov q₀ hq₀).choose⟩
    choose! a a' he he' hneg using hcov
    let u (j : ↥G) := j.val.val.1
    let v (j : ↥G) := j.val.val.2
    have hinj : Function.Injective (fun j => (u j,v j)) :=
      fun _ _ e => Subtype.ext (Subtype.ext e)
    have hp (q) (hq : q ∈ Q) := (mem_allComparisons hz).mp (hQ hq)
    have hpts (q) (hq : q ∈ Q) :=
      And.intro (mem_product.mp (hends q hq).1)
        (mem_product.mp (hends q hq).2)
    have hT : (10*log (2*n)*1*b)^100 ≤ T := by rw [← hL]; exact hcost
    refine popular_grid_comparisons (u := u) (v := v) S Q a a' (fun _ => ()) Z
      (fun _ => Z) o (fun _ => o) M w hδ hV hM hi hneg hz hn
      (hl.trans_eq hL) (hc.trans_eq hL) hC hGK hK (fun j => (middleMotions_spec hz j.val).1)
      hinj (fun j => (middleMotions_spec hz j.val).2.1) (le_refl 1) (by simp)
      hb hT (fun _ _ => rfl) hsize ha ?_ ?_
    · intro q hq
      obtain ⟨⟨hx,hy⟩,hx',hy'⟩ := hpts q hq
      have hm := (directMotion_spec hz (hp q hq)).2
      rw [← he q hq] at hm
      exact ⟨mem_inter.mpr ⟨hm.1,mem_product.mpr ⟨hx,hx'⟩⟩,
        mem_inter.mpr ⟨hm.2,mem_product.mpr ⟨hy,hy'⟩⟩⟩
    · intro q hq
      obtain ⟨⟨hx,hy⟩,hx',hy'⟩ := hpts q hq
      have hm := (directMotion_spec hz (uniformSegmentWeight_symmetries hz (hp q hq)).2.2.1).2
      rw [← he' q hq] at hm
      exact ⟨mem_inter.mpr ⟨hm.1,mem_product.mpr ⟨hx,hy'⟩⟩,
        mem_inter.mpr ⟨hm.2,mem_product.mpr ⟨hy,hx'⟩⟩⟩
  let U := allComparisons z \ Q
  have hp : ∑ q ∈ U, uniformSegmentWeight z q ≤ 14/L^(1/200:ℝ) := by
    unfold U
    rw [sum_sdiff_eq_sub hQ,sum_uniformSegmentWeight z hn]
    exact hmass
  obtain ⟨E,hE,hlost,_,hfull,hdiff,hpop⟩ := hrem z S f Q U T hL hz hn hd hhalf
    (exp_pos _) hQ hbad hp (by
      intro q hq _ _
      by_cases h : q ∈ Q
      · exact mem_union_left _ h
      exact mem_union_right _ (mem_sdiff.mpr ⟨hq,h⟩))
  obtain ⟨hT,hb'⟩ := prob_grid_cost hw
  have ht : 1 ≤ T := one_le_exp (by positivity)
  have h₄ : 4*T^4 ≤ exp (W^100/100) := (mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ ht (by decide : 4 ≤ 22)) (by norm_num : (0:ℝ) ≤ 4)).trans hT
  refine ⟨E,hE,hlost,hfull,hdiff.trans
    (mul_le_mul_of_nonneg_right hT (Nat.cast_nonneg _)),?_,?_,?_,?_⟩
  · refine (Nat.cast_le.mpr (card_le_card (image_subset_image hE))).trans ?_
    exact (le_mul_of_one_le_left (Nat.cast_nonneg _) (one_le_exp (by positivity))).trans hsize
  · intro i hi'
    rw [mul_right_comm]
    exact (hpop i hi').1.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right h₄ (Nat.cast_nonneg _)) (Nat.cast_nonneg _))
  · intro i hi'
    rw [mul_comm,mul_comm n]
    exact (hpop i hi').2.trans (mul_le_mul_of_nonneg_right
      ((le_mul_of_one_le_left (by positivity) (by norm_num : (1:ℝ) ≤ 4)).trans h₄)
      (Nat.cast_nonneg _))
  · intro j i _
    have hdeg := gridIndex_degrees_of_affine
      (directMatches z j.val.val.1 j.val.val.2 ∩ (E ×ˢ E)) Z Z o o (M j) (w j)
      hδ (hM j) (hi j) (fun p hp => ha j p (mem_inter.mpr
        ⟨(mem_inter.mp hp).1,product_subset_product hE hE (mem_inter.mp hp).2⟩))
    refine (hdeg.1 i).trans (le_trans ?_ (hb.trans hb'))
    refine pow_le_pow_left₀ (by positivity) ?_ _
    unfold d
    linarith only [Nat.cast_nonneg (α := ℝ) (Fintype.card ι)]

end PriceEntropy

