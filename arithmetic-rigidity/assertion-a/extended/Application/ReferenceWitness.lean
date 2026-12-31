module

public import Application.RegularFamily
public import Application.UniformSegmentsCondition
import Application.CoordinateBudget
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Retained comparison witnesses in §§8.1 and 8.5

The same retained comparison avoids the two small disks about ±1 for
*all* selected embeddings. It can be sought in any subevent of mass
at least one half. We count pairs of matches on the retained point set.
-/

public section

open Finset Real Filter

namespace PriceEntropy

variable {Y ι : Type*} [Fintype Y] [DecidableEq Y] [Fintype ι]
  {z : Y → ℂ} {L : ℝ} {P S : Finset Y} {D : Finset (Y × Y)}
  {U : Finset ((Y × Y) × (Y × Y))}

/-- A half-mass event has more than `n³` comparisons, with an explicit
threshold. The count is in the original segment law. -/
theorem card_gt_cube_of_half_mass
    {Q : Finset ((Y × Y) × (Y × Y))}
    (hL : L = log (2*(Fintype.card Y:ℝ))) (hl : 65537 < L)
    (hn : 2 ≤ (Fintype.card Y:ℝ)) (hz : Function.Injective z)
    (hd : ((segmentLengths z).card:ℝ) ≤ (Fintype.card Y:ℝ)/(L^(9/20:ℝ)))
    (hQ : Q ⊆ allComparisons z) (hm : 1/2 ≤ ∑ q ∈ Q, uniformSegmentWeight z q) :
    (Fintype.card Y:ℝ)^3 < Q.card := by
  subst L
  have h := hm.trans (uniformSegmentWeight_count_le hz hn hd
    (fun _ hq => (mem_allComparisons hz).mp (hQ hq)))
  have hs : 16 < ((log (2*(Fintype.card Y:ℝ)))^(9/20:ℝ)) :=
    threshold_gt_sixteen hl.le
  have hh := Real.le_sqrt (show (0:ℝ) ≤ 1/4 by norm_num)
    (div_nonneg (Nat.cast_nonneg Q.card)
      (mul_nonneg (pow_nonneg (Nat.cast_nonneg (Fintype.card Y)) 3) (le_trans (by norm_num : (0:ℝ) ≤ 16) hs.le)))
  have hn' := zero_lt_two.trans_le hn
  have ht := (le_div_iff₀ (by positivity)).mp (hh.mp (by linarith only [h]))
  linarith only [ht,mul_lt_mul_of_pos_left hs (pow_pos hn' 3)]

variable {J : Finset (ℂ × ℂ)} {V : ι → Y → ℂ} {u : ι → ↥J → ℂ}

/-- Convert the slope-square estimate into a bound on actual retained
comparisons. No uniformity of the distribution over motions is assumed. -/
theorem CommonCoordinates.card_comparisons_le
    (a : CommonCoordinates z L J V u P) (hz : Function.Injective z)
    (hS : S ⊆ P) (i : ι) {H : ℝ} (hH : (log L)^3 ≤ H) (hH' : H ≤ L^(1/100:ℝ))
    (c : ℂ) (hc : c ≠ 0) {Q : Finset ((Y × Y) × (Y × Y))}
    (hQ : Q ⊆ regularComparisons z S D U)
    (hu : ∀ q ∈ Q, ∃ j : ↥J, j.val = directMotion z q ∧
      ‖u i j/c-1‖ ≤ exp (-1035*H)) :
    (Q.card:ℝ) ≤ (Fintype.card Y:ℝ)^3 * exp (-100*H) := by
  classical
  let M := fun j : ↥J => directMatches z j.val.1 j.val.2 ∩ (S ×ˢ S)
  let A := univ.filter fun j : ↥J => ‖u i j/c-1‖ ≤ exp (-1035*H)
  have hsub : Q ⊆ A.biUnion (fun j => M j ×ˢ M j) := by
    intro q hq
    obtain ⟨j,hj,hε⟩ := hu q hq
    obtain ⟨he,h₁,h₂,_⟩ := mem_filter.mp (hQ hq)
    obtain ⟨hx,hy⟩ := mem_product.mp (mem_sdiff.mp h₁).1
    obtain ⟨hx',hy'⟩ := mem_product.mp (mem_sdiff.mp h₂).1
    have h := (directMotion_spec hz ((mem_allComparisons hz).mp he)).2
    rw [← hj] at h
    exact mem_biUnion.mpr ⟨j,mem_filter.mpr ⟨mem_univ _,hε⟩,mem_product.mpr
      ⟨mem_inter.mpr ⟨h.1,mem_product.mpr ⟨hx,hx'⟩⟩,
        mem_inter.mpr ⟨h.2,mem_product.mpr ⟨hy,hy'⟩⟩⟩⟩
  refine (Nat.cast_le.mpr ((card_le_card hsub).trans card_biUnion_le)).trans ?_
  simp only [Nat.cast_sum,card_product,← sq,Nat.cast_pow]
  exact a.slopes i S hS H hH hH' c hc

private theorem gap_budget {W r : ℝ} (hw : 3000 ≤ W) (hr : r ≤ W^10) :
    r * (2 * exp (-100*W^3)) ≤ 1 ∧ exp (-(W^500)) ≤ exp (-1035*W^3)^2 := by
  have h₁ : 1 ≤ W := by linarith only [hw]
  have h₀ := zero_lt_one.trans_le h₁
  have hw₃ : W ≤ W^3 := le_self_pow₀ h₁ (by decide)
  constructor
  · apply (mul_le_mul_of_nonneg_right hr (by positivity)).trans
    rw [← mul_assoc,← log_le_log_iff (by positivity) one_pos,log_one,
      log_mul (by positivity) (exp_pos _).ne',log_mul (by positivity) (by norm_num),
      log_pow, log_exp]
    norm_num
    linarith only [hw₃,hw,log_le_self h₀.le,log_le_self (by norm_num : (0:ℝ) ≤ 2)]
  · have hp : 3000 * W^3 ≤ W^500 := by
      apply (mul_le_mul_of_nonneg_right hw (by positivity : 0 ≤ W^3)).trans
      rw [← pow_succ']
      exact pow_le_pow_right₀ h₁ (by decide)
    rw [sq,← exp_add,exp_le_exp]
    linarith only [hp,show 0 ≤ W^3 by positivity]

private theorem close_sign {w : ℂ} {ε : ℝ} (hε : 0 < ε) (hw : ‖w^2 - 1‖ < ε^2) :
    ‖w/(1:ℂ) - 1‖ ≤ ε ∨ ‖w/(-1:ℂ) - 1‖ ≤ ε := by
  rw [show w^2-1=(w-1)*(w+1) by ring,norm_mul,sq] at hw
  rw [div_one,div_neg,div_one,neg_sub_left, norm_neg, add_comm 1 w]
  by_contra! h
  exact hw.not_ge (mul_le_mul h.1.le h.2.le hε.le (norm_nonneg _))

/-- One motion occurring in a retained comparison satisfies the §8.1
square gap in every selected embedding, even after additional exclusions
that leave the original comparison event with mass at least one half. -/
theorem eventually_reference_witness :
    ∀ᶠ L : ℝ in atTop, ∀ {Y ι : Type*} [Fintype Y] [DecidableEq Y] [Fintype ι]
      (z : Y → ℂ) (V : ι → Y → ℂ) (P S : Finset Y) (D : Finset (Y × Y))
      (U Q : Finset ((Y × Y) × (Y × Y))),
      let n := (Fintype.card Y:ℝ)
      let J := middleMotions z (exp (L^(3/20:ℝ)))
      ∀ (u : ι → ↥J → ℂ) (G : Finset ↥J),
      L = log (2*n) → 2 ≤ n → Function.Injective z →
      ((segmentLengths z).card:ℝ) ≤ n/(L^(9/20:ℝ)) → (Fintype.card ι:ℝ) ≤ (log L)^10 →
      CommonCoordinates z L J V u P → S ⊆ P → Q ⊆ regularComparisons z S D U →
      1/2 ≤ ∑ q ∈ Q, uniformSegmentWeight z q →
      (∀ q ∈ Q, ∃ j ∈ G, j.val = directMotion z q) →
      ∃ q ∈ Q, ∃ j ∈ G, j.val = directMotion z q ∧
        ∀ i, exp (-(log L)^500) ≤ ‖(u i j)^2 - 1‖ := by
  classical
  filter_upwards [eventually_coordinate_budget (le_refl (0:ℝ)) (le_refl (0:ℝ)),
    eventually_gt_atTop (65537:ℝ), tendsto_log_atTop.eventually
      (eventually_ge_atTop (3000:ℝ))] with L hb hl hw
  intro Y ι _ _ _ z V P S D U Q n J u G hL hn hz hd hr a hS hQ hm hcov
  have hbig := card_gt_cube_of_half_mass hL hl hn hz hd
    (hQ.trans (filter_subset _ _)) hm
  obtain ⟨hrate,hgap⟩ := gap_budget hw hr
  let H := (log L)^3
  let T := fun i c => Q.filter fun q => ∃ j : ↥J, j.val = directMotion z q ∧
    ‖u i j/c-1‖ ≤ exp (-1035*H)
  have ht (i : ι) (c : ℂ) (hc : c ≠ 0) :
      ((T i c).card:ℝ) ≤ n^3 * exp (-100*H) :=
    a.card_comparisons_le hz hS i le_rfl (hb hn hL).2.1 c hc
      ((filter_subset _ _).trans hQ) (fun _ hq => (mem_filter.mp hq).2)
  let B := fun i => T i 1 ∪ T i (-1)
  have hsmall : ((univ.biUnion B).card:ℝ) ≤ n^3 := by
    refine (Nat.cast_le.mpr card_biUnion_le).trans ?_
    rw [Nat.cast_sum]
    have hu (i : ι) : ((B i).card:ℝ) ≤ 2*(n^3*exp (-100*H)) := by
      refine (Nat.cast_le.mpr (card_union_le _ _)).trans ?_
      rw [Nat.cast_add,two_mul]
      exact add_le_add (ht i 1 one_ne_zero) (ht i (-1) (by simp))
    refine (sum_le_sum (fun i _ => hu i)).trans ?_
    rw [sum_const,card_univ,nsmul_eq_mul]
    have h := mul_le_mul_of_nonneg_left hrate (show 0 ≤ n^3 by positivity)
    rw [mul_one] at h
    exact le_trans (le_of_eq (by unfold H; ring)) h
  obtain ⟨q,hq,hq'⟩ := exists_mem_notMem_of_card_lt_card
    (Nat.cast_lt.mp (hsmall.trans_lt hbig))
  obtain ⟨j,hj,he⟩ := hcov q hq
  refine ⟨q,hq,j,hj,he,fun i => ?_⟩
  by_contra! hh
  apply hq'
  refine mem_biUnion.mpr ⟨i,mem_univ _,?_⟩
  rcases close_sign (exp_pos _) (hh.trans_le hgap) with h|h
  · exact mem_union_left _ (mem_filter.mpr ⟨hq,j,he,h⟩)
  · exact mem_union_right _ (mem_filter.mpr ⟨hq,j,he,h⟩)

end PriceEntropy
