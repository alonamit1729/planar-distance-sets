module

public import Application.RichMotionEnergy
import Application.MultiEnergy
import Reusable.Combinatorics.LogTail
import Reusable.Combinatorics.PopularPairs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Retaining both target orders in the middle range

Use the actual motion labels of all ordered comparisons. In either target
order the cost of each discarded range is bounded by the second moment
on a band whose ratio of endpoints is at most the cutoff. The estimate
also works when the two discarded ranges overlap.
-/

public section

open Finset Real Filter

namespace PriceEntropy

variable {Y : Type*} [Fintype Y] [DecidableEq Y] {z : Y → ℂ} {C : ℝ}

local notation "Pairs" => ((Y × Y) × (Y × Y))

/-- All occurring direct motions in the closed middle range. -/
@[expose] noncomputable def middleMotions (z : Y → ℂ) (K : ℝ) : Finset (ℂ × ℂ) :=
  (motionLabels z (allComparisons z)).filter fun m =>
    K ≤ ((directMatches z m.1 m.2).card : ℝ) ∧
      ((directMatches z m.1 m.2).card : ℝ) ≤ (Fintype.card Y : ℝ) / K

/-- Every listed motion is a direct isometry with the two required bounds. -/
theorem middleMotions_spec (hz : Function.Injective z) {K : ℝ} (m : ↥(middleMotions z K)) :
    ‖m.val.1‖ = 1 ∧ K ≤ ((directMatches z m.val.1 m.val.2).card : ℝ) ∧
      ((directMatches z m.val.1 m.val.2).card : ℝ) ≤ (Fintype.card Y : ℝ) / K := by
  obtain ⟨hm,hk⟩ := mem_filter.mp m.property
  refine ⟨?_,hk⟩
  obtain ⟨q,hq,he⟩ := mem_image.mp hm
  rw [← he]
  exact (directMotion_spec hz ((mem_allComparisons hz).mp hq)).1

/-- At cutoffs of at least two the list contains every direct isometry
in the middle range, including translations and the identity if eligible. -/
theorem mem_middleMotions (hz : Function.Injective z) {K : ℝ} (hK : 2 ≤ K) {m : ℂ × ℂ} :
    m ∈ middleMotions z K ↔ ‖m.1‖ = 1 ∧ K ≤ ((directMatches z m.1 m.2).card : ℝ) ∧
      ((directMatches z m.1 m.2).card : ℝ) ≤ (Fintype.card Y : ℝ) / K := by
  refine ⟨fun hm => middleMotions_spec hz ⟨m,hm⟩, ?_⟩
  rintro ⟨hu,hl,hr⟩
  have hc : 2 ≤ (directMatches z m.1 m.2).card := by exact_mod_cast hK.trans hl
  obtain ⟨p,hp,q,hq,hne⟩ := one_lt_card.mp hc
  obtain ⟨h,e⟩ := directMotion_of_two_matches hz hu hp hq hne
  exact mem_filter.mpr ⟨mem_image.mpr ⟨_,(mem_allComparisons hz).mpr h,e⟩,hl,hr⟩

private theorem comparison_band (hC : 0 ≤ C) (hz : Function.Injective z)
    (h : RichMotionBound z C) {t u H : ℝ} (hH : 1 ≤ H)
    (ht : 2 ≤ t) (htu : t ≤ u) (hratio : u/t ≤ exp H)
    {P : Finset Pairs} (hP : P ⊆ allComparisons z)
    (hk : ∀ q ∈ P, let m := directMotion z q
                   let k := ((directMatches z m.1 m.2).card : ℝ)
                   t ≤ k ∧ k ≤ u) :
    (P.card : ℝ) ≤ 3 * C * H * (Fintype.card Y : ℝ)^3 := by
  let S := motionLabels z P
  let D := fun m : ℂ × ℂ => directMatches z m.1 m.2
  have hs (m) (hm : m ∈ S) :
      ‖m.1‖ = 1 ∧ t ≤ ((D m).card : ℝ) ∧ ((D m).card : ℝ) ≤ u := by
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hm
    exact ⟨(directMotion_spec hz ((mem_allComparisons hz).mp (hP hq))).1, hk q hq⟩
  have hm : Set.MapsTo (directMotion z) (P : Set _) (S : Set _) :=
    fun _ hq => mem_image_of_mem _ hq
  have ht' := zero_lt_two.trans_le ht
  have hc := mul_nonneg hC (pow_nonneg (Nat.cast_nonneg (α := ℝ) (Fintype.card Y)) 3)
  calc
    (P.card : ℝ) ≤ ∑ m ∈ S, ((D m).card : ℝ)^2 := by
      rw [card_eq_sum_card_fiberwise hm, Nat.cast_sum]
      refine sum_le_sum fun m _ => ?_
      rw [sq, ← Nat.cast_mul, ← card_product]
      refine Nat.cast_le.mpr (card_le_card ?_)
      intro q hq
      obtain ⟨hp,e⟩ := mem_filter.mp hq
      rw [← e]
      exact mem_product.mpr (directMotion_spec hz ((mem_allComparisons hz).mp (hP hp))).2
    _ ≤ C * (Fintype.card Y : ℝ)^3 * (1 + 2 * log (u/t)) := by
      refine sum_sq_le_of_inv_sq_tail hc ht' htu (fun m hm => (hs m hm).2) ?_
      intro r hr
      rw [← card_univ]
      refine h univ _ r (ht.trans hr) ?_
      intro m hm'
      rw [univ_product_univ, inter_univ]
      exact ⟨(hs m (mem_filter.mp hm').1).1, (mem_filter.mp hm').2⟩
    _ ≤ C * (Fintype.card Y : ℝ)^3 * (3*H) := by
      have hl := (log_le_log (div_pos (ht'.trans_le htu) ht') hratio).trans_eq (log_exp H)
      exact mul_le_mul_of_nonneg_left (by linarith only [hH,hl]) hc
    _ = _ := by ring

/-- Finite two-order omission bound at any logarithmic cutoff at least
one. The upper tail starts at the larger of two and the upper cutoff,
since every comparison already supplies two distinct matches. -/
theorem comparison_ends (hC : 0 ≤ C) {H : ℝ} (hH : 1 ≤ H)
    (hn : 2 ≤ (Fintype.card Y : ℝ)) (hz : Function.Injective z) (h : RichMotionBound z C) :
    ∃ U : Finset Pairs, (U.card : ℝ) ≤ 12*C * H * (Fintype.card Y : ℝ)^3 ∧
      ∀ q ∈ allComparisons z, q ∉ U →
        directMotion z q ∈ middleMotions z (exp H) ∧
        directMotion z ((q.1.1,q.2.2),(q.2.1,q.1.2)) ∈ middleMotions z (exp H) := by
  let n := (Fintype.card Y : ℝ)
  let K := exp H
  let k := fun q : Pairs => let m := directMotion z q
                            ((directMatches z m.1 m.2).card : ℝ)
  let A := (allComparisons z).filter fun q => k q < K
  let B := (allComparisons z).filter fun q => n/K < k q
  have hK : 2 ≤ K := by unfold K; linarith only [hH,add_one_le_exp H]
  have hK' := zero_lt_two.trans_le hK
  have hk (q) (hq : q ∈ allComparisons z) : 2 ≤ k q ∧ k q ≤ n := by
    have hc := (mem_allComparisons hz).mp hq
    obtain ⟨_,hp,hr⟩ := directMotion_spec hz hc
    rw [← Nat.cast_two (R := ℝ)]
    refine ⟨Nat.cast_le.mpr (one_lt_card.mpr
      ⟨_,hp,_,hr,fun e => hc.1 (congrArg Prod.fst e)⟩),Nat.cast_le.mpr ?_⟩
    rw [← card_univ]
    refine card_le_card_of_injOn Prod.fst (fun _ _ => mem_univ _) ?_
    intro p hp' r hr' e
    have he := mem_directMatches.mp hp'
    rw [e] at he
    exact Prod.ext e (hz (he.symm.trans (mem_directMatches.mp hr')))
  have hA : (A.card : ℝ) ≤ 3*C * H * n^3 :=
    comparison_band hC hz h hH le_rfl hK (div_le_self hK'.le one_le_two)
      (filter_subset _ _) (fun q hq => ⟨(hk q (mem_filter.mp hq).1).1,(mem_filter.mp hq).2.le⟩)
  have hB : (B.card : ℝ) ≤ 3*C * H * n^3 := by
    have hu : max 2 (n/K) ≤ n :=
      max_le hn (div_le_self (Nat.cast_nonneg _) (one_le_two.trans hK))
    have ht : 0 < max 2 (n/K) := zero_lt_two.trans_le (le_max_left _ _)
    refine comparison_band hC hz h hH (le_max_left _ _) hu ?_ (filter_subset _ _) ?_
    · rw [div_le_iff₀ ht]
      exact (mul_div_cancel₀ n hK'.ne').symm.trans_le
        (mul_le_mul_of_nonneg_left (le_max_right _ _) hK'.le)
    · intro q hq
      obtain ⟨h₁,h₂⟩ := hk q (mem_filter.mp hq).1
      exact ⟨max_le h₁ (mem_filter.mp hq).2.le,h₂⟩
  let E := A ∪ B
  have he : (E.card : ℝ) ≤ 6*C * H * n^3 := by
    have hc : (E.card : ℝ) ≤ A.card + (B.card : ℝ) := by exact_mod_cast card_union_le A B
    linarith only [hc,hA,hB]
  have hmid (q) (hq : q ∈ allComparisons z) (hqe : q ∉ E) :
      directMotion z q ∈ middleMotions z K := by
    refine mem_filter.mpr ⟨mem_image_of_mem _ hq,le_of_not_gt ?_,le_of_not_gt ?_⟩
    · exact fun ha => hqe (mem_union_left _ (mem_filter.mpr ⟨hq,ha⟩))
    · exact fun hb => hqe (mem_union_right _ (mem_filter.mpr ⟨hq,hb⟩))
  let f := MatchMass.reverseTargets (α := Y) (β := Y)
  refine ⟨E ∪ E.image f,?_,?_⟩
  · have hc : ((E ∪ E.image f).card : ℝ) ≤ E.card + (E.card : ℝ) := by
      exact_mod_cast (card_union_le _ _).trans (Nat.add_le_add_left card_image_le _)
    change _ ≤ 12*C * H * n^3
    linarith only [hc,he]
  · intro q hq hne
    have hr : f q ∈ allComparisons z := (mem_allComparisons hz).mpr
      (uniformSegmentWeight_symmetries hz ((mem_allComparisons hz).mp hq)).2.2.1
    exact ⟨hmid q hq (fun hq' => hne (mem_union_left _ hq')),
      hmid (f q) hr (fun hq' => hne (mem_union_right _ (mem_image.mpr ⟨f q,hq',rfl⟩)))⟩

/-- The exceptional comparisons for the middle range in §6, with one
common discarded set for both orders of the target segment. -/
theorem eventually_comparison_ends {C : ℝ} (hC : 0 ≤ C) :
    ∀ᶠ L : ℝ in atTop, ∀ {Y : Type*} [Fintype Y] [DecidableEq Y] (z : Y → ℂ),
      let n := (Fintype.card Y : ℝ)
      let S := middleMotions z (exp (L^(3/20:ℝ)))
      L = log (2*n) → 2 ≤ n → Function.Injective z → RichMotionBound z C →
      ∃ U : Finset ((Y × Y) × (Y × Y)), (U.card : ℝ) ≤ 12*C * L^(3/20:ℝ) * n^3 ∧
        ∀ q ∈ allComparisons z, q ∉ U →
          directMotion z q ∈ S ∧ directMotion z ((q.1.1,q.2.2),(q.2.1,q.1.2)) ∈ S := by
  filter_upwards [eventually_ge_atTop (1:ℝ)] with L hl
  intro Y _ _ z n S _ hn hz h
  exact comparison_ends hC (one_le_rpow hl (by norm_num)) hn hz h

end PriceEntropy
