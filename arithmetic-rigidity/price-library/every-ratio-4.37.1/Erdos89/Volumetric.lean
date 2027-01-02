module

public import Mathlib

@[expose] public section

/-!
# Finite packing in a normed space

The exponent in the estimate is the dimension of the space containing
the points. We will apply it successively on smaller subspaces.
-/

noncomputable section
open Finset
open scoped Classical Pointwise

namespace Erdos89.Additive

open Module MeasureTheory Metric

variable {α V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {S : Finset α} {f : α → V} {R r : ℝ}

theorem packing (hr : 0 < r) (hrR : r ≤ R)
    (hf : ∀ i ∈ S, ‖f i‖ ≤ R)
    (hs : (↑S : Set α).Pairwise (fun i j => r ≤ dist (f i) (f j))) :
    (S.card:ℝ) ≤ (6*R/r)^finrank ℝ V := by
  let := FiniteDimensional.proper ℝ V
  let : MeasurableSpace V := borel V
  let : BorelSpace V := ⟨rfl⟩
  let μ : Measure V := Measure.addHaar
  let B := fun i => closedBall (f i) (r/3)
  have hd : (↑S : Set α).PairwiseDisjoint B := by
    intro i hi j hj hn
    apply Set.disjoint_left.mpr
    intro x h₁ h₂
    have h₃ := mem_closedBall.mp h₁
    have h₄ := mem_closedBall.mp h₂
    linarith [dist_triangle_left (f i) (f j) x,dist_comm x (f i),dist_comm x (f j),
      hs hi hj hn]
  have hc : (⋃ i ∈ S, B i) ⊆ closedBall 0 (2*R) := by
    apply Set.iUnion₂_subset
    intro i hi
    apply closedBall_subset_closedBall'
    rw [dist_zero_right]
    linarith [hf i hi]
  have h := measureReal_mono (μ:=μ) hc (isCompact_closedBall _ _).measure_lt_top.ne
  rw [measureReal_biUnion_finset hd (fun _ _ => measurableSet_closedBall)
      (fun _ _ => (isCompact_closedBall _ _).measure_lt_top.ne)] at h
  have hR := hr.trans_le hrR
  simp only [B, Measure.addHaar_real_closedBall μ _ (show 0 ≤ r/3 by positivity),
    Measure.addHaar_real_closedBall μ _ (show 0 ≤ 2*R by positivity),sum_const,nsmul_eq_mul] at h
  have hp : 0 < μ.real (ball 0 1) := by
    rw [measureReal_def]
    exact ENNReal.toReal_pos (measure_ball_pos μ _ (by norm_num)).ne'
      ((measure_mono ball_subset_closedBall).trans_lt (isCompact_closedBall _ _).measure_lt_top).ne
  rw [← mul_assoc] at h
  have ht := le_of_mul_le_mul_right h hp
  rw [show 6*R/r = 2*R/(r/3) by ring,div_pow,le_div_iff₀ (by positivity)]
  exact ht

theorem finite_net [DecidableEq α] {X : Type*} [PseudoMetricSpace X] (S : Finset α)
    (f : α → X) (hr : 0 < r) :
    ∃ B ⊆ S, (↑B : Set α).Pairwise (fun i j => r ≤ dist (f i) (f j)) ∧
      ∀ i ∈ S, ∃ j ∈ B, dist (f i) (f j) < r := by
  let D := fun i j => r ≤ dist (f i) (f j)
  let E := S.powerset.filter fun B : Finset α => (↑B : Set α).Pairwise D
  have h₀ : E.Nonempty := ⟨∅,by simp [E]⟩
  obtain ⟨B,hB,hmax⟩ := exists_max_image E card h₀
  obtain ⟨hB,hD⟩ := mem_filter.mp hB
  have hb := mem_powerset.mp hB
  refine ⟨B,hb,hD,?_⟩
  intro i hi
  by_contra! hn
  have he : i ∉ B := fun h => hr.not_ge ((hn i h).trans_eq (dist_self _))
  have hi' : insert i B ∈ E := by
    apply mem_filter.mpr
    refine ⟨mem_powerset.mpr (insert_subset hi hb),?_⟩
    have : Std.Symm D := ⟨fun a b ha => by unfold D at ha ⊢; rwa [dist_comm]⟩
    rw [coe_insert,Set.pairwise_insert_of_symm]
    exact ⟨hD,fun j hj _ => hn j hj⟩
  have hlt := hmax _ hi'
  rw [card_insert_of_notMem he] at hlt
  omega


theorem volume_bound [DecidableEq α] (S : Finset α) (f : α → V) {m : ℕ}
    (hr : 0 < r) (hrR : r ≤ R) (hf : ∀ i ∈ S, ‖f i‖ ≤ R)
    (hm : ∀ j ∈ S, (S.filter fun i => dist (f i) (f j) < r).card ≤ m) :
    (S.card:ℝ) ≤ (6*R/r)^finrank ℝ V * m := by
  obtain ⟨B,hb,hsep,hcov⟩ := finite_net S f hr
  let F := fun j => S.filter fun i => dist (f i) (f j) < r
  have hs : S ⊆ B.biUnion F := by
    intro i hi
    obtain ⟨j,hj,h⟩ := hcov i hi
    exact mem_biUnion.mpr ⟨j,hj,mem_filter.mpr ⟨hi,h⟩⟩
  have h₀ := (card_le_card hs).trans (card_biUnion_le_card_mul B F m (fun j h => hm j (hb h)))
  have h₁ := Nat.cast_le (α:=ℝ) |>.mpr h₀
  rw [Nat.cast_mul] at h₁
  exact h₁.trans (mul_le_mul_of_nonneg_right
    (packing hr hrR (fun i h => hf i (hb h)) hsep) (Nat.cast_nonneg _))

end Erdos89.Additive
