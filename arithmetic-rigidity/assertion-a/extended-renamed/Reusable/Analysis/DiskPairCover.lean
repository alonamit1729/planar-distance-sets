module

public import Reusable.Analysis.ProjectionNet
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# A finite ball cover capturing all nearby pairs

A maximal separated sample provides centers. A local packing argument bounds the
sum of cluster sizes without any bound on the size or diameter of the sample.
-/

public section

open Metric Module

namespace Finset

/-- For a finite indexed family in a real normed space of dimension `d`, there are
clusters of radius `R` centered at sample points, with total size at most `5 ^ d`
times the sample size. Every pair at distance at most `R / 2` lies together in
some cluster. Different indices may represent the same point. -/
theorem exists_ball_pair_cover {Y E : Type*} [Fintype Y] [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] (f : Y → E) {R : ℝ} (hR : 0 < R) :
    ∃ (A : Finset Y) (s : Y → Finset Y),
      (∀ i ∈ A, ∀ x ∈ s i, ‖f x - f i‖ ≤ R) ∧
      (∑ i ∈ A, ((s i).card : ℝ)) ≤ 5 ^ finrank ℝ E * (Fintype.card Y : ℝ) ∧
      ∀ x y, ‖f x - f y‖ ≤ R / 2 → ∃ i ∈ A, x ∈ s i ∧ y ∈ s i := by
  classical
  let sep (i j : Y) := R / 2 < dist (f i) (f j)
  let fam := (univ : Finset Y).powerset.filter fun t : Finset Y => (t : Set Y).Pairwise sep
  have hmem (t : Finset Y) : t ∈ fam ↔ (t : Set Y).Pairwise sep := by simp [fam]
  obtain ⟨A, hA, hmax⟩ := exists_max_image fam card ⟨∅, (hmem _).mpr (by simp)⟩
  have hsep := (hmem A).mp hA
  let s (i : Y) := univ.filter fun x => ‖f x - f i‖ ≤ R
  refine ⟨A, s, fun _ _ _ hx => (mem_filter.mp hx).2, ?_, ?_⟩
  · -- Count the centers within distance R of a given sample point.
    have hcount (x : Y) :
        ((A.filter fun i => ‖f x - f i‖ ≤ R).card : ℝ) ≤ 5 ^ finrank ℝ E := by
      let B := A.filter fun i => ‖f x - f i‖ ≤ R
      have hrad (i : Y) (hi : i ∈ B) : ‖f i - f x‖ ≤ R := by
        rw [norm_sub_rev]
        exact (mem_filter.mp hi).2
      have hd : (B : Set Y).PairwiseDisjoint fun i => ball (f i - f x) (R / 4) := by
        intro i hi j hj hij
        apply ball_disjoint_ball
        rw [dist_sub_right]
        have hh : R / 2 < dist (f i) (f j) :=
          hsep (mem_filter.mp hi).1 (mem_filter.mp hj).1 hij
        linarith
      have h := card_le_of_disjoint_ball_family hR.le (by positivity : 0 < R / 4) hrad hd
      rw [show (1 : ℝ) + R / (R / 4) = 5 by field_simp; ring] at h
      exact h
    calc
      (∑ i ∈ A, ((s i).card : ℝ)) = ∑ x : Y,
          ((A.filter fun i => ‖f x - f i‖ ≤ R).card : ℝ) := by
        unfold s
        simp_rw [← sum_boole]
        rw [sum_comm]
      _ ≤ ∑ _x : Y, (5 : ℝ) ^ finrank ℝ E := sum_le_sum fun x _ => hcount x
      _ = _ := by rw [sum_const, card_univ, nsmul_eq_mul, mul_comm]
  · intro x y hxy
    have hc : ∃ i ∈ A, dist (f x) (f i) ≤ R / 2 := by
      by_contra! h
      have hx : x ∉ A := fun hx => by
        have hh := h x hx
        rw [dist_self] at hh
        linarith
      have hins : insert x A ∈ fam := by
        rw [hmem, coe_insert, Set.pairwise_insert_of_notMem hx]
        refine ⟨hsep, fun i hi => ⟨h i hi, ?_⟩⟩
        unfold sep
        rw [dist_comm]
        exact h i hi
      have hh := hmax _ hins
      rw [card_insert_of_notMem hx] at hh
      exact Nat.not_succ_le_self _ hh
    obtain ⟨i, hi, hxi⟩ := hc
    rw [← dist_eq_norm] at hxy
    refine ⟨i, hi, mem_filter.mpr ⟨mem_univ _, ?_⟩, mem_filter.mpr ⟨mem_univ _, ?_⟩⟩
    · rw [← dist_eq_norm]
      linarith
    · rw [← dist_eq_norm]
      linarith only [hxy, hxi, dist_triangle_left (f y) (f i) (f x)]

end Finset
