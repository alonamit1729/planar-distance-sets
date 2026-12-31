module

public import Mathlib.Analysis.Normed.Group.Constructions
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# A uniformly separated antipodal labeling

Choose a maximal coordinate using only the vector of absolute values so
that ties are broken identically at antipodes. Uniform continuity on a
compact set then separates opposite signs at a common maximal coordinate.
-/

public section
open Finset Metric

namespace Antipodal

private theorem compact_unit_sum {I : Type} [Fintype I] [Nonempty I] :
    let s := {x : I → ℝ | ∑ i, |x i| = 1}
    IsCompact s ∧ s.Nonempty := by
  classical
  intro s
  refine ⟨?_, ?_⟩
  · apply (isCompact_closedBall (0 : I → ℝ) 1).of_isClosed_subset
    · exact isClosed_eq (continuous_finsetSum _ fun i _ => (continuous_apply i).abs)
        continuous_const
    · intro x hx
      change ∑ i, |x i| = 1 at hx
      rw [mem_closedBall, dist_zero_right]
      refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i => ?_
      rw [Real.norm_eq_abs, ← hx]
      exact single_le_sum (f := fun j => |x j|) (fun j _ => abs_nonneg _) (mem_univ i)
  · obtain ⟨i⟩ := ‹Nonempty I›
    refine ⟨(fun j => if i = j then (1 : ℝ) else 0), ?_⟩
    simp [s, apply_ite]

private theorem same_sign_of_close {a b : ℝ} (h : |a - b| < |a|) :
    (0 < a) ↔ (0 < b) := by
  obtain ⟨h₁,h₂⟩ := abs_lt.mp h
  constructor
  · intro ha
    rw [abs_of_pos ha] at h₂
    exact (sub_lt_self_iff a).mp h₂
  · intro hb
    by_contra! ha
    rw [abs_of_nonpos ha, neg_neg] at h₁
    exact (sub_lt_self a hb).not_gt h₁


/-- A continuous odd map nonvanishing on the unit 1-sphere gives an
antipodal labeling of the cross-polytope boundary by signed output
coordinates. Oppositely labeled points are uniformly separated. -/
theorem exists_label {I J : Type} [Fintype I] [Fintype J] [Nonempty I]
    (f : (I → ℝ) → (J → ℝ)) (hc : ContinuousOn f {x | ∑ i, |x i| = 1})
    (ho : ∀ x, (∑ i, |x i|) = 1 → f (-x) = - f x)
    (hn : ∀ x, (∑ i, |x i|) = 1 → f x ≠ 0) :
    ∃ (L : (I → ℝ) → J × Bool) (ε : ℝ), 0 < ε ∧
      (∀ x : I → ℝ, (∑ i, |x i|) = 1 → L (-x) = ((L x).1, !(L x).2)) ∧
      (∀ x y : I → ℝ, (∑ i, |x i|) = 1 → (∑ i, |y i|) = 1 →
        dist x y < ε → (L x).1 = (L y).1 → (L x).2 = (L y).2) := by
  classical
  obtain ⟨hcompact, hs⟩ := compact_unit_sum (I := I)
  obtain ⟨z, hz', hm⟩ := hcompact.exists_isMinOn hs hc.norm
  have hmin : 0 < ‖f z‖ := norm_pos_iff.mpr (hn z hz')
  obtain ⟨ε, hε, he⟩ := uniformContinuousOn_iff.mp
    (hcompact.uniformContinuousOn_of_continuous hc) _ hmin
  have hJ : (univ : Finset J).Nonempty := by
    by_contra h
    exact hn z hz' (funext fun j => False.elim (h ⟨j, mem_univ _⟩))
  choose k _ hk using fun v : J → ℝ => univ.exists_max_image v hJ
  let j (x : I → ℝ) := k fun i => |f x i|
  have jm (x : I → ℝ) : ‖f x‖ ≤ |f x (j x)| := by
    refine (pi_norm_le_iff_of_nonneg (abs_nonneg _)).mpr fun i => ?_
    rw [Real.norm_eq_abs]
    exact hk (fun i => |f x i|) i (mem_univ _)
  refine ⟨(fun x => (j x, decide (0 < f x (j x)))), ε, hε, ?_, ?_⟩
  · intro x hx
    have hneg : j (-x) = j x := by simp [j, ho x hx]
    have hne := abs_pos.mp (lt_of_lt_of_le hmin ((hm hx).trans (jm x)))
    change (j (-x), decide (0 < f (-x) (j (-x)))) = (j x, !decide (0 < f x (j x)))
    rw [ho x hx, hneg, Pi.neg_apply]
    rcases lt_or_gt_of_ne hne with ht | ht
    · simp [ht, ht.not_gt]
    · simp [ht, ht.not_gt]
  · intro x y hx hy hxy hij
    change j x = j y at hij
    have hd := he x hx y hy hxy
    rw [dist_eq_norm] at hd
    have hlt := (norm_le_pi_norm (f x - f y) (j x)).trans_lt hd
    rw [Real.norm_eq_abs, Pi.sub_apply] at hlt
    change decide (0 < f x (j x)) = decide (0 < f y (j y))
    rw [← hij, decide_eq_decide]
    exact same_sign_of_close (hlt.trans_le ((hm hx).trans (jm x)))

end Antipodal
