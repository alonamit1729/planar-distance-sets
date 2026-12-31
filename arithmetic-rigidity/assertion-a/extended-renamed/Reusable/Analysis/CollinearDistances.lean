module

public import Mathlib.Analysis.Normed.Group.AddTorsor
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Choose

/-! # Distances from an endpoint of a finite collinear set -/

public section

namespace Finset

/-- A finite nonempty collinear set in a real normed affine space has a
point from which all of its points are at distinct distances. -/
theorem exists_injOn_dist_of_collinear {V P : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [PseudoMetricSpace P] [NormedAddTorsor V P] {s : Finset P}
    (hs : s.Nonempty) (hc : Collinear ℝ (s : Set P)) :
    ∃ p ∈ s, Set.InjOn (dist p) (s : Set P) := by
  obtain ⟨a, v, hv⟩ := (collinear_iff_exists_forall_eq_smul_vadd _).mp hc
  choose! t ht using hv
  obtain ⟨p, hp, hmin⟩ := s.exists_min_image t hs
  have hd (q) (hq : q ∈ s) : dist p q = (t q - t p) * ‖v‖ := by
    calc
      _ = dist (t q • v +ᵥ a) (t p • v +ᵥ a) :=
        (dist_comm p q).trans (congrArg₂ dist (ht q hq) (ht p hp))
      _ = _ := by
        rw [dist_vadd_cancel_right, dist_eq_norm, ← sub_smul, norm_smul, Real.norm_eq_abs,
          abs_of_nonneg (sub_nonneg.mpr (hmin q hq))]
  refine ⟨p, hp, ?_⟩
  intro q hq r hr h
  rw [hd q hq, hd r hr] at h
  by_cases h₀ : v = 0
  · rw [ht q hq, ht r hr, h₀, smul_zero, smul_zero]
  · rw [ht q hq, ht r hr, sub_left_inj.mp (mul_right_cancel₀ (norm_ne_zero_iff.mpr h₀) h)]

end Finset
