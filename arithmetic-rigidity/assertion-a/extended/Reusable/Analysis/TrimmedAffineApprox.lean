module

public import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Choose

/-!
# Attainment of trimmed uniform affine approximation

For each retained sample the realizable value vectors form a closed subspace
of a finite product. The sup distance to that subspace is attained, even
when the space of coefficients is infinite-dimensional. Taking a minimum
over the admissible subsets then yields a single optimal affine functional.
-/

public section

namespace Finset

variable {Y E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

private theorem exists_affine_min (v : Y → E) (z : Y → ℂ) (S : Finset Y) :
    ∃ (s : ℝ) (f : E →L[ℂ] ℂ) (c : ℂ), 0 ≤ s ∧
      (∀ x ∈ S, ‖z x - (f (v x) + c)‖ ≤ s) ∧
      ∀ (g : E →L[ℂ] ℂ) (b : ℂ) (r : ℝ), 0 ≤ r →
        (∀ x ∈ S, ‖z x - (g (v x) + b)‖ ≤ r) → s ≤ r := by
  let L : ((E →L[ℂ] ℂ) × ℂ) →ₗ[ℂ] (↥S → ℂ) :=
    { toFun := fun p x => p.1 (v x.val) + p.2
      map_add' := by
        intro p q
        funext x
        exact add_add_add_comm (p.1 (v x.val)) (q.1 (v x.val)) p.2 q.2
      map_smul' := by
        intro a p
        funext x
        exact (smul_add a (p.1 (v x.val)) p.2).symm }
  let w : ↥S → ℂ := fun x => z x.val
  obtain ⟨y, hy, he⟩ := L.range.isClosed_of_finiteDimensional.exists_infDist_eq_dist
    ⟨0, L.range.zero_mem⟩ w
  obtain ⟨⟨f, c⟩, rfl⟩ := LinearMap.mem_range.mp hy
  refine ⟨dist w (L (f, c)), f, c, dist_nonneg, ?_, ?_⟩
  · intro x hx
    rw [dist_eq_norm]
    exact norm_le_pi_norm (w - L (f, c)) ⟨x, hx⟩
  · intro g b r hr hfit
    rw [← he]
    refine (Metric.infDist_le_dist_of_mem (L.mem_range_self (g, b))).trans ?_
    rw [dist_eq_norm]
    exact (pi_norm_le_iff_of_nonneg hr).mpr fun x => hfit x.val x.property

/-- Among subsets of at least `k` observations, the least uniform error of
a continuous complex affine functional is attained. The threshold is real,
and the explicit nonnegativity constraint covers the empty sample. -/
theorem exists_trimmed_affine_min (P : Finset Y) (v : Y → E) (z : Y → ℂ)
    (k : ℝ) (hk : k ≤ P.card) :
    ∃ (s : ℝ) (f : E →L[ℂ] ℂ) (c : ℂ) (S : Finset Y),
      0 ≤ s ∧ S ⊆ P ∧ k ≤ S.card ∧ (∀ x ∈ S, ‖z x - (f (v x) + c)‖ ≤ s) ∧
      ∀ T ⊆ P, k ≤ T.card → ∀ (g : E →L[ℂ] ℂ) (b : ℂ) (r : ℝ), 0 ≤ r →
        (∀ x ∈ T, ‖z x - (g (v x) + b)‖ ≤ r) → s ≤ r := by
  choose s f c hs hfit hmin using exists_affine_min v z
  let A := P.powerset.filter fun T => k ≤ T.card
  have hP : P ∈ A := mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl _), hk⟩
  obtain ⟨S, hS, hopt⟩ := A.exists_min_image s ⟨P, hP⟩
  obtain ⟨hsub, hsize⟩ := mem_filter.mp hS
  refine ⟨s S, f S, c S, S, hs S, mem_powerset.mp hsub, hsize, hfit S, ?_⟩
  intro T hT hkT g b r hr h
  exact (hopt T (mem_filter.mpr ⟨mem_powerset.mpr hT, hkT⟩)).trans (hmin T g b r hr h)

end Finset
