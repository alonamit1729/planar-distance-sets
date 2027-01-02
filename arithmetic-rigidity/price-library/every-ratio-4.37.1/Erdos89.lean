module

public import Erdos89.BoxImprovement
public import Erdos89.Reduction
public import Erdos89.External.Grid

@[expose] public section

/-!
# Erdős problem 89 — distinct distances in the Euclidean plane

The uniform theorem from the overview is `Erdos89.erdos_89`.
Its statement uses ordinary sets, the Euclidean metric and the cardinality
of the set of nonzero lengths. The constant is chosen before the point set.

* `planar_bound` combines the degree bound, first box, improvement and
  terminal count through the iteration of the overview.
* `erdos_89_lower` states the lower bound for the minimum.
* `erdos_89_theta` adjoins the separate upper bound from the square grid.
-/

noncomputable section
open Filter Asymptotics
open scoped Classical

namespace Erdos89

/-- Uniform lower bound for finite point configurations. -/
theorem planar_bound : PlanarBound :=
  planar_of_assertions degree_bound first_box
    (by norm_num [Rotation.Signal.Wide.Terminal.Rebox.exponent])
    zero_le_one box_improvement terminal_bound

/-- A finset statement with the distance set expanded. Ordered segments
give the same lengths as unordered segments, and the diagonal is excluded. -/
theorem erdos_89_finset :
    ∃ c : ℝ, 0 < c ∧ ∀ P : Finset (EuclideanSpace ℝ (Fin 2)), 2 ≤ P.card →
      c * (P.card : ℝ) / Real.sqrt (Real.log P.card) ≤
        ((P.offDiag.image fun xy => dist xy.1 xy.2).card : ℝ) :=
  planar_bound

/-- The main theorem, with the notation of the manuscript expanded. -/
theorem erdos_89 :
    ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 2 ≤ n →
      ∀ P : Set (EuclideanSpace ℝ (Fin 2)), P.ncard = n →
        c * (n : ℝ) / Real.sqrt (Real.log n) ≤
          (({r : ℝ | ∃ x ∈ P, ∃ y ∈ P, x ≠ y ∧ dist x y = r}).ncard : ℝ) := by
  obtain ⟨c,hc,h⟩ := planar_bound
  refine ⟨c,hc,fun n hn P hP => ?_⟩
  have hf : P.Finite := Set.finite_of_ncard_pos (by omega)
  have hs : hf.toFinset.card = n := (Set.ncard_eq_toFinset_card P hf).symm.trans hP
  have he : {r : ℝ | ∃ x ∈ P, ∃ y ∈ P, x ≠ y ∧ dist x y = r} =
      (distanceSet hf.toFinset : Set ℝ) := by
    ext r
    simp only [Set.mem_ofPred_eq,Finset.mem_coe,mem_distanceSet,Set.Finite.mem_toFinset]
  rw [he,Set.ncard_coe_finset,← hs]
  exact h _ (by omega)

/-- The extremal form with D(n) the minimum over all n-point sets. -/
theorem erdos_89_lower : ErdosBound :=
  planar_iff_bigO.mp planar_bound

/-- Combining the lower bound with the independent square-grid construction. -/
theorem erdos_89_theta :
    (fun n : ℕ => (minimalDistinctDistances Plane n : ℝ)) =Θ[atTop]
      (fun n : ℕ => (n : ℝ) / Real.sqrt (Real.log n)) :=
  ⟨grid_upper_bound, erdos_89_lower⟩

end Erdos89
