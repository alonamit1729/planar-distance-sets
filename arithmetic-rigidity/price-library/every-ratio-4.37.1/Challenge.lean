module

public import Mathlib

public section

/-!
# Erdős problem 89 — statements for independent comparison

The two holes belong to the statement file only. Comparator checks each
against the corresponding proof in the separately compiled Solution module.
-/

open Filter Asymptotics
open scoped Classical

namespace Erdos89

/-- Theorem 1.1. A single positive constant works for every planar set of
cardinality n ≥ 2. The set of lengths excludes the diagonal and ignores
multiplicity. Positive ncard implies finiteness. -/
theorem planar_distinct_distances :
    ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 2 ≤ n →
      ∀ P : Set (EuclideanSpace ℝ (Fin 2)), P.ncard = n →
        c * (n : ℝ) / Real.sqrt (Real.log n) ≤
          (({r : ℝ | ∃ x ∈ P, ∃ y ∈ P, x ≠ y ∧ dist x y = r}).ncard : ℝ) :=
  by sorry

/-- Erdős problem 89. Minimise the number of different lengths over all
n-point sets in the Euclidean plane. The infimum is taken in the natural
numbers. The two-sided bound is as n tends to infinity. -/
theorem minimal_distinct_distances_theta :
    (fun n : ℕ =>
      ((sInf {m : ℕ | ∃ P : Finset (EuclideanSpace ℝ (Fin 2)), P.card = n ∧
        (P.offDiag.image fun xy => dist xy.1 xy.2).card = m} : ℕ) : ℝ)) =Θ[atTop]
      (fun n : ℕ => (n : ℝ) / Real.sqrt (Real.log n)) :=
  by sorry

end Erdos89
