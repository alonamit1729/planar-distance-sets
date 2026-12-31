module

public import Application.SpatialInput

/-! # The cell and plane families used in §2.6 -/

public section

open Finset

namespace PriceEntropy

/-- Combinatorial output of a partition of degree `d`. After keeping
at least a fraction 1/m of the points, all except the charged points
retain at least half the threshold within one family. -/
@[expose] def RichCellCover (C : ℝ) (m : ℕ) : Prop :=
  ∀ (L : Finset (ℂ × ℂ)) (P : Finset (ℂ × ℝ)) (s : ℝ) (j d : ℕ),
    1 ≤ s → PlaneCap L s → 12 ≤ j → (∀ p ∈ P, j ≤ through L p) → 1 ≤ d →
    ∃ (U V : Finset (Finset (ℂ × ℂ))) (E Q : Finset (ℂ × ℝ)),
      Q ⊆ P ∧ P.card ≤ m * Q.card ∧
      (∀ A ∈ U, (A.card:ℝ) ≤ C * (L.card:ℝ) / (d:ℝ)^2) ∧
      (∑ A ∈ U, A.card) ≤ (d+1)*L.card ∧
      (∀ A ∈ V, (A.card:ℝ) ≤ s) ∧ (∑ A ∈ V, A.card) ≤ L.card ∧
      E.card * j ≤ 6*d*L.card ∧ ∀ p ∈ Q, p ∈ E ∨ ∃ A ∈ U ∪ V, j ≤ 2 * through A p

end PriceEntropy
