module

public import Application.MiddleIncidence
public import Mathlib.Analysis.Complex.Basic

/-!
# Spatial point-line incidence hypothesis

A nonhorizontal line in ℂ × ℝ is encoded by its intercept and slope. The
hypothesis permits any upper bound m for the number of points, by monotonicity.
Every affine plane is tested using a nonzero real-linear functional.
-/

@[expose] public section

open Finset

namespace PriceEntropy

/-- Number of lines from a finite family passing through a given spatial point. -/
noncomputable def through (L : Finset (ℂ × ℂ)) (p : ℂ × ℝ) : ℕ :=
  (L.filter fun l => p.1 = l.1 + (p.2 : ℂ) * l.2).card

/-- The coplanarity restriction with real cap n. -/
def PlaneCap (L : Finset (ℂ × ℂ)) (n : ℝ) : Prop :=
  ∀ (φ : (ℂ × ℝ) →ₗ[ℝ] ℝ), φ ≠ 0 → ∀ (c : ℝ) (J : Finset (ℂ × ℂ)), J ⊆ L →
    (∀ l ∈ J, ∀ s : ℝ, φ (l.1 + (s : ℂ) * l.2, s) = c) → (J.card : ℝ) ≤ n

/-- The external spatial incidence theorem in the form needed here. This
statement is used as a hypothesis, including its constant C. -/
def SpatialBound (C : ℝ) : Prop :=
  ∀ (B : Finset (ℂ × ℝ)) (L : Finset (ℂ × ℂ)) (m n : ℝ), (B.card : ℝ) ≤ m → 1 ≤ n →
    PlaneCap L n →
    (∑ p ∈ B, (through L p : ℝ)) ≤ C *
      (m ^ (1 / 2 : ℝ) * (L.card : ℝ) ^ (3 / 4 : ℝ) +
        m ^ (2 / 3 : ℝ) * (L.card : ℝ) ^ (1 / 3 : ℝ) * n ^ (1 / 3 : ℝ) +
        m + L.card)

/-- Matches for a direct motion in the complex plane. -/
noncomputable def directMatches {X : Type*} [Fintype X] (z : X → ℂ) (u t : ℂ) :
    Finset (X × X) := univ.filter fun a => u * z a.1 + t = z a.2

/-- Elementary membership criterion for the actual match sets. -/
theorem mem_directMatches {X : Type*} [Fintype X] {z : X → ℂ} {u t : ℂ} {a : X × X} :
    a ∈ directMatches z u t ↔ u * z a.1 + t = z a.2 := by simp [directMatches]

end PriceEntropy
