import Mathlib

/-!
# Request 3 in Lean: the two counts and the statement that is missing

Written by Claude, 30 December 2026. Lean 4.36.0, Mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842.
Only Mathlib is imported. Nothing of substance is proved here: the file fixes the meaning of `Q`,
of `E` and of the statement `Supply`, so that an answer can refer to them.
-/

open Filter Real Finset

namespace Requests

/-- The number of distinct distances, in the form used by `PriceEntropy.assertion_A`. -/
noncomputable def distances (P : Finset ℂ) : ℕ :=
  (P.offDiag.image (fun s => dist s.1 s.2)).card

/-- `Q(P)`: the number of ordered pairs of ordered segments of equal length. In PriceEntropy24 this
is `(sameFiberPairs (orderedSegments Y) (orderedSegments Y) (segmentLength z)).card`. -/
noncomputable def comparisons (P : Finset ℂ) : ℕ :=
  ((P.offDiag ×ˢ P.offDiag).filter (fun q => dist q.1.1 q.1.2 = dist q.2.1 q.2.2)).card

/-- `E(P)`: the additive energy, the number of quadruples with `a - b = c - d`. -/
noncomputable def energy (P : Finset ℂ) : ℕ :=
  (((P ×ˢ P) ×ˢ (P ×ˢ P)).filter (fun q => q.1.1 - q.1.2 = q.2.1 - q.2.2)).card

/-- The supply statement with constants `C` and `δ`: for large `n`, every set of `n` points with at
most `C n / √(log 2n)` distances has a piece `Y` with at least `δ n` points and additive energy at
least `δ |Y|³`. -/
def Supply (C δ : ℝ) : Prop :=
  ∀ᶠ n : ℕ in atTop, ∀ P : Finset ℂ, P.card = n →
    (distances P : ℝ) ≤ C * n / √(log (2*(n:ℝ))) →
    ∃ Y ⊆ P, δ * n ≤ (Y.card : ℝ) ∧ δ * (Y.card : ℝ)^3 ≤ (energy Y : ℝ)

/-- The same with a loss: energy at least `|Y|³ / f n`, for a function `f` that may grow. -/
def SupplyWithLoss (C δ : ℝ) (f : ℕ → ℝ) : Prop :=
  ∀ᶠ n : ℕ in atTop, ∀ P : Finset ℂ, P.card = n →
    (distances P : ℝ) ≤ C * n / √(log (2*(n:ℝ))) →
    ∃ Y ⊆ P, δ * n ≤ (Y.card : ℝ) ∧ (Y.card : ℝ)^3 / f n ≤ (energy Y : ℝ)

/-- The missing step: the supply statement for some constant above that of the triangular
lattice, `c_△ = 0.70449…`, and some `δ > 0`. -/
def MissingStep : Prop := ∃ C δ : ℝ, (0.7045 : ℝ) < C ∧ 0 < δ ∧ Supply C δ

/-- A loss is the constant case. -/
theorem supply_iff_loss (C δ : ℝ) (hδ : 0 < δ) : Supply C δ ↔ SupplyWithLoss C δ (fun _ => 1/δ) := by
  have key : ∀ x : ℝ, x / (1/δ) = δ * x := fun x => by field_simp
  unfold Supply SupplyWithLoss
  simp only [key]

end Requests

#print axioms Requests.supply_iff_loss
