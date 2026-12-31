module

public import Application.RoutedBlock
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Uniform weak single-block inequality

Calibration is uniform in the label type and law. The two truncation errors
are controlled by one common lower bound on the cap and its separation
from the endpoint scale.
-/

public section

open MeasureTheory Real Filter

namespace PriceEntropy.BlockLaw

variable {K : Type*} [RCLike K]
  {W : ℕ → Finset (EuclideanSpace K (Fin 2) × EuclideanSpace K (Fin 2) → ℝ)}

/-- For all sufficiently late lists the deficit is bounded below by minus
the calibration tolerance and the two explicit exponential errors. -/
theorem eventually_deficit_lower_with_errors (hw : SliceLists W) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ j in atTop, ∀ {ι : Type*} [Fintype ι] [Nonempty ι] (P : BlockLaw K ι),
      -ε - 2 * exp (P.M - P.D) - 3 * exp (-2 * P.D) ≤ P.deficit (W j) := by
  filter_upwards [route_budget hw hε] with j hj
  intro ι _ _ P
  obtain ⟨R⟩ := P.route_nonempty
  obtain ⟨_,hl,heq,hd,ht⟩ := hj R
  have hlo : 0 ≤ R.energy (W j) + (3 * exp (-2 * P.D) + ε) :=
    (integral_nonneg (fun y => hl y)).trans_eq heq
  have hz := ht (fun _ _ _ => 0) (fun _ _ => measurable_const) (by simp)
  have hu : R.energy (W j) + 3 * exp (-2 * P.D) + R.missing ≤ P.slack (W j) :=
    (le_add_of_nonneg_right (by positivity)).trans hz
  unfold slack at hu
  linarith only [hd, hlo, hu]

/-- Weak inequality (3.1) with one threshold for the list index, the cap
and its separation from the endpoint scale, uniform over all block laws. -/
theorem eventually_deficit_lower (hw : SliceLists W) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ j ≥ N, ∀ {ι : Type*} [Fintype ι] [Nonempty ι] (P : BlockLaw K ι),
      (N : ℝ) ≤ P.D → P.M - P.D ≤ -(N : ℝ) → -ε ≤ P.deficit (W j) := by
  obtain ⟨m,hm⟩ := eventually_atTop.1
    (eventually_deficit_lower_with_errors hw (show 0 < ε/2 by positivity))
  obtain ⟨n,hn⟩ := exists_nat_gt (-log (ε/10))
  refine ⟨max m n, ?_⟩
  intro j hj ι _ _ P hD hM
  have hN : (n : ℝ) ≤ (max m n : ℕ) := Nat.cast_le.mpr (le_max_right _ _)
  have hs : exp (P.M - P.D) ≤ ε/10 := by
    rw [← Real.le_log_iff_exp_le (by positivity : 0 < ε/10)]
    linarith only [hM,hN,hn]
  have ht : exp (-2 * P.D) ≤ ε/10 := by
    rw [← Real.le_log_iff_exp_le (by positivity : 0 < ε/10)]
    linarith only [hD,hN,hn,P.cap]
  linarith only [hs,ht,hm j ((le_max_left _ _).trans hj) P]

end PriceEntropy.BlockLaw
