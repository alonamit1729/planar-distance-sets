module

public import Application.FloorScale
public import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Volume at the truncation radius of §4

Pass to orthonormal coordinates and enclose the Euclidean ball in a cube.
This avoids a dimension-dependent estimate for the gamma function.
-/

public section

open Real MeasureTheory

namespace PriceEntropy

/-- Logarithmic volume bound for the enclosing cube at any scale of §4, valid
also in dimension zero. -/
theorem ball_volume_of_one_le {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X] {Q V : ℝ}
    (hv : 1 ≤ V) (hd : (Module.finrank ℝ X : ℝ) ≤ 80 * Q ^ 2) :
    (volume : Measure X).real (Metric.closedBall (0 : X) (exp (2 * V))) ≤
      exp (240 * Q ^ 2 * V) := by
  let b := stdOrthonormalBasis ℝ X
  let z : Fin (Module.finrank ℝ X) → ℝ := 0
  have hmap := (PiLp.volume_preserving_ofLp _).comp b.measurePreserving_repr
  have hmeas := (Metric.isClosed_closedBall (x := z) (ε := exp (2 * V))).measurableSet
  have hsubset : Metric.closedBall (0 : X) (exp (2 * V)) ⊆
      (WithLp.ofLp ∘ b.repr) ⁻¹' Metric.closedBall z (exp (2 * V)) := by
    intro x hx
    rw [Metric.mem_closedBall, dist_zero_right] at hx
    rw [Set.mem_preimage, Function.comp_apply, Metric.mem_closedBall,
      show z = 0 from rfl, dist_zero_right, pi_norm_le_iff_of_nonneg (exp_pos _).le]
    intro i
    exact (PiLp.norm_apply_le (b.repr x) i).trans ((b.repr.norm_map x).le.trans hx)
  refine le_trans (measureReal_mono (μ := volume) hsubset ?_) ?_
  · rw [hmap.measure_preimage hmeas.nullMeasurableSet]
    exact measure_closedBall_lt_top.ne
  · rw [hmap.measureReal_preimage hmeas.nullMeasurableSet, Measure.real,
      Real.volume_pi_closedBall z (exp_pos _).le, ENNReal.toReal_ofReal (by positivity),
      Fintype.card_fin]
    exact floor_volume hv hd

/-- Logarithmic volume bound for the Euclidean truncation in §4.3, valid
also in dimension zero. -/
theorem ball_volume {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X] {Q V : ℝ}
    (hQ : 4 ≤ Q) (hV : Q ^ 30 ≤ V) (hd : (Module.finrank ℝ X : ℝ) ≤ 80 * Q ^ 2) :
    (volume : Measure X).real (Metric.closedBall (0 : X) (exp (2 * V))) ≤
      exp (240 * Q ^ 2 * V) := by
  have hv : 1 ≤ V := (one_le_pow₀ (show 1 ≤ Q by linarith only [hQ])).trans hV
  exact ball_volume_of_one_le hv hd

end PriceEntropy
