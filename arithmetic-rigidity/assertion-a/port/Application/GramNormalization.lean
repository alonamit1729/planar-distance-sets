module

public import Application.GramTest
public import Reusable.MeasureTheory.MarginalConvergence
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Normalizing the determinant test of §3.1

Compute the common log score exactly. Record integrability at both
exponents and convergence of the unnormalized slices under domination.
-/

@[expose] public section

open MeasureTheory Real Filter Topology

namespace PriceEntropy

variable {K : Type*} [RCLike K]
local notation "V" => EuclideanSpace K (Fin 2)
local notation "Y" => V × V
local notation "β" => (Module.finrank ℝ K : ℝ)

/-- Four-thirds power of the Lebesgue norm of a test. -/
noncomputable def slicePower (w : Y → ℝ) : ℝ := ∫ y, |w y| ^ (4 / 3 : ℝ)

/-- Normalize the test before computing the squared marginals. -/
noncomputable def normalizeSliceTest (w : Y → ℝ) (y : Y) : ℝ :=
  slicePower w ^ (-(3 / 4) : ℝ) * w y

/-- Normalization has unit power integral on nonnegative functions of
positive, finite power mass. -/
theorem normalizeSliceTest_power {w : Y → ℝ} (hn : ∀ y, 0 ≤ w y)
    (hz : 0 < slicePower w) :
    (∫ y, normalizeSliceTest w y ^ (4 / 3 : ℝ)) = 1 := by
  have he : (∫ y, w y ^ (4 / 3 : ℝ)) = slicePower w := by
    simp only [slicePower, abs_of_nonneg (hn _)]
  simp_rw [normalizeSliceTest, Real.mul_rpow (rpow_nonneg hz.le _) (hn _)]
  rw [integral_const_mul, he, ← rpow_mul hz.le, show -(3 / 4 : ℝ) * (4 / 3) = -1 by norm_num,
    rpow_neg_one, inv_mul_cancel₀ hz.ne']

/-- Effect of normalization on the slice score. -/
theorem sliceC_normalize (u : V) (w : Y → ℝ) :
    sliceC u (normalizeSliceTest w) =
      (slicePower w ^ (-(3 / 4) : ℝ)) ^ 2 * sliceC u w := by
  simp only [sliceC, normalizeSliceTest, integral_const_mul, mul_pow]

/-- Separate the logarithm of the normalization from the slice logarithm. -/
theorem log_sliceC_normalize {u : V} {w : Y → ℝ} (hz : 0 < slicePower w)
    (hc : 0 < sliceC u w) :
    log (sliceC u (normalizeSliceTest w)) = log (sliceC u w) - 3 / 2 * log (slicePower w) := by
  rw [sliceC_normalize, log_mul (pow_pos (rpow_pos_of_pos hz _) _).ne' hc.ne',
    log_pow, log_rpow hz, Nat.cast_ofNat]
  ring

/-- The power integral of the base test is positive, so it is genuinely
integrable in degree four-thirds. -/
theorem slicePower_gramTest_pos (K : Type*) [RCLike K] : 0 < slicePower (gramTest (K := K)) := by
  obtain ⟨ha,hb⟩ := radialMass_ratio K
  simp only [slicePower, abs_of_pos (gramTest_pos _), gramTest_power K, hb]
  positivity

/-- The squared marginal of the base test is strictly positive. -/
theorem sliceC_gramTest_pos {u : V} (hu : ‖u‖ = 1) : 0 < sliceC u gramTest := by
  obtain ⟨ha,hb⟩ := radialMass_ratio K
  rw [sliceC_gramTest hu, hb]
  positivity

/-- Integrability on every row, with no exceptional offset. -/
theorem integrable_gramTest_row {u : V} (hu : ‖u‖ = 1) (s : V) :
    Integrable (fun t : V => gramTest (offsetChart u (s,t))) := by
  obtain ⟨ha,hb⟩ := radialMass_ratio K
  apply Integrable.of_integral_ne_zero
  rw [gramTest_row hu, hb]
  exact ne_of_gt (by positivity)

/-- The reference logarithm in (3.6) is exact in every unit direction. -/
theorem gramTest_calibration {u : V} (hu : ‖u‖ = 1) :
    2 * log (sliceC u (normalizeSliceTest gramTest)) = log (β + 1) := by
  obtain ⟨ha,hb⟩ := radialMass_ratio K
  have hp : 0 < β + 1 := by positivity
  have hb' : 0 < radialMass K (3 * β / 2) := hb.symm ▸ mul_pos hp ha
  rw [log_sliceC_normalize (slicePower_gramTest_pos K) (sliceC_gramTest_pos hu), sliceC_gramTest hu]
  simp only [slicePower, abs_of_pos (gramTest_pos _), gramTest_power K]
  rw [log_mul (pow_pos hb' _).ne' ha.ne', log_mul ha.ne' hb'.ne', log_pow,
    Nat.cast_ofNat, hb, log_mul hp.ne' ha.ne']
  ring

/-- Domination by the base test gives convergence of the squared
marginal in a fixed direction. This does not use total integrability
of the determinant test in degree one. -/
theorem tendsto_sliceC_gramTest {u : V} (hu : ‖u‖ = 1)
    {F : ℕ → Y → ℝ} (hm : ∀ n, Measurable (F n))
    (hb : ∀ n y, |F n y| ≤ gramTest y)
    (hl : ∀ y, Tendsto (fun n => F n y) atTop (𝓝 (gramTest y))) :
    Tendsto (fun n => sliceC u (F n)) atTop (𝓝 (sliceC u gramTest)) := by
  let : MeasurableSpace K := borel K
  have : BorelSpace K := ⟨rfl⟩
  have hchart := (measurePreserving_offsetChart hu).measurable
  have hi : Integrable (fun s : V => (∫ t, gramTest (offsetChart u (s,t)))^2) :=
    Integrable.of_integral_ne_zero (sliceC_gramTest_pos hu).ne'
  have hh := tendsto_integral_sq_norm_marginal
    (F := fun n => F n ∘ offsetChart u) (f := gramTest ∘ offsetChart u)
    (gramTest ∘ offsetChart u) (fun n => ((hm n).comp hchart).stronglyMeasurable)
    (ae_of_all _ (integrable_gramTest_row hu)) hi
    (fun n => ae_of_all _ fun s => ae_of_all _ fun t => by
      rw [Real.norm_eq_abs]; exact hb n _)
    (ae_of_all _ fun s => ae_of_all _ fun t => hl _)
  simp only [Real.norm_eq_abs, sq_abs] at hh
  exact hh

end PriceEntropy
