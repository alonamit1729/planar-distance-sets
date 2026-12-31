module

public import Application.GramNormalization
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Linear terms at the determinant test

The cross term from the squared marginal and the term from the normalizing
power have a common denominator. For signed compactly supported perturbations
their difference is exactly the test pairing with the two kernels in (3.3).
The identification uses Fubini on the perturbation, without an assumption
of finite total mass for the unperturbed determinant test.
-/

@[expose] public section

open MeasureTheory Real

namespace PriceEntropy

variable {K : Type*} [RCLike K]
local notation "V" => EuclideanSpace K (Fin 2)
local notation "Y" => V × V
local notation "β" => (Module.finrank ℝ K : ℝ)

/-- Relative cross term in the squared marginal of the determinant test. -/
noncomputable def sliceLinear (u : V) (φ : Y → ℝ) : ℝ :=
  (∫ s : V, (∫ t : V, gramTest (offsetChart u (s, t))) *
    (∫ t : V, φ (offsetChart u (s, t)))) / sliceC u gramTest

/-- Relative pairing with the cube root of the determinant test. -/
noncomputable def powerLinear (φ : Y → ℝ) : ℝ :=
  (∫ y : Y, gramTest y ^ (1 / 3 : ℝ) * φ y) / slicePower (gramTest (K := K))

private theorem sliceLinear_eq {u : V} (hu : ‖u‖ = 1) {φ : Y → ℝ}
    (hi : Integrable (fun y => φ y * (1 + ‖offset u y‖^2) ^ (-β))) :
    sliceLinear u φ =
      (∫ y, φ y * (1 + ‖offset u y‖^2) ^ (-β)) / slicePower (gramTest (K := K)) := by
  let : MeasurableSpace K := borel K
  have : BorelSpace K := ⟨rfl⟩
  let F := fun y => φ y * (1 + ‖offset u y‖^2) ^ (-β)
  have hm := measurePreserving_offsetChart hu
  have hm' : Integrable F ((volume.prod volume).map (offsetChart u)) := by
    rw [hm.map_eq]
    exact hi
  have he := integral_map hm.aemeasurable hm'.aestronglyMeasurable
  rw [hm.map_eq] at he
  have hf : Integrable (F ∘ offsetChart u) (volume.prod volume) :=
    hm.integrable_comp_of_integrable hi
  have hpair :
      (∫ s : V, (∫ t : V, gramTest (offsetChart u (s, t))) *
        (∫ t : V, φ (offsetChart u (s, t)))) =
        radialMass K (3 * β / 2) * ∫ y, F y := by
    rw [he, integral_prod (fun x => F (offsetChart u x)) hf, ← integral_const_mul (radialMass K (3 * β / 2))]
    apply integral_congr_ae
    refine ae_of_all _ fun s => ?_
    simp only [F, offset_offsetChart hu, integral_mul_const,
      gramTest_row hu]
    ring
  obtain ⟨ha, hb⟩ := radialMass_ratio K
  have hp : 0 < radialMass K (3 * β / 2) := hb.symm ▸ mul_pos (by positivity) ha
  have hden : sliceC u gramTest = radialMass K (3 * β / 2) * slicePower (gramTest (K := K)) := by
    simp only [sliceC_gramTest hu, slicePower, abs_of_pos (gramTest_pos _), gramTest_power K]
    ring
  rw [sliceLinear, hpair, hden, mul_div_mul_left _ _ hp.ne']

/-- Identification of the difference of the linear terms with the signed
kernel in (3.3). The perturbation can have either sign. -/
theorem gram_linear_difference {u : V} (hu : ‖u‖ = 1) {φ : Y → ℝ}
    (hc : Continuous φ) (hs : HasCompactSupport φ) :
    sliceLinear u φ - powerLinear φ =
      (∫ y : Y, φ y * ((1 + ‖offset u y‖^2) ^ (-β) - gramWeight y ^ (-β / 2))) /
        slicePower (gramTest (K := K)) := by
  have hc₁ : Continuous (fun y => (1 + ‖offset u y‖^2) ^ (-β)) :=
    (show Continuous (fun y => (1 : ℝ) + ‖offset u y‖^2) from
      continuous_const.add ((continuous_offset u).norm.pow 2)).rpow_const
      (fun y => Or.inl (ne_of_gt (by positivity)))
  have hc₂ : Continuous (fun y : Y => gramWeight y ^ (-β / 2)) :=
    (continuous_gramWeight K).rpow_const (fun y => Or.inl (gramWeight_pos y).ne')
  have hi : Integrable (fun y => φ y * (1 + ‖offset u y‖^2) ^ (-β)) :=
    (hc.mul hc₁).integrable_of_hasCompactSupport hs.mul_right
  have hj : Integrable (fun y => φ y * gramWeight y ^ (-β / 2)) :=
    (hc.mul hc₂).integrable_of_hasCompactSupport hs.mul_right
  have he (y : Y) : gramTest y ^ (1 / 3 : ℝ) * φ y = φ y * gramWeight y ^ (-β / 2) := by
    rw [gramTest, ← rpow_mul (gramWeight_pos y).le,
      show -(3 * β / 2) * (1 / 3) = -β / 2 by ring, mul_comm]
  simp_rw [sliceLinear_eq hu hi, powerLinear, he, mul_sub]
  rw [integral_sub hi hj, sub_div]

end PriceEntropy
