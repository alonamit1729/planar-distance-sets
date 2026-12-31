module

public import Application.GramChart
import Reusable.Analysis.GramRow
import Reusable.Analysis.RadialBeta
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exact integrals of the unnormalized determinant test

For the test of Price §3.1, integrating one variable gives a radial density
in the other. This works at two exponents. The exponent in the test gives
the squared-slice functional and its four-thirds power gives the total
mass for normalization. Positivity of the radial integrals supplies the
integrability needed for Fubini.
-/

@[expose] public section

open MeasureTheory Real

namespace PriceEntropy

variable (K : Type*) [RCLike K]
local notation "V" => EuclideanSpace K (Fin 2)
local notation "β" => (Module.finrank ℝ K : ℝ)

/-- Mass of the radial profile on one row. -/
noncomputable def radialMass (r : ℝ) : ℝ := ∫ t : V, (1 + ‖t‖^2) ^ (-r)

/-- At the two exponents used in the determinant test the radial masses
are positive and in ratio two over the reals or three over the complexes. -/
theorem radialMass_ratio :
    0 < radialMass K (2 * β) ∧ radialMass K (3 * β / 2) = (β + 1) * radialMass K (2 * β) := by
  have hr : Module.finrank ℝ V = 2 * Module.finrank ℝ K := by
    rw [← Module.finrank_mul_finrank ℝ K V, finrank_euclideanSpace_fin, mul_comm]
  have hlo : 1 ≤ Module.finrank ℝ K := Module.finrank_pos
  have hhi := RCLike.finrank_le_two K
  exact radial_beta_ratio volume hr (by omega)

variable {K}

/-- The unnormalized determinant test before taking a compact cutoff. -/
noncomputable def gramTest (y : V × V) : ℝ := gramWeight y ^ (-(3 * β / 2))

/-- The test is strictly positive everywhere. -/
theorem gramTest_pos (y : V × V) : 0 < gramTest y :=
  rpow_pos_of_pos (gramWeight_pos y) _

/-- The determinant test is continuous on all pairs of columns. -/
theorem continuous_gramTest (K : Type*) [RCLike K] : Continuous (gramTest (K := K)) :=
  (continuous_gramWeight K).rpow_const (fun y => Or.inl (gramWeight_pos y).ne')

/-- In every normal and tangential chart the marginal is the same radial function. -/
theorem gramTest_row {u : V} (hu : ‖u‖ = 1) (s : V) :
    (∫ t : V, gramTest (offsetChart u (s, t))) =
      (1 + ‖s‖^2) ^ (-β) * radialMass K (3 * β / 2) := by
  let : MeasurableSpace K := borel K
  have : BorelSpace K := ⟨rfl⟩
  simp_rw [gramTest, gramWeight_chart hu]
  rw [gram_row_integral, show β / 2 - 3 * β / 2 = -β by ring]
  rfl

/-- The squared normal marginal of the determinant test in any unit direction. -/
theorem sliceC_gramTest {u : V} (hu : ‖u‖ = 1) :
    sliceC u gramTest = radialMass K (3 * β / 2) ^ 2 * radialMass K (2 * β) := by
  change (∫ s : V, (∫ t : V, gramTest (offsetChart u (s, t))) ^ 2) = _
  have hs (s : V) : ((1 + ‖s‖^2) ^ (-β)) ^ 2 = (1 + ‖s‖^2) ^ (-(2 * β)) := by
    rw [← rpow_mul_natCast (by positivity), Nat.cast_ofNat, show -β * 2 = -(2 * β) by ring]
  simp_rw [gramTest_row hu, mul_pow, hs]
  rw [integral_mul_const, mul_comm]
  rfl

private theorem gramTest_power_row (s : V) :
    (∫ t : V, gramTest (t, s) ^ (4 / 3 : ℝ)) =
      (1 + ‖s‖^2) ^ (-(3 * β / 2)) * radialMass K (2 * β) := by
  let : MeasurableSpace K := borel K
  have : BorelSpace K := ⟨rfl⟩
  have h (t : V) : gramTest (t, s) ^ (4 / 3 : ℝ) =
      (1 + ‖s‖^2 + ‖t‖^2 + ‖t 0 * s 1 - t 1 * s 0‖^2) ^ (-(2 * β)) := by
    rw [gramTest, ← rpow_mul (gramWeight_pos _).le, show -(3 * β / 2) * (4 / 3) = -(2 * β) by ring]
    simp only [gramWeight, add_right_comm 1 (‖t‖^2) (‖s‖^2)]
  simp_rw [h]
  rw [gram_row_integral, show β / 2 - 2 * β = -(3 * β / 2) by ring]
  rfl

variable (K)

/-- Exact integral of the four-thirds power of the unnormalized test. -/
theorem gramTest_power :
    (∫ y : V × V, gramTest y ^ (4 / 3 : ℝ)) =
      radialMass K (2 * β) * radialMass K (3 * β / 2) := by
  let F := fun y : V × V => gramTest y ^ (4 / 3 : ℝ)
  have hcont : Continuous F :=
    (continuous_gramTest K).rpow_const fun _ => Or.inr (by positivity)
  have hpos (y : V × V) : 0 < F y := rpow_pos_of_pos (gramTest_pos y) _
  obtain ⟨ha, hb⟩ := radialMass_ratio K
  have hp : 0 < radialMass K (3 * β / 2) := hb.symm ▸ mul_pos (by positivity) ha
  have hrow (s : V) : (∫ t : V, F (t, s)) =
      (1 + ‖s‖^2) ^ (-(3 * β / 2)) * radialMass K (2 * β) := gramTest_power_row s
  have hi : Integrable F (volume.prod volume) := by
    refine (integrable_prod_iff' hcont.aestronglyMeasurable).mpr ⟨ae_of_all _ fun s => ?_, ?_⟩
    · exact Integrable.of_integral_ne_zero ((hrow s).trans_ne (mul_pos (by positivity) ha).ne')
    · simp_rw [Real.norm_of_nonneg (hpos _).le, hrow]
      exact (Integrable.of_integral_ne_zero hp.ne').mul_const _
  change (∫ y, F y ∂volume.prod volume) = _
  rw [integral_prod_symm F hi]
  simp_rw [hrow]
  rw [integral_mul_const, mul_comm]
  rfl

end PriceEntropy
