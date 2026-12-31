module

public import Application.GramNormalization
public import Application.GramCutoff
import Reusable.MeasureTheory.UniformIntegralTail
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-!
# Uniform normalization under truncation and perturbation

The cutoff index works simultaneously for every measurable perturbation
dominated in absolute value by half the base weight.
-/

@[expose] public section

open MeasureTheory Real Filter Topology

namespace PriceEntropy

variable {K : Type*} [RCLike K]
local notation "V" => EuclideanSpace K (Fin 2)
local notation "Y" => V × V
local notation "β" => (Module.finrank ℝ K : ℝ)

/-- Unnormalized compact truncation of the base determinant test. -/
noncomputable def cutGram (n : ℕ) : Y → ℝ := gramCutoff n * gramTest

/-- Continuity of the truncated test. -/
theorem continuous_cutGram (K : Type*) [RCLike K] (n : ℕ) :
    Continuous (cutGram (K := K) n) :=
  (continuous_gramCutoff K n).mul (continuous_gramTest K)

/-- Truncation gives an actual nonnegative minorant. -/
theorem cutGram_bounds (n : ℕ) (y : Y) : 0 ≤ cutGram n y ∧ cutGram n y ≤ gramTest y :=
  ⟨mul_nonneg (gramCutoff_bounds n y).1 (gramTest_pos y).le,
    mul_le_of_le_one_left (gramTest_pos y).le (gramCutoff_bounds n y).2⟩

private theorem cutGram_exhaust (y : Y) : ∀ᶠ n in atTop, cutGram n y = gramTest y := by
  have ht : Tendsto (fun n : ℕ => (n : ℝ) ^ 2) atTop atTop :=
    (tendsto_pow_atTop (by decide : 2 ≠ 0)).comp tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually (eventually_ge_atTop (frobSq y))] with n hn
  exact (congrArg (· * gramTest y) (gramCutoff_eq_one hn)).trans (one_mul _)

variable (K)

private theorem gram_majorant :
    Integrable (fun y : Y => (2 : ℝ) ^ (4 / 3 : ℝ) * |gramTest y| ^ (4 / 3 : ℝ)) :=
  (Integrable.of_integral_ne_zero (slicePower_gramTest_pos K).ne').const_mul _

variable {K}

private theorem gram_bound {a b : ℝ} (ha : 0 ≤ a) (h : a ≤ b) {x : ℝ} (hx : |x| ≤ b / 2) :
    ‖|a + x| ^ (4 / 3 : ℝ)‖ ≤ (2 : ℝ) ^ (4 / 3 : ℝ) * |b| ^ (4 / 3 : ℝ) := by
  rw [Real.norm_of_nonneg (rpow_nonneg (abs_nonneg _) _), ← Real.mul_rpow zero_le_two
    (abs_nonneg _), abs_of_nonneg (ha.trans h)]
  apply rpow_le_rpow (abs_nonneg _) _ (by positivity)
  exact (abs_add_le _ _).trans (by rw [abs_of_nonneg ha]; linarith)

/-- The untruncated power mass has a common strictly positive lower bound. -/
theorem gram_perturb_power_lower {φ : Y → ℝ} (hm : Measurable φ)
    (hb : ∀ y, |φ y| ≤ gramTest y / 2) :
    (1 / 2 : ℝ) ^ (4 / 3 : ℝ) * slicePower (gramTest (K := K)) ≤
      slicePower (gramTest + φ) := by
  have hi : Integrable (fun y : Y => |gramTest y + φ y| ^ (4 / 3 : ℝ)) :=
    (gram_majorant K).mono' ((continuous_abs.measurable.comp ((continuous_gramTest K).measurable.add hm)).pow_const
      (4 / 3 : ℝ)).aestronglyMeasurable (ae_of_all _ fun y =>
        gram_bound (gramTest_pos y).le le_rfl (hb y))
  unfold slicePower
  rw [← integral_const_mul]
  refine integral_mono ((Integrable.of_integral_ne_zero (slicePower_gramTest_pos K).ne').const_mul _)
    hi (fun y => ?_)
  simp only [Pi.add_apply, ← Real.mul_rpow (by norm_num : (0:ℝ) ≤ 1 / 2) (abs_nonneg _)]
  apply rpow_le_rpow (by positivity) _ (by positivity)
  rw [abs_of_pos (gramTest_pos y)]
  apply le_trans _ (le_abs_self _)
  linarith [(abs_le.mp (hb y)).1]

variable (K)

/-- The four-thirds power masses converge uniformly over the same class. -/
theorem gram_perturb_power_uniform {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ φ : Y → ℝ, Measurable φ → (∀ y, |φ y| ≤ gramTest y / 2) →
      |slicePower (gramTest + φ) - slicePower (cutGram n + φ)| < ε := by
  let S := fun n => {y : Y | cutGram n y = gramTest y}
  have hm (n) : MeasurableSet (S n) :=
    (isClosed_eq (continuous_cutGram K n) (continuous_gramTest K)).measurableSet
  filter_upwards [eventually_norm_integral_sub_lt_of_eqOn (E := ℝ)
    (gram_majorant K) (fun _ => by positivity) hm (ae_of_all _ cutGram_exhaust) hε] with n hn
  intro φ hφ hb
  rw [← Real.norm_eq_abs]
  apply hn _ _ ((continuous_abs.measurable.comp ((continuous_gramTest K).measurable.add hφ)).pow_const
    (4 / 3 : ℝ)).aestronglyMeasurable ((continuous_abs.measurable.comp ((continuous_cutGram K n).measurable.add hφ)).pow_const
    (4 / 3 : ℝ)).aestronglyMeasurable (fun y => gram_bound (gramTest_pos y).le le_rfl (hb y))
    (fun y => gram_bound (cutGram_bounds n y).1 (cutGram_bounds n y).2 (hb y))
  intro y hy
  change cutGram n y = gramTest y at hy
  simp only [Function.comp_apply, Pi.add_apply, hy]

end PriceEntropy
