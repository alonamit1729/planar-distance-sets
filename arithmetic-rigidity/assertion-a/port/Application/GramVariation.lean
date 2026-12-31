module

public import Application.GramDerivative
import Reusable.Analysis.SquareVariation
import Reusable.Analysis.PowerVariation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A uniform remainder for the first variation in §3.1

Vary the entire logarithm of the normalized slice. All constants are
independent of the field, the direction, and the measurable perturbation.
-/

@[expose] public section

open MeasureTheory Real Filter Topology

namespace PriceEntropy

variable {K : Type*} [RCLike K]
local notation "V" => EuclideanSpace K (Fin 2)
local notation "Y" => V × V
local notation "β" => (Module.finrank ℝ K : ℝ)

private theorem log_sliceC_variation {u : V} (hu : ‖u‖ = 1)
    {φ : Y → ℝ} (hm : Measurable φ) (hb : ∀ y, |φ y| ≤ gramTest y)
    {t : ℝ} (ht : |t| ≤ 1/8) :
    |sliceLinear u φ| ≤ 1 ∧ 0 < sliceC u (gramTest + t • φ) ∧
    |log (sliceC u (gramTest + t • φ)) - log (sliceC u gramTest) -
      2 * sliceLinear u φ * t| ≤ 6 * t^2 := by
  let : MeasurableSpace K := borel K
  have : BorelSpace K := ⟨rfl⟩
  let m := fun (w : Y → ℝ) (s : V) => ∫ z : V, w (offsetChart u (s,z))
  have hc := (measurePreserving_offsetChart hu).measurable
  have hme (w : Y → ℝ) (hw : Measurable w) : Measurable (m w) :=
    (hw.comp hc).stronglyMeasurable.integral_prod_right'.measurable
  have hb' (s : V) : |m φ s| ≤ m gramTest s := by
    apply abs_integral_le_integral_abs.trans
    exact integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _)
      (integrable_gramTest_row hu s) (ae_of_all _ fun _ => hb _)
  have hi (s : V) : Integrable fun z => φ (offsetChart u (s,z)) :=
    (integrable_gramTest_row hu s).mono' (((hm.comp hc).comp
      measurable_prodMk_left).aestronglyMeasurable) (ae_of_all _ fun z =>
        (Real.norm_eq_abs _).trans_le (hb _))
  have he : sliceC u (gramTest + t • φ) = ∫ s : V, (m gramTest s + t * m φ s)^2 := by
    change (∫ s : V, (∫ z : V, gramTest (offsetChart u (s,z)) + t * φ (offsetChart u (s,z)))^2) = _
    apply integral_congr_ae
    refine ae_of_all _ fun s => ?_
    simp only [integral_add (integrable_gramTest_row hu s) ((hi s).const_mul t), integral_const_mul, m]
  rw [he]
  exact log_square_variation (hme _ (continuous_gramTest K).measurable) (hme _ hm) hb'
    (sliceC_gramTest_pos hu) ht

private theorem log_slicePower_variation {φ : Y → ℝ} (hm : Measurable φ)
    (hb : ∀ y, |φ y| ≤ gramTest y) {t : ℝ} (ht : |t| ≤ 1/8) :
    |powerLinear φ| ≤ 1 ∧ 0 < slicePower (gramTest + t • φ) ∧
    |log (slicePower (gramTest + t • φ)) - log (slicePower (gramTest (K := K))) -
      4 / 3 * powerLinear φ * t| ≤ 4 * t^2 := by
  have he : slicePower (gramTest (K := K)) = ∫ y : Y, gramTest y ^ (4/3:ℝ) := by
    simp only [slicePower, abs_of_pos (gramTest_pos _)]
  unfold powerLinear
  rw [he]
  exact log_four_thirds_variation (continuous_gramTest K).measurable hm hb
    ((slicePower_gramTest_pos K).trans_eq he) ht

/-- Both signs of the normalized log score have the same uniform remainder.
The linear coefficient is identified by `gram_linear_difference`. -/
theorem gram_first_variation {u : V} (hu : ‖u‖ = 1)
    {φ : Y → ℝ} (hm : Measurable φ) (hb : ∀ y, |φ y| ≤ gramTest y)
    {t : ℝ} (ht : |t| ≤ 1/8) :
    |sliceLinear u φ - powerLinear φ| ≤ 2 ∧
    |log (sliceC u (normalizeSliceTest (gramTest + t • φ))) - log (β + 1) / 2 -
      2 * t * (sliceLinear u φ - powerLinear φ)| ≤ 12 * t^2 := by
  obtain ⟨h₁,hc,hl⟩ := log_sliceC_variation hu hm hb ht
  obtain ⟨h₂,hz,hp⟩ := log_slicePower_variation hm hb ht
  constructor
  · exact (abs_sub _ _).trans (by linarith only [h₁,h₂])
  · have h := gramTest_calibration hu
    rw [log_sliceC_normalize (slicePower_gramTest_pos K) (sliceC_gramTest_pos hu)] at h
    rw [log_sliceC_normalize hz hc]
    obtain ⟨hl₁,hl₂⟩ := abs_le.mp hl
    obtain ⟨hp₁,hp₂⟩ := abs_le.mp hp
    exact abs_le.mpr (by constructor <;> linarith only [hl₁,hl₂,hp₁,hp₂,h])

end PriceEntropy
