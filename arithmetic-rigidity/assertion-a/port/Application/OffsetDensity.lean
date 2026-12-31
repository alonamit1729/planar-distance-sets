module

public import Application.OffsetPair
public import Reusable.InformationTheory.ScalingData

/-!
# Density and log likelihood of an ordered pair of graph labels

At fixed labels the source density is the product of the block density
and the partial coupling entry. The zero-Jacobian case has zero source
mass. For transverse directions the two offsets determine the block, so
the target density is the source divided by the real Jacobian.
-/

public section

open MeasureTheory Real InformationTheory Finset

namespace PriceEntropy

variable {K ι : Type*} [RCLike K] [MeasurableSpace K] [BorelSpace K]
local notation "V" => EuclideanSpace K (Fin 2)

/-- Transport the source density and every likelihood integral through
the two offsets. The support condition handles the case of vanishing
Jacobian without a change of variables on a singular map. -/
theorem offset_pair_density (u : ι → V) (i j : ι) {w : V × V → ℝ}
    (hw : Measurable w) (hw₀ : ∀ y, 0 ≤ w y) (hi : Integrable w)
    (hs : ∀ y, 0 < w y → 0 < directionKernel u i j) :
    let e := fun y : V × V => (offset (u i) y, offset (u j) y)
    ∃ d : V × V → ℝ, Measurable d ∧ (∀ z, 0 ≤ d z) ∧ Integrable d ∧
      (volume.withDensity (fun y => ENNReal.ofReal (w y))).map e =
        volume.withDensity (fun z => ENNReal.ofReal (d z)) ∧
      (∀ y, d (e y) = w y / directionKernel u i j) ∧
      ∀ T : V × V → ℝ → ℝ,
        (Integrable (fun z => d z * T z (d z)) ↔
          Integrable (fun y => w y * T (e y) (w y / directionKernel u i j))) ∧
        (∫ z, d z * T z (d z)) = ∫ y, w y * T (e y) (w y / directionKernel u i j) := by
  intro e
  by_cases hk : 0 < directionKernel u i j
  · obtain ⟨E, hE⟩ := exists_offset_pair_equiv hk
    change ⇑E = e at hE
    have hm : Measure.map E volume =
        ENNReal.ofReal (directionKernel u i j)⁻¹ • (volume : Measure (V × V)) := by
      rw [hE]
      exact map_volume_offset_pair hk
    let d := fun z => w (E.symm z) / directionKernel u i j
    have ht := E.integral_density_test_of_map_eq_smul hk hm w
    have hd : Integrable d := by
      simpa only [mul_one, d] using (ht (fun _ _ => 1)).1.mpr (by simpa only [mul_one] using hi)
    refine ⟨d, (hw.comp E.symm.measurable).div_const _, fun z => div_nonneg (hw₀ _) hk.le,
      hd, ?_, ?_, ?_⟩
    · rw [← hE, E.map_withDensity_of_map_eq_smul (inv_nonneg.mpr hk.le) hm w]
      simp only [d, div_eq_inv_mul]
    · intro y
      rw [← hE]
      simp only [d, E.symm_apply_apply]
    · rw [← hE]
      exact ht
  · have hz : w = fun _ => 0 := funext fun y =>
      le_antisymm (le_of_not_gt fun h => hk (hs y h)) (hw₀ y)
    refine ⟨fun _ => 0, measurable_const, fun _ => le_rfl, integrable_zero _ _ _, ?_, ?_, ?_⟩
    · simp [hz]
    · simp [hz]
    · simp [hz]

end PriceEntropy
