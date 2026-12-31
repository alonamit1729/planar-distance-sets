module

public import Reusable.MeasureTheory.SphereIsometry

/-!
# Angular change of variables for a linear automorphism

An angular change of variables follows by integrating radial intervals in polar
coordinates. The sector over a target direction `x` extends to radius
`‖e.symm x‖⁻¹` in the image of the unit ball. Its radial integral gives the
density `‖e.symm x‖⁻ᵈ`, where `d` is the real dimension.
The unnormalized statement only uses a norm and an additive Haar measure.
-/

@[expose] public section

open MeasureTheory Metric Set
open scoped Pointwise ENNReal

namespace ContinuousLinearEquiv

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
local notation "S" => sphere (0 : E) 1
local notation "R" => Ioi (0 : ℝ)

private theorem sphere_ne_zero (e : E ≃L[ℝ] E) (x : S) : ‖e x.val‖ ≠ 0 := by
  refine norm_ne_zero_iff.mpr fun h => ?_
  have hx : x.val = 0 := e.injective (h.trans (map_zero e).symm)
  have ht := mem_sphere_zero_iff_norm.mp x.property
  rw [hx, norm_zero] at ht
  exact zero_ne_one ht

/-- Radial action of a linear equivalence on the unit sphere. -/
noncomputable def sphereAction (e : E ≃L[ℝ] E) (x : S) : S :=
  ⟨‖e x.val‖⁻¹ • e x.val, mem_sphere_zero_iff_norm.mpr (by
    rw [norm_smul, norm_inv, Real.norm_of_nonneg (norm_nonneg _),
      inv_mul_cancel₀ (sphere_ne_zero e x)])⟩

/-- The radial action on the unit sphere is continuous. -/
theorem continuous_sphereAction (e : E ≃L[ℝ] E) : Continuous e.sphereAction :=
  let h := e.continuous.comp (continuous_subtype_val (p := fun x => x ∈ S))
  (((h.norm.inv₀ (sphere_ne_zero e)).smul h).subtype_mk _)

/-- The radial stretch of the inverse map at the image direction is reciprocal. -/
theorem norm_symm_sphereAction (e : E ≃L[ℝ] E) (x : S) :
    ‖e.symm (e.sphereAction x).val‖ = ‖e x.val‖⁻¹ := by
  simp only [sphereAction, map_smul, symm_apply_apply, norm_smul, norm_inv,
    Real.norm_of_nonneg (norm_nonneg _), mem_sphere_zero_iff_norm.mp x.property, mul_one]

/-- The inverse linear equivalence induces the inverse action on the sphere. -/
@[simp]
theorem symm_sphereAction_sphereAction (e : E ≃L[ℝ] E) (x : S) :
    e.symm.sphereAction (e.sphereAction x) = x := by
  apply Subtype.ext
  change ‖e.symm (e.sphereAction x).val‖⁻¹ • e.symm (e.sphereAction x).val = x.val
  rw [norm_symm_sphereAction, inv_inv]
  simp only [sphereAction, map_smul, symm_apply_apply, smul_inv_smul₀ (sphere_ne_zero e x)]

private def sector (e : E ≃L[ℝ] E) (s : Set S) : Set (S × R) :=
  {p | p.1 ∈ s ∧ p.2.val * ‖e.symm p.1.val‖ < 1}

private theorem sector_preimage (e : E ≃L[ℝ] E) (s : Set S) :
    Ioo (0 : ℝ) 1 • (Subtype.val '' (e.sphereAction ⁻¹' s)) =
    e ⁻¹' (Subtype.val '' ((homeomorphUnitSphereProd E) ⁻¹' sector e s)) := by
  rw [← Homeomorph.image_symm]
  ext y
  simp only [mem_smul, mem_image, mem_preimage]
  constructor
  · rintro ⟨r, hr, _, ⟨x, hx, rfl⟩, rfl⟩
    let d : R := ⟨r * ‖e x.val‖, mul_pos hr.1 (lt_of_le_of_ne (norm_nonneg _)
      (sphere_ne_zero e x).symm)⟩
    refine ⟨_, ⟨(e.sphereAction x, d), ⟨hx, ?_⟩, rfl⟩, ?_⟩
    · change r * ‖e x.val‖ * ‖e.symm (e.sphereAction x).val‖ < 1
      rw [norm_symm_sphereAction, mul_assoc, mul_inv_cancel₀ (sphere_ne_zero e x), mul_one]
      exact hr.2
    · rw [homeomorphUnitSphereProd_symm_apply_coe, map_smul]
      change (r * ‖e x.val‖) • (‖e x.val‖⁻¹ • e x.val) = _
      rw [smul_smul, mul_assoc, mul_inv_cancel₀ (sphere_ne_zero e x), mul_one]
  · rintro ⟨_, ⟨⟨x, r⟩, ⟨hx, hr⟩, rfl⟩, hy⟩
    refine ⟨r.val * ‖e.symm x.val‖, ⟨mul_pos r.property (lt_of_le_of_ne (norm_nonneg _)
      (sphere_ne_zero e.symm x).symm), hr⟩, _, ⟨e.symm.sphereAction x, ?_, rfl⟩, ?_⟩
    · have hp : e.sphereAction (e.symm.sphereAction x) = x :=
        e.symm.symm_sphereAction_sphereAction x
      rwa [hp]
    · apply e.injective
      rw [← hy, homeomorphUnitSphereProd_symm_apply_coe]
      change e ((r.val * ‖e.symm x.val‖) • (‖e.symm x.val‖⁻¹ • e.symm x.val)) =
        r.val • x.val
      rw [smul_smul, mul_assoc, mul_inv_cancel₀ (sphere_ne_zero e.symm x), mul_one,
        map_smul, apply_symm_apply]

variable [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E]

omit [FiniteDimensional ℝ E] [Nontrivial E] in
private theorem measurableSet_sector (e : E ≃L[ℝ] E) {s : Set S} (hs : MeasurableSet s) :
    MeasurableSet (sector e s) :=
  (measurable_fst hs).inter (measurableSet_lt
    ((measurable_subtype_coe.comp measurable_snd).mul
      (e.symm.continuous.measurable.comp (measurable_subtype_coe.comp measurable_fst)).norm)
    measurable_const)

local notation "d" => Module.finrank ℝ E

omit [MeasurableSpace E] [BorelSpace E] in
private theorem sector_fiber (e : E ≃L[ℝ] E) (s : Set S) (x : S) :
    (d : ℝ≥0∞) * Measure.volumeIoiPow (d - 1) (Prod.mk x ⁻¹' sector e s) =
      s.indicator (fun u : S => ENNReal.ofReal ((‖e.symm u.val‖ ^ d)⁻¹)) x := by
  by_cases hx : x ∈ s
  · have hpos : 0 < ‖e.symm x.val‖ :=
      lt_of_le_of_ne (norm_nonneg _) (sphere_ne_zero e.symm x).symm
    let b : R := ⟨‖e.symm x.val‖⁻¹, inv_pos.mpr hpos⟩
    have hf : Prod.mk x ⁻¹' sector e s = Iio b := by
      ext r
      change (x ∈ s ∧ r.val * ‖e.symm x.val‖ < 1) ↔ r.val < ‖e.symm x.val‖⁻¹
      rw [← one_div, lt_div_iff₀ hpos, and_iff_right hx]
    have hd : 0 < d := Module.finrank_pos
    rw [indicator_of_mem hx, hf, Measure.volumeIoiPow_apply_Iio, Nat.sub_add_cancel hd,
      Nat.cast_pred hd, sub_add_cancel, ENNReal.ofReal_div_of_pos (Nat.cast_pos.mpr hd),
      ENNReal.ofReal_natCast, ENNReal.mul_div_cancel (Nat.cast_ne_zero.mpr hd.ne')
        (ENNReal.natCast_ne_top _)]
    simp only [b, inv_pow]
  · have hf : Prod.mk x ⁻¹' sector e s = ∅ := by
      ext r
      simp [sector, hx]
    rw [indicator_of_notMem hx, hf, measure_empty, mul_zero]

/-- Angular change of variables for arbitrary Haar normalizations related
by a continuous linear equivalence. -/
theorem map_toSphere (e : E ≃L[ℝ] E) {μ ν : Measure E} [ν.IsAddHaarMeasure]
    (he : MeasurePreserving e μ ν) :
    μ.toSphere.map e.sphereAction =
      ν.toSphere.withDensity (fun x => ENNReal.ofReal ((‖e.symm x.val‖ ^ d)⁻¹)) := by
  ext s hs
  have hm := e.continuous_sphereAction.measurable
  have ht := e.measurableSet_sector hs
  have hco := MeasurableEmbedding.subtype_coe (measurableSet_singleton (0 : E)).compl
  rw [Measure.map_apply hm hs, Measure.toSphere_apply' _ (hm hs), sector_preimage,
    he.measure_preimage_emb e.toHomeomorph.measurableEmbedding, ← hco.comap_apply,
    ν.measurePreserving_homeomorphUnitSphereProd.measure_preimage ht.nullMeasurableSet,
    Measure.prod_apply ht, ← lintegral_const_mul' _ _ (ENNReal.natCast_ne_top _),
    withDensity_apply _ hs, ← lintegral_indicator hs]
  exact lintegral_congr (e.sector_fiber s)

end ContinuousLinearEquiv

namespace ContinuousLinearEquiv

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E]

/-- A volume-preserving linear equivalence acts on angular probability with
density given by the inverse radial stretch raised to minus the real dimension. -/
theorem map_unitSphereProbability (e : E ≃L[ℝ] E)
    (he : MeasurePreserving e (volume : Measure E) volume) :
    (Measure.unitSphereProbability E).map e.sphereAction =
      (Measure.unitSphereProbability E).withDensity
        (fun x => ENNReal.ofReal ((‖e.symm x.val‖ ^ Module.finrank ℝ E)⁻¹)) := by
  unfold Measure.unitSphereProbability
  dsimp only
  rw [Measure.map_smul _ e.continuous_sphereAction.measurable.aemeasurable,
    withDensity_smul_measure, e.map_toSphere he]

end ContinuousLinearEquiv
