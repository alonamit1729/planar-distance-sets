module

public import Reusable.MeasureTheory.FiberDensityMap

/-!
# Cancellation of a Jacobian depending only on the parameter

The exceptional parameters where the Jacobian might vanish may be
discarded without imposing a uniform bound on it or its reciprocal.
-/

public section

namespace MeasureTheory.Measure

/-- A family of maps scaling the fiber measures by the reciprocal of a
parameter-dependent Jacobian preserves the joint measures after weighting
the source by the Jacobian. The base can have arbitrary total mass. -/
theorem map_fiber_jacobian {A B C : Type*} [MeasurableSpace A] [MeasurableSpace B]
    [MeasurableSpace C] {μ : Measure A} {ν : Measure B} {ρ : Measure C}
    [SFinite ν] [SFinite ρ] {f : A × B → C} {j : A → ℝ} (hf : Measurable f)
    (hj : Measurable j)
    (h : ∀ᵐ t ∂μ, 0 < j t ∧ ν.map (fun x => f (t, x)) = ENNReal.ofReal (j t)⁻¹ • ρ) :
    ((μ.prod ν).withDensity (fun p => ENNReal.ofReal (j p.1))).map
      (fun p => (p.1, f p)) = μ.prod ρ := by
  let d : A × C → ENNReal := fun p => ENNReal.ofReal (j p.1)
  let q : A × C → ENNReal := fun p => ENNReal.ofReal (j p.1)⁻¹
  let F : A × B → A × C := fun p => (p.1, f p)
  have hd : Measurable d := (hj.comp measurable_fst).ennreal_ofReal
  have hq : Measurable q := (hj.comp measurable_fst).inv.ennreal_ofReal
  have hF : Measurable F := measurable_fst.prodMk hf
  have he : (μ.prod ν).map F = (μ.prod ρ).withDensity q := by
    refine map_prod_of_fiber_density hf hq ?_
    filter_upwards [h] with t ht
    exact ht.2.trans (withDensity_const _).symm
  have hc : q * d =ᵐ[μ.prod ρ] 1 := by
    filter_upwards [quasiMeasurePreserving_fst.ae h] with p hp
    change ENNReal.ofReal (j p.1)⁻¹ * ENNReal.ofReal (j p.1) = 1
    rw [← ENNReal.ofReal_mul (inv_pos.mpr hp.1).le, inv_mul_cancel₀ hp.1.ne', ENNReal.ofReal_one]
  change ((μ.prod ν).withDensity (d ∘ F)).map F = _
  rw [map_withDensity_comp _ hF hd, he, ← withDensity_mul _ hq hd,
    withDensity_congr_ae hc, withDensity_one]

end MeasureTheory.Measure
