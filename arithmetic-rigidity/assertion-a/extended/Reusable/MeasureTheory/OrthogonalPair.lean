module

public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Analysis.InnerProductSpace.ProdL2

/-!
# Orthogonal changes of coordinates on products

A sum-of-squares identity suffices to identify an orthogonal change of
coordinates, even when the ambient product carries the maximum norm.
-/

public section

namespace MeasureTheory

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
  [MeasurableSpace E] [BorelSpace E] [MeasurableSpace F] [BorelSpace F]
  {X : (E × F) →ₗ[ℝ] E} {Y : (E × F) →ₗ[ℝ] F}

/-- A real linear map preserving the sum of the squares of the norms
of the components preserves product volume. -/
theorem volume_preserving_prod_of_norm_sq
    (h : ∀ z, ‖X z‖ ^ 2 + ‖Y z‖ ^ 2 = ‖z.1‖ ^ 2 + ‖z.2‖ ^ 2) :
    MeasurePreserving (fun z => (X z, Y z)) volume volume := by
  let L : WithLp 2 (E × F) →ₗᵢ[ℝ] WithLp 2 (E × F) := {
    toFun z := WithLp.toLp 2 (X z.ofLp, Y z.ofLp)
    map_add' z w := by
      apply WithLp.ofLp_injective
      exact (X.prod Y).map_add z.ofLp w.ofLp
    map_smul' r z := by
      apply WithLp.ofLp_injective
      exact (X.prod Y).map_smul r z.ofLp
    norm_map' z := by
      apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
      rw [WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2]
      exact h z.ofLp
  }
  exact (WithLp.volume_preserving_ofLp E F).comp
    ((L.toLinearIsometryEquiv rfl).measurePreserving.comp (WithLp.volume_preserving_toLp E F))

/-- Integrability and factorization of integrals in any orthogonal pair
of coordinates on a real finite-dimensional product space. -/
theorem integrable_mul_prod_of_norm_sq
    (h : ∀ z, ‖X z‖ ^ 2 + ‖Y z‖ ^ 2 = ‖z.1‖ ^ 2 + ‖z.2‖ ^ 2)
    {a : E → ℝ} {b : F → ℝ} (ha : Integrable a) (hb : Integrable b) :
    Integrable (fun z => a (X z) * b (Y z)) ∧
      (∫ z, a (X z) * b (Y z)) = (∫ s, a s) * (∫ t, b t) := by
  have hμ := volume_preserving_prod_of_norm_sq h
  refine ⟨hμ.integrable_comp_of_integrable (ha.mul_prod hb), ?_⟩
  have he : Integrable (fun z : E × F => a z.1 * b z.2) (Measure.map (fun z => (X z, Y z)) volume) :=
    hμ.map_eq.symm ▸ (show Integrable _ (volume : Measure (E × F)) from ha.mul_prod hb)
  rw [← integral_map hμ.measurable.aemeasurable he.aestronglyMeasurable, hμ.map_eq]
  exact integral_prod_mul a b

end MeasureTheory
