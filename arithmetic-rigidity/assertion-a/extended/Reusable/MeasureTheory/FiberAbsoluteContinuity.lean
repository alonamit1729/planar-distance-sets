module

public import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Probability.Kernel.Composition.AbsolutelyContinuous

/-!
# Absolute continuity on fibers of measurable pushforwards

When the base coordinate is retained, absolute continuity between two
joint laws implies the same on almost every fiber. The exceptional set
of base points is independent of the measurable test set in the target.
-/

public section

open ProbabilityTheory

namespace MeasureTheory.Measure

variable {T X Y Z : Type*} [MeasurableSpace T] [MeasurableSpace X]
  [MeasurableSpace Y] [MeasurableSpace Z]
  {μ : Measure T} {ν : Measure X} {ρ : Measure Y}
  [SFinite μ] [IsFiniteMeasure ν] [IsFiniteMeasure ρ]
  {f : T × X → Z} {g : T × Y → Z}

private noncomputable def fiberMapKernel (ν : Measure X) [IsFiniteMeasure ν]
    (hf : Measurable f) : Kernel T Z where
  toFun t := ν.map (fun x => f (t, x))
  measurable' := by
    refine measurable_of_measurable_coe _ fun s hs => ?_
    change Measurable fun t => ν.map (f ∘ Prod.mk t) s
    simp only [map_apply (hf.comp measurable_prodMk_left) hs]
    exact measurable_measure_prodMk_left (hf hs)

private instance (hf : Measurable f) : IsFiniteKernel (fiberMapKernel ν hf) := by
  refine ⟨ν Set.univ, measure_lt_top _ _, fun t => ?_⟩
  change ν.map (f ∘ Prod.mk t) Set.univ ≤ ν Set.univ
  rw [map_apply (hf.comp measurable_prodMk_left) MeasurableSet.univ, Set.preimage_univ]

private theorem map_prod_eq_compProd (hf : Measurable f) :
    (μ.prod ν).map (fun p => (p.1, f p)) = μ ⊗ₘ fiberMapKernel ν hf := by
  ext s hs
  rw [map_apply (measurable_fst.prodMk hf) hs, prod_apply ((measurable_fst.prodMk hf) hs),
    compProd_apply hs]
  refine lintegral_congr fun t => ?_
  change _ = ν.map (f ∘ Prod.mk t) (Prod.mk t ⁻¹' s)
  rw [map_apply (hf.comp measurable_prodMk_left) (measurable_prodMk_left hs)]
  rfl

/-- If the joint laws retaining the base coordinate are absolutely continuous,
the pushforwards on the fibers are absolutely continuous for almost every
base point. The fiber source measures may be defined on different spaces. -/
theorem ae_map_absolutelyContinuous_of_joint [MeasurableSpace.CountableOrCountablyGenerated T Z]
    (hf : Measurable f) (hg : Measurable g)
    (h : (μ.prod ν).map (fun p => (p.1, f p)) ≪ (μ.prod ρ).map (fun p => (p.1, g p))) :
    ∀ᵐ t ∂μ, ν.map (fun x => f (t, x)) ≪ ρ.map (fun y => g (t, y)) := by
  rw [map_prod_eq_compProd hf, map_prod_eq_compProd hg] at h
  exact h.kernel_of_compProd

end MeasureTheory.Measure
