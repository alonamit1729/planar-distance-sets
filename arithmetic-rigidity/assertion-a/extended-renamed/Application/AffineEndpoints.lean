module

public import Application.AffineOffsets
public import Reusable.InformationTheory.EmbeddingKL
public import Mathlib.Probability.Independence.Basic
import Mathlib.Tactic.Linarith

/-!
# Transporting the endpoint comparison in §3.4

Pull each linear endpoint map through the inverse linear part of the
change of coordinates. The resulting pair remains complementary, with
its joint law and the product of its marginals translated by the same
amount. Consequently the full relative entropy and exact independence
are invariant, even when the endpoint maps are no longer orthogonal.
-/

public section

open MeasureTheory InformationTheory ProbabilityTheory

namespace PriceEntropy

variable {K : Type*} [RCLike K]
local notation "V" => EuclideanSpace K (Fin 2)
local notation "Y" => V × V
local notation "Mat" => Matrix (Fin 2) (Fin 2) K
local notation "EndPt" => (V × V) →ₗ[ℝ] V

/-- The original orthogonal endpoints give a bijective pair of coordinates. -/
theorem orthogonal_endpoints_bijective {X C : EndPt}
    (h : ∀ y, ‖X y‖ ^ 2 + ‖C y‖ ^ 2 = ‖y.1‖ ^ 2 + ‖y.2‖ ^ 2) :
    Function.Bijective (X.prod C) := by
  have hi : Function.Injective (X.prod C) := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro y hy
    have he := h y
    have hx : X y = 0 := congrArg Prod.fst hy
    have hc : C y = 0 := congrArg Prod.snd hy
    rw [hx, hc, norm_zero] at he
    exact Prod.ext (norm_eq_zero.mp (by nlinarith [norm_nonneg y.1, sq_nonneg ‖y.2‖]))
      (norm_eq_zero.mp (by nlinarith [norm_nonneg y.2, sq_nonneg ‖y.1‖]))
  exact ⟨hi, LinearMap.injective_iff_surjective.mp hi⟩

/-- The endpoint pushforwards after the affine transformation are just
translations of the original laws, including the full joint law. -/
theorem affine_endpoint_laws {A R : Mat} (hA : A.det ≠ 0) (hR : R.det ≠ 0)
    (T : Y) (X C : EndPt) (μ : Measure Y) :
    let e := columnsLinearEquiv hA hR
    let X' := X.comp e.symm.toLinearMap
    let C' := C.comp e.symm.toLinearMap
    let ν := μ.map (affineColumns A R T)
    let d := Homeomorph.addRight (X' T)
    let g := Homeomorph.addRight (C' T)
    ν.map X' = (μ.map X).map d ∧ ν.map C' = (μ.map C).map g ∧
      ν.map (fun z => (X' z, C' z)) =
        (μ.map (fun y => (X y, C y))).map (Prod.map d g) := by
  intro e X' C' ν d g
  let t := affineColumns A R T
  have ht : Measurable t := (affineColumnsHomeomorph hA hR T).measurable
  have hx : Measurable X := X.continuous_of_finiteDimensional.measurable
  have hc : Measurable C := C.continuous_of_finiteDimensional.measurable
  have hx' : Measurable X' := X'.continuous_of_finiteDimensional.measurable
  have hc' : Measurable C' := C'.continuous_of_finiteDimensional.measurable
  have he (L : EndPt) (y : Y) :
      (L.comp e.symm.toLinearMap) (t y) = L y + (L.comp e.symm.toLinearMap) T := by
    change L (e.symm (e y + T)) = L y + L (e.symm T)
    rw [map_add, e.symm_apply_apply, map_add]
  have ex : ν.map X' = (μ.map X).map d := by
    change (μ.map t).map X' = _
    rw [Measure.map_map hx' ht, Measure.map_map d.measurable hx]
    exact congrArg (fun f => μ.map f) (funext (he X))
  have ec : ν.map C' = (μ.map C).map g := by
    change (μ.map t).map C' = _
    rw [Measure.map_map hc' ht, Measure.map_map g.measurable hc]
    exact congrArg (fun f => μ.map f) (funext (he C))
  have ep : ν.map (fun z => (X' z, C' z)) =
      (μ.map (fun y => (X y, C y))).map (Prod.map d g) := by
    change (μ.map t).map _ = _
    rw [Measure.map_map (hx'.prodMk hc') ht,
      Measure.map_map (d.measurable.prodMap g.measurable) (hx.prodMk hc)]
    exact congrArg (fun f => μ.map f) (funext fun y => Prod.ext (he X y) (he C y))
  exact ⟨ex,ec,ep⟩

/-- The real-linear endpoint maps transported to the new matrix variable
remain jointly bijective. For any finite input measure their relative
entropy against the product of their marginals is unchanged. -/
theorem affine_endpoint_transport {A R : Mat} (hA : A.det ≠ 0) (hR : R.det ≠ 0)
    (T : Y) {X C : EndPt}
    (h : ∀ y, ‖X y‖ ^ 2 + ‖C y‖ ^ 2 = ‖y.1‖ ^ 2 + ‖y.2‖ ^ 2) :
    let e := columnsLinearEquiv hA hR
    let X' := X.comp e.symm.toLinearMap
    let C' := C.comp e.symm.toLinearMap
    Function.Bijective (X'.prod C') ∧
    ∀ μ : Measure Y, ∀ [IsFiniteMeasure μ],
      let ν := μ.map (affineColumns A R T)
      klDiv (ν.map (fun z => (X' z, C' z))) ((ν.map X').prod (ν.map C')) =
        klDiv (μ.map (fun y => (X y, C y))) ((μ.map X).prod (μ.map C)) ∧
      (IndepFun X' C' ν ↔ IndepFun X C μ) := by
  intro e X' C'
  refine ⟨(orthogonal_endpoints_bijective h).comp e.symm.bijective, ?_⟩
  intro μ _ ν
  let d := Homeomorph.addRight (X' T)
  let g := Homeomorph.addRight (C' T)
  have hx : Measurable X := X.continuous_of_finiteDimensional.measurable
  have hc : Measurable C := C.continuous_of_finiteDimensional.measurable
  have hx' : Measurable X' := X'.continuous_of_finiteDimensional.measurable
  have hc' : Measurable C' := C'.continuous_of_finiteDimensional.measurable
  obtain ⟨ex,ec,ep⟩ := affine_endpoint_laws hA hR T X C μ
  have hm : MeasurableEmbedding (Prod.map d g) := (d.prodCongr g).measurableEmbedding
  constructor
  · rw [ep, ex, ec, Measure.map_prod_map _ _ d.measurable g.measurable, hm.klDiv_map]
  · rw [indepFun_iff_map_prod_eq_prod_map_map hx'.aemeasurable hc'.aemeasurable,
      indepFun_iff_map_prod_eq_prod_map_map hx.aemeasurable hc.aemeasurable,
      ep, ex, ec, Measure.map_prod_map _ _ d.measurable g.measurable]
    exact hm.map_injective.eq_iff

end PriceEntropy
