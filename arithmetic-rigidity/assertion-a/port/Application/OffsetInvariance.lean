module

public import Application.Offset
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Topology.Instances.Matrix
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Exact translation invariance along offset fibres

For a continuous representative of a matrix field, quadratic evaluations
that almost surely factor through their offsets are constant on the
corresponding fibres. The exceptional sets can vary with the direction.
-/

public section

open Matrix MeasureTheory RCLike

namespace PriceEntropy

variable {K : Type*} [RCLike K]
local notation "V" => EuclideanSpace K (Fin 2)
local notation "Y" => V × V
local notation "Mat" => Matrix (Fin 2) (Fin 2) K

private theorem offset_shift (u : V) (y : Y) (a b : K) :
    offset u (y + (a • u, b • u)) = offset u y := by
  ext i
  fin_cases i <;> simp [offset] <;> ring

set_option synthInstance.maxSize 512 in
/-- Almost-everywhere offset factorization implies pointwise translation
invariance for a continuous version of the matrix field. No smoothness,
measurability, or uniform exceptional set is assumed for the factors. -/
theorem offset_invariant_of_ae_factors {B C : Y → Mat} (hc : Continuous C)
    (he : B =ᵐ[(volume : Measure Y)] C)
    (h : ∀ᵐ u ∂(volume : Measure V), ∃ f : V → ℝ, ∀ᵐ y ∂(volume : Measure Y),
      re (star u.ofLp ⬝ᵥ (B y *ᵥ u.ofLp)) = f (offset u y))
    (u : V) (y : Y) (a b : K) :
    re (star u.ofLp ⬝ᵥ (C (y + (a • u, b • u)) *ᵥ u.ofLp)) =
      re (star u.ofLp ⬝ᵥ (C y *ᵥ u.ofLp)) := by
  let F (v : V) (z : Y) := re (star v.ofLp ⬝ᵥ (C z *ᵥ v.ofLp))
  have hall : (fun v : V => F v (y + (a • v, b • v))) = fun v => F v y := by
    refine Measure.eq_of_ae_eq (μ := volume) ?_ (by unfold F; fun_prop) (by unfold F; fun_prop)
    filter_upwards [h] with v hv
    obtain ⟨f, hf⟩ := hv
    have hg : ∀ᵐ z ∂(volume : Measure Y), F v z = f (offset v z) := by
      filter_upwards [he, hf] with z hz hzf
      unfold F
      rwa [← hz]
    have hv' : (fun z : Y => F v (z + (a • v, b • v))) = F v := by
      refine Measure.eq_of_ae_eq (μ := volume) ?_ (by unfold F; fun_prop) (by unfold F; fun_prop)
      have ht := (measurePreserving_add_left ((volume : Measure V).prod (volume : Measure V))
        (a • v, b • v)).quasiMeasurePreserving.ae hg
      filter_upwards [hg, ht] with z hz hzt
      rw [add_comm (a • v, b • v)] at hzt
      exact hzt.trans ((congrArg f (offset_shift v z a b)).trans hz.symm)
    exact congrFun hv' y
  exact congrFun hall u

end PriceEntropy
