module

public import Application.DisintegrateMoment
public import Reusable.Analysis.QuadraticSpace
import Reusable.Analysis.QuarticMinimum
import Reusable.MeasureTheory.SmallBallDensity
import Mathlib.Tactic.Ring

/-!
# Exclusion of singularities before completing the square

The exponent of the inverse determinant equals half the dimension
of the entire point space. At a zero, a nonnegative determinant of
degree at most four has at most quadratic growth, giving a fixed
positive lower bound on the mass of every small ball.
-/

public section
set_option synthInstance.maxSize 512
set_option maxHeartbeats 780000
open Function MeasureTheory Matrix RCLike Metric Filter Topology
open scoped ComplexOrder ENNReal
namespace PriceEntropy
variable {K : Type*} [RCLike K]
local notation "V" => EuclideanSpace K (Fin 2)
local notation "Y" => V × V
local notation "β" => Module.finrank ℝ K
local notation "Mat" => Matrix (Fin 2) (Fin 2) K


/-- In the inverse determinant density of (3.13), a positive semidefinite
quadratic representative of the matrix is positive definite everywhere.
No special form of its quadratic part is required. -/
theorem plane_field_posDef {ν : Measure Y} [IsFiniteMeasure ν]
    (hν : ν ≪ volume) {C : (Y) → Mat} (hc : Continuous C)
    (hq : ∀ i j, (fun y => re (C y i j)) ∈ quadraticAffine (Y) ∧
        (fun y => im (C y i j)) ∈ quadraticAffine (Y))
    (hps : ∀ y, (C y).PosSemidef)
    (hd : ∀ᵐ y ∂(volume : Measure Y), (C y).PosDef ∧
      pointDensity ν y = ((β : ℝ) + 1)⁻¹ * (re (C y).det ^ (2 * β))⁻¹) :
    ∀ y, (C y).PosDef := by
  let p := fun y => re (C y).det
  have hq' (i j k l : Fin 2) : HasQuarticSymmDiff (fun y => re (C y i j * C y k l)) := by
    simp only [RCLike.mul_re]
    exact (hasQuarticSymmDiff_mul (hq i j).1 (hq k l).1).sub
      (hasQuarticSymmDiff_mul (hq i j).2 (hq k l).2)
  have h4 : HasQuarticSymmDiff p := by
    simp only [p,det_fin_two,map_sub]
    exact (hq' 0 0 1 1).sub (hq' 0 1 1 0)
  have hn (y : Y) : 0 ≤ p y := (RCLike.nonneg_iff.mp (hps y).det_nonneg).1
  have hc' : Continuous p := RCLike.continuous_re.comp hc.matrix_det
  have hdim : Module.finrank ℝ (Y) = 2 * (2 * β) := by
    rw [Module.finrank_prod, ← Module.finrank_mul_finrank ℝ K V,finrank_euclideanSpace_fin]
    ring
  have : Measure.IsAddHaarMeasure (volume : Measure Y) :=
    Measure.prod.instIsAddHaarMeasure (volume : Measure V) (volume : Measure V)
  intro y
  apply (hps y).posDef_iff_det_ne_zero.mpr
  intro hy
  have hz : p y = 0 := by simp [p,hy]
  obtain ⟨M,hM,hm⟩ := h4.exists_bound_of_zero hc' hn hz
  exact no_inverse_pow_quadratic_zero (p := p) hdim hν
    (show 0 < ((β : ℝ) + 1)⁻¹ by positivity)
    (hd.mono fun _ h => ⟨(RCLike.pos_iff.mp h.1.det_pos).1,h.2⟩) y hM hm

end PriceEntropy
