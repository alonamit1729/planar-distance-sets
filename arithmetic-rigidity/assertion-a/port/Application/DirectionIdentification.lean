module

public import Reusable.Analysis.HopfSphere
public import Reusable.Analysis.ChordKernel
public import Reusable.MeasureTheory.RadialUniqueness
public import Reusable.MeasureTheory.SphereIsometry
public import Application.Offset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Direction identification from the stationary equation

The normalized rank-one tests evaluated at two directions form a radial
kernel in Hopf coordinates. Couple the unknown law and spherical probability
by this kernel. Its two marginals are exact and its mass concentrates on
the diagonal. This avoids a moment problem.
-/

@[expose] public section

open EuclideanGeometry MeasureTheory Real Metric Matrix

namespace PriceEntropy

variable {K Ω : Type*} [RCLike K] [MeasurableSpace K] [BorelSpace K] [MeasurableSpace Ω]
local notation "V" => EuclideanSpace K (Fin 2)
local notation "E" => WithLp 2 (ℝ × K)
local notation "S" => sphere (0 : E) 1

/-- Direction in the real sphere model of the projective line. -/
noncomputable def sphereDirection {U : Ω → V} (hu : ∀ x, ‖U x‖ = 1) (x : Ω) : S :=
  ⟨hopfCoords (U x),mem_sphere_zero_iff_norm.mpr (by rw [norm_hopfCoords,hu,one_pow])⟩

/-- The rank-one restrictions of (3.3) already force the direction law
to be uniform on the Hopf sphere. The law on representatives is arbitrary. -/
theorem uniform_of_rank_one {μ : Measure Ω} [IsProbabilityMeasure μ]
    {U : Ω → V} (hm : Measurable U) (hu : ∀ x, ‖U x‖ = 1)
    (h : ∀ v : V, ‖v‖ = 1 → ∀ t : ℝ, 0 ≤ t →
      (∫ x, ((1 + t * ‖U x 0 * v 1 - U x 1 * v 0‖ ^ 2) ^ Module.finrank ℝ K)⁻¹ ∂μ) =
        (√(1+t) ^ Module.finrank ℝ K)⁻¹) :
    μ.map (sphereDirection hu) = Measure.unitSphereProbability E := by
  have hU : Measurable (sphereDirection hu) :=
    ((continuous_hopfCoords K).measurable.comp hm).subtype_mk
  have : IsProbabilityMeasure (μ.map (sphereDirection hu)) :=
    (Measure.isProbabilityMeasure_map_iff hU.aemeasurable).mpr inferInstance
  apply Measure.eq_of_radial_mass_one Measure.transitive_unitSphereProbability
  intro δ ε hδ hε
  let β := Module.finrank ℝ K
  obtain ⟨t,ht,htail⟩ := chordApprox_small (β := β) Module.finrank_pos hδ hε
  refine ⟨chordApprox β t,continuous_chordApprox β ht,chordApprox_nonneg β ht,?_,htail⟩
  intro y
  obtain ⟨v,hv,he⟩ := exists_hopfCoords y.val (mem_sphere_zero_iff_norm.mp y.prop)
  have hc : Continuous (fun x : S => chordApprox β t (dist x y)) :=
    (continuous_chordApprox β ht).comp (continuous_id.dist continuous_const)
  rw [integral_map hU.aemeasurable hc.aestronglyMeasurable]
  have hid (x : Ω) : chordApprox β t (dist (sphereDirection hu x) y) =
      √(1+t) ^ β * ((1 + t * ‖U x 0 * v 1 - U x 1 * v 0‖ ^ 2) ^ β)⁻¹ := by
    change chordApprox β t (dist (hopfCoords (U x)) y.val) = _
    rw [chordApprox,← he,dist_hopfCoords_sq (hu x) hv,div_pow,div_eq_mul_inv]
  simp_rw [hid]
  rw [integral_const_mul,h v hv t ht,mul_inv_cancel₀ (by positivity)]

omit [MeasurableSpace K] [BorelSpace K] in
private theorem offset_sq {v : V} {t : ℝ} (ht : 0 ≤ t) (u : V) :
    ‖offset u (√t • v,0)‖^2 = t * ‖u 0 * v 1 - u 1 * v 0‖^2 := by
  have he : offset u (√t • v,0) = !₂[√t • (u 0 * v 1 - u 1 * v 0),0] := by
    ext i
    fin_cases i <;> simp [offset,smul_sub]
    abel
  rw [he,EuclideanSpace.norm_sq_eq,Fin.sum_univ_two]
  simp [norm_smul,Real.norm_eq_abs,mul_pow,sq_sqrt ht]

/-- A pair of columns as a matrix, for the shifted Gram determinant in (3.3). -/
noncomputable def columnMatrix (y : V × V) : Matrix (Fin 2) (Fin 2) K :=
  !![y.1 0,y.2 0;y.1 1,y.2 1]

omit [MeasurableSpace K] [BorelSpace K] in
private theorem gram_rank_one {v : V} (hv : ‖v‖ = 1) {t : ℝ} (ht : 0 ≤ t) :
    let Z := columnMatrix (√t • v,0)
    RCLike.re (1 + Zᴴ * Z).det = 1 + t := by
  intro Z
  have he : RCLike.re (1 + Zᴴ * Z).det = 1 + ‖√t • v‖ ^ 2 := by
    simp [det_fin_two,Z,columnMatrix,Matrix.mul_apply,Fin.sum_univ_two,EuclideanSpace.norm_sq_eq,
      RCLike.conj_mul]
  rw [he,norm_smul,Real.norm_eq_abs,hv,mul_one,sq_abs,sq_sqrt ht]

/-- Price (3.3) implies uniform projective measure in both real dimensions.
The power on the right is written as the inverse of an integer power of
the square root, so the real case requires no complex exponent choices. -/
theorem uniform_of_stationary_equation {μ : Measure Ω} [IsProbabilityMeasure μ]
    {U : Ω → V} (hm : Measurable U) (hu : ∀ x, ‖U x‖ = 1)
    (h : ∀ y : V × V, let Z := columnMatrix y
      (∫ x, ((1 + ‖offset (U x) y‖ ^ 2) ^ Module.finrank ℝ K)⁻¹ ∂μ) =
        (√(RCLike.re (1 + Zᴴ * Z).det) ^ Module.finrank ℝ K)⁻¹) :
    μ.map (sphereDirection hu) = Measure.unitSphereProbability E := by
  apply uniform_of_rank_one hm hu
  intro v hv t ht
  have he := h (√t • v,0)
  dsimp only at he
  simp_rw [offset_sq ht,gram_rank_one hv ht] at he
  exact he

end PriceEntropy
