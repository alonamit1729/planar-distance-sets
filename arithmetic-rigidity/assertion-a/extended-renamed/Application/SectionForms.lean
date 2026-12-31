module

public import Application.HopfSection
public import Mathlib.Topology.Instances.Matrix

/-!
# Quadratic forms on the Hopf quotient

Although the chosen unit section is merely measurable, a quadratic form
is independent of the choices of phase. Its descent is continuous by the
compact quotient property of the Hopf projection.
-/

public section

open Metric EuclideanGeometry MeasureTheory Matrix

namespace PriceEntropy

variable {K : Type*} [RCLike K]
local notation "V" => EuclideanSpace K (Fin 2)
local notation "X" => (sphere (0 : V) 1)
local notation "E" => WithLp 2 (ℝ × K)
local notation "Z" => (sphere (0 : E) 1)
local notation "H" => hopfProjection K
local notation "S" => hopfSection K

private theorem section_phase (x : X) :
    ∃ c : K, ‖c‖ = 1 ∧ x.val = c • (S (H x)).val :=
  exists_unit_smul_of_hopfCoords_eq
    (mem_sphere_zero_iff_norm.mp (S (H x)).prop)
    (mem_sphere_zero_iff_norm.mp x.prop)
    (congrArg Subtype.val (hopfProjection_section K (H x)))

/-- Evaluating the real part of any matrix form along unit representatives
is continuous on the space of directions. No self-adjointness is needed. -/
theorem continuous_section_form (A : Matrix (Fin 2) (Fin 2) K) :
    Continuous fun u : Z => RCLike.re
      (star (S u).val.ofLp ⬝ᵥ (A *ᵥ (S u).val.ofLp)) := by
  have hq := (H).continuous.isClosedMap.isQuotientMap (H).continuous
    (fun z => ⟨S z, hopfProjection_section K z⟩)
  rw [hq.continuous_iff]
  have hv : Continuous fun x : X => x.val.ofLp :=
    (PiLp.continuous_ofLp 2 _).comp continuous_subtype_val
  have hc : Continuous fun x : X => RCLike.re
      (star x.val.ofLp ⬝ᵥ (A *ᵥ x.val.ofLp)) :=
    RCLike.continuous_re.comp (hv.star.dotProduct (continuous_const.matrix_mulVec hv))
  apply hc.congr
  intro x
  obtain ⟨c, hc, he⟩ := section_phase x
  have hs : star c * c = 1 := by
    change (starRingEnd K) c * c = 1
    rw [RCLike.conj_mul, hc, RCLike.ofReal_one, one_pow]
  dsimp only [Function.comp_apply]
  rw [he, WithLp.ofLp_smul, star_smul, Matrix.mulVec_smul, smul_dotProduct,
    dotProduct_smul, smul_smul, hs, one_smul]

/-- Unit representatives never vanish. -/
theorem section_ne_zero (u : Z) : (S u).val.ofLp ≠ 0 := by
  intro he
  have hz : (S u).val = 0 := PiLp.ext fun i => congrFun he i
  simpa [hz] using mem_sphere_zero_iff_norm.mp (S u).prop

/-- Each nonzero vector is a scalar multiple of the chosen lift of a direction. -/
theorem section_span (x : Fin 2 → K) (hx : x ≠ 0) :
    ∃ (u : Z) (t : K), x = t • (S u).val.ofLp := by
  let v : V := WithLp.toLp 2 x
  have hv : v ≠ 0 := fun h => hx (congrArg WithLp.ofLp h)
  let a : K := ↑‖v‖
  have ha : ‖a‖ = ‖v‖ := (RCLike.norm_ofReal _).trans (abs_of_nonneg (norm_nonneg v))
  have hn : a ≠ 0 := norm_ne_zero_iff.mp (ha.trans_ne (norm_ne_zero_iff.mpr hv))
  let w : X := ⟨a⁻¹ • v, mem_sphere_zero_iff_norm.mpr (by
    rw [norm_smul, norm_inv, ha, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)])⟩
  obtain ⟨c, _, hc⟩ := section_phase w
  refine ⟨H w, a * c, ?_⟩
  have h : v = (a * c) • (S (H w)).val := by
    rw [mul_smul, ← hc]
    exact (smul_inv_smul₀ hn v).symm
  exact congrArg WithLp.ofLp h

variable (K)

/-- Every nonempty open set of directions has positive uniform mass. -/
theorem uniformDirections_openPos :
    (uniformDirections K : Measure Z).IsOpenPosMeasure := by
  let σ := (volume : Measure E).toSphere
  change Measure.IsOpenPosMeasure ((σ Set.univ)⁻¹ • σ)
  exact Measure.isOpenPosMeasure_smul σ (ENNReal.inv_ne_zero.mpr (measure_ne_top σ _))

end PriceEntropy
