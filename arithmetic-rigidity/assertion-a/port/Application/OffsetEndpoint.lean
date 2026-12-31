module

public import Application.Offset
public import Application.PlaneSlices
public import Reusable.MeasureTheory.AffineFibres
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Normal offsets paired with endpoint coordinates

In the orthonormal chart of a graph direction the offset is the first
coordinate and the endpoint is affine in the other. This gives the exact
Jacobian and the reference mass bound used for unpaired labels in §3.3.
-/

@[expose] public section

open MeasureTheory Matrix Real
open scoped ComplexConjugate

namespace PriceEntropy

variable {K : Type*} [RCLike K]
local notation "V" => EuclideanSpace K (Fin 2)

/-- Restrict the endpoint map to the tangent plane in its column coordinates. -/
noncomputable def endpointAlong (u : V) (X : (V × V) →ₗ[ℝ] V) : V →ₗ[ℝ] V where
  toFun t := X (alongDirection u t)
  map_add' t t' := by
    rw [← map_add]
    congr 1
    simp [alongDirection,add_smul]
  map_smul' r t := by
    rw [RingHom.id_apply,← map_smul]
    congr 1
    simp [alongDirection,smul_assoc]

private noncomputable def perp (u : V) : V := !₂[-conj (u 1), conj (u 0)]

private theorem det_chart {u : V} (hu : ‖u‖ = 1) :
    (directionFrame u).det = 1 := by
  rw [directionFrame,det_fin_two_of,neg_mul,sub_neg_eq_add,RCLike.mul_conj,RCLike.conj_mul,
    ← RCLike.ofReal_pow,← RCLike.ofReal_pow,← RCLike.ofReal_add]
  have h := EuclideanSpace.norm_sq_eq u
  rw [hu,one_pow,Fin.sum_univ_two] at h
  rw [← h,RCLike.ofReal_one]

private theorem offset_chart {u : V} (hu : ‖u‖ = 1) (s t : V) :
    offset u (leftColumns (directionFrame u) (transposeColumns (t,s))) = s := by
  have h := det_chart hu
  rw [directionFrame,det_fin_two_of] at h
  have h' (v w : K) :
      -(u 1 * (v * u 0 + -(w * conj (u 1)))) + u 0 * (v * u 1 + w * conj (u 0)) = w := by
    calc
      _ = (u 0 * conj (u 0) - -conj (u 1) * u 1) * w := by ring
      _ = w := by rw [h,one_mul]
  ext i
  fin_cases i <;> simp [offset,leftColumns,directionFrame,transposeColumns,h']

private theorem decompose_chart (u s t : V) :
    leftColumns (directionFrame u) (transposeColumns (t,s)) =
      alongDirection u t + alongDirection (perp u) s := by
  ext i <;> fin_cases i <;>
    simp [leftColumns,directionFrame,transposeColumns,alongDirection,perp]

/-- Reconstruct both columns from the normal coordinate followed by
the tangent coordinate in the unit frame. -/
noncomputable def offsetChart (u : V) : V × V → V × V :=
  leftColumns (directionFrame u) ∘ transposeColumns ∘ Prod.swap

/-- The normal projection reads the first coordinate in the frame. -/
theorem offset_offsetChart {u : V} (hu : ‖u‖ = 1) (s t : V) :
    offset u (offsetChart u (s,t)) = s := offset_chart hu s t

variable [MeasurableSpace K] [BorelSpace K]

/-- Normal and tangent coordinates use product volume. -/
theorem measurePreserving_offsetChart {u : V} (hu : ‖u‖ = 1) :
    MeasurePreserving (offsetChart u) (volume.prod volume) volume :=
  (volume_preserving_columns _ (det_chart hu)).comp
    (volume_preserving_transposeColumns.comp Measure.measurePreserving_swap)


/-- The image of volume under the graph offset and one endpoint has
constant density equal to the reciprocal absolute tangent determinant. -/
theorem measurePreserving_offset_endpoint {u : V} {X : (V × V) →ₗ[ℝ] V}
    (hu : ‖u‖ = 1) (hd : LinearMap.det (endpointAlong u X) ≠ 0) :
    MeasurePreserving (fun y => (offset u y, X y)) volume
      (volume.prod (ENNReal.ofReal |(LinearMap.det (endpointAlong u X))⁻¹| • volume)) := by
  let F : V × V → V × V := fun y => (offset u y, X y)
  have hc : MeasurePreserving (offsetChart u) volume volume := measurePreserving_offsetChart hu
  have hf : Measurable F :=
    (continuous_offset u).measurable.prodMk X.continuous_of_finiteDimensional.measurable
  have he : F ∘ offsetChart u = fun z : V × V =>
      (z.1, endpointAlong u X z.2 + endpointAlong (perp u) X z.1) := by
    funext z
    simp only [F,offsetChart,Function.comp_apply,Prod.swap,offset_chart hu]
    rw [decompose_chart,map_add]
    rfl
  refine ⟨hf, ?_⟩
  change Measure.map F volume = _
  rw [← hc.map_eq,Measure.map_map hf hc.measurable,he]
  exact (measurePreserving_affineFibres volume volume hd
    (endpointAlong (perp u) X).continuous_of_finiteDimensional.measurable).map_eq

/-- Exact mass of a product reference pulled back by the graph offset and
an endpoint, valid for signed integrable factors. -/
theorem offset_endpoint_mass {u : V} {X : (V × V) →ₗ[ℝ] V} {a b : V → ℝ}
    (hu : ‖u‖ = 1) (hd : LinearMap.det (endpointAlong u X) ≠ 0)
    (ha : Integrable a) (hb : Integrable b) :
    Integrable (fun y => a (offset u y) * b (X y)) ∧
      (∫ y, a (offset u y) * b (X y)) =
        |(LinearMap.det (endpointAlong u X))⁻¹| * ((∫ s, a s) * (∫ t, b t)) := by
  let F : V × V → V × V := fun y => (offset u y, X y)
  let d := ENNReal.ofReal |(LinearMap.det (endpointAlong u X))⁻¹|
  have h : MeasurePreserving F volume (volume.prod (d • volume)) :=
    measurePreserving_offset_endpoint hu hd
  have hi := ha.mul_prod (hb.smul_measure (c := d) ENNReal.ofReal_ne_top)
  refine ⟨h.integrable_comp_of_integrable hi, ?_⟩
  have he : Integrable (fun z : V × V => a z.1 * b z.2) (Measure.map F volume) := by
    rw [h.map_eq]
    exact hi
  rw [← integral_map h.measurable.aemeasurable he.aestronglyMeasurable,h.map_eq,
    integral_prod_mul,integral_smul_measure,smul_eq_mul]
  unfold d
  rw [ENNReal.toReal_ofReal (abs_nonneg _),mul_left_comm]

/-- With tangent determinant at least exp(−M), the damped reference for
one unpaired direction has at most the product mass. -/
theorem offset_endpoint_bound {u : V} {X : (V × V) →ₗ[ℝ] V} {M : ℝ} {a b : V → ℝ}
    (hu : ‖u‖ = 1) (hd : Real.exp (-M) ≤ |LinearMap.det (endpointAlong u X)|)
    (ha : Integrable a) (hb : Integrable b) (ha₀ : ∀ s, 0 ≤ a s) (hb₀ : ∀ t, 0 ≤ b t) :
    Integrable (fun y => Real.exp (-M) * (a (offset u y) * b (X y))) ∧
      (∫ y, Real.exp (-M) * (a (offset u y) * b (X y))) ≤ (∫ s, a s) * (∫ t, b t) := by
  have hp := lt_of_lt_of_le (exp_pos _) hd
  obtain ⟨hi,he⟩ := offset_endpoint_mass hu (abs_pos.mp hp) ha hb
  refine ⟨hi.const_mul _, ?_⟩
  rw [integral_const_mul,he,abs_inv,← mul_assoc]
  have h₁ := (mul_inv_le_iff₀ hp).mpr (by simpa only [one_mul] using hd :
    Real.exp (-M) ≤ 1 * |LinearMap.det (endpointAlong u X)|)
  exact mul_le_of_le_one_left (mul_nonneg (integral_nonneg ha₀) (integral_nonneg hb₀)) h₁

end PriceEntropy
