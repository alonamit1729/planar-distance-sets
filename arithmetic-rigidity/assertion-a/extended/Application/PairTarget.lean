module

public import Application.ProjectiveLists
public import Reusable.MeasureTheory.SphereMoments
public import Mathlib.MeasureTheory.Measure.FiniteMeasureProd
import Reusable.MeasureTheory.MarginalDensity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# The limiting pair law of Price (3.7)

In Hopf coordinates the density relative to independent uniform directions
is a power of the squared half-chord times the ambient real dimension.
Its row integral is one by the first two moments of spherical volume.
-/

@[expose] public section

open MeasureTheory Metric EuclideanGeometry
open scoped RealInnerProductSpace

namespace PriceEntropy

variable {K : Type*} [RCLike K]
local notation "E" => WithLp 2 (ℝ × K)
local notation "Z" => (sphere (0 : E) 1)
local notation "β" => Module.finrank ℝ K
local notation "σ" => (uniformDirections K : Measure Z)

/-- Exact row normalization of the limiting pair density for both projective lines. -/
theorem integral_chordKernel_uniformDirections (x : Z) :
    (∫ z : Z, ((β : ℝ) + 1) * chordKernel β Subtype.val x z ∂σ) = 1 := by
  have hc : Continuous (fun z : Z => ⟪x.val, z.val⟫) := continuous_const.inner continuous_subtype_val
  have hi : Integrable (fun z : Z => ⟪x.val, z.val⟫) σ :=
    hc.integrable_of_hasCompactSupport (.of_compactSpace _)
  have hi₂ : Integrable (fun z : Z => ⟪x.val, z.val⟫ ^ 2) σ :=
    (hc.pow 2).integrable_of_hasCompactSupport (.of_compactSpace _)
  have h₁ : (∫ z : Z, ⟪x.val, z.val⟫ ∂σ) = 0 :=
    Measure.integral_inner_unitSphereProbability x.val
  have h₂ : (∫ z : Z, ⟪x.val, z.val⟫ ^ 2 ∂σ) = 1 / ((β : ℝ) + 1) := by
    rw [show σ = Measure.unitSphereProbability E from rfl,
      Measure.integral_inner_sq_unitSphereProbability, mem_sphere_zero_iff_norm.mp x.prop,
      one_pow, finrank_hopf, Nat.cast_add, Nat.cast_one]
  have hlo : 1 ≤ β := Module.finrank_pos
  have hhi := RCLike.finrank_le_two K
  rw [integral_const_mul]
  unfold chordKernel
  rcases (show β = 1 ∨ β = 2 by omega) with h|h
  · simp_rw [h, pow_one]
    rw [integral_div, integral_sub (integrable_const _) hi, h₁]
    norm_num
  · rw [h] at h₂ ⊢
    simp_rw [div_pow, sub_sq, one_pow, mul_one]
    rw [integral_div, integral_add ((integrable_const (1 : ℝ)).sub' (hi.const_mul 2)) hi₂,
      integral_sub (integrable_const _) (hi.const_mul _), integral_const_mul, h₁, h₂]
    norm_num

/-- Density of the limiting ordered pair relative to two independent
uniform projective directions, in Hopf coordinates. -/
noncomputable def directionPairDensity (p : Z × Z) : ℝ :=
  ((β : ℝ) + 1) * chordKernel β Subtype.val p.1 p.2

/-- The density in (3.7) is continuous even on the diagonal. -/
theorem continuous_directionPairDensity (K : Type*) [RCLike K] :
    Continuous (directionPairDensity (K := K)) := by
  unfold directionPairDensity chordKernel
  fun_prop

/-- Positivity in the weak sense allows the diagonal density to vanish. -/
theorem directionPairDensity_nonneg (p : Z × Z) : 0 ≤ directionPairDensity p :=
  mul_nonneg (by positivity)
    (chordKernel_bounds β (fun z : Z => mem_sphere_zero_iff_norm.mp z.prop) p.1 p.2).1

variable (K)

private theorem pairDensity_integrable : Integrable directionPairDensity ((σ).prod σ) :=
  (continuous_directionPairDensity K).integrable_of_hasCompactSupport (.of_compactSpace _)

private theorem directionPair_fst :
    (((σ).prod σ).withDensity (fun p => ENNReal.ofReal (directionPairDensity p))).map
      Prod.fst = σ := by
  rw [(MeasurePreserving.id ((σ).prod σ)).map_withDensity_fst measurable_fst
    (fun _ _ => rfl) (pairDensity_integrable K) directionPairDensity_nonneg]
  simp only [id, directionPairDensity, integral_chordKernel_uniformDirections,
    ENNReal.ofReal_one, withDensity_const, one_smul]

/-- The probability measure in (3.7) on ordered pairs of projective directions. -/
noncomputable def uniformDirectionPair : ProbabilityMeasure (Z × Z) :=
  ⟨((σ).prod σ).withDensity (fun p => ENNReal.ofReal (directionPairDensity p)), by
    apply (Measure.isProbabilityMeasure_map_iff measurable_fst.aemeasurable).mp
    rw [directionPair_fst]
    infer_instance⟩

/-- The first marginal of (3.7) is uniform. -/
theorem map_fst_uniformDirectionPair :
    (uniformDirectionPair K).map Prod.fst = uniformDirections K := by
  apply Subtype.ext
  rw [ProbabilityMeasure.val_eq_to_measure, ProbabilityMeasure.toMeasure_map]
  exact directionPair_fst K

/-- The second marginal of (3.7) is uniform. -/
theorem map_snd_uniformDirectionPair :
    (uniformDirectionPair K).map Prod.snd = uniformDirections K := by
  apply Subtype.ext
  rw [ProbabilityMeasure.val_eq_to_measure, ProbabilityMeasure.toMeasure_map]
  change (((σ).prod σ).withDensity (fun p => ENNReal.ofReal (directionPairDensity p))).map
      Prod.snd = σ
  have hs (x z : Z) : directionPairDensity (z,x) = directionPairDensity (x,z) := by
    simp only [directionPairDensity, chordKernel, real_inner_comm z.val x.val]
  rw [Measure.measurePreserving_swap.map_withDensity_fst measurable_snd
    (fun _ _ => rfl) (pairDensity_integrable K) directionPairDensity_nonneg]
  have h (x : Z) : (∫ z : Z, directionPairDensity (z,x) ∂σ) = 1 := by
    simp_rw [hs x]
    exact integral_chordKernel_uniformDirections x
  simp only [Prod.swap_prod_mk, h, ENNReal.ofReal_one, withDensity_const, one_smul]

variable {K}

/-- Testing (3.7) is the same as testing the product measure against
the continuous function weighted by the projective kernel. -/
theorem integral_uniformDirectionPair (T : C(Z × Z, ℝ)) :
    (∫ p, T p ∂(uniformDirectionPair K : Measure (Z × Z))) =
      ∫ p, ((β : ℝ) + 1) * chordKernel β Subtype.val p.1 p.2 * T p
        ∂((uniformDirections K).prod (uniformDirections K) : Measure (Z × Z)) := by
  change (∫ p, T p ∂((σ).prod σ).withDensity
    (fun p => ENNReal.ofReal (directionPairDensity p))) = _
  rw [integral_withDensity_eq_integral_toReal_smul
    (continuous_directionPairDensity K).measurable.ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (directionPairDensity_nonneg _), smul_eq_mul]
  rfl

end PriceEntropy
