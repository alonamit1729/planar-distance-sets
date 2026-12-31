module

public import Application.PosteriorNeighborhood
public import Mathlib.MeasureTheory.Measure.FiniteMeasureProd
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# The routed posterior on pairs of projective directions

The finite pairing can have mass below one. Its test integrals are
compared to the weighted square of the actual one-direction posterior.
The error estimate is independent of the number of labels.
-/

@[expose] public section

open MeasureTheory Real Filter Topology Metric InformationTheory

namespace PriceEntropy

variable {K : Type*} [RCLike K]
local notation "V" => EuclideanSpace K (Fin 2)
local notation "Y" => V × V
local notation "β" => (Module.finrank ℝ K : ℝ)
local notation "X" => (sphere (0 : V) 1)
local notation "Z" => (sphere (0 : WithLp 2 (ℝ × K)) 1)
local notation "Mat" => Matrix (Fin 2) (Fin 2) K

/-- Integral predicted by (3.7) with a general law in place of spherical
volume. The right side need not have mass one before passage to the limit. -/
noncomputable def pairPrediction (g : BoundedContinuousFunction (Z × Z) ℝ)
    (μ : ProbabilityMeasure Z) : ℝ :=
  ∫ w : Z × Z, (β + 1) * chordKernel (Module.finrank ℝ K) Subtype.val w.1 w.2 * g w
    ∂(μ.prod μ : Measure (Z × Z))

private theorem continuous_weighted (g : BoundedContinuousFunction (Z × Z) ℝ) :
    Continuous (fun w : Z × Z =>
      (β + 1) * chordKernel (Module.finrank ℝ K) Subtype.val w.1 w.2 * g w) := by
  unfold chordKernel
  fun_prop

/-- Continuity in the weak topology, including the complex case. -/
theorem continuous_pairPrediction (g : BoundedContinuousFunction (Z × Z) ℝ) :
    Continuous (pairPrediction g) := by
  let F : C(Z × Z, ℝ) := ⟨_, continuous_weighted g⟩
  have h : Continuous (fun μ : ProbabilityMeasure Z => μ.prod μ) :=
    ProbabilityMeasure.continuous_prod.comp (continuous_id.prodMk continuous_id)
  exact (ProbabilityMeasure.continuous_integral_continuousMap F).comp h

variable {ι : Type*} [Fintype ι]

/-- The actual projective pair law. Repeated representatives are allowed,
and the zero measure is permitted. We use this with nonnegative weights. -/
noncomputable def directionPairLaw (a : ι → X) (γ : ι → ι → ℝ) : FiniteMeasure (Z × Z) :=
  ⟨∑ ij : ι × ι, ENNReal.ofReal (γ ij.1 ij.2) •
    Measure.dirac (hopfProjection K (a ij.1), hopfProjection K (a ij.2)), by
      constructor
      simp only [sum_apply, smul_apply, measure_univ, smul_eq_mul, mul_one]
      exact ENNReal.sum_lt_top.mpr (fun _ _ => ENNReal.ofReal_lt_top)⟩

/-- The unnormalized test identity for every real test function. -/
theorem integral_directionPairLaw (a : ι → X) {γ : ι → ι → ℝ} (hγ : ∀ i j, 0 ≤ γ i j)
    (g : Z × Z → ℝ) :
    (∫ w, g w ∂(directionPairLaw a γ : Measure (Z × Z))) =
      ∑ i, ∑ j, γ i j * g (hopfProjection K (a i), hopfProjection K (a j)) := by
  unfold directionPairLaw
  rw [FiniteMeasure.toMeasure_mk, integral_finsetSum_measure (fun _ _ =>
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top)]
  simp only [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (hγ _ _),
    smul_eq_mul, Fintype.sum_prod_type]

/-- Expand the weakly continuous prediction as a finite sum without
choosing a section of the Hopf projection. -/
theorem pairPrediction_directionLaw (a : ι → X) {p : ι → ℝ} (hp : ∀ i, 0 ≤ p i)
    (h1 : ∑ i, p i = 1) (g : BoundedContinuousFunction (Z × Z) ℝ) :
    pairPrediction g ((directionLaw a hp h1).map (hopfProjection K)) =
      ∑ i, ∑ j, (β + 1) * directionKernel (fun i => (a i).val) i j * p i * p j *
        g (hopfProjection K (a i), hopfProjection K (a j)) := by
  have hm := (hopfProjection K).continuous.measurable
  have hc := (continuous_weighted g).comp
    ((hopfProjection K).continuous.prodMap (hopfProjection K).continuous)
  simp only [Function.comp_def] at hc
  unfold pairPrediction
  rw [ProbabilityMeasure.toMeasure_prod, ProbabilityMeasure.toMeasure_map,
    Measure.map_prod_map _ _ hm hm,
    integral_map (hm.prodMap hm).aemeasurable (continuous_weighted g).aestronglyMeasurable,
    integral_prod _ (hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)),
    integral_directionLaw]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_directionLaw, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [directionKernel_eq (u := fun i => (a i).val)
    (fun i => mem_sphere_zero_iff_norm.mp (a i).property)]
  rw [show chordKernel (Module.finrank ℝ K)
      (EuclideanGeometry.hopfCoords ∘ fun i => (a i).val) i j =
    chordKernel (Module.finrank ℝ K) Subtype.val
      (hopfProjection K (a i)) (hopfProjection K (a j)) from rfl]
  dsimp only [Prod.map]
  ring

/-- The pair-test discrepancy in (3.7), before passage to the limit,
with an explicit bound in terms of the same routing gap as in (3.5). -/
theorem DirectionRoute.pair_error {D : ℝ} {u : ι → V} {p x : ι → ℝ} {B : Mat}
    (hr : DirectionRoute D u p x B)
    (hp : ∀ i, 0 ≤ p i) (h1 : ∑ i, p i = 1)
    (g : BoundedContinuousFunction (Z × Z) ℝ) :
    let a := fun i => (⟨directionImage B (u i),
      mem_sphere_zero_iff_norm.mpr (directionImage_unit (hr.positive i))⟩ : X)
    let γ := scaledPair p (directionKernel u) x
    |(∫ w, g w ∂(directionPairLaw a γ : Measure (Z × Z))) -
      pairPrediction g ((directionLaw a hp h1).map (hopfProjection K))| ≤
      4 * (β + 1) * √(routingGap D u p γ B) * ‖g‖ := by
  intro a γ
  let k := directionKernel (directionImage B ∘ u)
  let e i j := γ i j - (β + 1) * k i j * p i * p j
  rw [integral_directionPairLaw a hr.feasible.nonneg, pairPrediction_directionLaw,
    ← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ i, ∑ j, |e i j| * ‖g‖ := by
      apply (Finset.abs_sum_le_sum_abs _ _).trans
      refine Finset.sum_le_sum fun i _ => ?_
      rw [← Finset.sum_sub_distrib]
      apply (Finset.abs_sum_le_sum_abs _ _).trans
      refine Finset.sum_le_sum fun j _ => ?_
      rw [← sub_mul, abs_mul]
      exact mul_le_mul_of_nonneg_left (g.norm_coe_le_norm _) (abs_nonneg _)
    _ = (∑ i, ∑ j, |e i j|) * ‖g‖ := by simp only [Finset.sum_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right hr.stability (norm_nonneg _)

end PriceEntropy
