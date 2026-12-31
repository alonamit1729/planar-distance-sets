module

public import Application.ArrayNormalization

/-!
# Conditional direction laws in the new coordinates

Compensate the common left factor by right multiplication of the
pointwise normalizer by its inverse. Retaining these representatives
avoids any measurable choice of polar decompositions.
-/

@[expose] public section

open MeasureTheory Filter Topology Metric

namespace PriceEntropy.BlockLaw

variable {K : Type*} [RCLike K]
local notation "V" => EuclideanSpace K (Fin 2)
local notation "Y" => V × V
local notation "X" => (sphere (0 : V) 1)
local notation "Z" => (sphere (0 : WithLp 2 (ℝ × K)) 1)

variable {ι : Type*} [Fintype ι] {P : BlockLaw K ι}

/-- Single and paired posteriors at the transformed point. The matrix
acting on the new representatives is exactly `B y * A⁻¹`. -/
noncomputable def Route.transformedPosterior (r : P.Route) (N : P.Normalization) (z : Y) :
    ProbabilityMeasure Z × FiniteMeasure (Z × Z) :=
  let hA := N.det.trans_ne one_ne_zero
  let y := (affineColumnsHomeomorph hA N.invertible N.T).symm z
  let a := fun i => (⟨directionImage (r.B y * N.A⁻¹) (directionImage N.A (P.u i)),
    mem_sphere_zero_iff_norm.mpr (by
      rw [directionImage_comp_inv hA _ (P.ref.unit i)]
      exact directionImage_unit ((r.valid y).positive i))⟩ : X)
  ((directionLaw a (P.nonneg y) (P.prob y)).map (hopfProjection K),
    directionPairLaw a (r.weights y))

/-- Exact preservation of the outer probability of every bad set of
conditional direction laws. The set need not be measurable. -/
theorem Route.transformed_exception (r : P.Route) (N : P.Normalization)
    (U : Set (ProbabilityMeasure Z × FiniteMeasure (Z × Z))) :
    (P.pointLaw.map (affineColumns N.A N.R N.T) : Measure Y).real
      {z | r.transformedPosterior N z ∉ U} = r.exception U := by
  let hA := N.det.trans_ne one_ne_zero
  let e := affineColumnsHomeomorph hA N.invertible N.T
  have he (z : Y) : r.transformedPosterior N z =
      (r.valid (e.symm z)).posterior (P.nonneg _) (P.prob _) := by
    unfold transformedPosterior DirectionRoute.posterior
    dsimp only
    congr 2 <;> first
      | exact funext fun i => Subtype.ext (directionImage_comp_inv hA _ (P.ref.unit i))
      | congr 1; exact funext fun i => Subtype.ext (directionImage_comp_inv hA _ (P.ref.unit i))
  change (P.pointLaw.map e : Measure Y).real _ = _
  rw [ProbabilityMeasure.toMeasure_map, measureReal_def, e.measurableEmbedding.map_apply]
  simp only [Set.preimage_ofPred_eq, he, Homeomorph.symm_apply_apply]
  rfl

/-- Joint convergence in probability persists uniformly over all the
common affine normalizations. -/
theorem NearEquality.transformed_posteriors {J : Type*} {l : Filter J} {j : J → ℕ}
    {κ : J → Type*} [∀ n, Fintype (κ n)] [∀ n, Nonempty (κ n)]
    {W : ℕ → Finset (Y → ℝ)} {Q : ∀ n, BlockLaw K (κ n)} (h : NearEquality Q W j l)
    (r : ∀ n, (Q n).Route) {U : Set (ProbabilityMeasure Z × FiniteMeasure (Z × Z))}
    (hU : U ∈ 𝓝 (uniformDirections K, (uniformDirectionPair K).toFiniteMeasure))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in l, ∀ N : (Q n).Normalization,
      ((Q n).pointLaw.map (affineColumns N.A N.R N.T) : Measure Y).real
        {z | (r n).transformedPosterior N z ∉ U} < ε := by
  filter_upwards [((h.limits r).2.2.2 U hU).eventually (gt_mem_nhds hε)] with n hn
  intro N
  rw [Route.transformed_exception]
  exact hn

end PriceEntropy.BlockLaw
