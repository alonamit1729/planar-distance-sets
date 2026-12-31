module

public import Application.ArrayNormalization
public import Reusable.MeasureTheory.RecordedLimit
public import Reusable.MeasureTheory.RecordedAtoms

/-!
# Joint limits of transformed posteriors and auxiliary data

This identifies the laws recorded before pushing the projective
directions back through a possibly singular limiting matrix.
-/

@[expose] public section

open MeasureTheory Real Filter Topology Metric InformationTheory

open EuclideanGeometry Matrix

namespace PriceEntropy

variable {K : Type*} [RCLike K]
local notation "V" => EuclideanSpace K (Fin 2)
local notation "Y" => V × V
local notation "β" => (Module.finrank ℝ K : ℝ)
local notation "X" => (sphere (0 : V) 1)
local notation "Z" => (sphere (0 : WithLp 2 (ℝ × K)) 1)
local notation "Mat" => Matrix (Fin 2) (Fin 2) K

namespace BlockLaw

variable {ι : Type*} [Fintype ι] {P : BlockLaw K ι} (R : P.Route)
  {T : Type*} [MetricSpace T] [MeasurableSpace T] [BorelSpace T]

/-- The transformed unit representatives of a fixed route. -/
noncomputable def Route.rep (y : Y) (i : ι) : X :=
  ⟨directionImage (R.B y) (P.u i),
    mem_sphere_zero_iff_norm.mpr (directionImage_unit ((R.valid y).positive i))⟩

/-- Entrywise measurability of the chosen matrices suffices for
measurability of the transformed representatives. -/
theorem Route.measurable_rep (i : ι) : Measurable (fun y => R.rep y i) := by
  have h : Measurable (fun y => (R.B y).toEuclideanLin (P.u i)) := by
    apply (PiLp.continuous_toLp 2 (fun _ : Fin 2 => K)).measurable.comp
      (f := fun y => (R.B y) *ᵥ (P.u i).ofLp)
    apply measurable_pi_iff.mpr
    intro a
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    exact ((R.mB a 0).mul_const _).add ((R.mB a 1).mul_const _)
  have hc := (RCLike.continuous_ofReal (K := K)).measurable.comp h.norm
  exact (hc.inv.smul h).subtype_mk

/-- Finite-measure version of the single conditional law. -/
noncomputable def Route.single (y : Y) :=
  ((R.valid y).posterior (P.nonneg y) (P.prob y)).1.toFiniteMeasure

/-- The paired subprobability at one point. -/
noncomputable def Route.pair (y : Y) :=
  ((R.valid y).posterior (P.nonneg y) (P.prob y)).2

private theorem sum_bound (y : Y) : (∑ i, ∑ k, R.weights y i k) ≤ 1 :=
  (Finset.sum_le_sum (fun i _ => (R.valid y).feasible.row i)).trans_eq (P.prob y)

/-- No normalization by a possibly zero paired mass is needed. -/
theorem Route.pair_mass (y : Y) : (R.pair y : Measure (Z × Z)).real Set.univ ≤ 1 := by
  have he := integral_directionPairLaw (R.rep y) (R.valid y).feasible.nonneg
    (fun _ => (1:ℝ))
  simp only [integral_const, smul_eq_mul, mul_one] at he
  exact he.trans_le (sum_bound R y)

/-- Both joint laws exist for any measurable extra coordinate. The
second law uses the scaled pair, even at points of zero paired mass. -/
theorem Route.exists_records {t : Y → T} (ht : Measurable t) :
    (∃ ξ : FiniteMeasure (T × Z), ξ.Records P.pointLaw t R.single) ∧
    (∃ ξ : FiniteMeasure (T × (Z × Z)), ξ.Records P.pointLaw t R.pair) := by
  let z := fun y i => hopfProjection K (R.rep y i)
  have hz i : Measurable (fun y => z y i) :=
    (hopfProjection K).continuous.measurable.comp (R.measurable_rep i)
  constructor
  · obtain ⟨ξ,hξ⟩ := exists_recorded_atoms P.pointLaw (w := P.p) (z := z) ht hz
      (fun i => P.meas.eval (a := i)) P.nonneg (fun y => (P.prob y).le)
    refine ⟨ξ,fun f g => ?_⟩
    rw [hξ]
    refine integral_congr_ae (ae_of_all _ fun y => congrArg (f (t y) * ·) ?_)
    change _ = ∫ v, g v ∂((directionLaw (R.rep y) (P.nonneg y) (P.prob y)).map
      (hopfProjection K) : Measure Z)
    rw [ProbabilityMeasure.toMeasure_map, integral_map
      (hopfProjection K).continuous.measurable.aemeasurable g.continuous.aestronglyMeasurable,
      integral_directionLaw]
  · obtain ⟨ξ,hξ⟩ := exists_recorded_atoms P.pointLaw
      (w := fun y (i : ι × ι) => R.weights y i.1 i.2)
      (z := fun y (i : ι × ι) => (z y i.1, z y i.2))
      ht (fun i => (hz i.1).prodMk (hz i.2))
      (fun i => (R.mγ.eval (a := i.1)).eval (a := i.2))
      (fun y i => (R.valid y).feasible.nonneg _ _)
      (fun y => by rw [Fintype.sum_prod_type]; exact sum_bound R y)
    refine ⟨ξ,fun f g => ?_⟩
    rw [hξ]
    refine integral_congr_ae (ae_of_all _ fun y => congrArg (f (t y) * ·) ?_)
    rw [Fintype.sum_prod_type]
    exact (integral_directionPairLaw (R.rep y) (R.valid y).feasible.nonneg g).symm

variable [SecondCountableTopology T]

/-- Along any near-equality array, any weak limits of the two joint
records are products with the respective fixed laws. The first
coordinate may include the incidence point and compactified matrix.
No almost sure limit of a conditional distribution is assumed. -/
theorem NearEquality.records_prod {J : Type*} {l : Filter J} [l.NeBot] {j : J → ℕ}
    {κ : J → Type*} [∀ n, Fintype (κ n)] [∀ n, Nonempty (κ n)]
    {W : ℕ → Finset (Y → ℝ)} {Q : ∀ n, BlockLaw K (κ n)} (h : NearEquality Q W j l)
    (r : ∀ n, (Q n).Route) {t : J → Y → T}
    {ξ : J → FiniteMeasure (T × Z)} {η : J → FiniteMeasure (T × (Z × Z))}
    {ρ : FiniteMeasure (T × Z)} {τ : FiniteMeasure (T × (Z × Z))}
    (hs : ∀ n, (ξ n).Records (Q n).pointLaw (t n) (r n).single)
    (hp : ∀ n, (η n).Records (Q n).pointLaw (t n) (r n).pair)
    (hξ : Tendsto ξ l (𝓝 ρ)) (hη : Tendsto η l (𝓝 τ)) :
    (ρ : Measure (T × Z)) = ((ρ : Measure (T × Z)).map Prod.fst).prod
        (uniformDirections K : Measure Z) ∧
    (τ : Measure (T × (Z × Z))) = ((τ : Measure (T × (Z × Z))).map Prod.fst).prod
        (uniformDirectionPair K : Measure (Z × Z)) := by
  have hc := (h.limits r).2.2.2
  constructor
  · refine FiniteMeasure.Records.eq_prod_of_tendsto hs (fun i y => ?_) ?_ hξ
    · exact (probReal_univ (μ := (((r i).valid y).posterior
        ((Q i).nonneg y) ((Q i).prob y)).1.toMeasure)).le
    intro U hU
    let F := fun p : ProbabilityMeasure Z × FiniteMeasure (Z × Z) => p.1.toFiniteMeasure
    have hF : Continuous F := ProbabilityMeasure.toFiniteMeasure_continuous.comp continuous_fst
    exact hc (F ⁻¹' U) (hF.continuousAt.preimage_mem_nhds hU)
  · refine FiniteMeasure.Records.eq_prod_of_tendsto hp (fun n => (r n).pair_mass) ?_ hη
    intro U hU
    exact hc (Prod.snd ⁻¹' U) (continuous_snd.continuousAt.preimage_mem_nhds hU)

end BlockLaw
end PriceEntropy
