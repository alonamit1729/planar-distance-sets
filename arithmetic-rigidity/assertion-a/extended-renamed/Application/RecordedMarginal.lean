module

public import Application.RecordedDirections
import Mathlib.Tactic.Ring

/-!
# The common first marginal of the two limiting records

For each row we compare the two recordings by the actual missing mass.
The common auxiliary marginal in the limit is a probability.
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

open BoundedContinuousFunction
variable {ι : Type*} [Fintype ι] {P : BlockLaw K ι} (R : P.Route)
  {T : Type*} [MetricSpace T] [MeasurableSpace T] [BorelSpace T]
  {t : EuclideanSpace K (Fin 2) × EuclideanSpace K (Fin 2) → T}
  {ξ : FiniteMeasure (T × (sphere (0 : WithLp 2 (ℝ × K)) 1))}
  {η : FiniteMeasure (T × ((sphere (0 : WithLp 2 (ℝ × K)) 1) × (sphere (0 : WithLp 2 (ℝ × K)) 1)))}

omit [BorelSpace T] in
private theorem single_fst_eq (hs : ξ.Records P.pointLaw t R.single)
    (f : T →ᵇ ℝ) :
    (∫ w, f w.1 ∂(ξ : Measure (T × Z))) = ∫ y, f (t y) ∂(P.pointLaw : Measure Y) := by
  have he := hs f (const _ 1)
  have hu (y : Y) : (R.single y : Measure Z).real Set.univ = 1 :=
    probReal_univ (μ := ((R.valid y).posterior (P.nonneg y) (P.prob y)).1.toMeasure)
  simpa only [const_apply, mul_one, integral_const, hu, one_smul] using he

/-- The difference between the two first-marginal integrals is at most
the sup norm times the missing mass in (3.10). -/
theorem Route.record_difference (ht : Measurable t)
    (hs : ξ.Records P.pointLaw t R.single) (hp : η.Records P.pointLaw t R.pair)
    (f : T →ᵇ ℝ) :
    ‖(∫ w, f w.1 ∂(ξ : Measure (T × Z))) -
      (∫ w, f w.1 ∂(η : Measure (T × (Z × Z))))‖ ≤ ‖f‖ * R.missing := by
  let m := fun y => ∑ i, ∑ k, R.weights y i k
  have he := hp f (const _ 1)
  have hm (y : Y) : (∫ _ : Z × Z, (1:ℝ) ∂(R.pair y : Measure (Z × Z))) = m y := by
    have h := integral_directionPairLaw (R.rep y) (R.valid y).feasible.nonneg (fun _ => (1:ℝ))
    simp only [mul_one] at h
    exact h
  simp only [const_apply, mul_one, hm] at he
  rw [single_fst_eq R hs, he]
  have hg (y : Y) : PartialPair (P.p y) (directionKernel P.u) (R.weights y) :=
    (R.valid y).feasible
  obtain ⟨hi,hn,_⟩ := partialPair_integrable P.int P.pos P.prob R.mγ hg
  change ∀ y, 0 ≤ missingDensity P.f R.weights y at hn
  have hq : Integrable (fun y => P.f y * f (t y)) :=
    P.int.mul_bdd (f.continuous.measurable.comp ht).aestronglyMeasurable
      (ae_of_all _ fun _ => f.norm_coe_le_norm _)
  have hd : Integrable (fun y => missingDensity P.f R.weights y * f (t y)) :=
    hi.mul_bdd (f.continuous.measurable.comp ht).aestronglyMeasurable
      (ae_of_all _ fun _ => f.norm_coe_le_norm _)
  have hden (g : Y → ℝ) : (∫ y, g y ∂(P.pointLaw : Measure Y)) = ∫ y, P.f y * g y := by
    change (∫ y, g y ∂volume.withDensity (fun y => ENNReal.ofReal (P.f y))) = _
    rw [integral_withDensity_eq_integral_toReal_smul₀ P.int.aemeasurable.ennreal_ofReal
        (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    simp only [ENNReal.toReal_ofReal (P.pos _).le, smul_eq_mul]
  rw [hden, hden]
  have hid : (fun y => P.f y * (f (t y) * m y)) =
      fun y => P.f y * f (t y) - missingDensity P.f R.weights y * f (t y) := by
    funext y
    unfold missingDensity m
    ring
  rw [hid, integral_sub hq hd, sub_sub_cancel]
  unfold Route.missing
  rw [← integral_const_mul]
  apply norm_integral_le_of_norm_le (hi.const_mul ‖f‖)
  refine ae_of_all _ fun y => ?_
  rw [norm_mul, Real.norm_of_nonneg (hn y), mul_comm]
  exact mul_le_mul_of_nonneg_right (f.norm_coe_le_norm _) (hn y)

/-- In particular any two weak limits taken together have the same
auxiliary marginal, with full mass. -/
theorem NearEquality.record_marginals [SecondCountableTopology T]
    {J : Type*} {l : Filter J} [l.NeBot] {j : J → ℕ}
    {κ : J → Type*} [∀ n, Fintype (κ n)] [∀ n, Nonempty (κ n)]
    {W : ℕ → Finset (Y → ℝ)} {Q : ∀ n, BlockLaw K (κ n)} (h : NearEquality Q W j l)
    (r : ∀ n, (Q n).Route) {t : J → Y → T} (ht : ∀ n, Measurable (t n))
    {a : J → FiniteMeasure (T × Z)} {b : J → FiniteMeasure (T × (Z × Z))}
    {ρ : FiniteMeasure (T × Z)} {τ : FiniteMeasure (T × (Z × Z))}
    (hs : ∀ n, (a n).Records (Q n).pointLaw (t n) (r n).single)
    (hp : ∀ n, (b n).Records (Q n).pointLaw (t n) (r n).pair)
    (ha : Tendsto a l (𝓝 ρ)) (hb : Tendsto b l (𝓝 τ)) :
    ∃ μ : ProbabilityMeasure T,
      (ρ : Measure (T × Z)) = (μ : Measure T).prod (uniformDirections K : Measure Z) ∧
      (τ : Measure (T × (Z × Z))) = (μ : Measure T).prod (uniformDirectionPair K : Measure (Z × Z)) := by
  have ha' (f : T →ᵇ ℝ) := FiniteMeasure.tendsto_iff_forall_integral_tendsto.mp ha
    (f.compContinuous ⟨Prod.fst,continuous_fst⟩)
  have hb' (f : T →ᵇ ℝ) := FiniteMeasure.tendsto_iff_forall_integral_tendsto.mp hb
    (f.compContinuous ⟨Prod.fst,continuous_fst⟩)
  let m := (ρ : Measure (T × Z)).map Prod.fst
  have hprob : IsProbabilityMeasure m := by
    have one : (∫ w, (1:ℝ) ∂(ρ : Measure (T × Z))) = 1 := by
      refine tendsto_nhds_unique (ha' (const T 1)) (tendsto_const_nhds.congr' ?_)
      filter_upwards with n
      have he := single_fst_eq (r n) (hs n) (const T 1)
      simp only [const_apply] at he
      exact ((integral_const (μ := ((Q n).pointLaw : Measure Y)) (1:ℝ)).trans
        (by rw [probReal_univ, one_smul])).symm.trans he.symm
    rw [integral_const, smul_eq_mul, mul_one, measureReal_def] at one
    constructor
    unfold m
    rw [Measure.map_apply measurable_fst MeasurableSet.univ,
      Set.preimage_univ]
    rw [← ENNReal.ofReal_toReal (measure_ne_top _ _),one, ENNReal.ofReal_one]
  have hsame : m = (τ : Measure (T × (Z × Z))).map Prod.fst := by
    apply ext_of_forall_integral_eq_of_IsFiniteMeasure
    intro f
    unfold m
    rw [integral_map measurable_fst.aemeasurable f.continuous.aestronglyMeasurable,
        integral_map measurable_fst.aemeasurable f.continuous.aestronglyMeasurable]
    apply sub_eq_zero.mp
    have hz : Tendsto (fun n => ‖f‖ * (r n).missing) l (𝓝 0) := by
      simpa only [mul_zero] using (h.limits r).2.1.const_mul ‖f‖
    refine tendsto_nhds_unique ((ha' f).sub (hb' f)) ?_
    apply tendsto_iff_dist_tendsto_zero.mpr
    simp only [dist_zero_right]
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hz
      (fun _ => norm_nonneg _) (fun n => (r n).record_difference (ht n) (hs n) (hp n) f)
  obtain ⟨hs',hp'⟩ := h.records_prod r hs hp ha hb
  rw [← hsame] at hp'
  exact ⟨⟨m,hprob⟩,hs',hp'⟩

end BlockLaw
end PriceEntropy
