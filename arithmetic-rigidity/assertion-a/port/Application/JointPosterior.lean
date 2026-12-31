module

public import Application.PairTarget
public import Application.PairedLaw
public import Reusable.MeasureTheory.WeakApproximation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Joint posterior convergence in probability in §3.3

One neighborhood may impose simultaneous weak constraints on the
single and pair conditional laws. The bad-set estimate uses the outer
measure for the original point density, with no measurability premise
on the bad set and no renormalization of the pair.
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

/-- The pushforwards by the *same* matrix in the single and pair laws. -/
noncomputable def DirectionRoute.posterior {ι : Type*} [Fintype ι]
    {D : ℝ} {u : ι → V} {p x : ι → ℝ} {B : Mat}
    (hr : DirectionRoute D u p x B) (hp : ∀ i, 0 ≤ p i) (h1 : ∑ i, p i = 1) :
    ProbabilityMeasure Z × FiniteMeasure (Z × Z) :=
  let a := fun i => (⟨directionImage B (u i),
    mem_sphere_zero_iff_norm.mpr (directionImage_unit (hr.positive i))⟩ : X)
  ((directionLaw a hp h1).map (hopfProjection K),
    directionPairLaw a (scaledPair p (directionKernel u) x))

variable {W : ℕ → Finset (EuclideanSpace K (Fin 2) × EuclideanSpace K (Fin 2) → ℝ)}

/-- Pointwise form of the concluding implication of §3.2. Small unweighted
loss forces both laws into the joint neighborhood. The tolerance and list
cutoff are uniform in the law, the label set and the cap. -/
theorem SliceLists.joint_neighborhood (hw : SliceLists W)
    {U : Set (ProbabilityMeasure Z × FiniteMeasure (Z × Z))}
    (hU : U ∈ 𝓝 (uniformDirections K, (uniformDirectionPair K).toFiniteMeasure)) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ j in atTop, ∀ {ι : Type*} [Fintype ι]
      {D : ℝ} {u : ι → V} {p x : ι → ℝ} {B : Mat}
      (_ : 1 ≤ D) (_ : ∀ i, ‖u i‖ = 1)
      (hp : ∀ i, 0 ≤ p i) (h1 : ∑ i, p i = 1)
      (hr : DirectionRoute D u p x B),
      pairValue D p (directionKernel u) (scaledPair p (directionKernel u) x) +
        2 * sliceEnvelope D u (W j) p + 3 * exp (-2*D) ≤ δ →
          hr.posterior hp h1 ∈ U := by
  obtain ⟨S,hS,ε,hε,hs⟩ := FiniteMeasure.exists_nhds_integral_error
    (a := uniformDirections K) (μ := (uniformDirectionPair K).toFiniteMeasure)
    pairPrediction (fun g => (continuous_pairPrediction g).continuousAt)
    (fun g => (integral_uniformDirectionPair g.toContinuousMap).symm) hU
  obtain ⟨d,hd,N,hN⟩ := hw.weak_neighborhood hS
  have hc : Continuous (fun t : ℝ => 4 * (β + 1) * √(2*t)) := by fun_prop
  obtain ⟨r,hr,hball⟩ := Metric.mem_nhds_iff.mp
    ((hc.continuousAt (x := (0 : ℝ))).preimage_mem_nhds
      (gt_mem_nhds (show 4 * (β + 1) * √(2 * (0:ℝ)) < ε by simpa using hε)))
  let δ := min d (r/2)
  have hδ : 0 < δ := lt_min hd (half_pos hr)
  have hsmall : 4 * (β + 1) * √(2*δ) < ε :=
    hball (show δ ∈ ball (0:ℝ) r by
      rw [mem_ball, Real.dist_eq, sub_zero, abs_of_pos hδ]
      exact (min_le_right _ _).trans_lt (half_lt_self hr))
  refine ⟨δ,hδ,?_⟩
  filter_upwards [eventually_ge_atTop N,hw.eventually_lower (half_pos hδ)] with j hj hlow
  intro ι _ D u p x B hD hu hp h1 hR h
  let a := fun i => (⟨directionImage B (u i),
    mem_sphere_zero_iff_norm.mpr (directionImage_unit (hR.positive i))⟩ : X)
  let ν := directionLaw a hp h1
  let γ := scaledPair p (directionKernel u) x
  have hb : 2 * hw.defect j ν + routingGap D u p γ B ≤ δ :=
    (hR.defect_bound hu hp h1 hD hw j).trans h
  have hg : 0 ≤ routingGap D u p γ B := hR.gap
  have hr' : routingGap D u p γ B ≤ 2 * δ := by linarith only [hb,hlow ν]
  have hν : hw.defect j ν ≤ d := by
    have hd' : δ ≤ d := min_le_left _ _
    linarith only [hb,hg,hd',hδ]
  refine hs _ (hN j hj ν hν) (directionPairLaw a γ) (fun g => ?_)
  exact (hR.pair_error hp h1 g).trans (mul_le_mul_of_nonneg_right
    ((mul_le_mul_of_nonneg_left (sqrt_le_sqrt hr') (by positivity)).trans hsmall.le)
    (norm_nonneg g))

/-- The joint conclusion following (3.10) as an outer-probability bound.
The original density, unnormalized pair and finite-list loss are used
without discarding exceptional points. -/
theorem SliceLists.joint_bad_mass (hw : SliceLists W)
    {U : Set (ProbabilityMeasure Z × FiniteMeasure (Z × Z))}
    (hU : U ∈ 𝓝 (uniformDirections K, (uniformDirectionPair K).toFiniteMeasure)) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ j in atTop, ∀ {ι : Type*} [Fintype ι]
      {D ε : ℝ} {u : ι → V} {p x : Y → ι → ℝ} {B : Y → Mat} {f : Y → ℝ}
      (_ : 1 ≤ D) (_ : 0 ≤ ε) (_ : ∀ i, ‖u i‖ = 1)
      (_ : Integrable f) (_ : ∀ y, 0 < f y)
      (hp : ∀ y i, 0 ≤ p y i) (h1 : ∀ y, ∑ i, p y i = 1)
      (hr : ∀ y, DirectionRoute D u (p y) (x y) (B y)),
      let γ := fun y => scaledPair (p y) (directionKernel u) (x y)
      let L := directionLoss D ε u f (fun y => sliceEnvelope D u (W j) (p y)) p γ
      Integrable L → (∀ y, 0 ≤ L y) →
        δ * (volume.withDensity (fun y => ENNReal.ofReal (f y))).real
          {y | (hr y).posterior (hp y) (h1 y) ∉ U} ≤ ∫ y, L y := by
  obtain ⟨δ,hδ,he⟩ := hw.joint_neighborhood hU
  refine ⟨δ,hδ,?_⟩
  filter_upwards [he] with j hj
  intro ι _ D ε u p x B f hD hε hu hf hf₀ hp h1 hr γ L hi hl
  have hn : ∀ y, 0 ≤ f y := fun y => (hf₀ y).le
  rw [withDensity_real_apply', ← ofReal_integral_eq_lintegral_ofReal
    hf.integrableOn (ae_of_all _ hn), ENNReal.toReal_ofReal (integral_nonneg hn)]
  apply direction_bad_mass hδ hf hf₀ hi hl
  intro y hy
  have hgt := lt_of_not_ge (fun h => hy (hj hD hu (hp y) (h1 y) (hr y) h))
  rw [mul_comm]
  unfold L directionLoss γ
  exact mul_le_mul_of_nonneg_left (by linarith only [hgt,hε]) (hn y)

end PriceEntropy
