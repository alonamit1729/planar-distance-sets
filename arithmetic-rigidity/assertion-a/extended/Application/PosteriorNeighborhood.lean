module

public import Application.RouteDefect
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# A weak neighborhood bound for the transformed posterior in §3.3

The loss controls the mass of all offsets at which the normalized
direction law misses a given neighborhood. No common label space is
required across the approximating laws.
-/

@[expose] public section

open MeasureTheory Real Filter Topology

namespace PriceEntropy

variable {K : Type*} [RCLike K]
local notation "V" => EuclideanSpace K (Fin 2)
local notation "Y" => V × V
local notation "β" => (Module.finrank ℝ K : ℝ)
open Metric InformationTheory
local notation "X" => (sphere (0 : V) 1)
local notation "Z" => (sphere (0 : WithLp 2 (ℝ × K)) 1)
local notation "Mat" => Matrix (Fin 2) (Fin 2) K
variable {W : ℕ → Finset (EuclideanSpace K (Fin 2) × EuclideanSpace K (Fin 2) → ℝ)}

/-- A single positive tolerance works for all sufficiently late lists
and all probability laws on unit representatives. -/
theorem SliceLists.weak_neighborhood (hw : SliceLists W)
    {U : Set (ProbabilityMeasure Z)} (hU : U ∈ 𝓝 (uniformDirections K)) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ N : ℕ, ∀ j ≥ N, ∀ ν : ProbabilityMeasure X,
      hw.defect j ν ≤ δ → ν.map (hopfProjection K) ∈ U := by
  by_contra! h
  let J := ℕ × Set.Ioi (0 : ℝ)
  have h' (p : J) : ∃ j ≥ p.1, ∃ ν : ProbabilityMeasure X, hw.defect j ν ≤ p.2 ∧
      ν.map (hopfProjection K) ∉ U := h p.2 p.2.property p.1
  choose j hj ν hv hout using h'
  let L : Filter J := atTop ×ˢ atBot
  have ht : Tendsto j L atTop :=
    tendsto_atTop_mono hj (tendsto_fst (f := atTop) (g := atBot))
  have hs := hw.tendsto_projective ht ν (fun ε hε => by
    filter_upwards [(tendsto_snd (f := (atTop : Filter ℕ))).eventually
      (eventually_le_atBot (⟨ε,hε⟩ : Set.Ioi (0 : ℝ)))] with p hp
    exact (hv p).trans hp)
  obtain ⟨p,hp⟩ := (hs.eventually_mem hU).exists
  exact hout p hp

/-- An integrable loss dominating a multiple of the density on a bad
set bounds its mass, even if measurability of that set is unavailable. -/
theorem direction_bad_mass {δ : ℝ} (hδ : 0 < δ)
    {f L : Y → ℝ} (hf : Integrable f) (hf₀ : ∀ y, 0 < f y)
    (hi : Integrable L) (hl : ∀ y, 0 ≤ L y) {s : Set Y}
    (hs : ∀ y ∈ s, δ * f y ≤ L y) :
    δ * (∫ y in s, f y) ≤ ∫ y, L y := by
  let b := {y | δ * f y ≤ L y}
  have hb : NullMeasurableSet b volume :=
    nullMeasurableSet_le (hf.const_mul δ).aemeasurable hi.aemeasurable
  have hsub : s ≤ᵐ[volume] b := ae_of_all _ fun y => hs y
  have hmono := setIntegral_mono_set (hf.integrableOn (s := b))
    (ae_of_all _ fun y => (hf₀ y).le) hsub
  refine (mul_le_mul_of_nonneg_left hmono hδ.le).trans ?_
  rw [← integral_const_mul]
  exact (integral_mono_ae (hf.const_mul δ).integrableOn hi.integrableOn (ae_restrict_mem₀ hb)).trans
    (setIntegral_le_integral hi (ae_of_all _ hl))

/-- A finite integrated version of the direction part of the conclusion
after (3.10). The very same loss returned by `single_block_list` controls
the mass outside any prescribed weak neighborhood. -/
theorem SliceLists.posterior_neighborhood (hw : SliceLists W)
    {U : Set (ProbabilityMeasure Z)} (hU : U ∈ 𝓝 (uniformDirections K)) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ j in atTop, ∀ {ι : Type*} [Fintype ι]
      {D ε : ℝ} {u : ι → V} {p x : Y → ι → ℝ} {B : Y → Mat} {f : Y → ℝ}
      (_ : 1 ≤ D) (_ : 0 ≤ ε) (_ : ∀ i, ‖u i‖ = 1)
      (_ : Integrable f) (_ : ∀ y, 0 < f y)
      (hp : ∀ y i, 0 ≤ p y i) (h1 : ∀ y, ∑ i, p y i = 1)
      (hr : ∀ y, DirectionRoute D u (p y) (x y) (B y)),
      let a := fun y i => (⟨directionImage (B y) (u i),
        mem_sphere_zero_iff_norm.mpr (directionImage_unit ((hr y).positive i))⟩ : X)
      let ν := fun y => directionLaw (a y) (hp y) (h1 y)
      let γ := fun y => scaledPair (p y) (directionKernel u) (x y)
      let L := directionLoss D ε u f (fun y => sliceEnvelope D u (W j) (p y)) p γ
      Integrable L → (∀ y, 0 ≤ L y) →
        δ * (∫ y in {y | (ν y).map (hopfProjection K) ∉ U}, f y) ≤ ∫ y, L y := by
  obtain ⟨δ,hδ,N,hN⟩ := hw.weak_neighborhood hU
  refine ⟨δ,hδ,?_⟩
  filter_upwards [eventually_ge_atTop N] with j hj
  intro ι _ D ε u p x B f hD hε hu hf hf₀ hp h1 hr a ν γ L hi hl
  apply direction_bad_mass hδ hf hf₀ hi hl
  intro y hy
  have hgt : δ < hw.defect j (ν y) := lt_of_not_ge (fun h => hy (hN j hj (ν y) h))
  have hb := (hr y).defect_bound hu (hp y) (h1 y) hD hw j
  change 2 * hw.defect j (ν y) + routingGap D u (p y) (γ y) (B y) ≤
    pairValue D (p y) (directionKernel u) (γ y) +
      2 * sliceEnvelope D u (W j) (p y) + 3 * exp (-2*D) at hb
  have hg : 0 ≤ routingGap D u (p y) (γ y) (B y) := (hr y).gap
  rw [mul_comm]
  unfold L directionLoss
  exact mul_le_mul_of_nonneg_left (by linarith only [hb,hg,hgt,hε,hδ]) (hf₀ y).le

end PriceEntropy
