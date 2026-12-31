module

public import Application.ProjectiveLists
import Mathlib.Tactic.Linarith

/-!
# Reading the projective defect directly from the entropy remainder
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
local notation "Mat" => Matrix (Fin 2) (Fin 2) K

variable {ι : Type*} [Fintype ι]

/-- The actual law on unit representatives, with repetitions allowed. -/
noncomputable def directionLaw (a : ι → X) {p : ι → ℝ}
    (hp : ∀ i, 0 ≤ p i) (h1 : ∑ i, p i = 1) : ProbabilityMeasure X := by
  refine ⟨∑ i, ENNReal.ofReal (p i) • Measure.dirac (a i), ⟨?_⟩⟩
  simp only [sum_apply, smul_apply, measure_univ, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => hp i), h1, ENNReal.ofReal_one]

/-- The posterior test integral is the corresponding finite mean. -/
theorem integral_directionLaw (a : ι → X) {p : ι → ℝ}
    (hp : ∀ i, 0 ≤ p i) (h1 : ∑ i, p i = 1) (g : X → ℝ) :
    (∫ v, g v ∂(directionLaw a hp h1 : Measure X)) = ∑ i, p i * g (a i) := by
  change (∫ v, g v ∂(∑ i, ENNReal.ofReal (p i) • Measure.dirac (a i))) = _
  rw [integral_finsetSum_measure (fun _ _ =>
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top)]
  simp only [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (hp _), smul_eq_mul]

/-- In the notation of (3.10), twice the projective defect plus the routing
gap is bounded by the unweighted loss without the test tolerance. -/
theorem DirectionRoute.defect_bound {D : ℝ} {u : ι → V} {p x : ι → ℝ} {B : Mat}
    (hr : DirectionRoute D u p x B) (hu : ∀ i, ‖u i‖ = 1)
    (hp : ∀ i, 0 ≤ p i) (h1 : ∑ i, p i = 1) (hD : 1 ≤ D)
    {W : ℕ → Finset (Y → ℝ)} (hw : SliceLists W) (j : ℕ) :
    let a := fun i => (⟨directionImage B (u i),
      mem_sphere_zero_iff_norm.mpr (directionImage_unit (hr.positive i))⟩ : X)
    let γ := scaledPair p (directionKernel u) x
    2 * hw.defect j (directionLaw a hp h1) + routingGap D u p γ B ≤
      pairValue D p (directionKernel u) γ + 2 * sliceEnvelope D u (W j) p + 3 * exp (-2*D) := by
  intro a γ
  have hs := fun w h => (hw.valid j w h).toIsSliceTest
  have hl := (sliceEnvelope_spec hD hu (hw.nonempty j) hs
    (f := fun _ => (0:ℝ)) (p := fun _ => p) (integrable_zero _ _ _) (fun _ => hp)
    (fun _ => h1) measurable_const).2
  have hh := hr.test_list (A := sliceEnvelope D u (W j) p) hu hD (hw.nonempty j)
    (fun w h => (hs w h).cont) (fun w h => (hs w h).compact) (fun w h => by
      obtain ⟨_,hb⟩ := bounded_log_sliceC_unit (hs w h).cont (hs w h).compact
        (hs w h).nonneg (hs w h).mass
      exact fun v hv => (hb v hv).1) (fun w h => hl w h 0)
  dsimp only at hh
  unfold SliceLists.defect routingGap
  simp only [integral_directionLaw, a]
  linarith only [hh]

end PriceEntropy
