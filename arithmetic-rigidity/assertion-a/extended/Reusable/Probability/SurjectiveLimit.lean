module
public import Reusable.Probability.ParameterLimit
public import Mathlib.Analysis.Normed.Module.FiniteDimension
import Reusable.Analysis.NormalizeSurjections

/-!
# Independent limits of moving surjective linear observations

Output coordinates are allowed to vary because the test estimate is uniform.
The compactness argument takes a common subsequence of the two frames.
-/

public section
open MeasureTheory Filter Topology BoundedContinuousFunction
namespace ProbabilityTheory
variable {E F G : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
  [MeasurableSpace G] [BorelSpace G]
local notation "Param" => (E →L[ℝ] F) × (E →L[ℝ] G)

/-- Approximate independence in bounded tests for pairs of surjections
gives two independent surjections under any weak limit. The maps can
change with the index and can be arbitrarily ill-conditioned. -/
theorem exists_indepFun_of_surjective_tests
    {μ : ℕ → ProbabilityMeasure E} {ν : ProbabilityMeasure E}
    (hμ : Tendsto μ atTop (𝓝 ν))
    {L : ℕ → E →ₗ[ℝ] F} {R : ℕ → E →ₗ[ℝ] G}
    (hl : ∀ n, Function.Surjective (L n)) (hr : ∀ n, Function.Surjective (R n))
    (htest : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
      ∀ H : F × G → ℝ, Measurable H → (∀ z, |H z| ≤ 1) →
        |(∫ z, H (L n z,R n z) ∂(μ n : Measure E)) -
          ∫ z, H z ∂((μ n : Measure E).map (L n)).prod ((μ n : Measure E).map (R n))| < ε) :
    ∃ (X : E →ₗ[ℝ] F) (Y : E →ₗ[ℝ] G), Function.Surjective X ∧ Function.Surjective Y ∧
      IndepFun X Y (ν : Measure E) := by
  obtain ⟨φ,A,X,hφ,hx,hX⟩ := LinearMap.exists_normalized_subsequence L hl
  obtain ⟨ψ,B,Y,hψ,hy,hY⟩ := LinearMap.exists_normalized_subsequence
    (fun n => R (φ n)) (fun n => hr (φ n))
  have hj := hφ.tendsto_atTop.comp hψ.tendsto_atTop
  have hp := (hX.comp hψ.tendsto_atTop).prodMk_nhds hY
  let : MeasurableSpace (Param) := borel (Param)
  have : BorelSpace (Param) := ⟨rfl⟩
  have h₁ : Continuous (fun p : (Param) × E => p.1.1 p.2) :=
    continuous_fst.fst.clm_apply continuous_snd
  have h₂ : Continuous (fun p : (Param) × E => p.1.2 p.2) :=
    continuous_fst.snd.clm_apply continuous_snd
  refine ⟨X.toLinearMap,Y.toLinearMap,hx,hy,?_⟩
  apply indepFun_of_tendsto_param_test hp (hμ.comp hj) h₁ h₂
  intro f g hf hg
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [hj.eventually (htest ε hε)] with n hn
  let a : F → ℝ := fun y => f (A (ψ n) y)
  let b : G → ℝ := fun y => g (B n y)
  have ha : Continuous a := f.continuous.comp (A (ψ n)).continuous_of_finiteDimensional
  have hb : Continuous b := g.continuous.comp (B n).continuous_of_finiteDimensional
  have test := hn (fun z => a z.1 * b z.2)
    ((ha.comp continuous_fst).mul (hb.comp continuous_snd)).measurable
    (fun z => by rw [abs_mul]; exact (mul_le_mul (hf _) (hg _) (abs_nonneg _) zero_le_one).trans_eq (one_mul _))
  rw [integral_prod_mul,
    integral_map (L ((φ ∘ ψ) n)).continuous_of_finiteDimensional.measurable.aemeasurable
      ha.aestronglyMeasurable,
    integral_map (R ((φ ∘ ψ) n)).continuous_of_finiteDimensional.measurable.aemeasurable
      hb.aestronglyMeasurable] at test
  rw [Real.dist_eq, sub_zero]
  exact test

end ProbabilityTheory
