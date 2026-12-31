module

public import Mathlib.MeasureTheory.Measure.FiniteMeasureProd
public import Mathlib.Probability.Independence.Basic
import Mathlib.MeasureTheory.Measure.DiracProba
public import Reusable.MeasureTheory.ProductLimit

/-!
# Independence for jointly continuous observations with varying parameters

Use the joint law of a deterministic parameter and a random point to pass
product tests to the limit. Both the parameter and the point law may vary.
-/

public section

open MeasureTheory Filter Topology BoundedContinuousFunction
open scoped Topology

namespace ProbabilityTheory

variable {J T Ω A B : Type*} [TopologicalSpace T] [TopologicalSpace Ω]
  [TopologicalSpace A] [TopologicalSpace B]
  [SecondCountableTopology T] [SecondCountableTopology Ω]
  [TopologicalSpace.PseudoMetrizableSpace T] [TopologicalSpace.PseudoMetrizableSpace Ω]
  [MeasurableSpace T] [MeasurableSpace Ω] [MeasurableSpace A] [MeasurableSpace B]
  [OpensMeasurableSpace T] [OpensMeasurableSpace Ω]
  [BorelSpace A] [BorelSpace B] [HasOuterApproxClosed A] [HasOuterApproxClosed B]

/-- Suppose two observations are jointly continuous in the parameter and
point. If the discrepancy of bounded product tests tends to zero, the
observations at the limiting parameter are independent under the weak
limit of the point laws. No compactness of the state space is needed. -/
theorem indepFun_of_tendsto_param_test {l : Filter J} [l.NeBot]
    {t : J → T} {s : T} {μ : J → ProbabilityMeasure Ω} {ν : ProbabilityMeasure Ω}
    (ht : Tendsto t l (𝓝 s)) (hμ : Tendsto μ l (𝓝 ν))
    {X : T × Ω → A} {Y : T × Ω → B} (hx : Continuous X) (hy : Continuous Y)
    (htest : ∀ (f : A →ᵇ ℝ) (g : B →ᵇ ℝ), (∀ x, |f x| ≤ 1) → (∀ x, |g x| ≤ 1) →
      Tendsto (fun n => (∫ z, f (X (t n,z)) * g (Y (t n,z)) ∂(μ n : Measure Ω)) -
        (∫ z, f (X (t n,z)) ∂(μ n : Measure Ω)) * (∫ z, g (Y (t n,z)) ∂(μ n : Measure Ω)))
        l (𝓝 0)) :
    IndepFun (fun z => X (s,z)) (fun z => Y (s,z)) (ν : Measure Ω) := by
  let ρ (u : T) (P : ProbabilityMeasure Ω) := ((diracProba u).prod P).toFiniteMeasure
  have hc : Tendsto (fun n => ρ (t n) (μ n)) l (𝓝 (ρ s ν)) :=
    ProbabilityMeasure.toFiniteMeasure_continuous.continuousAt.tendsto.comp
      (ProbabilityMeasure.continuous_prod.continuousAt.tendsto.comp
        ((continuous_diracProba.continuousAt.tendsto.comp ht).prodMk_nhds hμ))
  have he (u : T) (P : ProbabilityMeasure Ω) :
      (ρ u P : Measure (T × Ω)) = (P : Measure Ω).map (Prod.mk u) :=
    Measure.dirac_prod u
  have hm := hx.measurable
  have hn := hy.measurable
  apply (indepFun_iff_map_prod_eq_prod_map_map
    (hm.comp measurable_prodMk_left).aemeasurable
    (hn.comp measurable_prodMk_left).aemeasurable).mpr
  have eq : (ρ s ν : Measure (T × Ω)).map (fun z => (X z,Y z)) =
      ((ρ s ν : Measure (T × Ω)).map X).prod ((ρ s ν : Measure (T × Ω)).map Y) := by
    apply FiniteMeasure.map_eq_prod_map_of_tendsto_test hc hc hx hy hx hy
    intro f g hf hg
    refine (htest f g hf hg).congr' (Eventually.of_forall fun n => ?_)
    dsimp only
    have h₁ : Continuous (fun w => f (X w)) := f.continuous.comp hx
    have h₂ : Continuous (fun w => g (Y w)) := g.continuous.comp hy
    have h₃ : Continuous (fun w => f (X w) * g (Y w)) := h₁.mul h₂
    rw [he, integral_map measurable_prodMk_left.aemeasurable h₃.aestronglyMeasurable,
      integral_map measurable_prodMk_left.aemeasurable h₁.aestronglyMeasurable,
      integral_map measurable_prodMk_left.aemeasurable h₂.aestronglyMeasurable]
  rw [he, Measure.map_map (hm.prodMk hn) measurable_prodMk_left,
    Measure.map_map hm measurable_prodMk_left, Measure.map_map hn measurable_prodMk_left] at eq
  exact eq

end ProbabilityTheory
