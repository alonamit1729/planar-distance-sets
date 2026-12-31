module

public import Reusable.MeasureTheory.AtomicObservations

/-!
# Measurably recoded finite observations

A bounded continuous test can be applied after a merely measurable change
of coordinates. Record the original and recoded observations together.
The first marginal is determined by continuous tests and the second
coordinate agrees almost surely with the recoding on this graph.
-/

public section

open BoundedContinuousFunction

namespace MeasureTheory.FiniteMeasure

/-- Evaluate a bounded continuous test after a measurable change of an
observation. The recoding need not be continuous on the support or have
any continuity properties with respect to the underlying law. -/
theorem Observes.integral_comp {Ω ι X A : Type*} [MeasurableSpace Ω] [Fintype ι]
    [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X] [HasOuterApproxClosed X]
    [TopologicalSpace A] [MeasurableSpace A] [BorelSpace A] [MeasurableEq A]
    [BorelSpace (X × A)]
    {ξ : FiniteMeasure X} {μ : ProbabilityMeasure Ω} {w : Ω → ι → ℝ}
    {x : Ω → ι → X} {g : X → A}
    (h : ξ.Observes μ w x)
    (hx : ∀ i, Measurable fun y => x y i)
    (hw : ∀ i, Measurable fun y => w y i) (hp : ∀ y i, 0 ≤ w y i)
    (h1 : ∀ y, ∑ i, w y i ≤ 1)
    (hg : Measurable g) (f : A →ᵇ ℝ) :
    (∫ z, f (g z) ∂(ξ : Measure X)) =
      ∫ y, ∑ i, w y i * f (g (x y i)) ∂(μ : Measure Ω) := by
  let q := fun y i => (x y i, g (x y i))
  obtain ⟨η,hη⟩ := exists_observes μ (x := q)
    (fun i => (hx i).prodMk (hg.comp (hx i))) hw hp h1
  have he : (ξ : Measure X) = (η : Measure (X × A)).map Prod.fst := by
    apply ext_of_forall_integral_eq_of_IsFiniteMeasure
    intro φ
    rw [integral_map measurable_fst.aemeasurable φ.continuous.aestronglyMeasurable]
    exact (h.integral φ).trans
      (hη.integral (φ.compContinuous ⟨Prod.fst,continuous_fst⟩)).symm
  have hs := hη.support {p | g p.1 = p.2}
    (measurableSet_eq_fun (hg.comp measurable_fst) measurable_snd) (fun _ _ => rfl)
  rw [he, integral_map measurable_fst.aemeasurable
    (show Measurable (fun z => f (g z)) from f.continuous.measurable.comp hg).aestronglyMeasurable]
  refine Eq.trans ?_ (hη.integral (f.compContinuous ⟨Prod.snd,continuous_snd⟩))
  exact integral_congr_ae (hs.mono fun _ h' => congrArg f h')

end MeasureTheory.FiniteMeasure
