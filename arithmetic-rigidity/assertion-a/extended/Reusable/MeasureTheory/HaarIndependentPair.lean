module

public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.MeasureTheory.Group.Prod
import Mathlib.Tactic.FinCases

/-!
# Linear independence of two random vectors

In dimension at least two, a pair of vectors sampled from product Haar
measure is almost surely linearly independent. The same holds for the two
coordinates of a difference of independent draws from any joint law with
a density on the product.
-/

public section

namespace MeasureTheory.Measure

variable {K E : Type*} [NontriviallyNormedField K] [CompleteSpace K] [NormedSpace ℝ K]
  [NormedAddCommGroup E] [NormedSpace K E] [NormedSpace ℝ E] [IsScalarTower ℝ K E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  (μ : Measure E) [IsAddHaarMeasure μ]

/-- In dimension at least two over the scalar field, almost every pair
for product additive Haar measure is linearly independent. -/
theorem ae_linearIndependent_pair (hd : 1 < Module.finrank K E) :
    ∀ᵐ p ∂μ.prod μ, LinearIndependent K ![p.1, p.2] := by
  have hc : Continuous (fun p : E × E => ![p.1, p.2]) := by
    apply continuous_pi
    intro i
    fin_cases i <;> simp <;> fun_prop
  have hm : MeasurableSet {p : E × E | LinearIndependent K ![p.1, p.2]} :=
    (isOpen_setOfPred_linearIndependent.preimage hc).measurableSet
  rw [ae_prod_iff_ae_ae hm]
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (lt_trans zero_lt_one hd)
  filter_upwards [μ.ae_ne 0] with x hx
  have hs : (K ∙ x).restrictScalars ℝ ≠ ⊤ := by
    intro he
    have he' : K ∙ x = ⊤ := (Submodule.restrictScalars_eq_top_iff ℝ K E).mp he
    have hr : Module.finrank K (K ∙ x) = 1 := finrank_span_singleton hx
    rw [he', finrank_top] at hr
    exact hd.ne hr.symm
  have ht : ∀ᵐ y ∂μ, y ∉ K ∙ x := by
    rw [ae_iff]
    simp only [not_not]
    exact addHaar_submodule μ _ hs
  filter_upwards [ht] with y hy
  exact (LinearIndependent.pair_iff' hx).mpr fun a ha => hy (Submodule.mem_span_singleton.mpr ⟨a, ha⟩)

/-- Two independent draws from a joint density on a product space have
linearly independent coordinate differences almost surely. -/
theorem AbsolutelyContinuous.ae_linearIndependent_pair_sub {ν : Measure (E × E)}
    (hν : ν ≪ μ.prod μ) (hd : 1 < Module.finrank K E) :
    ∀ᵐ p ∂ν.prod ν, LinearIndependent K ![p.1.1 - p.2.1, p.1.2 - p.2.2] := by
  apply (hν.prod hν).ae_le
  exact (quasiMeasurePreserving_sub (μ.prod μ) (μ.prod μ)).ae
    (ae_linearIndependent_pair μ hd)

end MeasureTheory.Measure
