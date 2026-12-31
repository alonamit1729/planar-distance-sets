module

public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Excluding a diagonal component of a product law

Suppose an event forces two independent copies of a random variable to
agree. If every point mass of the first copy comes entirely from the event,
then its size is bounded by its square. In the absence of a point of full
mass all singletons are null, hence so is the entire diagonal and therefore
the event.
-/

public section

open Set

namespace MeasureTheory

variable {α Ω : Type*} [MeasurableSpace α] [MeasurableSpace Ω]

/-- A product measure gives the diagonal measure zero as soon as the diagonal
is measurable and the second marginal vanishes on singletons. -/
theorem Measure.prod_diagonal_eq_zero [MeasurableEq α] (μ ν : Measure α)
    [NullSingletonClass ν] : (μ.prod ν) (diagonal α) = 0 := by
  apply Measure.measure_prod_null_of_ae_null measurableSet_diagonal
  refine ae_of_all μ fun x => ?_
  change ν (Prod.mk x ⁻¹' diagonal α) = 0
  rw [measure_eq_zero_iff_ae_notMem]
  exact (ν.ae_ne x).mono fun _ h => Ne.symm h

variable {μ : Measure α} [IsProbabilityMeasure μ]

/-- If the mass of each point is bounded by that of its diagonal pair under
two independent samples, then either a point has full mass or all singletons
are null. This comparison does not require a measurable diagonal. -/
theorem nullSingletonClass_of_le_prod_singleton (hfull : ∀ x, μ {x} ≠ 1)
    (hle : ∀ x, μ {x} ≤ (μ.prod μ) {(x, x)}) : NullSingletonClass μ := by
  refine ⟨fun x => ?_⟩
  by_contra hx
  have h := hle x
  rw [← singleton_prod_singleton, Measure.prod_prod] at h
  have hlt := ENNReal.mul_lt_mul_right hx (measure_ne_top μ _)
    (lt_of_le_of_ne prob_le_one (hfull x))
  rw [mul_one] at hlt
  exact hlt.not_ge h

/-- Suppose `(U,V)` has product law with two identical probability marginals.
On the event `B` the two maps agree almost surely, and off `B` the first map
assigns zero mass to every singleton. If no point has full marginal mass, all
singletons and the entire diagonal have measure zero, and `B` is null.
The exceptional set off `B` may depend on the singleton. -/
theorem nullSingletonClass_and_measure_eq_zero_of_prod_map [MeasurableEq α]
    {P : Measure Ω} {U V : Ω → α} {B : Set Ω}
    (hU : Measurable U) (hV : Measurable V)
    (hlaw : P.map (fun y => (U y, V y)) = μ.prod μ)
    (heq : ∀ᵐ y ∂P, y ∈ B → U y = V y)
    (hoff : ∀ x, P (Bᶜ ∩ {y | U y = x}) = 0)
    (hfull : ∀ x, μ {x} ≠ 1) :
    NullSingletonClass μ ∧ (μ.prod μ) (diagonal α) = 0 ∧ P B = 0 := by
  have hfst : P.map U = μ := by
    have h := congrArg (Measure.map Prod.fst) hlaw
    rw [Measure.map_map measurable_fst (hU.prodMk hV), Measure.map_fst_prod,
      measure_univ, one_smul] at h
    exact h
  have hle (x : α) : μ {x} ≤ (μ.prod μ) {(x, x)} := by
    calc
      μ {x} = P (U ⁻¹' {x}) := by
        rw [← hfst, Measure.map_apply hU (measurableSet_singleton x)]
      _ ≤ P ((fun y => (U y, V y)) ⁻¹' {(x, x)}) := by
        apply measure_mono_ae
        filter_upwards [heq, measure_eq_zero_iff_ae_notMem.mp (hoff x)] with y hy hn
        intro hx
        have hb : y ∈ B := by_contra fun h => hn ⟨h, hx⟩
        exact Prod.ext hx ((hy hb).symm.trans hx)
      _ = (μ.prod μ) {(x, x)} := by
        rw [← hlaw, Measure.map_apply (hU.prodMk hV) (measurableSet_singleton _)]
  have hnull := nullSingletonClass_of_le_prod_singleton hfull hle
  have hd := μ.prod_diagonal_eq_zero μ
  refine ⟨hnull, hd, ?_⟩
  rw [← hlaw, Measure.map_apply (hU.prodMk hV) measurableSet_diagonal] at hd
  apply measure_eq_zero_iff_ae_notMem.mpr
  filter_upwards [heq, measure_eq_zero_iff_ae_notMem.mp hd] with y hy hn
  exact fun hb => hn (hy hb)

/-- A probability supporting a unit-vector-valued map of zero mean has no
point of full mass. The vectors need only be unit almost everywhere. -/
theorem prob_singleton_ne_one_of_unit_mean_zero [MeasurableSingletonClass α]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {u : α → E} (hu : ∀ᵐ x ∂μ, ‖u x‖ = 1) (hm : ∫ x, u x ∂μ = 0) :
    ∀ x, μ {x} ≠ 1 := by
  intro x hx
  have he : u =ᵐ[μ] fun _ => u x := by
    filter_upwards [(mem_ae_iff_prob_eq_one (measurableSet_singleton x)).mpr hx] with y hy
    exact congrArg u hy
  have hzero := (integral_congr_ae he).symm.trans hm
  rw [integral_const, probReal_univ, one_smul] at hzero
  obtain ⟨y, hy, hy'⟩ := (hu.and he).exists
  rw [hy', hzero, norm_zero] at hy
  exact zero_ne_one hy

end MeasureTheory
