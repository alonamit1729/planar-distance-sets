module

public import Reusable.Probability.HaarDensity
public import Reusable.Probability.IndepDenseRange
public import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# A necessary factorization for independent linear images

A strictly positive continuous density on a finite-dimensional real space is constrained
by independence of two surjective linear images whose dimensions add to the dimension of
the source. The conclusion yields an actual nontrivial splitting of the source.
-/

public section

open MeasureTheory MeasureTheory.Measure Function Filter Module
open scoped ENNReal

namespace ProbabilityTheory

variable {V E F : Type*}
  [AddCommGroup V] [Module ℝ V] [TopologicalSpace V] [IsTopologicalAddGroup V]
  [MeasurableSpace V] [BorelSpace V] [ContinuousSMul ℝ V] [T2Space V]
  [FiniteDimensional ℝ V]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ E] [Nontrivial E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [MeasurableSpace F] [BorelSpace F]
  [FiniteDimensional ℝ F] [Nontrivial F]

/-- Independent surjective linear images of complementary dimensions give a nontrivial
additive projection along which a positive continuous density separates. -/
theorem IndepFun.exists_projection_density_mul
    {μ P : Measure V} [μ.IsAddHaarMeasure] [IsFiniteMeasure P] {f : V → ℝ}
    (hf : Continuous f) (hp : ∀ z, 0 < f z)
    (hd : P = μ.withDensity fun z => ENNReal.ofReal (f z))
    {X : V →ₗ[ℝ] E} {Y : V →ₗ[ℝ] F} (hx : Surjective X) (hy : Surjective Y)
    (hdim : finrank ℝ V = finrank ℝ (E × F)) (hind : IndepFun X Y P) :
    ∃ T : V →+ V, T ≠ 0 ∧ T ≠ AddMonoidHom.id V ∧ (∀ z, T (T z) = T z) ∧
      ∀ z, f z * f 0 = f (T z) * f (z - T z) := by
  have hfull : P.IsOpenPosMeasure := by
    rw [hd]
    exact (withDensity_absolutelyContinuous' hf.measurable.ennreal_ofReal.aemeasurable
      (Eventually.of_forall fun z => (ENNReal.ofReal_pos.mpr (hp z)).ne')).isOpenPosMeasure
  have hs : Surjective (X.prod Y) := by
    intro w
    have hcl : w ∈ closure (Set.range ⇑(X.prod Y)) :=
      hind.denseRange_prodMk X.continuous_of_finiteDimensional
        Y.continuous_of_finiteDimensional hx.denseRange hy.denseRange w
    have hclosed : IsClosed (Set.range ⇑(X.prod Y)) :=
      (X.prod Y).range.isClosed_of_finiteDimensional
    rwa [hclosed.closure_eq] at hcl
  have hj : Injective (X.prod Y) :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mpr hs
  let e := (LinearEquiv.ofBijective (X.prod Y) ⟨hj, hs⟩).toContinuousLinearEquiv
  let T : V →+ V :=
    { toFun := fun z => e.symm ((e z).1, 0)
      map_zero' := by simp
      map_add' := by
        intro x y
        rw [map_add, ← map_add e.symm]
        congr 1
        ext
        all_goals simp }
  have t (z : V) : e (T z) = ((e z).1, 0) := e.apply_symm_apply _
  refine ⟨T, ?_, ?_, ?_, ?_⟩
  · obtain ⟨x, h⟩ := exists_ne (0 : E)
    obtain ⟨z, hz⟩ := e.surjective (x, 0)
    intro ht
    have eq := t z
    rw [ht, hz] at eq
    exact h (by simpa using (congrArg Prod.fst eq).symm)
  · obtain ⟨y, h⟩ := exists_ne (0 : F)
    obtain ⟨z, hz⟩ := e.surjective (0, y)
    intro ht
    have eq := t z
    rw [ht, AddMonoidHom.id_apply, hz] at eq
    exact h (congrArg Prod.snd eq)
  · intro z
    apply e.injective
    rw [t, t]
  · intro z
    have hi : IndepFun (fun z => (e z).1) (fun z => (e z).2) P := hind
    have h := hi.addHaar_density_rectangle e hf (fun z => (hp z).le) hd (e z).1 0 (e z).2 0
    have hz : e.symm (0, (e z).2) = z - T z := by
      apply e.injective
      rw [e.apply_symm_apply, map_sub, t]
      ext <;> simp
    rw [Prod.mk.eta, e.symm_apply_apply, Prod.mk_zero_zero, map_zero, hz] at h
    exact h

end ProbabilityTheory
