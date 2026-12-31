module

public import Application.SliceMeasurable
public import Application.SliceEnvelope
import Reusable.Topology.DenseSelection
import Mathlib.Topology.ContinuousMap.SecondCountableSpace

/-!
# Increasing finite selections of single-block tests

For fixed tolerance and a fixed test, the approximation holds uniformly
over unit directions. The finite sets are selected from the original tests
by taking a dense sequence in their image in the continuous functions on
the unit sphere. This works even when there is no common bound on the
supports of the tests.
-/

public section

open Real Metric Filter

namespace PriceEntropy

variable {K : Type*} [RCLike K]

local notation "V" => EuclideanSpace K (Fin 2)
local notation "Y" => V × V

/-- The logarithmic directional score of a normalized test is continuous
on the unit sphere. -/
theorem IsSliceTest.continuousOn_log_sliceC {w : Y → ℝ} (h : IsSliceTest w) :
    ContinuousOn (fun u : V => log (sliceC u w)) (sphere 0 1) := by
  obtain ⟨_, hp⟩ := bounded_log_sliceC_unit h.cont h.compact h.nonneg h.mass
  exact (continuousOn_sliceC h.cont h.compact).log fun u hu =>
    (hp u (mem_sphere_zero_iff_norm.mp hu)).1.ne'

variable (K)

/-- An increasing sequence of finite nonempty test sets eventually
approximates the score of each fixed test uniformly over the directions. -/
theorem exists_dense_slice_sequence
    (S : Set (Y → ℝ)) (hne : S.Nonempty) (hs : ∀ w ∈ S, IsSliceTest w) :
    ∃ W : ℕ → Finset (Y → ℝ), Monotone W ∧ (∀ j, (W j).Nonempty) ∧
      (∀ j, ∀ w ∈ W j, w ∈ S) ∧ ∀ w ∈ S, ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop,
        ∃ v ∈ W j, ∀ u : V, ‖u‖ = 1 → |log (sliceC u w) - log (sliceC u v)| < ε := by
  classical
  have : Nonempty S := hne.to_subtype
  let f : S → C(↥(sphere (0 : V) 1), ℝ) := fun w =>
    ⟨fun u => log (sliceC u.val w.val),
      continuousOn_iff_continuous_domRestrict.mp (hs w w.property).continuousOn_log_sliceC⟩
  obtain ⟨A, hA, hAne, hAapprox⟩ := exists_monotone_finset_approx f
  refine ⟨fun j => (A j).image Subtype.val, (Finset.image_mono _).comp hA,
    fun j => (hAne j).image _, ?_, ?_⟩
  · intro j w hw
    obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hw
    exact v.property
  · intro w hw ε hε
    filter_upwards [hAapprox ⟨w, hw⟩ ε hε] with j hj
    obtain ⟨v, hv, hd⟩ := hj
    refine ⟨v.val, Finset.mem_image_of_mem _ hv, ?_⟩
    intro u hu
    have ht := (ContinuousMap.dist_lt_iff hε).mp hd ⟨u, mem_sphere_zero_iff_norm.mpr hu⟩
    rw [Real.dist_eq] at ht
    exact ht

end PriceEntropy
