module

public import Application.GramStationarity
public import Application.SingleBlockList
public import Application.SliceSequence
public import Reusable.MeasureTheory.WeakTests
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Finite lists detecting the uniform projective law

Choose a countable dense family of logarithmic scores on the unit sphere.
Include the normalized Gram cutoffs explicitly. This gives the two properties
of the lists needed in §3 and avoids choosing dense families on each ball.
-/

@[expose] public section

open MeasureTheory Real Filter Topology

namespace PriceEntropy

variable {K : Type*} [RCLike K]
local notation "V" => EuclideanSpace K (Fin 2)
local notation "Y" => V × V
local notation "β" => (Module.finrank ℝ K : ℝ)
open Metric EuclideanGeometry
local notation "X" => (sphere (0 : V) 1)
local notation "E" => WithLp 2 (ℝ × K)
local notation "Z" => (sphere (0 : E) 1)

/-- Compact smooth lists, including common calibration tests and
approximating the log scores of all such tests one at a time. -/
structure SliceLists (W : ℕ → Finset (Y → ℝ)) : Prop where
  mono : Monotone W
  nonempty : ∀ j, (W j).Nonempty
  valid : ∀ j, ∀ w ∈ W j, SmoothSliceTest w
  base : ∀ n, ∀ᶠ j in atTop, normalizeSliceTest (cutGram n) ∈ W j
  approx : ∀ w : Y → ℝ, SmoothSliceTest w → ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop,
    ∃ v ∈ W j, ∀ u : V, ‖u‖ = 1 → |log (sliceC u w) - log (sliceC u v)| < ε

variable (K)

/-- Existence of an increasing sequence of admissible lists. The selection
uses second countability in score space and can be noncomputable. -/
theorem exists_sliceLists : ∃ W : ℕ → Finset (Y → ℝ), SliceLists W := by
  classical
  let b := fun n => normalizeSliceTest (cutGram (K := K) n)
  obtain ⟨A,hm,hn,hv,ha⟩ := exists_dense_slice_sequence K {w | SmoothSliceTest w}
    ⟨b 0, smoothSliceTest_cutGram K 0⟩ (fun _ h => SmoothSliceTest.toIsSliceTest h)
  refine ⟨fun j => A j ∪ (Finset.range j).image b, ?_, ?_, ?_, ?_, ?_⟩
  · exact fun i j h => Finset.union_subset_union (hm h) (Finset.image_mono _ (Finset.range_mono h))
  · exact fun j => (hn j).mono Finset.subset_union_left
  · intro j w hw
    rcases Finset.mem_union.mp hw with h | h
    · exact hv j w h
    · obtain ⟨n,_,rfl⟩ := Finset.mem_image.mp h
      exact smoothSliceTest_cutGram K n
  · intro n
    filter_upwards [eventually_gt_atTop n] with j hj
    exact Finset.mem_union_right _ (Finset.mem_image_of_mem b (Finset.mem_range.mpr hj))
  · intro w hw ε hε
    filter_upwards [ha w hw ε hε] with j hj
    obtain ⟨v,hv,hh⟩ := hj
    exact ⟨v,Finset.mem_union_left _ hv,hh⟩

/-- Projective quotient in Hopf coordinates. -/
noncomputable def hopfProjection : C(X, Z) :=
  ⟨sphereDirection (U := fun u : X => u.val)
    (fun u => mem_sphere_zero_iff_norm.mp u.property),
    ((continuous_hopfCoords K).comp continuous_subtype_val).subtype_mk _⟩

/-- Normalized spherical volume in the projective model. -/
noncomputable def uniformDirections : ProbabilityMeasure Z :=
  ⟨Measure.unitSphereProbability E, inferInstance⟩

variable {K} {W : ℕ → Finset (EuclideanSpace K (Fin 2) × EuclideanSpace K (Fin 2) → ℝ)}

/-- Price's finite maximum minus the calibrated score. -/
noncomputable def SliceLists.defect (hW : SliceLists W) (j : ℕ) (ν : ProbabilityMeasure X) : ℝ :=
  (W j).sup' (hW.nonempty j)
    (fun w => ∫ u : X, log (sliceC u.val w) ∂(ν : Measure X)) - log (β + 1) / 2

private theorem rep_unit (u : X) : ‖u.val‖ = 1 :=
  mem_sphere_zero_iff_norm.mp u.property

/-- The negative part of the defect vanishes uniformly over all laws. -/
theorem SliceLists.eventually_lower (hW : SliceLists W) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ j in atTop, ∀ ν : ProbabilityMeasure X, -ε ≤ hW.defect j ν := by
  obtain ⟨n,hw,ht⟩ := (calibrated_cutGram K hε).exists
  filter_upwards [hW.base n] with j hj
  intro ν
  let w := normalizeSliceTest (cutGram (K := K) n)
  have hlow : log (β + 1) / 2 - ε ≤ ∫ u : X, log (sliceC u.val w) ∂(ν : Measure X) := by
    have h := integral_mono (integrable_const (μ := (ν : Measure X)) (log (β + 1) / 2 - ε))
      (hw.integrable_log measurable_subtype_coe rep_unit) (fun u => by
        have he := (abs_lt.mp (ht u.val (rep_unit u)).2).1
        dsimp only
        linarith only [he,hε])
    simpa using h
  have hsup := Finset.le_sup' (s := W j)
    (fun w => ∫ u : X, log (sliceC u.val w) ∂(ν : Measure X)) hj
  unfold SliceLists.defect
  exact le_sub_iff_add_le.mpr (by rw [add_comm, ← sub_eq_add_neg]; exact hlow.trans hsup)

/-- Expected log score of a test restricted to the unit sphere as integrand. -/
noncomputable def smoothLogScore (w : {w : Y → ℝ // SmoothSliceTest w}) : C(X, ℝ) :=
  ⟨fun u => log (sliceC u.val w.val),
    continuousOn_iff_continuous_domRestrict.mp w.property.toIsSliceTest.continuousOn_log_sliceC⟩

private theorem projective_identify (ν : ProbabilityMeasure X)
    (h : ∀ w, (∫ u, smoothLogScore w u ∂(ν : Measure X)) ≤ log (β + 1) / 2) :
    ν.map (hopfProjection K) = uniformDirections K := by
  apply Subtype.ext
  change ((ν.map (hopfProjection K)) : Measure Z) = Measure.unitSphereProbability E
  rw [ProbabilityMeasure.toMeasure_map]
  exact uniform_of_log_slice_tests (μ := (ν : Measure X)) measurable_subtype_coe rep_unit
    (fun w hw => h ⟨w,hw⟩)

/-- For an arbitrary varying index tending to infinity, even the one-sided
upper condition on the defects forces weak convergence in projective space.
The laws on representatives need not converge. -/
theorem SliceLists.tendsto_projective (hW : SliceLists W)
    {J : Type*} {L : Filter J} {j : J → ℕ} (hj : Tendsto j L atTop)
    (ν : J → ProbabilityMeasure X)
    (hh : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in L, hW.defect (j i) (ν i) ≤ ε) :
    Tendsto (fun i => (ν i).map (hopfProjection K)) L (𝓝 (uniformDirections K)) := by
  apply ProbabilityMeasure.tendsto_map_of_integral_tests smoothLogScore (log (β+1) / 2)
    (hopfProjection K) (uniformDirections K) projective_identify ν
  intro w ε hε
  filter_upwards [hh (ε/2) (half_pos hε),
    hj.eventually (hW.approx w.val w.property (ε/2) (half_pos hε))] with i hi hv
  obtain ⟨v,hv,he⟩ := hv
  have hiw := w.property.toIsSliceTest.integrable_log
    (μ := (ν i : Measure X)) measurable_subtype_coe rep_unit
  have hiv := (hW.valid _ _ hv).toIsSliceTest.integrable_log
    (μ := (ν i : Measure X)) measurable_subtype_coe rep_unit
  have hs := Finset.le_sup' (s := W (j i))
    (fun φ => ∫ u : X, log (sliceC u.val φ) ∂(ν i : Measure X)) hv
  have hv' : (∫ u : X, log (sliceC u.val v) ∂(ν i : Measure X)) ≤ log (β+1)/2 + ε/2 := by
    unfold SliceLists.defect at hi
    rw [add_comm]
    exact hs.trans (sub_le_iff_le_add.mp hi)
  have hdiff := integral_mono (hiw.sub hiv) (integrable_const (ε/2))
    (fun u => (abs_lt.mp (he u.val (rep_unit u))).2.le)
  simp only [Pi.sub_apply, integral_sub hiw hiv, integral_const, probReal_univ, one_smul] at hdiff
  change (∫ u : X, log (sliceC u.val w.val) ∂(ν i : Measure X)) ≤ _
  linarith only [hdiff,hv']

end PriceEntropy
