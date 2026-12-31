module

public import Reusable.MeasureTheory.WeakEscape
public import Mathlib.MeasureTheory.Measure.Tight

/-!
# Tightness of images with discontinuities on a boundary

Let the source laws live on a compact metrizable space. A map can become
unbounded or discontinuous near a closed zero locus. Its images are still
tight if that locus is null for every subsequential weak limit.
-/

public section

open Filter Set Topology TopologicalSpace
open scoped ENNReal NNReal

namespace MeasureTheory

variable {Y : Type*} [TopologicalSpace Y] [IsCompletelyPseudoMetrizableSpace Y]
  [SecondCountableTopology Y] [MeasurableSpace Y] [BorelSpace Y]

/-- Eventual compact containment, with starting index allowed to depend on
the tolerance, suffices for tightness of a sequence of finite measures
on a completely pseudometrizable second countable Borel space. -/
theorem isTightMeasureSet_range_of_eventually_measure_compl_le {ρ : ℕ → Measure Y}
    [∀ n, IsFiniteMeasure (ρ n)]
    (h : ∀ ε : ℝ≥0∞, 0 < ε → ∃ K : Set Y, IsCompact K ∧ ∀ᶠ n in atTop, ρ n Kᶜ ≤ ε) :
    IsTightMeasureSet (range ρ) := by
  refine isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mpr fun ε hε => ?_
  obtain ⟨K, hk, he⟩ := h ε hε
  obtain ⟨N, hN⟩ := eventually_atTop.mp he
  have hpiece (n : ℕ) : ∃ C : Set Y, IsCompact C ∧ ρ n Cᶜ ≤ ε := by
    obtain ⟨C, hc, hρ⟩ := isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp
      (isTightMeasureSet_singleton (μ := ρ n)) ε hε
    exact ⟨C, hc, hρ _ rfl⟩
  choose C hc hρ using hpiece
  have hU : IsCompact (⋃ i ∈ Iio N, C i) :=
    (finite_Iio N).isCompact_biUnion fun i _ => hc i
  refine ⟨_, hk.union hU, ?_⟩
  rintro _ ⟨n, rfl⟩
  rcases lt_or_ge n N with hlt | hge
  · have hsub : C n ⊆ K ∪ ⋃ i ∈ Iio N, C i :=
      (subset_iUnion₂ (s := fun i (_ : i ∈ Iio N) => C i) n (show n ∈ Iio N from hlt)).trans subset_union_right
    exact (measure_mono (compl_subset_compl.mpr hsub)).trans (hρ n)
  · exact (measure_mono (compl_subset_compl.mpr subset_union_left)).trans (hN n hge)

/-- Pushforwards by a map continuous away from a zero locus are tight if
every subsequential weak limit of the source sequence gives that locus
measure zero. Only almost everywhere measurability for the individual
source laws is needed. Those laws can assign positive mass to the boundary. -/
theorem FiniteMeasure.isTightMeasureSet_range_map_of_continuousOn [T2Space Y]
    {Ω : Type*} [TopologicalSpace Ω] [MetrizableSpace Ω] [CompactSpace Ω]
    [MeasurableSpace Ω] [BorelSpace Ω]
    {μ : ℕ → FiniteMeasure Ω} {C : ℝ≥0} (hm : ∀ n, (μ n).mass ≤ C)
    {f : Ω → ℝ} (hf : Continuous f)
    (hlim : ∀ (ν : FiniteMeasure Ω) (φ : ℕ → ℕ), StrictMono φ →
      Tendsto (μ ∘ φ) atTop (𝓝 ν) → (ν : Measure Ω) {x | f x = 0} = 0)
    {g : Ω → Y} (hg : ContinuousOn g {x | f x ≠ 0})
    (hgm : ∀ n, AEMeasurable g (μ n : Measure Ω)) :
    IsTightMeasureSet (range fun n => (μ n : Measure Ω).map g) := by
  apply isTightMeasureSet_range_of_eventually_measure_compl_le
  intro ε hε
  obtain ⟨δ, hδ, he⟩ := exists_eventually_measure_abs_le_lt hm hf hlim hε
  let K := {x | δ ≤ |f x|}
  have hk : IsCompact K := (isClosed_le continuous_const hf.abs).isCompact
  have hsub : K ⊆ {x | f x ≠ 0} := by
    intro x hx
    exact abs_pos.mp (hδ.trans_le hx)
  have him := hk.image_of_continuousOn (hg.mono hsub)
  refine ⟨_, him, ?_⟩
  filter_upwards [he] with n hn
  rw [Measure.map_apply_of_aemeasurable (hgm n) him.measurableSet.compl]
  refine (measure_mono ?_).trans hn.le
  intro x hx
  have hnmem : ¬ δ ≤ |f x| := fun h => hx (mem_image_of_mem g (show x ∈ K from h))
  exact (not_le.mp hnmem).le

end MeasureTheory
