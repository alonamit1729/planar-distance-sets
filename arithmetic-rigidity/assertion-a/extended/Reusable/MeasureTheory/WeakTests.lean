module

public import Mathlib.MeasureTheory.Measure.Prokhorov

/-!
# Weak convergence from approximate integral inequalities

On a compact source, exact test inequalities may determine just the
pushforward of a probability law. Approximate inequalities for each test
separately then imply convergence of the pushforwards. A finite family
and a common positive tolerance suffice for each weak neighborhood.
-/

public section

open Filter Topology
namespace MeasureTheory.ProbabilityMeasure

variable {X Z ι : Type*}
  [TopologicalSpace X] [CompactSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X]
  [TopologicalSpace Z] [MeasurableSpace Z] [BorelSpace Z]

/-- If test inequalities identify the image law, pointwise asymptotic test
inequalities imply weak convergence of image laws. Neither uniqueness of
the source law nor a uniform convergence rate over the tests is required. -/
theorem tendsto_map_of_integral_tests (F : ι → C(X, ℝ)) (a : ℝ)
    (P : C(X, Z)) (m : ProbabilityMeasure Z)
    (hidentify : ∀ ν : ProbabilityMeasure X,
      (∀ i, (∫ x, F i x ∂(ν : Measure X)) ≤ a) → ν.map P = m)
    {J : Type*} {L : Filter J} (ν : J → ProbabilityMeasure X)
    (htests : ∀ i, ∀ ε : ℝ, 0 < ε →
      ∀ᶠ n in L, (∫ x, F i x ∂(ν n : Measure X)) ≤ a + ε) :
    Tendsto (fun n => (ν n).map P) L (𝓝 m) := by
  let S := {ρ : ProbabilityMeasure X | ∀ i, (∫ x, F i x ∂(ρ : Measure X)) ≤ a}
  have hS : Tendsto ν L (𝓝ˢ S) := by
    apply isCompact_univ.tendsto_nhdsSet_of_mapClusterPt (Eventually.of_forall (fun _ => trivial))
    intro ρ _ hρ i
    apply le_of_forall_pos_le_add
    intro ε hε
    exact (isClosed_le (continuous_integral_continuousMap (F i)) continuous_const).mem_of_mapClusterPt
      hρ (htests i ε hε)
  have hP : Set.EqOn (fun ρ : ProbabilityMeasure X => ρ.map P) (fun _ => m) S :=
    fun ρ hρ => hidentify ρ hρ
  exact ((continuous_map P.continuous).tendsto_nhdsSet_nhds hP).comp hS

/-- A finite list with one common positive tolerance forces the image law
into any prescribed weak neighborhood. The list and tolerance are existential. -/
theorem exists_finset_integral_tests_map_mem (F : ι → C(X, ℝ)) (a : ℝ)
    (P : C(X, Z)) (m : ProbabilityMeasure Z)
    (hidentify : ∀ ν : ProbabilityMeasure X,
      (∀ i, (∫ x, F i x ∂(ν : Measure X)) ≤ a) → ν.map P = m)
    {U : Set (ProbabilityMeasure Z)} (hU : U ∈ 𝓝 m) :
    ∃ s : Finset ι, ∃ ε : ℝ, 0 < ε ∧ ∀ ν : ProbabilityMeasure X,
      (∀ i ∈ s, (∫ x, F i x ∂(ν : Measure X)) ≤ a + ε) → ν.map P ∈ U := by
  classical
  by_contra! h
  let J := Finset ι × Set.Ioi (0 : ℝ)
  have hb (p : J) : ∃ ν : ProbabilityMeasure X,
      (∀ i ∈ p.1, (∫ x, F i x ∂(ν : Measure X)) ≤ a + p.2) ∧ ν.map P ∉ U :=
    h p.1 p.2 p.2.property
  choose ν htest hout using hb
  have ht : Tendsto (fun p => (ν p).map P) (atTop ×ˢ atBot) (𝓝 m) := by
    apply tendsto_map_of_integral_tests F a P m hidentify ν
    intro i ε hε
    filter_upwards [(eventually_ge_atTop ({i} : Finset ι)).prod_mk
      (eventually_le_atBot (⟨ε, hε⟩ : Set.Ioi (0 : ℝ)))] with p hp
    have hε' : (p.2 : ℝ) ≤ ε := hp.2
    exact (htest p i (Finset.singleton_subset_iff.mp hp.1)).trans (add_le_add_right hε' a)
  obtain ⟨p, hp⟩ := (ht.eventually_mem hU).exists
  exact hout p hp

end MeasureTheory.ProbabilityMeasure
