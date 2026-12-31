module

public import Mathlib.Topology.MetricSpace.Pseudo.Constructions
public import Mathlib.Topology.Bases

/-!
# Increasing finite selections from a family with separable range

The selections consist of original indices. No topology on the index
set or compactness of the range is required.
-/

public section

open Filter TopologicalSpace

namespace Metric

/-- If the range of a family is separable, there are increasing nonempty
finite sets of indices that eventually approximate each fixed member to
any prescribed tolerance. The threshold may depend on that member. -/
theorem exists_monotone_finset_approx {α β : Type*} [Nonempty α] [PseudoMetricSpace β]
    (f : α → β) [SeparableSpace (Set.range f)] :
    ∃ W : ℕ → Finset α, Monotone W ∧ (∀ j, (W j).Nonempty) ∧
      ∀ x : α, ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop, ∃ y ∈ W j, dist (f x) (f y) < ε := by
  classical
  have : Nonempty (Set.range f) := (Set.range_nonempty f).to_subtype
  obtain ⟨u, hu⟩ := exists_dense_seq (Set.range f)
  choose v hv using fun n => (u n).property
  refine ⟨fun j => (Finset.range (j + 1)).image v, ?_, ?_, ?_⟩
  · exact fun _ _ h => Finset.image_mono _ (Finset.range_mono (Nat.succ_le_succ h))
  · exact fun j => (Finset.nonempty_range_iff.mpr (Nat.succ_ne_zero j)).image _
  · intro x ε hε
    obtain ⟨n, hn⟩ := denseRange_iff.mp hu (Set.rangeFactorization f x) ε hε
    filter_upwards [eventually_ge_atTop n] with j hj
    refine ⟨v n, Finset.mem_image_of_mem _ (Finset.mem_range.mpr (Nat.lt_succ_of_le hj)), ?_⟩
    rw [hv n]
    exact hn

end Metric
