module

public import Application.JointTight
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric

/-!
# Compactness for finite-label blocks approaching equality

The hypotheses are those of the reverse-bound array alone. The theorem
constructs a tail with normalizations, proves joint tightness there and
extracts an ordinary weakly convergent subsequence of point laws.
-/

public section

set_option synthInstance.maxSize 512

open MeasureTheory Filter Topology Set

namespace PriceEntropy.BlockLaw

variable {K : Type*} [RCLike K]
local notation "V" => EuclideanSpace K (Fin 2)
local notation "Y" => V × V

variable {κ : ℕ → Type*} [∀ n, Fintype (κ n)] [∀ n, Nonempty (κ n)]
  {j : ℕ → ℕ}
  {W : ℕ → Finset (EuclideanSpace K (Fin 2) × EuclideanSpace K (Fin 2) → ℝ)}
  {Q : ∀ n, BlockLaw K (κ n)}

/-- The actual normalized point laws have a subsequential probability
limit, with every nonzero column evaluation nonconstant. This holds
for an arbitrary admissible choice of the normalizations. -/
theorem NearEquality.point_subsequence (h : NearEquality Q W j atTop)
    (N : ∀ n, (Q n).Normalization) :
    ∃ (φ : ℕ → ℕ) (ν : ProbabilityMeasure Y), StrictMono φ ∧
      Tendsto (fun n => (Q (φ n)).pointLaw.map
        (affineColumns (N (φ n)).A (N (φ n)).R (N (φ n)).T)) atTop (𝓝 ν) ∧
      ∀ v : V, v ≠ 0 → ∀ z : V, ¬ ∀ᵐ y ∂(ν : Measure Y), columnOperator y v = z := by
  let r := fun n => Classical.choice (Q n).route_nonempty
  obtain ⟨_,ν,_,_,_,_,ht,hv⟩ := h.radial_limits r N
  obtain ⟨φ,hφ,ht'⟩ := (ht.mapClusterPt.mono (Ultrafilter.of_le atTop)).tendsto_subseq
  exact ⟨φ,ν,hφ,ht',hv⟩

/-- The two tightness statements and subsequential nondegeneracy in
§3.4, directly from near equality. No route, normalization, weak limit,
atom exclusion or a priori tightness is a hypothesis of this theorem. -/
theorem NearEquality.compactness (h : NearEquality Q W j atTop) :
    ∃ (k : ℕ) (N : ∀ n : ℕ, (Q (n+k)).Normalization),
      (∀ r : ∀ n : ℕ, (Q (n+k)).Route,
        IsTightMeasureSet (range fun n => (r n).jointLaw (N n))) ∧
      ∃ (φ : ℕ → ℕ) (ν : ProbabilityMeasure Y), StrictMono φ ∧
        Tendsto (fun n => (Q (φ n+k)).pointLaw.map
          (affineColumns (N (φ n)).A (N (φ n)).R (N (φ n)).T)) atTop (𝓝 ν) ∧
        ∀ v : V, v ≠ 0 → ∀ z : V, ¬ ∀ᵐ y ∂(ν : Measure Y), columnOperator y v = z := by
  obtain ⟨k,hk⟩ := eventually_atTop.mp h.normalizations
  let N (n : ℕ) := Classical.choice (hk (n+k) (Nat.le_add_left k n))
  have ht := h.reindex (tendsto_add_atTop_nat k)
  exact ⟨k,N,fun r => ht.joint_tight r N,ht.point_subsequence N⟩

end PriceEntropy.BlockLaw
