/-
Recovery of the remaining points (paper: circumcentre lemma `qr:lem:circumcentre` and the
last step of the proofs of the rigidity theorems).
-/
import ArithmeticRigidity.Defs

namespace ArithmeticRigidity

/-- The number of distances is invariant under direct similarities. -/
theorem D_image_similarity (P : Finset ℂ) (a b : ℂ) (ha : a ≠ 0) :
    D (P.image fun z => a * z + b) = D P := by
  sorry

/-- A subset has at most as many distances. -/
theorem D_mono {S P : Finset ℂ} (h : S ⊆ P) : D S ≤ D P := by
  sorry

/-- If more than `2 D(P)` points of `P` are mapped into `ℚ(ω)` by a similarity, then all of
`P` is, and `P` is similar to a subset of the triangular lattice. -/
theorem similar_of_large_subset_in_Qω (P S : Finset ℂ) (a b : ℂ) (ha : a ≠ 0) (hSP : S ⊆ P)
    (hS : ∀ z ∈ S, a * z + b ∈ Qω) (hcard : 2 * D P < S.card) :
    SimilarToSubsetOfTriLattice P := by
  sorry

end ArithmeticRigidity
