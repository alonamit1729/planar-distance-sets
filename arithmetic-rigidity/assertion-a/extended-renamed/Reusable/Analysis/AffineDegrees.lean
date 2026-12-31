module

public import Reusable.Analysis.GridDegree

/-!
# Degrees of the grid relation of an affine graph

The coordinate maps on the two sides and the grid origins are independent.
All assumptions on the affine graph are imposed only on the sampled pairs.
-/

public section

open Real

namespace Finset

/-- For a finite set of pairs on an affine graph, each source cell meets at
most `(2 U d + 2)^d` target cells, and conversely. Here `d` is the dimension
and `U` controls the linear map from above and from below. The lower bound
requires no choice of an inverse. -/
theorem gridIndex_degrees_of_affine {X Y I : Type*} [Fintype I] [DecidableEq I]
    (D : Finset (X × Y)) (z : X → EuclideanSpace ℝ I) (z' : Y → EuclideanSpace ℝ I)
    (o o' : I → ℝ) (M : EuclideanSpace ℝ I →L[ℝ] EuclideanSpace ℝ I)
    (t : EuclideanSpace ℝ I) {δ U : ℝ} (hδ : 0 < δ) (hM : ‖M‖ ≤ U)
    (hMi : ∀ x, ‖x‖ ≤ U * ‖M x‖)
    (h : ∀ p ∈ D, z' p.2 = M (z p.1) + t) :
    let R := D.image fun p => (gridIndex o δ (z p.1), gridIndex o' δ (z' p.2))
    let b := (2 * (U * Fintype.card I) + 2)^Fintype.card I
    (∀ i, ((R.filter fun v => v.1 = i).card : ℝ) ≤ b) ∧
    (∀ j, ((R.filter fun v => v.2 = j).card : ℝ) ≤ b) := by
  intro R b
  have hU : 0 ≤ U := (norm_nonneg _).trans hM
  have hdiff (p) (hp : p ∈ D) (q) (hq : q ∈ D) :
      z' p.2 - z' q.2 = M (z p.1 - z q.1) := by
    rw [h p hp, h q hq, add_sub_add_right_eq_sub, map_sub]
  constructor
  · refine card_gridIndex_fst_le_of_lipschitz D (fun p => z p.1) (fun p => z' p.2)
      o o' hδ hU ?_
    intro p hp q hq
    rw [hdiff p hp q hq]
    exact (M.le_opNorm _).trans (mul_le_mul_of_nonneg_right hM (norm_nonneg _))
  · intro j
    have hrev : ∀ p ∈ D, ∀ q ∈ D, ‖z p.1 - z q.1‖ ≤ U * ‖z' p.2 - z' q.2‖ := by
      intro p hp q hq
      rw [hdiff p hp q hq]
      exact hMi _
    refine le_trans (Nat.cast_le.mpr ?_)
      (card_gridIndex_fst_le_of_lipschitz D (fun p => z' p.2) (fun p => z p.1)
        o' o hδ hU hrev j)
    refine card_le_card_of_injOn Prod.swap ?_ Prod.swap_injective.injOn
    intro v hv
    obtain ⟨hvi,he⟩ := mem_filter.mp hv
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hvi
    exact mem_filter.mpr ⟨mem_image.mpr ⟨p,hp,rfl⟩,he⟩

end Finset
