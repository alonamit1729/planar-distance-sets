module

public import Reusable.Combinatorics.ClusterCover
public import Reusable.Analysis.GridCluster
import Mathlib.Tactic.Linarith
import Reusable.Combinatorics.LabelMass

/-!
# Covering a planar sample from one dense cluster

A bound on the populations of square-grid cells forces any large
subsample to occupy many labels. When the label difference set is
small, a dense cluster therefore gives a cover of the entire sample
by a bounded number of disks centered at sample points.
-/

public section
open scoped Pointwise
namespace Finset

/-- Suppose that a disk of radius `r` contains at least `n/J` points,
no grid cell has more than `K` times the reference population `n/|X|`,
and the difference set of the occupied labels has size at most `K|X|`.
If `|X| > 36 K J`, the disk radius exceeds the grid mesh,
and `J K²` disks of radius `10 r` suffice to cover the sample. -/
theorem exists_cover_of_grid_cluster {Y : Type*} [DecidableEq Y]
    (E T : Finset Y) (Z : Y → ℂ) (o : Fin 2 → ℝ)
    {δ r n K J : ℝ} {c : ℂ} (hd : 0 < δ) (hn : 0 < n) (hK : 0 < K) (hJ : 0 < J)
    (hs : T ⊆ E) (ht : n ≤ J*T.card) (hc : ∀ x ∈ T, ‖Z x-c‖ ≤ r) :
    let f := fun y => Real.gridIndex o δ (Complex.planeCoords (Z y))
    let X := E.image f
    36*K*J < (X.card : ℝ) →
    ((X-X).card : ℝ) ≤ K*X.card →
    (∀ i ∈ X, ((E.filter fun y => f y = i).card : ℝ) * X.card ≤ n*K) →
    ∃ A ⊆ E, (A.card : ℝ) ≤ J*K^2 ∧ ∀ x ∈ E, ∃ y ∈ A, ‖Z x-Z y‖ ≤ 10*r := by
  intro f X hx hdiff hpop
  let W := T.image f
  have hw : (X.card : ℝ) ≤ J*K*W.card :=
    card_image_le_of_occupancy E T f hn hJ.le hs ht hpop
  have hr : δ < r := by
    by_contra! he
    have hw' : (W.card : ℝ) ≤ 36 := Complex.card_gridIndex_le_of_ball T Z o hd he hc
    have hh := mul_le_mul_of_nonneg_left hw' (mul_pos hJ hK).le
    linarith only [hw,hx,hh]
  have ht' : T.Nonempty := by
    by_contra! he
    rw [he,card_empty,Nat.cast_zero,mul_zero] at ht
    exact hn.not_ge ht
  obtain ⟨A,hA,hsize,hcover⟩ := exists_cover_of_cluster E T f ht' hs
  refine ⟨A,hA,?_,?_⟩
  · have hsize' : (A.card : ℝ) * W.card ≤ (X-X).card := by exact_mod_cast hsize
    apply le_of_mul_le_mul_right _ (Nat.cast_pos.mpr (card_pos.mpr (ht'.image f)) : 0 < (W.card : ℝ))
    exact (hsize'.trans hdiff).trans ((mul_le_mul_of_nonneg_left hw hK.le).trans_eq (by ring))
  intro x hxe
  obtain ⟨y,hy,a,ha,b,hb,he⟩ := hcover x hxe
  exact ⟨y,hy,(Complex.norm_sub_le_of_grid_diff_eq hd (hc a ha) (hc b hb) he).trans
    (by linarith only [hr])⟩

end Finset

