module

public import Reusable.Analysis.ComplexGrid
import Mathlib.Tactic.Linarith

/-!
# Translated grid differences near a cluster

A common difference of square-grid labels transports a bound on the
diameter of the starting points to the endpoints. A disk of radius at
most one mesh width also occupies a bounded number of labels.
-/

public section

open Finset
namespace Complex

/-- When the two initial points are in a common disk and the two
displacements have the same grid-label difference, the endpoints
remain within the disk diameter plus eight mesh widths. -/
theorem norm_sub_le_of_grid_diff_eq {x y a b c : ℂ} {r δ : ℝ} {o : Fin 2 → ℝ}
    (hd : 0 < δ) (ha : ‖a-c‖ ≤ r) (hb : ‖b-c‖ ≤ r)
    (h : Real.gridIndex o δ (planeCoords x) - Real.gridIndex o δ (planeCoords a) =
      Real.gridIndex o δ (planeCoords y) - Real.gridIndex o δ (planeCoords b)) :
    ‖x-y‖ ≤ 2*r + 8*δ := by
  have haxis (i : Fin 2) :
      |(planeCoords x i - planeCoords a i) - (planeCoords y i - planeCoords b i)| ≤ 2*δ := by
    have hc (z : ℂ) := (Real.gridIndex_eq_iff (a := o) (v := planeCoords z) hd).mp rfl i
    have hi := congrArg (fun k : ℤ => (k : ℝ) * δ) (congrFun h i)
    simp only [Pi.sub_apply,Int.cast_sub] at hi
    apply abs_le.mpr
    constructor <;> linarith only [hi,hc x,hc a,hc y,hc b]
  have hdiff : ‖(x-a) - (y-b)‖ ≤ 2*δ + 2*δ := by
    refine (norm_le_abs_re_add_abs_im _).trans ?_
    simp only [sub_re,sub_im]
    exact add_le_add (haxis 0) (haxis 1)
  rw [sub_sub_sub_comm] at hdiff
  have hab := norm_sub_le_norm_sub_add_norm_sub a c b
  rw [norm_sub_rev c b] at hab
  exact (norm_le_norm_sub_add (x-y) (a-b)).trans (by linarith only [hdiff,hab,ha,hb,hd])

/-- At most thirty-six square-grid cells are occupied by a sample
lying in a disk of radius at most the mesh width, for any origin. -/
theorem card_gridIndex_le_of_ball {X : Type*} (S : Finset X) (z : X → ℂ)
    {c : ℂ} {r δ : ℝ} (o : Fin 2 → ℝ) (hd : 0 < δ) (hr : r ≤ δ)
    (h : ∀ x ∈ S, ‖z x-c‖ ≤ r) :
    ((S.image fun x => Real.gridIndex o δ (planeCoords (z x))).card : ℝ) ≤ 36 := by
  refine (card_image_gridIndex_le_of_diam S (fun x => planeCoords (z x))
    o hd (by norm_num : (0:ℝ) ≤ 2) ?_).trans (by norm_num)
  intro x hx y hy i
  have ht := norm_sub_le_norm_sub_add_norm_sub (z x) c (z y)
  rw [norm_sub_rev c (z y)] at ht
  have hh : ‖z x-z y‖ ≤ 2*δ := by linarith only [ht,h x hx,h y hy,hr]
  unfold planeCoords
  split
  · exact (abs_re_le_norm (z x - z y)).trans hh
  · exact (abs_im_le_norm (z x - z y)).trans hh

end Complex
