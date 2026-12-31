module

public import Reusable.Combinatorics.GridMatch
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Translated square grids under almost translational complex affine maps

In each fixed source square, the displacement of a nearby affine map
lies in a box comparable with a fine square. Thus the difference of the
fine integer labels has bounded range even with arbitrary origins.
-/

@[expose] public section

namespace Complex

/-- Real and imaginary parts indexed by the two axes of a square grid. -/
def planeCoords (z : ℂ) (i : Fin 2) : ℝ := if i = 0 then z.re else z.im

private theorem coord_sub (z w : ℂ) (i : Fin 2) :
    planeCoords (z - w) i = planeCoords z i - planeCoords w i := by
  unfold planeCoords
  split <;> rfl

private theorem coord_le (z : ℂ) (i : Fin 2) : |planeCoords z i| ≤ ‖z‖ := by
  unfold planeCoords
  split
  · exact abs_re_le_norm _
  · exact abs_im_le_norm _

/-- Two points with the same label are at distance at most twice the side. -/
theorem norm_sub_le_of_gridIndex_eq {z w : ℂ} {a : Fin 2 → ℝ} {δ : ℝ}
    (hδ : 0 < δ) (he : Real.gridIndex a δ (planeCoords z) = Real.gridIndex a δ (planeCoords w)) :
    ‖z - w‖ ≤ 2 * δ := by
  have h (i) : |planeCoords (z - w) i| ≤ δ := by
    rw [coord_sub]
    have h₁ := (Real.gridIndex_eq_iff hδ).mp he i
    have h₂ := (Real.gridIndex_eq_iff (a := a) (v := planeCoords w) hδ).mp rfl i
    refine abs_le.mpr ⟨?_,?_⟩ <;> linarith only [h₁,h₂]
  refine (norm_le_abs_re_add_abs_im _).trans ?_
  rw [two_mul]
  exact add_le_add (h 0) (h 1)

end Complex

open Complex Real

namespace Finset

/-- For the graph of an affine map with slope within half of one, both
coarse cell degrees are at most 100. If the slope error times the coarse
width is at most the fine width, each coarse source cell sees at most
100 differences of fine labels. Repeated points and boundary points are allowed. -/
theorem card_gridIndex_of_affine {X : Type*} (S : Finset X) (z w : X → ℂ)
    (a b : Fin 2 → ℝ) {δ h : ℝ} {u t : ℂ} (hh : 0 < h) (hs : h ≤ δ / 2)
    (hu : ‖u-1‖ * δ ≤ h) (hw : ∀ p ∈ S, w p = u * z p + t) :
    let f := fun p => Real.gridIndex a δ (planeCoords (z p))
    let g := fun p => Real.gridIndex b δ (planeCoords (w p))
    let c := fun p => Real.gridIndex b h (planeCoords (w p)) -
      Real.gridIndex a h (planeCoords (z p))
    (∀ i, (((S.filter fun p => f p = i).image g).card : ℝ) ≤ 100 ∧
      (((S.filter fun p => f p = i).image c).card : ℝ) ≤ 100) ∧
    ∀ j, (((S.filter fun p => g p = j).image f).card : ℝ) ≤ 100 := by
  intro f g c
  have hδ : 0 < δ := by linarith only [hh,hs]
  have hu₀ : ‖u-1‖ ≤ 1 / 2 :=
    (mul_le_mul_iff_left₀ hδ).mp (by linarith only [hu,hs])
  have hl : 1/2 ≤ ‖u‖ := by
    have he := norm_sub_norm_le (1 : ℂ) u
    rw [norm_one,norm_sub_rev] at he
    linarith only [he,hu₀]
  have hr : ‖u‖ ≤ 2 := by
    have he := norm_sub_norm_le u (1 : ℂ)
    rw [norm_one] at he
    linarith only [he,hu₀]
  have he (p) (hp : p ∈ S) (q) (hq : q ∈ S) :
      ‖w p - w q‖ = ‖u‖ * ‖z p - z q‖ := by
    rw [hw p hp,hw q hq,add_sub_add_right_eq_sub,← mul_sub,norm_mul]
  constructor
  · intro i
    let A := S.filter fun p => f p = i
    have hd (p) (hp : p ∈ A) (q) (hq : q ∈ A) : ‖z p - z q‖ ≤ 2*δ :=
      norm_sub_le_of_gridIndex_eq hδ
        ((mem_filter.mp hp).2.trans (mem_filter.mp hq).2.symm)
    constructor
    · refine (card_image_gridIndex_le_of_diam A (fun p => planeCoords (w p))
        b hδ (by norm_num : (0:ℝ) ≤ 4) ?_).trans (by norm_num)
      intro p hp q hq l
      rw [← coord_sub]
      refine (coord_le _ _).trans ?_
      rw [he p (mem_filter.mp hp).1 q (mem_filter.mp hq).1]
      exact (mul_le_mul hr (hd p hp q hq) (norm_nonneg _) (by norm_num)).trans_eq (by ring)
    · refine (card_image_gridIndex_sub_le A (fun p => planeCoords (z p))
        (fun p => planeCoords (w p)) a b hh (by norm_num : (0:ℝ) ≤ 2) ?_).trans (by norm_num)
      intro p hp q hq l
      rw [← coord_sub,← coord_sub,← coord_sub]
      refine (coord_le _ _).trans ?_
      rw [hw p (mem_filter.mp hp).1,hw q (mem_filter.mp hq).1,
        show u*z p+t-z p-(u*z q+t-z q) = (u-1)*(z p-z q) by ring,norm_mul]
      exact (mul_le_mul_of_nonneg_left (hd p hp q hq) (norm_nonneg _)).trans
        (by linarith only [hu])
  · intro j
    refine (card_image_gridIndex_le_of_diam (S.filter fun p => g p = j)
      (fun p => planeCoords (z p)) a hδ (by norm_num : (0:ℝ) ≤ 4) ?_).trans (by norm_num)
    intro p hp q hq l
    rw [← coord_sub]
    refine (coord_le _ _).trans ?_
    have ht := norm_sub_le_of_gridIndex_eq (z := w p) (w := w q) (a := b) hδ
      ((mem_filter.mp hp).2.trans (mem_filter.mp hq).2.symm)
    rw [he p (mem_filter.mp hp).1 q (mem_filter.mp hq).1] at ht
    linarith only [ht,mul_le_mul_of_nonneg_right hl (norm_nonneg (z p - z q))]

end Finset
