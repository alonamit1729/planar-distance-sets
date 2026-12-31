module

public import Reusable.Analysis.ComplexGrid
public import Reusable.Combinatorics.ClusterCover
import Mathlib.Tactic.Linarith

/-!
# Projecting a cluster cover to the complex plane

When equal differences of labels give nearly equal displacements, a
difference cover by labels lifts to a disk cover of the projected sample.
It suffices to control displacements on the sample, without requiring a
map on the whole label group or injectivity of the labels.
-/

public section

open scoped Pointwise
open Complex

namespace Finset

variable {Y A : Type*} [AddCommGroup A] [DecidableEq A]

private theorem card_unit_grid_of_disk (S : Finset Y) (f : Y → ℂ) (c : ℂ)
    (h : ∀ x ∈ S, ‖f x - c‖ ≤ 8) :
    (S.image fun x => Real.gridIndex 0 1 (planeCoords (f x))).card ≤ 1600 := by
  have hb : ((S.image fun x => Real.gridIndex 0 1 (planeCoords (f x))).card : ℝ) ≤ 1600 := by
    refine (card_image_gridIndex_le_of_diam S (fun x => planeCoords (f x))
      0 zero_lt_one (by norm_num : (0 : ℝ) ≤ 16) ?_).trans (by norm_num)
    intro x hx y hy i
    have ht := norm_sub_le_norm_sub_add_norm_sub (f x) c (f y)
    rw [norm_sub_rev c (f y)] at ht
    have hd : ‖f x - f y‖ ≤ 16 * 1 := by linarith only [ht, h x hx, h y hy]
    unfold planeCoords
    split
    · exact (abs_re_le_norm (f x - f y)).trans hd
    · exact (abs_im_le_norm (f x - f y)).trans hd
  exact_mod_cast hb

/-- The number of occupied unit squares in a projection times the number
of labels inside a radius-two disk is bounded by the number of label
differences, up to an absolute factor. Distinct sample points may have
equal labels or equal projections. -/
theorem card_projected_cluster_le (S T : Finset Y) (l : Y → A) (f : Y → ℂ) (hT : T ⊆ S)
    (H : ∀ x ∈ S, ∀ y ∈ S, ∀ a ∈ S, ∀ b ∈ S, l x - l a = l y - l b →
      ‖(f x - f a) - (f y - f b)‖ ≤ 4)
    (c : ℂ) (h : ∀ a ∈ T, ‖f a - c‖ ≤ 2) :
    (S.image fun x => Real.gridIndex 0 1 (planeCoords (f x))).card * (T.image l).card ≤
      1600 * (S.image l - S.image l).card := by
  classical
  rcases T.eq_empty_or_nonempty with rfl | ht
  · simp
  obtain ⟨C,hC,hsize,hcover⟩ := exists_cover_of_cluster S T l ht hT
  let B (y : Y) := S.filter fun x => ‖f x - f y‖ ≤ 8
  let p (x : Y) := Real.gridIndex 0 1 (planeCoords (f x))
  have hsub : S.image p ⊆ C.biUnion (fun y => (B y).image p) := by
    intro i hi
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
    obtain ⟨y,hy,a,ha,b,hb,he⟩ := hcover x hx
    refine mem_biUnion.mpr ⟨y,hy,mem_image_of_mem p (mem_filter.mpr ⟨hx,?_⟩)⟩
    have hd := H x hx y (hC hy) a (hT ha) b (hT hb) he
    rw [sub_sub_sub_comm] at hd
    have hab := norm_sub_le_norm_sub_add_norm_sub (f a) c (f b)
    rw [norm_sub_rev c (f b)] at hab
    exact (norm_le_norm_sub_add (f x - f y) (f a - f b)).trans
      (by linarith only [hd,hab,h a ha,h b hb])
  have hcard : (S.image p).card ≤ 1600 * C.card := by
    refine ((card_le_card hsub).trans card_biUnion_le).trans ?_
    refine (sum_le_sum (g := fun _ => 1600) fun y _ =>
      card_unit_grid_of_disk (B y) f (f y) (fun _ hx => (mem_filter.mp hx).2)).trans_eq ?_
    rw [sum_const,smul_eq_mul,mul_comm]
  refine (Nat.mul_le_mul_right _ hcard).trans ?_
  rw [mul_assoc]
  exact Nat.mul_le_mul_left _ hsize

/-- If the projection of the cluster lies in a translate of a second
projected sample, charge once for each occupied unit square of that
second projection. Matching points need not be selected injectively. -/
theorem card_projected_cluster_le_of_translate (S T : Finset Y) (l : Y → A)
    (f g : Y → ℂ) (hT : T ⊆ S)
    (H : ∀ x ∈ S, ∀ y ∈ S, ∀ a ∈ S, ∀ b ∈ S, l x - l a = l y - l b →
      ‖(f x - f a) - (f y - f b)‖ ≤ 4)
    (c : ℂ) (h : ∀ x ∈ T, ∃ y ∈ S, f x = g y + c) :
    (S.image fun x => Real.gridIndex 0 1 (planeCoords (f x))).card * (T.image l).card ≤
      1600 * (S.image l - S.image l).card *
        (S.image fun y => Real.gridIndex 0 1 (planeCoords (g y))).card := by
  let p (z : ℂ) := Real.gridIndex 0 1 (planeCoords z)
  let J := S.image fun y => p (g y)
  let B (i) := T.filter fun x => p (f x - c) = i
  let N := (S.image fun x => p (f x)).card
  let K := 1600 * (S.image l - S.image l).card
  have hsub : T.image l ⊆ J.biUnion (fun i => (B i).image l) := by
    intro a ha
    obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
    obtain ⟨y,hy,he⟩ := h x hx
    refine mem_biUnion.mpr ⟨p (g y),mem_image_of_mem _ hy,
      mem_image_of_mem l (mem_filter.mpr ⟨hx,?_⟩)⟩
    rw [he,add_sub_cancel_right]
  have hb (i) (hi : i ∈ J) : N * ((B i).image l).card ≤ K := by
    obtain ⟨y,_,he⟩ := mem_image.mp hi
    refine card_projected_cluster_le S (B i) l f ((filter_subset _ _).trans hT) H (g y + c) ?_
    intro x hx
    have heq : p (f x - c) = p (g y) := (mem_filter.mp hx).2.trans he.symm
    have hd := norm_sub_le_of_gridIndex_eq (z := f x - c) (w := g y) (a := 0) zero_lt_one heq
    rwa [mul_one,sub_sub,add_comm c] at hd
  refine (Nat.mul_le_mul_left N ((card_le_card hsub).trans card_biUnion_le)).trans ?_
  rw [mul_sum]
  refine (sum_le_sum hb).trans_eq ?_
  rw [sum_const,smul_eq_mul,mul_comm]

end Finset
