module

public import Erdos89.GridExtraction

@[expose] public section

/-!
# Comparing two cell sizes

All grid sizes are arbitrary positive real numbers. We use the same
origin at both levels, but no divisibility between levels.
-/

noncomputable section
open Finset
open scoped Classical

namespace Erdos89.Scale
open Motion Real

variable {P : Finset ℂ} {z : ℂ → ℂ} {ρ C H δ : ℝ}


abbrev Label := Bool → ℤ

theorem fibers {α β : Type*} [DecidableEq β] {A : Finset α} {B : Finset β}
    {f : α → β} {D : ℝ}
    (h : ∀ x ∈ A, f x ∈ B) (he : ∀ y ∈ B, ((A.filter fun x => f x = y).card:ℝ) ≤ D) :
    (A.card:ℝ) ≤ B.card * D := by
  rw [card_eq_sum_card_fiberwise h,Nat.cast_sum,← nsmul_eq_mul,← sum_const]
  exact sum_le_sum he

theorem label_gap {s : ℝ} (hs : 0 ≤ s) (z : ℂ → ℂ) (x y : ℂ) (i : Bool) :
    |((coarse z s x i - coarse z s y i:ℤ):ℝ)| ≤ s*dist (z x) (z y) + 1 := by
  rw [← scale_dist hs]
  exact Axes.plane.gap _ _ i

theorem label_dist {s : ℝ} (hs : 0 ≤ s) (z : ℂ → ℂ) (x y : ℂ)
    {D : ℝ} (hd : 0 ≤ D)
    (h : ∀ i, |((coarse z s x i - coarse z s y i:ℤ):ℝ)| ≤ D) :
    s * dist (z x) (z y) ≤ 2 * (D+1) := by
  rw [← scale_dist hs]
  apply Axes.plane.norm _ _ (by linarith)
  intro i
  rw [map_sub]
  let a := Axes.plane.coord i (scaleBy s z x)
  let b := Axes.plane.coord i (scaleBy s z y)
  have h' : |((⌊a⌋-⌊b⌋:ℤ):ℝ)| ≤ D := h i
  rw [Int.cast_sub,abs_le] at h'
  change |a-b| ≤ _
  rw [abs_le]
  constructor <;> linarith [Int.floor_le a,Int.lt_floor_add_one a,
    Int.floor_le b,Int.lt_floor_add_one b]

theorem few_labels {s : ℝ} {m : ℕ} {U : Finset ℂ} (hs : 0 ≤ s)
    (h : ∀ x ∈ U, ∀ y ∈ U, s * dist (z x) (z y) + 1 ≤ m) :
    ((U.image (coarse z s)).card:ℝ) ≤ gridCount Bool m := by
  apply grid_card
  intro a ha b hb i
  obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hb
  exact (label_gap hs _ _ _ _).trans (h x hx y hy)

theorem representatives {α β : Type*} [DecidableEq β] (S : Finset α) (f : α → β) :
    ∃ A ⊆ S, A.card = (S.image f).card ∧ Set.InjOn f (A : Set α) := by
  obtain ⟨A,ha,he,hf⟩ := exists_subset_injOn_image_eq_of_surjOn (f:=f) S (S.image f)
    (fun _ hx => mem_image.mp hx)
  exact ⟨A,ha,(card_image_iff.mpr he).symm.trans (congrArg Finset.card hf),he⟩

theorem fewer {s t : ℝ} {U : Finset ℂ} (z : ℂ → ℂ) (ht : 0 ≤ t) (ht' : t ≤ s) :
    ((U.image (coarse z t)).card:ℝ) ≤ (U.image (coarse z s)).card * (49:ℝ) := by
  obtain ⟨A,ha,hc,hi⟩ := representatives U (coarse z t)
  rw [← hc]
  apply fibers (f:=coarse z s) (fun x hx => mem_image_of_mem _ (ha hx))
  intro i _
  let R := A.filter fun x => coarse z s x = i
  have he := card_image_iff.mpr (hi.mono (show (R:Set ℂ) ⊆ A from filter_subset _ _))
  rw [← he]
  apply le_trans _ (show gridCount Bool 3 ≤ 49 by norm_num [gridCount])
  apply few_labels ht
  intro x hx y hy
  have h₁ := (mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm
  have h₂ := Axes.plane.near (x:=scaleBy s z x) (y:=scaleBy s z y) h₁
  rw [scale_dist (ht.trans ht')] at h₂
  push_cast
  linarith [mul_le_mul_of_nonneg_right ht' (dist_nonneg (x:=z x) (y:=z y))]

end Erdos89.Scale
