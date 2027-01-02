module

public import Erdos89.SlopeMarks

@[expose] public section

/-!
# Counting the occupied marks, with target populations as weights
-/

noncomputable section
open Finset
open scoped Classical

namespace Erdos89.Scale
open Motion Real

variable {P : Finset ℂ} {z : ℂ → ℂ} {ρ C H δ : ℝ}

variable {E : Finset ℂ} {a : Coordinate P} {u : ℂ} {n M : ℕ}
    {g : Motion} {D : ℝ} {p q : Segment}


theorem planar_fiber {α : Type*} {A : Finset α} {f : α → ℂ}
    (h : ∀ p ∈ A, ∀ q ∈ A, ‖f p - f q‖ ≤ 4) :
    ((A.image (Axes.plane.cell ∘ f)).card:ℝ) ≤ 121 := by
  apply le_trans _ (show gridCount Bool 5 ≤ 121 by norm_num [gridCount])
  apply grid_card
  intro x hx y hy i
  obtain ⟨p,hp,rfl⟩ := mem_image.mp hx
  obtain ⟨q,hq,rfl⟩ := mem_image.mp hy
  apply (Axes.plane.gap (f p) (f q) i).trans
  push_cast
  linarith [h p hp q hq]

def visible (E : Finset ℂ) (g : Motion) (z : ℂ → ℂ) (u : ℂ) (n : ℕ) :=
  (matchesOf (E ×ˢ E) g).image (tag z u n)

theorem Close.visible_targets (h : Close a u n g) (hn : 1 ≤ n) (he : E ⊆ P) :
    (((visible E g a.val u n).image Prod.fst).card:ℝ) ≤ rowCount E a.val * 121 := by
  let A := matchesOf (E ×ˢ E) g
  let f := fun p : Segment => grid a.val p.1
  let b := fun p : Segment => output a.val u p.2
  let F := Axes.plane.cell ∘ b
  let R := E.image (grid a.val)
  have hs : (visible E g a.val u n).image Prod.fst ⊆
      R.biUnion (fun i => (A.filter (fun p => f p = i)).image F) := by
    intro i hi
    obtain ⟨c,hc,rfl⟩ := mem_image.mp hi
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hc
    have hm : f p ∈ R := mem_image_of_mem _ (mem_product.mp (mem_matchesOf.mp hp).1).1
    exact mem_biUnion.mpr ⟨_,hm,mem_image_of_mem _ (mem_filter.mpr ⟨hp,rfl⟩)⟩
  apply (Nat.cast_le.mpr ((card_le_card hs).trans card_biUnion_le)).trans
  unfold rowCount
  rw [Nat.cast_sum,← nsmul_eq_mul,← sum_const]
  apply sum_le_sum
  intro i _
  apply planar_fiber (f:=b)
  intro p hp q hq
  exact h.targets hn he (mem_filter.mp hp).1 (mem_filter.mp hq).1
    ((mem_filter.mp hp).2.trans (mem_filter.mp hq).2.symm)

theorem Close.visible_fiber (h : Close a u n g) (hn : 1 ≤ n) (he : E ⊆ P) (i : Label) :
    (((visible E g a.val u n).filter fun t => t.1 = i).card:ℝ) ≤ 121 := by
  let S := (visible E g a.val u n).filter fun t => t.1 = i
  let A := (matchesOf (E ×ˢ E) g).filter fun p => grid (output a.val u) p.2 = i
  let f := fun p => (8*(n:ℂ)) * res a.val u p
  have hi : Set.InjOn Prod.snd (S : Set Tag) :=
    fun _ hp _ hq eq => Prod.ext ((mem_filter.mp hp).2.trans (mem_filter.mp hq).2.symm) eq
  have hs : S.image Prod.snd ⊆ A.image (Axes.plane.cell ∘ f) := by
    intro b hb
    obtain ⟨c,hc,rfl⟩ := mem_image.mp hb
    obtain ⟨hc',heq⟩ := mem_filter.mp hc
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hc'
    exact mem_image_of_mem _ (mem_filter.mpr ⟨hp,heq⟩)
  rw [← card_image_iff.mpr hi]
  apply (Nat.cast_le.mpr (card_le_card hs)).trans
  apply planar_fiber
  intro p hp q hq
  exact (h.residual hn he (mem_filter.mp hp).1 (mem_filter.mp hq).1
    ((mem_filter.mp hp).2.trans (mem_filter.mp hq).2.symm)).trans (by norm_num)

theorem Close.visible_count (h : Close a u n g) (hn : 1 ≤ n) (he : E ⊆ P) :
    ((visible E g a.val u n).card:ℝ) ≤ rowCount E a.val * 14641 := by
  apply le_trans (b:=(((visible E g a.val u n).image Prod.fst).card:ℝ)*121)
  · exact fibers (fun _ hp => mem_image_of_mem _ hp) (fun i _ => h.visible_fiber hn he i)
  linarith [h.visible_targets hn he]

theorem Close.visible_sum (h : Close a u n g) (hn : 1 ≤ n) (he : E ⊆ P) :
    ∑ c ∈ visible E g a.val u n, freq E (grid (output a.val u)) c.1 ≤
    121 * P.card := by
  let F := grid (output a.val u)
  let B := E.image F
  have hs : ∀ c ∈ visible E g a.val u n, c.1 ∈ B := by
    intro c hc
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hc
    exact mem_image_of_mem F (mem_product.mp (mem_matchesOf.mp hp).1).2
  apply (sum_weight_le hs (fun i _ => h.visible_fiber hn he i) (freq E F)
    (fun _ _ => freq_nonneg ..)).trans
  rw [freq_sum (show ∀ x ∈ E, F x ∈ B from fun _ hx => mem_image_of_mem _ hx)]
  gcongr

end Erdos89.Scale
