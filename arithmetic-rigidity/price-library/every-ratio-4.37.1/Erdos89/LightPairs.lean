module

public import Erdos89.LightBins

@[expose] public section

/-!
# Comparisons with logarithmic marks
-/

noncomputable section
open Finset
open scoped Classical

namespace Erdos89.Scale
open Motion Real

variable {P : Finset ℂ} {z : ℂ → ℂ} {ρ C H δ : ℝ}


structure Coordinate (P : Finset ℂ) where
  val : ℂ → ℂ
  inj : Set.InjOn val (P : Set ℂ)
  slope : Motion → ℂ
  rel : ∀ g, ∀ x ∈ matchesOf (P ×ˢ P) g, ∀ y ∈ matchesOf (P ×ˢ P) g,
    val x.2 - val y.2 = slope g * (val x.1 - val y.1)

variable {a : Coordinate P} {x : Comparison} {S : Finset Comparison} {f : ℂ → ℤ}

theorem Coordinate.positive (a : Coordinate P) {p : Segment} (hp : p ∈ P.offDiag) :
    0 < length a.val p := by
  obtain ⟨hx,hy,he⟩ := mem_offDiag.mp hp
  exact dist_pos.mpr (fun eq => he (a.inj hx hy eq))

theorem Coordinate.eq (a : Coordinate P) (hx : x ∈ all P) :
    a.val x.2.1 - a.val x.2.2 = a.slope (ofPair x) * (a.val x.1.1 - a.val x.1.2) :=
  a.rel _ _ (left_mem hx) _ (right_mem hx)

theorem Coordinate.dist (a : Coordinate P) (hx : x ∈ all P) :
    length a.val x.2 = ‖a.slope (ofPair x)‖ * length a.val x.1 := by
  rw [length,length,dist_eq_norm,dist_eq_norm,a.eq hx,norm_mul]

theorem Coordinate.nonzero (a : Coordinate P) (hx : x ∈ all P) :
    0 < ‖a.slope (ofPair x)‖ := by
  have hi := a.positive (mem_comparisons.mp hx).2.1
  rw [a.dist hx] at hi
  exact pos_of_mul_pos_left hi (dist_nonneg)

theorem Coordinate.neg (a : Coordinate P) (hx : x ∈ all P) :
    a.slope (ofPair (opposite x)) = -a.slope (ofPair x) := by
  have h' := a.positive (mem_comparisons.mp hx).1
  unfold length at h'
  apply mul_right_cancel₀ (sub_ne_zero.mpr (dist_pos.mp h'))
  rw [neg_mul,← a.eq hx,neg_sub]
  exact (a.eq (opposite_mem hx)).symm

theorem light_bound (hC : SparseCount C) (hc : 0 ≤ C) (hH : 2 ≤ H)
    (hd : 1/H ≤ δ^2) (hd' : 0 ≤ δ) (hs : S ⊆ all P)
    (hh : ∀ x ∈ S, Middle P H (ofPair x))
    (hl : ∀ x ∈ S, Light P f δ x.1.1)
    (j : Motion → ℤ) (hj : ∀ x ∈ S, mark f (left x) = j (ofPair x)) :
    (S.card:ℝ) ≤ 32 * δ*C*P.card^3*L P.card := by
  let I := (lightPairs P f δ).image (mark f)
  have h (x) (hx : x ∈ S) : left x ∈ lightPairs P f δ :=
    mem_filter.mpr ⟨(mem_matchesOf.mp (left_mem (hs hx))).1,hl x hx⟩
  apply hC.marked hc hH hs hh (I:=I) (slice P f δ)
    (fun _ _ => (filter_subset _ _).trans (filter_subset _ _)) j ?_ ?_ hd hd'
    (fun _ _ => slice_card ..)
  · intro x hx
    exact ⟨(hj _ hx) ▸ mem_image_of_mem _ (h _ hx),mem_filter.mpr ⟨h _ hx,hj _ hx⟩⟩
  unfold slice
  have he : ∀ x ∈ lightPairs P f δ, mark f x ∈ I := fun _ hx => mem_image_of_mem _ hx
  rw [← card_eq_sum_card_fiberwise he]
  exact (card_le_card (filter_subset _ _)).trans_eq (by rw [card_product,sq])

theorem mark_bound (hC : SparseCount C) (hc : 0 ≤ C) (hH : 2 ≤ H)
    (hd : 1/H ≤ δ^2) (hd' : 0 ≤ δ) (hs : S ⊆ all P)
    (hl : ∀ x ∈ S, Light P f δ x.1.1)
    (j : Motion → ℤ) (hj : ∀ x ∈ S, |mark f (left x) - j (ofPair x)| ≤ 20) :
    (S.card:ℝ) ≤ 64*C*P.card^3*Real.log H + 41*(32*δ*C*P.card^3*L P.card) := by
  let R := S.filter fun x => Middle P H (ofPair x)
  let F := S.filter fun x => ¬Middle P H (ofPair x)
  have he : R.card + F.card = S.card := card_filter_add_card_filter_not _
  rw [← he,add_comm,Nat.cast_add]
  refine add_le_add (hC.outside hc hH ((filter_subset _ _).trans hs)
      (fun _ hx => (mem_filter.mp hx).2)) ?_
  let I := Icc (-20:ℤ) 20
  let t := fun x => mark f (left x) - j (ofPair x)
  have ht : ∀ x ∈ R, t x ∈ I :=
    fun _ hx => mem_Icc.mpr (abs_le.mp (hj _ (mem_filter.mp hx).1))
  rw [card_eq_sum_card_fiberwise ht,Nat.cast_sum]
  have hh (i : ℤ) : ((R.filter fun x => t x = i).card:ℝ) ≤ 32*δ*C*P.card^3*L P.card := by
    refine light_bound hC hc hH hd hd'
      ((filter_subset _ _).trans ((filter_subset _ _).trans hs))
      (fun x hx => (mem_filter.mp (mem_filter.mp hx).1).2)
      (fun x hx => hl _ (mem_filter.mp (mem_filter.mp hx).1).1)
      (fun g => i + j g) ?_
    exact fun _ hx => sub_eq_iff_eq_add.mp (mem_filter.mp hx).2
  apply (sum_le_sum fun i _ => hh i).trans_eq
  rw [sum_const,nsmul_eq_mul,show I.card = 41 by decide]
  norm_num

end Erdos89.Scale
