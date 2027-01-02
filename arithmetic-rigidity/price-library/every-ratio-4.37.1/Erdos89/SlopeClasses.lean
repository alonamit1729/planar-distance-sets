module

public import Erdos89.ManyMarks
public import Erdos89.SlopeBound

@[expose] public section

/-!
# Classifying slopes with a label of the first match
-/

noncomputable section
open Finset
open scoped Classical

namespace Erdos89.Scale
open Motion Real

variable {P : Finset ℂ} {z : ℂ → ℂ} {ρ C H δ : ℝ}

variable {E : Finset ℂ} {a : Coordinate P} {u : ℂ} {n M : ℕ}
    {g : Motion} {D : ℝ} {p q : Segment}

variable {ι : Type*} [DecidableEq ι] {η : ℝ} {S : Finset Comparison}

theorem SlopeBound.comparisons (h : SlopeBound a E H n η)
    (hs : S ⊆ all E) (hu : u ≠ 0)
    (hg : ∀ x ∈ S, Middle P H (ofPair x) ∧ Close a u n (ofPair x)) :
    (S.card:ℝ) ≤ η * P.card^3 := by
  apply (count_motions hs).trans
  apply h _ hu
  intro g hm
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hm
  exact hg x hx

theorem SlopeBound.classes (h : SlopeBound a E H n η)
    (hs : S ⊆ all E) (hg : ∀ x ∈ S, Middle P H (ofPair x))
    (f : Comparison → ι)
    (hf : ∀ x ∈ S, ∃ u : ℂ, u ≠ 0 ∧ ∀ y ∈ S, f y = f x → Close a u n (ofPair y)) :
    (S.card:ℝ) ≤ (S.image f).card * (η * P.card^3) := by
  rw [card_eq_sum_card_fiberwise (f:=f) (t:=S.image f)
    (fun _ hx => mem_image_of_mem _ hx),Nat.cast_sum,← nsmul_eq_mul,← sum_const]
  apply sum_le_sum
  intro i hi
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
  obtain ⟨u,hu,hh⟩ := hf x hx
  exact h.comparisons ((filter_subset _ _).trans hs) hu (fun _ hy =>
    ⟨hg _ (mem_filter.mp hy).1,hh _ (mem_filter.mp hy).1 (mem_filter.mp hy).2⟩)

theorem SlopeBound.first [Nonempty ι] (h : SlopeBound a E H n η)
    (hC : SparseCount C) (hc : 0 ≤ C) (hH : 2 ≤ H) (hn : 0 < P.card)
    (he : E ⊆ P) (hs : S ⊆ all E) (hg : ∀ x ∈ S, Middle P H (ofPair x))
    (f : Segment → ι) {m : ℕ} (hm : ∀ g, (seen S f g).card ≤ m)
    (hf : ∀ x ∈ S, ∃ u : ℂ, u ≠ 0 ∧ ∀ y ∈ S, f (left y) = f (left x) → Close a u n (ofPair y))
    (hd : 1/H ≤ δ^2) (hd' : 0 < δ) (hη : 0 ≤ η) :
    (S.card:ℝ) ≤ m*(32*δ*C*P.card^3*L P.card) + 1/δ^4*(η * P.card^3) := by
  let T := fun x => ((part (P ×ˢ P) f (f (left x))).card:ℝ) ≤ (δ^2*P.card)^2
  let A := S.filter T
  let B := S.filter fun x => ¬T x
  have h₀ : A.card+B.card = S.card := card_filter_add_card_filter_not _
  have hs' : S ⊆ all P := hs.trans (comparisons_mono (offDiag_mono he) _)
  rw [← h₀,Nat.cast_add]
  apply add_le_add
  · apply hC.many_marks hc hH ((filter_subset _ _).trans hs') (fun x hx => hg _ (mem_filter.mp hx).1)
      f _ hd hd'.le (fun _ hx => (mem_filter.mp hx).2)
    exact fun g => (card_le_card (image_mono _ (filter_subset_filter _ (filter_subset _ _)))).trans (hm g)
  let I := B.image (f ∘ left)
  have hb : B ⊆ S := filter_subset _ _
  have hs₁ := h.classes (hb.trans hs) (fun x hx => hg _ (hb hx)) (f ∘ left)
    (fun x hx => by
      obtain ⟨u,hu,hh⟩ := hf x (hb hx)
      exact ⟨u,hu,fun y hy => hh y (hb hy)⟩)
  apply hs₁.trans
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  have hi : I ⊆ (P ×ˢ P).image f := by
    intro i hi
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
    exact mem_image_of_mem _ (mem_matchesOf.mp (left_mem (hs' (hb hx)))).1
  have hv : (I.card:ℝ)*(δ^2*P.card)^2 ≤ (P.card:ℝ)^2 := by
    rw [← nsmul_eq_mul,← sum_const]
    apply le_trans (b:=∑ i ∈ I, freq (P ×ˢ P) f i)
    · apply sum_le_sum
      intro i hi
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
      exact le_of_not_ge (mem_filter.mp hx).2
    apply (sum_le_sum_of_subset_of_nonneg hi (fun _ _ _ => freq_nonneg ..)).trans_eq
    rw [freq_sum (fun _ hx => mem_image_of_mem _ hx),card_product,Nat.cast_mul,sq]
  rw [le_div_iff₀ (by positivity)]
  apply le_of_mul_le_mul_right _ (show 0 < (P.card:ℝ)^2 by positivity)
  change (I.card:ℝ) * δ^4 * _ ≤ _
  linarith

end Erdos89.Scale
