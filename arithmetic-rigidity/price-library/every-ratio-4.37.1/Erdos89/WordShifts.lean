module

public import Erdos89.Empirical

@[expose] public section

/-!
# A large family of shifts shared by accurate words
-/

noncomputable section
open Finset
open scoped Classical Pointwise

namespace Erdos89.Additive

variable {G : Type*} [AddCommGroup G] [DecidableEq G] [Fintype G]
variable {A : Finset G} {k l : ℕ} {t K : ℝ}

theorem large_fiber {α β : Type*} [Fintype β] [DecidableEq β] [Nonempty β]
    (S : Finset α) (f : α → β) :
    ∃ y, S.card ≤ (S.filter (fun x => f x = y)).card * Fintype.card β := by
  obtain ⟨y,_,hy⟩ := exists_max_image univ (fun y => (S.filter fun x => f x = y).card) univ_nonempty
  refine ⟨y,?_⟩
  rw [← card_univ]
  exact card_le_mul_card_image_of_maps_to (f:=f) (fun _ _ => mem_univ _) _ hy

theorem shifts_of_words (W : Finset (Fin k → A)) (hW : W.Nonempty) :
    ∃ (v : Fin k → A) (_ : v ∈ W) (T : Finset G),
      W.card * Fintype.card G ≤ T.card * Fintype.card G ^ k ∧
      ∀ u ∈ T, ∃ w ∈ W, ∀ i, (w i : G) = (v i : G) + u := by
  let f := fun z : (Fin k → A) × G => fun i => (z.1 i : G) + z.2
  let S := W ×ˢ (univ : Finset G)
  obtain ⟨y,hy⟩ := large_fiber S f
  let B := S.filter fun z => f z = y
  have he : W.card * Fintype.card G ≤ B.card * Fintype.card G ^ k := by
    simpa only [B,S,card_product,card_univ,Fintype.card_fun,Fintype.card_fin] using hy
  have hp := card_pos.mpr hW
  obtain ⟨⟨v,t⟩,hv⟩ := card_pos.mp
    (Nat.pos_of_mul_pos_right ((show 0 < W.card * Fintype.card G by positivity).trans_le he))
  obtain ⟨hv,ht⟩ := mem_filter.mp hv
  let d := fun z : (Fin k → A) × G => t - z.2
  have hinj : Set.InjOn d (↑B : Set ((Fin k → A) × G)) := by
    rintro ⟨w,u⟩ hw ⟨w',u'⟩ hw' h
    have heq : u = u' := sub_right_inj.mp h
    subst u'
    refine Prod.ext ?_ rfl
    change w = w'
    funext i
    apply Subtype.ext
    have e := (mem_filter.mp hw).2.trans (mem_filter.mp hw').2.symm
    exact add_right_cancel (congrFun e i)
  refine ⟨v,(mem_product.mp hv).1,B.image d,by rw [card_image_iff.mpr hinj]; exact he,?_⟩
  intro u hu
  obtain ⟨⟨w,s⟩,hw,rfl⟩ := mem_image.mp hu
  obtain ⟨hw,hs⟩ := mem_filter.mp hw
  refine ⟨w,(mem_product.mp hw).1,?_⟩
  intro i
  have h : (w i : G) + s = (v i : G) + t := congrFun (hs.trans ht.symm) i
  change (w i : G) = (v i : G) + (t-s)
  rw [← add_sub_assoc,← h, add_sub_cancel_right]

end Erdos89.Additive
