module

public import Erdos89.GridLevels

@[expose] public section

/-!
# Population bounds via projected differences

Equal differences of fine labels need only give *approximately*
equal differences after projection.
-/

noncomputable section
open Finset
open scoped Classical

namespace Erdos89.Scale
open Motion Real

variable {P : Finset ℂ} {z : ℂ → ℂ} {ρ C H δ : ℝ}

open scoped Pointwise
variable {Γ : Type*} [AddCommGroup Γ] [DecidableEq Γ]
  {E Y : Finset ℂ} {f : ℂ → Γ} {T R s : ℝ}

def Compatible (E : Finset ℂ) (f : ℂ → Γ) (z : ℂ → ℂ) :=
  ∀ x ∈ E, ∀ y ∈ E, ∀ u ∈ E, ∀ v ∈ E,
    f x - f y = f u - f v → ‖z x - z y - (z u - z v)‖ ≤ 2

theorem Compatible.count (h : Compatible E f z) (hy : Y ⊆ E)
    (hd : ∀ x ∈ Y, ∀ y ∈ Y, ‖z x-z y‖ ≤ 2) :
    ((E.image (grid z)).card:ℝ)*(Y.image f).card ≤
      ((E.image f-E.image f).card:ℝ)*121 := by
  obtain ⟨A,ha,ha',hi⟩ := representatives E (grid z)
  obtain ⟨B,hb,hb',hj⟩ := representatives Y f
  let F := fun p : Segment => f p.1-f p.2
  have hs : ∀ p ∈ A ×ˢ B, F p ∈ E.image f-E.image f := by
    intro p hp
    obtain ⟨hx,hy'⟩ := mem_product.mp hp
    exact sub_mem_sub (mem_image_of_mem _ (ha hx)) (mem_image_of_mem _ (hy (hb hy')))
  rw [← ha',← hb',← Nat.cast_mul,← card_product]
  apply fibers hs
  intro i _
  let S := (A ×ˢ B).filter fun p => F p = i
  have hp (p) (hh : p ∈ S) := mem_product.mp (mem_filter.mp hh).1
  have hi' : Set.InjOn (fun p => grid z p.1) (S : Set Segment) := by
    intro p hp' q hq' e
    obtain ⟨ha₁,hb₁⟩ := hp p hp'
    obtain ⟨ha₂,hb₂⟩ := hp q hq'
    have h₁ := hi ha₁ ha₂ e
    have h₂ := (mem_filter.mp hp').2.trans (mem_filter.mp hq').2.symm
    unfold F at h₂
    rw [h₁] at h₂
    exact Prod.ext h₁ (hj hb₁ hb₂ (sub_right_injective h₂))
  rw [← card_image_iff.mpr hi']
  apply le_trans _ (show gridCount Bool 5 ≤ 121 by norm_num [gridCount])
  apply grid_card
  intro a ha' b hb' j
  obtain ⟨p,hp',rfl⟩ := mem_image.mp ha'
  obtain ⟨q,hq',rfl⟩ := mem_image.mp hb'
  obtain ⟨ha₁,hb₁⟩ := hp p hp'
  obtain ⟨ha₂,hb₂⟩ := hp q hq'
  have h₁ := h _ (ha ha₁) _ (hy (hb hb₁)) _ (ha ha₂) _ (hy (hb hb₂))
    ((mem_filter.mp hp').2.trans (mem_filter.mp hq').2.symm)
  rw [sub_sub_sub_comm] at h₁
  have h₂ := hd _ (hb hb₁) _ (hb hb₂)
  apply (Axes.plane.gap (z p.1) (z q.1) j).trans
  push_cast
  linarith [norm_le_norm_sub_add (z p.1 - z q.1) (z p.2 - z q.2)]

theorem Extraction.count (he : Extraction P z ρ R T s E) (hy : Y ⊆ E) :
    ((E.image (coarse z s)).card:ℝ)*Y.card ≤ (Y.image (coarse z s)).card * (T^16*P.card) := by
  let B := Y.image (coarse z s)
  have hi : ∀ x ∈ Y, coarse z s x ∈ B := fun _ hx => mem_image_of_mem _ hx
  rw [← freq_sum hi,mul_sum,← nsmul_eq_mul,← sum_const]
  apply sum_le_sum
  intro b hb
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hb
  exact le_trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr
    (card_le_card (filter_subset_filter _ hy))) (Nat.cast_nonneg _)) (he.size x (hy hx))

theorem Extraction.project {w : ℂ → ℂ} (he : Extraction P z ρ R T s E) (hy : Y ⊆ E)
    (h : Compatible E (coarse z s) w) (hd : ∀ x ∈ Y, ∀ y ∈ Y, ‖w x-w y‖ ≤ 2) :
    ((E.image (grid w)).card:ℝ)*Y.card ≤ 7744*T^96*P.card := by
  let X := E.image (coarse z s)
  have hp : (0:ℝ) < X.card := by
    by_contra! hn
    have he' : (X.card:ℝ) = 0 := le_antisymm hn (Nat.cast_nonneg _)
    have h' : 1 ≤ 8*(X.card:ℝ)*ρ := he.lower
    rw [he',mul_zero,zero_mul] at h'
    norm_num at h'
  have ht := h.count hy hd
  have hh := mul_le_mul_of_nonneg_left (he.count hy) (Nat.cast_nonneg (α:=ℝ) (E.image (grid w)).card)
  have hu := ht.trans (mul_le_mul_of_nonneg_right he.diff (by norm_num : (0:ℝ) ≤ 121))
  apply le_of_mul_le_mul_right _ hp
  unfold X
  linarith [mul_le_mul_of_nonneg_right hu (by positivity : 0 ≤ T^16*P.card)]

end Erdos89.Scale
