module

public import Erdos89.Valence

@[expose] public section

/-!
# Pushing counts forward and comparing products

Everything here is on finite sets. Neither the labels nor sums of labels
need have uniform fibers.
-/

noncomputable section
open Finset
open scoped Classical

namespace Erdos89
open Motion

variable {α β γ : Type*} [DecidableEq β] [DecidableEq γ]

def freq (A : Finset α) (f : α → β) (y : β) : ℝ := (A.filter fun x => f x = y).card

theorem freq_sum {A : Finset α} {B : Finset β} {f : α → β}
    (h : ∀ x ∈ A, f x ∈ B) : ∑ y ∈ B, freq A f y = (A.card:ℝ) := by
  unfold freq
  rw [← Nat.cast_sum,← card_eq_sum_card_fiberwise h]

theorem freq_nonneg (A : Finset α) (f : α → β) (y : β) : 0 ≤ freq A f y :=
  Nat.cast_nonneg _

theorem freq_at {A : Finset α} {f : α → β} {x : α} (h : x ∈ A) :
    0 < freq A f (f x) :=
  Nat.cast_pos.mpr (card_pos.mpr ⟨x,mem_filter.mpr ⟨h,rfl⟩⟩)

theorem freq_comp {A : Finset α} {B : Finset β} {f : α → β}
    (h : ∀ x ∈ A, f x ∈ B) (g : β → γ) (z : γ) :
    freq A (g ∘ f) z = ∑ y ∈ B with g y = z, freq A f y := by
  let S := A.filter fun x => g (f x) = z
  have hh : ∀ x ∈ S, f x ∈ B.filter fun y => g y = z := by
    intro x hx
    obtain ⟨ha,hb⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨h _ ha,hb⟩
  change (S.card : ℝ) = _
  rw [← freq_sum hh]
  apply sum_congr rfl
  intro y hy
  have h' := (mem_filter.mp hy).2
  have he : (S.filter fun x => f x = y) = (A.filter fun x => f x = y) := by
    ext x
    simp only [S,mem_filter]
    grind
  simp only [freq,he]

theorem freq_prod {δ : Type*} (A : Finset α) (D : Finset δ) (f : α → β)
    (g : δ → γ) (z : β × γ) :
    freq (A ×ˢ D) (Prod.map f g) z = freq A f z.1 * freq D g z.2 := by
  have h : ((A ×ˢ D).filter fun x => Prod.map f g x = z) =
      (A.filter fun x => f x = z.1) ×ˢ (D.filter fun x => g x = z.2) := by
    ext x
    simp [Prod.ext_iff,and_assoc,and_left_comm]
  rw [freq,h,card_product,Nat.cast_mul]
  rfl

theorem freq_pair_bound {δ : Type*} {A : Finset α} {D : Finset δ} {B : Finset β}
    {f : α → β} {g : δ → β} (hf : ∀ a ∈ A, f a ∈ B) (hg : ∀ a ∈ D, g a ∈ B)
    {n k : ℝ} (hn : 0 ≤ n) (hk : 0 ≤ k)
    (he : ∀ y ∈ B, freq A f y * n ≤ k * freq D g y) (l : β × β → γ) (z : γ) :
    freq (A ×ˢ A) (l ∘ Prod.map f f) z * n^2 ≤
      k^2 * freq (D ×ˢ D) (l ∘ Prod.map g g) z := by
  have h₁ : ∀ p ∈ A ×ˢ A, Prod.map f f p ∈ B ×ˢ B := by
    intro p h
    exact mem_product.mpr ⟨hf _ (mem_product.mp h).1,hf _ (mem_product.mp h).2⟩
  have h₂ : ∀ p ∈ D ×ˢ D, Prod.map g g p ∈ B ×ˢ B := by
    intro p h
    exact mem_product.mpr ⟨hg _ (mem_product.mp h).1,hg _ (mem_product.mp h).2⟩
  rw [freq_comp h₁, freq_comp h₂,sum_mul,mul_sum]
  apply sum_le_sum
  intro p h
  rw [freq_prod,freq_prod]
  obtain ⟨ha,hb⟩ := mem_product.mp (mem_filter.mp h).1
  have hx := mul_le_mul (he _ ha) (he _ hb)
    (mul_nonneg (freq_nonneg ..) hn) (mul_nonneg hk (freq_nonneg ..))
  linarith

end Erdos89
