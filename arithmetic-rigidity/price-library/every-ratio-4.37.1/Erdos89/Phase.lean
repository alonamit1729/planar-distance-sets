module

public import Erdos89.ShortBasis

@[expose] public section

/-!
# Packing elements with small phase

The phase map takes representatives in a real normed space. We only use
exact addition or subtraction when the resulting vector has norm at most one.
-/

noncomputable section
open Finset
open scoped Classical Pointwise

namespace Erdos89.Additive

open Module
variable {G V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] {A : Finset G} {f : G → V}

variable [AddCommGroup G] [DecidableEq G] {R r : ℝ}

structure Phase (f : G → V) : Prop where
  zero : f 0 = 0
  norm : ∀ x, ‖f x‖ ≤ 4
  add : ∀ a b, ‖f a + f b‖ ≤ 1 → f (a+b) = f a + f b
  sub : ∀ a b, ‖f a - f b‖ ≤ 1 → f (a-b) = f a - f b

theorem cluster (hr : 0 < r) (hrR : r ≤ R)
    (hA : ∀ i ∈ A, ‖f i‖ ≤ R) {B : Finset G}
    (hB : ∀ a b, a ∈ A → b ∈ A → ‖f a - f b‖ < r → a-b ∈ B) :
    (A.card:ℝ) ≤ (6*R/r)^finrank ℝ (space f A) * B.card := by
  let F : G → space f A := fun a => if h : a ∈ A then ⟨f a,mem_space f h⟩ else 0
  have he (a) (h : a ∈ A) : (F a:V) = f a := by simp [F,h]
  apply volume_bound A F hr hrR
  · intro a ha
    change ‖(F a:V)‖ ≤ R
    rw [he a ha]
    exact hA a ha
  intro b hb
  apply card_le_card_of_injOn (fun a => a-b)
  · intro a ha
    obtain ⟨ha',hd⟩ := mem_filter.mp ha
    have heq : ‖f a - f b‖ < r := by
      rw [← he a ha',← he b hb,← dist_eq_norm]
      exact hd
    exact hB a b ha' hb heq
  exact fun _ _ _ _ e => sub_left_inj.mp e

variable [Fintype G]

def smallBall (f : G → V) (r : ℝ) : Finset G := univ.filter fun x => ‖f x‖ ≤ r

theorem Phase.first (hf : Phase f) :
    (Fintype.card G:ℝ) ≤ 24^finrank ℝ V * (smallBall f 1).card := by
  have h : (Fintype.card G:ℝ) ≤ (6*4/1:ℝ)^finrank ℝ V * (smallBall f 1).card := by
    rw [← card_univ]
    apply volume_bound univ f (by norm_num) (by norm_num) (fun a _ => hf.norm a)
    intro b _
    apply card_le_card_of_injOn (fun a => a-b)
    · intro a ha
      have he := (mem_filter.mp ha).2
      rw [dist_eq_norm] at he
      exact mem_filter.mpr ⟨mem_univ _,by rw [hf.sub a b he.le]; exact he.le⟩
    exact fun _ _ _ _ e => sub_left_inj.mp e
  norm_num at h
  exact h

omit [Fintype G] in
theorem Phase.step (hf : Phase f) (h : 0 < finrank ℝ (space f A)) (hR : R ≤ 1)
    (hA : ∀ i ∈ A, ‖f i‖ ≤ R)
    (hc : ∀ a b, a ∈ A → b ∈ A → ‖f a - f b‖ < R → a-b ∈ A) :
    ∃ v ∈ A, ∃ B ⊆ A, 0 < ‖f v‖ ∧ f v ∉ space f B ∧
      finrank ℝ (space f B) + 1 = finrank ℝ (space f A) ∧
      (∀ a ∈ B, ‖f a‖ ≤ ‖f v‖) ∧
      (∀ a b, a ∈ B → b ∈ B → ‖f a - f b‖ < ‖f v‖ → a-b ∈ B) ∧
      (A.card:ℝ) ≤ (6*R/‖f v‖)^finrank ℝ (space f A) * B.card := by
  obtain ⟨v,hv,S,hs,hn,he,hm,hh⟩ := step_basis h
  have hp := norm_pos_iff.mpr (show f v ≠ 0 from fun h => hn (h.symm ▸ (space f S).zero_mem))
  have hr := hA v hv
  let B := A.filter fun i => ‖f i‖ ≤ ‖f v‖ ∧ f i ∈ space f S
  have hb : B ⊆ A := filter_subset _ _
  have hsp : space f B = space f S := by
    apply le_antisymm
    · exact space_le (fun a ha => (mem_filter.mp ha).2.2)
    apply space_mono
    exact fun i hi => mem_filter.mpr ⟨hs hi,hm _ hi,mem_space f hi⟩
  have hmem (a b) (ha : a ∈ A) (hd : b ∈ A) (hab : ‖f a - f b‖ < ‖f v‖) :
      a-b ∈ B := by
    have hx := hc a b ha hd (hab.trans_le hr)
    have hy : ‖f (a-b)‖ < ‖f v‖ := by
      rw [hf.sub _ _ (hab.le.trans (hr.trans hR))]
      exact hab
    exact mem_filter.mpr ⟨hx,hy.le,hh _ hx hy⟩
  refine ⟨v,hv,B,hb,hp,by rw [hsp]; exact hn,by rw [hsp]; exact he,
    fun _ ha => (mem_filter.mp ha).2.1,fun a b ha hb' => hmem a b (hb ha) (hb hb'),?_⟩
  exact cluster hp hr hA hmem

end Erdos89.Additive
