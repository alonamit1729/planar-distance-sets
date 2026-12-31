module

public import Mathlib.Logic.Function.Conjugate
public import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Tauto

/-! # Monochromatic representatives for two commuting involutions -/

public section
open Finset

/-- From a finite sample in a possibly infinite type with two commuting
involutions, select representatives of disjoint orbits all of one color.
The coloring need not be invariant on orbits, and the sample need not
be closed under the involutions. -/
theorem Function.Commute.exists_monochromatic_orbits
    {α β : Type*} [Fintype β] [Nonempty β] {c p : α → α}
    (h : Function.Commute c p) (hc : Function.Involutive c) (hp : Function.Involutive p)
    (color : α → β) (S : Finset α) (m : ℕ) (hS : 4 * (Fintype.card β * m) ≤ S.card) :
    ∃ b : β, ∃ f : Fin m → α, (∀ i, f i ∈ S ∧ color (f i) = b) ∧
      ∀ i j z, (z = f i ∨ z = c (f i) ∨ z = p (f i) ∨ z = c (p (f i))) →
        (z = f j ∨ z = c (f j) ∨ z = p (f j) ∨ z = c (p (f j))) → i = j := by
  classical
  let O := fun x => ({x, c x, p x, c (p x)} : Finset α)
  have horbit (x z : α) (hz : z = x ∨ z = c x ∨ z = p x ∨ z = c (p x)) : O z = O x := by
    have h₁ (u) : O (c u) = O u := by
      ext v
      simp only [O, mem_insert, mem_singleton, ← h u, hc u, hc (p u)]
      tauto
    have h₂ (u) : O (p u) = O u := by
      ext v
      simp only [O, mem_insert, mem_singleton, hp u]
      tauto
    rcases hz with rfl|rfl|rfl|rfl
    · rfl
    · exact h₁ _
    · exact h₂ _
    · rw [h₁,h₂]
  obtain ⟨b,_,hb⟩ := univ.exists_max_image
    (fun b : β => (S.filter fun x => color x = b).card) univ_nonempty
  let T := S.filter fun x => color x = b
  have hT : 4 * m ≤ T.card := by
    refine Nat.le_of_mul_le_mul_left (c := Fintype.card β) ?_ Fintype.card_pos
    rw [← Nat.mul_assoc, Nat.mul_comm _ 4, Nat.mul_assoc]
    refine hS.trans ?_
    rw [card_eq_sum_card_fiberwise (f := color) (t := univ) (fun _ _ => mem_univ _)]
    have hs := sum_le_card_nsmul univ (fun a => (S.filter fun x => color x = a).card) T.card hb
    rw [card_univ] at hs
    exact hs
  have hO : m ≤ (T.image O).card := by
    refine Nat.le_of_mul_le_mul_left (hT.trans (card_le_mul_card_image T 4 ?_)) (by decide)
    rintro B hB
    obtain ⟨x,_,rfl⟩ := mem_image.mp hB
    have hsub : (T.filter (fun y => O y = O x)) ⊆ O x := by
      intro y hy
      rw [← (mem_filter.mp hy).2]
      exact mem_insert_self _ _
    exact (card_le_card hsub).trans ((card_insert_le _ _).trans (Nat.succ_le_succ
      ((card_insert_le _ _).trans (Nat.succ_le_succ
        ((card_insert_le _ _).trans (Nat.succ_le_succ (card_singleton _).le))))))
  obtain ⟨w⟩ := Function.Embedding.nonempty_of_card_le (α := Fin m) (β := ↥(T.image O))
    (by simpa only [Fintype.card_fin,Fintype.card_coe] using hO)
  choose f hf he using fun i => mem_image.mp (w i).property
  refine ⟨b,f,fun i => mem_filter.mp (hf i),?_⟩
  intro i j z hi hj
  apply w.injective
  apply Subtype.ext
  rw [← he i,← he j,← horbit _ _ hi,← horbit _ _ hj]
