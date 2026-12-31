module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Sampling a small set of landmarks

For each row of an array, retain the entries strictly smaller than every
sampled entry. Inserting such an entry at any position in the sample gives
a word with a unique strict minimum at that position. Counting the words
bounds the number of retained entries, even when the array has ties.
-/

public section
namespace Finset

variable {Y R : Type*} [Fintype Y] [DecidableEq Y] [LinearOrder R] [Nonempty Y]

/-- There is a set of at most `s` landmarks such that at most a fraction
`1/(s+1)` of ordered pairs have second point strictly closer to the first
than every landmark. The score `d` need not be symmetric or a metric. -/
theorem exists_anchor_sample (d : Y → Y → R) (s : ℕ) :
    ∃ A : Finset Y, A.card ≤ s ∧
      (s+1) * ((univ.filter fun p : Y × Y => ∀ a ∈ A, d p.1 p.2 < d p.1 a).card) ≤
        (Fintype.card Y)^2 := by
  let B (w : Fin s → Y) := univ.filter fun p : Y × Y =>
    ∀ a ∈ univ.image w, d p.1 p.2 < d p.1 a
  let S := (univ : Finset (Fin s → Y)).sigma B
  let word (j : Fin (s+1)) (w : Fin s → Y) (y : Y) (k : Fin (s+1)) :=
    Fin.cons (α := fun _ => Y) y w (Equiv.swap 0 j k)
  have hmin (j : Fin (s+1)) (w : Fin s → Y) (x y : Y) (h : (x,y) ∈ B w)
      (k : Fin (s+1)) (hk : k ≠ j) :
      d x (word j w y j) < d x (word j w y k) := by
    have hne : Equiv.swap 0 j k ≠ 0 := fun he =>
      hk (Equiv.swap_apply_eq_iff.mp he |>.trans (Equiv.swap_apply_left _ _))
    obtain ⟨i,hi⟩ := Fin.exists_succ_eq_of_ne_zero hne
    unfold word
    rw [Equiv.swap_apply_right, ← hi, Fin.cons_zero, Fin.cons_succ]
    exact (mem_filter.mp h).2 _ (mem_image_of_mem w (mem_univ i))
  let encode (p : Fin (s+1) × (Σ _ : Fin s → Y, Y × Y)) :=
    (p.2.2.1, word p.1 p.2.1 p.2.2.2)
  have hinj : Set.InjOn encode ↑((univ : Finset (Fin (s+1))) ×ˢ S) := by
    rintro ⟨i,⟨w,x,y⟩⟩ ha ⟨j,⟨u,x',z⟩⟩ hb h
    change (x,word i w y) = (x',word j u z) at h
    obtain ⟨rfl,hword⟩ := Prod.mk.inj h
    have h₁ : (x,y) ∈ B w := (mem_sigma.mp (mem_product.mp ha).2).2
    have h₂ : (x,z) ∈ B u := (mem_sigma.mp (mem_product.mp hb).2).2
    have hij : i = j := by
      by_contra he
      have hi := hmin i w x y h₁ j (Ne.symm he)
      rw [hword] at hi
      exact (hmin j u x z h₂ i he).not_ge hi.le
    subst j
    have hcons (k : Fin (s+1)) :
        Fin.cons (α := fun _ => Y) y w k = Fin.cons (α := fun _ => Y) z u k := by
      simpa only [word,Equiv.swap_apply_self] using congrFun hword (Equiv.swap 0 i k)
    have hy : y = z := by simpa only [Fin.cons_zero] using hcons 0
    have hw : w = u := funext fun k => by simpa only [Fin.cons_succ] using hcons k.succ
    subst z u
    rfl
  have hcard := card_le_card_of_injOn encode (fun _ _ => mem_univ _) hinj
  rw [card_product,card_univ,Fintype.card_fin,card_univ,Fintype.card_prod,
    Fintype.card_fun,Fintype.card_fin] at hcard
  have havg : (∑ w : Fin s → Y, (s+1) * (B w).card) ≤
      ∑ _ : Fin s → Y, (Fintype.card Y)^2 := by
    rw [← mul_sum, ← card_sigma, sum_const, nsmul_eq_mul, card_univ, Fintype.card_fun,
      Fintype.card_fin]
    exact hcard.trans_eq (by rw [Nat.cast_id,pow_succ,sq]; ac_rfl)
  obtain ⟨w,_,hw⟩ := exists_le_of_sum_le univ_nonempty havg
  exact ⟨univ.image w, card_image_le.trans_eq (by rw [card_univ,Fintype.card_fin]),hw⟩

end Finset
