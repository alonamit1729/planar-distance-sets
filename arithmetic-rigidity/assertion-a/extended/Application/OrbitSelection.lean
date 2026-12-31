module

public import Reusable.Combinatorics.CommutingInvolutions
public import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.FinCases

/-! # Ordered lists from the four classes of §8.1 -/

public section
namespace PriceEntropy

/-- The compact class includes the almost compact case. -/
inductive OrbitClass
  | real | compact | nearReal | separated
  deriving DecidableEq, Inhabited

namespace OrbitClass
instance : Fintype OrbitClass where
  elems := {real,compact,nearReal,separated}
  complete := by intro x; cases x <;> simp

variable {α : Type*}

/-- Number of listed embeddings in a block. -/
@[expose] def width : OrbitClass → ℕ
  | real | compact => 2
  | nearReal | separated => 4

/-- Classification on one representative per orbit. No invariance of the tests
under reciprocation is assumed. -/
@[expose] def Valid (c p : α → α) (C R : α → Prop) (x : α) : OrbitClass → Prop
  | real => c x = x
  | compact => c x ≠ x ∧ (c x = p x ∨ C x)
  | nearReal => c x ≠ x ∧ c x ≠ p x ∧ ¬ C x ∧ R x
  | separated => c x ≠ x ∧ c x ≠ p x ∧ ¬ C x ∧ ¬ R x

/-- Ordinary conjugation is `c`, and `p` is the field involution.
In four-element blocks the last two entries precompose the first two. -/
@[expose] def entry (c p : α → α) (x : α) : (b : OrbitClass) → Fin b.width → α
  | real => fun j => if j.val = 0 then x else p x
  | compact => fun j => if j.val = 0 then x else c x
  | nearReal | separated => fun j =>
      if j.val = 0 then x else if j.val = 1 then c x else if j.val = 2 then p x else c (p x)

private theorem entry_mem (c p : α → α) (x : α) (b : OrbitClass) (j : Fin b.width) :
    entry c p x b j = x ∨ entry c p x b j = c x ∨
      entry c p x b j = p x ∨ entry c p x b j = c (p x) := by
  cases b <;> simp only [entry] <;> split_ifs <;> simp

private theorem quad_inj {c p : α → α} (hc : Function.Involutive c)
    (hp₀ : Function.Involutive p) (hp : ∀ x, p x ≠ x) (h : Function.Commute c p)
    {x : α} (h₁ : c x ≠ x) (h₂ : c x ≠ p x) :
    Function.Injective (fun j : Fin 4 =>
      if j.val = 0 then x else if j.val = 1 then c x else if j.val = 2 then p x else c (p x)) := by
  have h₃ : x ≠ c (p x) := fun e => h₂ ((congrArg c e).trans (hc _))
  have h₄ : c x ≠ c (p x) := fun e => hp x (hc.injective e).symm
  have h₅ : p x ≠ c (p x) := by
    intro he
    rw [h x] at he
    exact h₁ (hp₀.injective he.symm)
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [h₁, h₁.symm, h₂, h₂.symm, h₃, h₃.symm, h₄, h₄.symm, h₅, h₅.symm, hp x, (hp x).symm]

private theorem entry_inj {c p : α → α} (hc : Function.Involutive c)
    (hp : Function.Involutive p) (h : Function.Commute c p) (hfree : ∀ x, p x ≠ x)
    {C R : α → Prop} {x : α} {b : OrbitClass} (hv : Valid c p C R x b) :
    Function.Injective (entry c p x b) := by
  cases b with
  | real =>
    intro i j
    fin_cases i <;> fin_cases j <;> simp [entry, hfree x, (hfree x).symm]
  | compact =>
    have hne : c x ≠ x := hv.1
    intro i j
    fin_cases i <;> fin_cases j <;> simp [entry, hne, hne.symm]
  | nearReal | separated => exact quad_inj hc hp hfree h hv.1 hv.2.1

private theorem entry_conj {c p : α → α} (hc : Function.Involutive c)
    (h : Function.Commute c p) {C R : α → Prop} {x : α} {b : OrbitClass}
    (hv : Valid c p C R x b) (j : Fin b.width) :
    ∃ i : Fin b.width, entry c p x b i = c (entry c p x b j) := by
  cases b with
  | real =>
    have he : c x = x := hv
    exact ⟨j,by simp only [entry]; split <;> simp [h x,he]⟩
  | compact =>
    fin_cases j
    · exact ⟨(1 : Fin 2), rfl⟩
    · exact ⟨(0 : Fin 2), (hc _).symm⟩
  | nearReal | separated =>
    fin_cases j
    · exact ⟨(1 : Fin 4), rfl⟩
    · exact ⟨(0 : Fin 4), (hc _).symm⟩
    · exact ⟨(3 : Fin 4), rfl⟩
    · exact ⟨(2 : Fin 4), (hc _).symm⟩

/-- Select the list of §8.1, retaining the order within each consecutive
block as well as the explicit conjugation partner in that same block. -/
theorem exists_embedding {c p : α → α} (hc : Function.Involutive c)
    (hp : Function.Involutive p) (h : Function.Commute c p) (hfree : ∀ x, p x ≠ x)
    (C R : α → Prop) (S : Finset α) (m : ℕ) (hS : 16 * m ≤ S.card) :
    ∃ b : OrbitClass, ∃ f : Fin m → α, ∃ σ : Fin (m*b.width) ↪ α,
      (∀ i, f i ∈ S ∧ Valid c p C R (f i) b) ∧
      (∀ i j, σ (finProdFinEquiv (i,j)) = entry c p (f i) b j) ∧
      (∀ i j, ∃ k, σ (finProdFinEquiv (i,k)) = c (σ (finProdFinEquiv (i,j)))) ∧
      (∀ i, ∃ j, σ j = c (σ i)) ∧
      (∀ i j z, (z = f i ∨ z = c (f i) ∨ z = p (f i) ∨ z = c (p (f i))) →
        (z = f j ∨ z = c (f j) ∨ z = p (f j) ∨ z = c (p (f j))) → i = j) := by
  classical
  have hv (x : α) : ∃ b, Valid c p C R x b := by
    by_cases h₁ : c x = x
    · exact ⟨real,h₁⟩
    by_cases h₂ : c x = p x ∨ C x
    · exact ⟨compact,h₁,h₂⟩
    obtain ⟨hn,hc'⟩ := not_or.mp h₂
    by_cases hr : R x
    · exact ⟨nearReal,h₁,hn,hc',hr⟩
    exact ⟨separated,h₁,hn,hc',hr⟩
  choose color hcolor using hv
  have hcard : Fintype.card OrbitClass = 4 := by decide
  obtain ⟨b,f,hf,hdis⟩ := h.exists_monochromatic_orbits hc hp color S m
    (by rw [hcard,← Nat.mul_assoc]; exact hS)
  have hvalid (i) : Valid c p C R (f i) b := (hf i).2 ▸ hcolor (f i)
  let g := fun t : Fin m × Fin b.width => entry c p (f t.1) b t.2
  have hg : Function.Injective g := by
    rintro ⟨i,j⟩ ⟨k,l⟩ he
    change entry c p (f i) b j = entry c p (f k) b l at he
    have he' : i = k := hdis i k _ (entry_mem c p (f i) b j) (by
      rw [he]; exact entry_mem c p (f k) b l)
    subst k
    rw [entry_inj hc hp h hfree (hvalid i) he]
  let σ : Fin (m*b.width) ↪ α := ⟨g ∘ finProdFinEquiv.symm,hg.comp finProdFinEquiv.symm.injective⟩
  have hentry (i j) : σ (finProdFinEquiv (i,j)) = entry c p (f i) b j := by
    change g (finProdFinEquiv.symm (finProdFinEquiv (i,j))) = _
    rw [Equiv.symm_apply_apply]
  have hconj (i j) : ∃ k, σ (finProdFinEquiv (i,k)) = c (σ (finProdFinEquiv (i,j))) := by
    simp only [hentry]
    exact entry_conj hc h (hvalid i) j
  refine ⟨b,f,σ,fun i => ⟨(hf i).1,hvalid i⟩,hentry,hconj,?_,hdis⟩
  intro t
  obtain ⟨⟨i,j⟩,rfl⟩ := (finProdFinEquiv (m := m) (n := b.width)).surjective t
  obtain ⟨k,hk⟩ := hconj i j
  exact ⟨_,hk⟩

end OrbitClass
end PriceEntropy
