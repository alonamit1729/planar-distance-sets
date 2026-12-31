module

public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Prod

/-!
# Iterating simultaneous bisections by polynomials

One bisection polynomial is shared by all cells at a fixed depth.
The product therefore costs the sum of the degree bounds over the levels.
Cells use strict signs, so a point on a zero set need not belong to a child.
-/

public section
namespace MvPolynomial

open Finset

variable {X σ R : Type*} [CommRing R] [LinearOrder R] [IsDomain R]
  (x : X → σ → R) (d : ℕ → ℕ)

/-- Iterated simultaneous bisection. If a polynomial of degree at most
`d i` bisects every family of `2 ^ i` finite samples, a product of degree
at most the sum of these bounds cuts out cells of relative size at most
`1 / 2 ^ k`. Cells are tested by constancy of the strict sign of each
divisor of the product. No injectivity of the coordinate map is required. -/
theorem exists_product_partition_of_bisect
    (h : ∀ i : ℕ, ∀ Q : Fin (2 ^ i) → Finset X,
      ∃ G : MvPolynomial σ R, G ≠ 0 ∧ G.totalDegree ≤ d i ∧ ∀ j,
        2 * ((Q j).filter fun p => 0 < eval (x p) G).card ≤ (Q j).card ∧
        2 * ((Q j).filter fun p => eval (x p) G < 0).card ≤ (Q j).card)
    (P : Finset X) (k : ℕ) :
    ∃ F : MvPolynomial σ R, F ≠ 0 ∧ F.totalDegree ≤ ∑ i ∈ range k, d i ∧
      ∀ A : Finset X, A ⊆ P →
        (∀ G : MvPolynomial σ R, G ∣ F →
          (∀ p ∈ A, 0 < eval (x p) G) ∨ (∀ p ∈ A, eval (x p) G < 0)) →
        2 ^ k * A.card ≤ P.card := by
  have cells (n : ℕ) :
      ∃ (F : MvPolynomial σ R) (Q : Fin (2 ^ n) → Finset X),
        F ≠ 0 ∧ F.totalDegree ≤ ∑ i ∈ range n, d i ∧
        (∀ j, 2 ^ n * (Q j).card ≤ P.card) ∧
        ∀ A : Finset X, A ⊆ P →
          (∀ G : MvPolynomial σ R, G ∣ F →
            (∀ p ∈ A, 0 < eval (x p) G) ∨ (∀ p ∈ A, eval (x p) G < 0)) →
          ∃ j, A ⊆ Q j := by
    induction n with
    | zero =>
      exact ⟨1, fun _ => P, one_ne_zero, by simp, fun _ => by simp, fun _ hA _ => ⟨0, hA⟩⟩
    | succ n ih =>
      obtain ⟨F, Q, hf, hdeg, hq, hcover⟩ := ih
      obtain ⟨G, hg, hgdeg, hsplit⟩ := h n Q
      let S : (Fin (2 ^ n) × Bool) → Finset X := fun v =>
        if v.2 then (Q v.1).filter fun p => 0 < eval (x p) G
        else (Q v.1).filter fun p => eval (x p) G < 0
      let e : (Fin (2 ^ n) × Bool) ≃ Fin (2 ^ (n + 1)) :=
        Fintype.equivFinOfCardEq (by simp [pow_succ])
      refine ⟨F * G, fun j => S (e.symm j), mul_ne_zero hf hg, ?_, ?_, ?_⟩
      · rw [sum_range_succ]
        exact (totalDegree_mul F G).trans (Nat.add_le_add hdeg hgdeg)
      · intro j
        have hle : 2 * (S (e.symm j)).card ≤ (Q (e.symm j).1).card := by
          unfold S
          split
          · exact (hsplit _).1
          · exact (hsplit _).2
        have hbound := (Nat.mul_le_mul_left (2 ^ n) hle).trans (hq _)
        rw [← Nat.mul_assoc, ← pow_succ] at hbound
        exact hbound
      · intro A hA hsign
        obtain ⟨j, hj⟩ := hcover A hA fun H hh =>
          hsign H (hh.trans (dvd_mul_right _ _))
        rcases hsign G (dvd_mul_left _ _) with hp | hn
        · refine ⟨e (j,true), ?_⟩
          simp only [Equiv.symm_apply_apply]
          exact fun p hmem => mem_filter.mpr ⟨hj hmem, hp p hmem⟩
        · refine ⟨e (j,false), ?_⟩
          simp only [Equiv.symm_apply_apply]
          exact fun p hmem => mem_filter.mpr ⟨hj hmem, hn p hmem⟩
  obtain ⟨F, Q, hf, hd, hq, hcover⟩ := cells k
  refine ⟨F, hf, hd, fun A hA hsign => ?_⟩
  obtain ⟨j, hj⟩ := hcover A hA hsign
  exact (Nat.mul_le_mul_left _ (card_le_card hj)).trans (hq j)

end MvPolynomial
