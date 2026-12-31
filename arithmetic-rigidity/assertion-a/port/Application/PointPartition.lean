module

public import Application.BisectPartition
public import Application.WallRich
public import Application.LightCells
public import Application.CountCover
import Application.CellSign
import Mathlib.Tactic.Ring

/-!
# Polynomial partition of points from Borsuk–Ulam

The degree is arbitrary, including degree budgets too small for one full
round of three cuts. We count heavy components before identifying any
that are met by the same set of lines.
-/

public section
namespace PriceEntropy
open Finset MvPolynomial Wall

/-- At every degree budget the complement components contain
at most a constant times the point count divided by the degree cubed. -/
theorem point_partition (P : Finset (ℂ × ℝ)) (d : ℕ) :
    ∃ F : MvPolynomial (Fin 3) ℝ, F ≠ 0 ∧ F.totalDegree ≤ d ∧
      ∀ A : Finset (ℂ × ℝ), A ⊆ P →
        (∀ p ∈ A, eval (coord p) F ≠ 0) →
        (∀ p ∈ A, ∀ q ∈ A, q ∈ connectedComponentIn
          {x : ℂ × ℝ | eval (coord x) F ≠ 0} p) →
        d^3*A.card ≤ 36^3*P.card := by
  obtain ⟨k,hk,hk'⟩ := dyadic_degree d
  obtain ⟨F,hF,hd,hsign⟩ := odd_partition_sign P k
  refine ⟨F,hF,hd.trans hk,?_⟩
  intro A ha hn hc
  have hm := hsign A ha (factor_sign A F hn hc)
  calc
    _ ≤ 36^3 * 8^k * A.card := Nat.mul_le_mul_right _ hk'
    _ ≤ _ := by rw [mul_assoc]; exact Nat.mul_le_mul_left _ hm

/-- Alternative covering proof using point partition only. Heavy open
cells cost at most half the population. All remaining wall points use
the same normalized plane assignment as for the line partition. -/
theorem point_richCellCover : RichCellCover (4*36^3) 2 := by
  intro L P s j d _ hpl hj hr hd
  obtain ⟨F,hn,hf,hcap⟩ := point_partition P d
  obtain ⟨U,R,hu,hu',hr',hcell⟩ := light_cells L P d hd F hf hcap
  obtain ⟨V,E,hv,hv',he,hwall⟩ := Wall.rich_points L P F hn hf hpl (by omega) hr
  have hsize : P.card ≤ 2 * (P \ R).card := by
    have := card_le_card_sdiff_add_card (s := P) (t := R)
    omega
  refine ⟨U,V,E,P \ R,sdiff_subset,hsize,hu,hu',hv,hv',he,?_⟩
  intro p hp
  obtain ⟨hp,hp'⟩ := mem_sdiff.mp hp
  by_cases hx : p ∈ E
  · exact Or.inl hx
  right
  by_cases hz : eval (coord p) F = 0
  · obtain ⟨A,ha,hh⟩ := hwall p hp hz hx
    exact ⟨A,mem_union_right _ ha,hh⟩
  · obtain ⟨A,ha,hh⟩ := hcell p hp hz hp'
    have := hr p hp
    exact ⟨A,mem_union_left _ ha,by omega⟩

end PriceEntropy
