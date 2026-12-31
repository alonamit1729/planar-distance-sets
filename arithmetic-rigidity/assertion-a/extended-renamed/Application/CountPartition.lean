module

public import Application.WallVisits

/-!
# Finite cells for the spatial line partition

Guth's partition theorem enters only as existence of a polynomial with
a line count bound for each connected component of its complement.
The bound on the sum of line counts follows by restricting the polynomial
to each line, including lines contained in its zero set.
-/

public section

open Finset

namespace PriceEntropy
open Wall

/-- Guth's partition theorem for finite families of nonhorizontal real
affine lines. A line is counted if any point on it is in the component.
This is a hypothesis, with a single constant for every partition degree. -/
@[expose] def LinePartition (C : ℝ) : Prop :=
  ∀ (L : Finset (ℂ × ℂ)) (d : ℕ), 1 ≤ d →
    ∃ F : MvPolynomial (Fin 3) ℝ, F ≠ 0 ∧ F.totalDegree ≤ d ∧
    ∀ p : ℂ × ℝ, MvPolynomial.eval (coord p) F ≠ 0 →
    ∀ J : Finset (ℂ × ℂ), J ⊆ L →
      (∀ l ∈ J, ∃ t : ℝ, pt l t ∈ connectedComponentIn
        {x : ℂ × ℝ | MvPolynomial.eval (coord x) F ≠ 0} p) →
      (J.card : ℝ) ≤ C * (L.card : ℝ) / (d : ℝ)^2

namespace LinePartition

/-- Keep the families of lines visiting the off-wall sample components,
merging identical families. Each incident line is retained and the total
of all family sizes is at most `(d+1)*L.card`. -/
theorem cells {C : ℝ} (part : LinePartition C) (L : Finset (ℂ × ℂ))
    (P : Finset (ℂ × ℝ)) (d : ℕ) (hd : 1 ≤ d) :
    ∃ (F : MvPolynomial (Fin 3) ℝ) (U : Finset (Finset (ℂ × ℂ))),
      F ≠ 0 ∧ F.totalDegree ≤ d ∧
      (∀ A ∈ U, (A.card:ℝ) ≤ C * (L.card:ℝ) / (d:ℝ)^2) ∧
      (∑ A ∈ U, A.card) ≤ (d+1)*L.card ∧
      ∀ p ∈ P, MvPolynomial.eval (coord p) F ≠ 0 →
        ∃ A ∈ U, through L p ≤ through A p := by
  classical
  obtain ⟨F, hn, hf, hcap⟩ := part L d hd
  let S := {x : ℂ × ℝ | MvPolynomial.eval (coord x) F ≠ 0}
  let J (V : Set (ℂ × ℝ)) := L.filter fun l => ∃ t, pt l t ∈ V
  let U := (P.filter fun p => p ∈ S).image fun p => J (connectedComponentIn S p)
  have hsub : ∀ A ∈ U, A ⊆ L := by
    intro A hA
    obtain ⟨p, _, rfl⟩ := mem_image.mp hA
    exact filter_subset _ _
  refine ⟨F, U, hn, hf, ?_, ?_, ?_⟩
  · intro A hA
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hA
    exact hcap p (mem_filter.mp hp).2 _ (filter_subset _ _) fun l hl => (mem_filter.mp hl).2
  · have hmem : ∀ A ∈ U, (L.filter fun l => l ∈ A) = A := by
      intro A hA
      ext l
      exact mem_filter.trans (and_iff_right_of_imp fun h => hsub A hA h)
    calc
      _ = ∑ A ∈ U, ∑ l ∈ L, if l ∈ A then 1 else 0 := by
        refine sum_congr rfl fun A hA => ?_
        rw [← card_filter, hmem A hA]
      _ = ∑ l ∈ L, (U.filter fun A => l ∈ A).card := by rw [sum_comm]; simp only [card_filter]
      _ ≤ ∑ _l ∈ L, (d+1) := by
        refine sum_le_sum fun l _ => le_trans (visit_bound l F _ J ?_) (Nat.add_le_add_right hf 1)
        intro A hA
        obtain ⟨hm, hl⟩ := mem_filter.mp hA
        obtain ⟨p, _, rfl⟩ := mem_image.mp hm
        exact ⟨p, rfl, (mem_filter.mp hl).2⟩
      _ = _ := by rw [sum_const, smul_eq_mul, mul_comm]
  · intro p hp hv
    refine ⟨J (connectedComponentIn S p), mem_image.mpr ⟨p,mem_filter.mpr ⟨hp,hv⟩,rfl⟩, ?_⟩
    apply card_le_card
    intro l hl
    obtain ⟨hm, he⟩ := mem_filter.mp hl
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨hm, p.2, ?_⟩, he⟩
    rw [show pt l p.2 = p from Prod.ext he.symm rfl]
    exact mem_connectedComponentIn hv

end LinePartition
end PriceEntropy
