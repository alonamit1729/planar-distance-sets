module

public import Reusable.Analysis.ComplexGrid
public import Mathlib.Data.Matrix.Mul
import Reusable.LinearAlgebra.SamplingRows
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset

/-!
# Sampling simultaneous square-grid evaluations of complex rows

Only a subfamily of at most the ambient dimension is used for the joint
label. Choosing a representative of each occupied label gives simultaneous
approximation of every row, independently of the number of rows.
-/

public section

namespace Finset

/-- Suppose each of a finite family of complex linear forms occupies at
most `N` unit squares on a point set in dimension `d`. At most `N ^ d`
sample points suffice to approximate every point to within `2 * 2 ^ d`
in all the forms at once. -/
theorem exists_test_grid {Y ι : Type*} [Fintype ι] (E : Finset Y) (z : Y → ι → ℂ)
    (S : Finset (ι → ℂ)) {N : ℝ} (hN : 1 ≤ N)
    (hcount : ∀ a ∈ S,
      ((E.image fun x => Real.gridIndex 0 1 (Complex.planeCoords (a ⬝ᵥ z x))).card : ℝ) ≤ N) :
    ∃ W ⊆ E, (W.card : ℝ) ≤ N ^ Fintype.card ι ∧
      ∀ x ∈ E, ∃ y ∈ W, ∀ a ∈ S, ‖a ⬝ᵥ z x - a ⬝ᵥ z y‖ ≤ 2 * (2 : ℝ) ^ Fintype.card ι := by
  classical
  obtain ⟨T, hT, hsize, hrows⟩ := exists_norming_rows (univ : Finset ι) S id
  rw [card_univ] at hsize hrows
  let f (x : Y) (a : ↥T) := Real.gridIndex 0 1 (Complex.planeCoords (a.val ⬝ᵥ z x))
  have hs : Set.SurjOn f (E : Set Y) (E.image f) := by
    rw [coe_image]
    exact Set.surjOn_image _ _
  obtain ⟨W, hW, hinj, heq⟩ := exists_subset_injOn_image_eq_of_surjOn _ _ hs
  refine ⟨W, hW, ?_, ?_⟩
  · let C (a : ↥T) := E.image fun x => f x a
    have hsub : E.image f ⊆ Fintype.piFinset C := by
      refine image_subset_iff.mpr fun x hx => Fintype.mem_piFinset.mpr fun a => ?_
      exact mem_image_of_mem _ hx
    rw [← card_image_of_injOn hinj, heq]
    refine (Nat.cast_le.mpr (card_le_card hsub)).trans ?_
    rw [Fintype.card_piFinset, Nat.cast_prod]
    calc
      _ ≤ ∏ _a : ↥T, N :=
        prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) (fun a _ => hcount a.val (hT a.property))
      _ = N ^ T.card := by rw [prod_const, card_univ, Fintype.card_coe]
      _ ≤ _ := pow_le_pow_right₀ hN hsize
  · intro x hx
    have hm : f x ∈ W.image f := by rw [heq]; exact mem_image_of_mem _ hx
    obtain ⟨y, hy, he⟩ := mem_image.mp hm
    refine ⟨y, hy, ?_⟩
    have htest (a) (ha : a ∈ T) : ‖a ⬝ᵥ (z x - z y)‖ ≤ 2 := by
      rw [dotProduct_sub]
      exact (Complex.norm_sub_le_of_gridIndex_eq (a := 0) zero_lt_one
        (congrFun he.symm ⟨a,ha⟩)).trans_eq (mul_one _)
    intro a ha
    rw [← dotProduct_sub, mul_comm]
    exact (hrows (z x - z y) 2 zero_le_two htest a ha).trans
      (mul_le_mul_of_nonneg_right (sub_le_self _ zero_le_one) zero_le_two)

end Finset
