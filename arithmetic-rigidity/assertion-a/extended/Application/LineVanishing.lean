module
public import Application.WallData
import Reusable.Algebra.LineInterpolation
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Tactic.Linarith

/-! # A surface through all lines in the two-rich problem -/

public section
namespace PriceEntropy.Wall
open MvPolynomial

private theorem dimension_gap {h : ℕ} (hh : 1 ≤ h) :
    h ^ 2 * (3 * h + 1) < (3 + 3 * h).choose (3 * h) := by
  rw [← Nat.choose_symm_add]
  let n := 3 + 3 * h
  have h₂ : n.choose 2 * 2 = n * (3 * h + 2) := by
    rw [Nat.choose_succ_right_eq n 1, Nat.choose_one_right, show n - 1 = 3 * h + 2 by omega]
  have h₃ : n.choose 3 * 3 = n.choose 2 * (3 * h + 1) := by
    rw [Nat.choose_succ_right_eq n 2, show n - 2 = 3 * h + 1 by omega]
  have hl : 6 * h ^ 2 < n * (3 * h + 2) := by
    unfold n
    nlinarith
  rw [← h₂] at hl
  have hr := Nat.mul_lt_mul_of_pos_right (show 3 * h ^ 2 < n.choose 2 by omega)
    (show 0 < 3 * h + 1 by omega)
  change _ < n.choose 3
  nlinarith only [hr, h₃]

/-- For `h²` spatial lines, a single nonzero polynomial of total degree at
most `3h` restricts to the zero polynomial on every line. -/
theorem exists_vanishing {h : ℕ} (hh : 1 ≤ h) (L : Finset (ℂ × ℂ)) (hn : L.card = h ^ 2) :
    ∃ F : MvPolynomial (Fin 3) ℝ, F ≠ 0 ∧ F.totalDegree ≤ 3 * h ∧
      ∀ l ∈ L, cut l F = 0 := by
  let a := fun (l : L) (i : Fin 3) => Polynomial.C (coord (l.val.1, 0) i) +
    Polynomial.X * Polynomial.C (dir l.val i)
  have ha (l : L) (i : Fin 3) : (a l i).natDegree ≤ 1 := by
    refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
    · simp
    · exact Polynomial.natDegree_mul_le.trans (by simp)
  have hd : Fintype.card L * (3 * h + 1) < (Fintype.card (Fin 3) + 3 * h).choose (3 * h) := by
    rw [Fintype.card_coe, hn, Fintype.card_fin]
    exact dimension_gap hh
  obtain ⟨F, hF, hdeg, hz⟩ := exists_ne_zero_aeval_eq_zero_of_card_mul_lt_choose a ha hd
  exact ⟨F, hF, hdeg, fun l hl => hz ⟨l, hl⟩⟩

end PriceEntropy.Wall
