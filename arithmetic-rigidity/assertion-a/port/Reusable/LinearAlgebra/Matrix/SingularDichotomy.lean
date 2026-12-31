module

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Data.Matrix.Basis

/-!
# Additive maps that fix or annihilate each singular matrix

A pointwise dichotomy on singular matrices forces a global dichotomy. The proof propagates
along pairs of matrix units with a common row or column. No linearity over the coefficient
ring is required.
-/

public section

namespace Matrix

variable {n R : Type*} [Fintype n] [DecidableEq n] [Nontrivial n] [CommRing R]

private theorem single_det_zero (i j : n) (a : R) : (single i j a).det = 0 := by
  obtain ⟨k, hk⟩ := exists_ne i
  exact det_eq_zero_of_row_eq_zero k fun l => single_apply_of_row_ne hk.symm j l a

private theorem zero_of_kills_single (T : Matrix n n R →+ Matrix n n R)
    (h : ∀ A, det A = 0 → T A = 0 ∨ T A = A)
    (i₀ : n) {b : R} (hb : b ≠ 0) (h₀ : T (single i₀ i₀ b) = 0) : T = 0 := by
  have step (A B : Matrix n n R) (hA : A ≠ 0) (ha : T A = 0) (hB : det B = 0)
      (hAB : det (A + B) = 0) : T B = 0 := by
    rcases h (A + B) hAB with h' | h'
    · simpa only [map_add, ha, zero_add] using h'
    rcases h B hB with hz | hf
    · exact hz
    rw [map_add, ha, zero_add, hf] at h'
    exact (hA (add_eq_right.mp h'.symm)).elim
  have nz (i j : n) : single i j b ≠ 0 := by
    intro he
    exact hb (by simpa using congrArg (fun A : Matrix n n R => A i j) he)
  apply AddMonoidHom.ext
  intro M
  change T M = 0
  induction M using Matrix.induction_on' with
  | h_zero => exact map_zero T
  | h_add _ _ hp hq => rw [map_add, hp, hq, add_zero]
  | h_std_basis i j a =>
    have hc : T (single i i₀ b) = 0 := by
      apply step _ _ (nz i₀ i₀) h₀ (single_det_zero ..)
      obtain ⟨k, hk⟩ := exists_ne i₀
      apply det_eq_zero_of_column_eq_zero k
      intro r
      rw [Matrix.add_apply, single_apply_of_col_ne _ _ hk.symm,
        single_apply_of_col_ne _ _ hk.symm, add_zero]
    apply step _ _ (nz i i₀) hc (single_det_zero ..)
    obtain ⟨k, hk⟩ := exists_ne i
    apply det_eq_zero_of_row_eq_zero k
    intro l
    rw [Matrix.add_apply, single_apply_of_row_ne hk.symm,
      single_apply_of_row_ne hk.symm, add_zero]

/-- If an additive endomorphism of square matrices of size at least two sends each
singular matrix to zero or to itself, it is zero or the identity on all matrices. -/
theorem eq_zero_or_eq_id_of_det_eq_zero (T : Matrix n n R →+ Matrix n n R)
    (h : ∀ A, det A = 0 → T A = 0 ∨ T A = A) :
    T = 0 ∨ T = AddMonoidHom.id _ := by
  nontriviality R
  obtain ⟨i⟩ := (inferInstance : Nonempty n)
  rcases h _ (single_det_zero i i (1 : R)) with h0 | h1
  · exact Or.inl (zero_of_kills_single T h i one_ne_zero h0)
  · right
    refine (sub_eq_zero.mp (zero_of_kills_single (AddMonoidHom.id _ - T) ?_ i
      one_ne_zero ?_)).symm
    · intro A hA
      change A - T A = 0 ∨ A - T A = A
      rcases h A hA with hh | hh
      · exact Or.inr (by rw [hh, sub_zero])
      · exact Or.inl (by rw [hh, sub_self])
    · exact sub_eq_zero.mpr h1.symm

end Matrix
