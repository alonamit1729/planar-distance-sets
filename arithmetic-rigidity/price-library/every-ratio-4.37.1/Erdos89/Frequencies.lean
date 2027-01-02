module

public import Erdos89.Shifts

@[expose] public section

/-!
# Fourier identities for a finite abelian group
-/

noncomputable section
open Finset
open scoped Classical Pointwise

namespace Erdos89.Additive

variable {G : Type*} [AddCommGroup G] [DecidableEq G] [Fintype G]
variable {A : Finset G} {k l : ℕ} {t K : ℝ}

open scoped ComplexConjugate
variable {T D : Finset G}

def charSum (A : Finset G) (χ : AddChar G ℂ) := ∑ a ∈ A, χ a

omit [DecidableEq G] in
theorem charSum_le (A : Finset G) (χ : AddChar G ℂ) : ‖charSum A χ‖ ≤ A.card := by
  apply (norm_sum_le _ _).trans
  simp [AddChar.norm_apply]

omit [DecidableEq G] in
theorem charSum_sq (A : Finset G) (χ : AddChar G ℂ) :
    (↑(‖charSum A χ‖ ^ 2) : ℂ) = ∑ a ∈ A, ∑ b ∈ A, χ (a-b) := by
  rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
  simp only [charSum,map_sum,sum_mul,mul_sum,sub_eq_add_neg,AddChar.map_add_eq_mul,
    AddChar.map_neg_eq_conj]
  rw [sum_comm]

theorem charSum_energy (A : Finset G) :
    ∑ χ : AddChar G ℂ, ‖charSum A χ‖ ^ 2 = Fintype.card G * (A.card:ℝ) := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum]
  simp_rw [charSum_sq]
  rw [sum_comm]
  have h (a : G) (ha : a ∈ A) :
      (∑ χ : AddChar G ℂ, ∑ b ∈ A, χ (a-b)) = (Fintype.card G:ℂ) := by
    rw [sum_comm]
    simp [AddChar.sum_apply_eq_ite,sub_eq_zero,ha]
  rw [sum_congr rfl h]
  simp [mul_comm]

def test (D : Finset G) (x : G) : ℝ := if x ∈ D then 1 else 0

omit [Fintype G] in
theorem test_zero (A : Finset G) : correlate A (test (A-A)) 0 = (A.card:ℝ)^2 := by
  unfold correlate
  have h (a : G) (ha : a ∈ A) : (∑ b ∈ A, test (A-A) (0+a-b)) = A.card := by
    have he (b : G) (hb : b ∈ A) : test (A-A) (0+a-b) = 1 := by
      rw [test,zero_add,if_pos (mem_sub.mpr ⟨a,ha,b,hb,rfl⟩)]
    rw [sum_congr rfl he]
    simp
  rw [sum_congr rfl h]
  simp [sq]

theorem test_expand (D : Finset G) (x : G) :
    (Fintype.card G:ℂ) * test D x =
      ∑ χ : AddChar G ℂ, χ x * conj (charSum D χ) := by
  simp only [charSum,map_sum,mul_sum,← AddChar.map_neg_eq_conj,← AddChar.map_add_eq_mul,
    ← sub_eq_add_neg]
  rw [sum_comm]
  by_cases hx : x ∈ D <;> simp [AddChar.sum_apply_eq_ite,sub_eq_zero,test,hx]

def coeff (A D : Finset G) (χ : AddChar G ℂ) : ℂ :=
  (‖charSum A χ‖ ^ 2:ℝ) * conj (charSum D χ)

theorem correlate_expand (A D : Finset G) (x : G) :
    (Fintype.card G:ℂ) * correlate A (test D) x =
      ∑ χ : AddChar G ℂ, χ x * coeff A D χ := by
  simp only [correlate,Complex.ofReal_sum,mul_sum,test_expand,coeff,charSum_sq,sum_mul]
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro a _
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro b _
  apply sum_congr rfl
  intro χ _
  rw [add_sub_assoc,AddChar.map_add_eq_mul,mul_assoc]

theorem coeff_sum (A D : Finset G) :
    ∑ χ : AddChar G ℂ, ‖coeff A D χ‖ ≤
      (Fintype.card G:ℝ) * A.card * Fintype.card G := by
  rw [← charSum_energy,sum_mul]
  apply sum_le_sum
  intro χ _
  rw [coeff,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),
    Complex.norm_conj]
  exact mul_le_mul_of_nonneg_left ((charSum_le D χ).trans
    (Nat.cast_le.mpr (card_le_univ _))) (sq_nonneg _)

end Erdos89.Additive
