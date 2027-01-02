module

public import Erdos89.SpectrumControl

@[expose] public section

/-!
# A square of a product of dissociated characters

The expansion by subsets has pairwise distinct frequencies. Orthogonality
therefore evaluates the squared norm by a second product, with real,
nonnegative coefficients.
-/

noncomputable section
open Finset
open scoped Classical Pointwise

namespace Erdos89.Additive

variable {G : Type*} [AddCommGroup G] [DecidableEq G] [Fintype G]
variable {A : Finset G} {k l : ℕ} {t K : ℝ}

open scoped ComplexConjugate
variable {T D : Finset G}

omit [DecidableEq G] in
theorem eval_orth {ι : Type*} (s : Finset ι) (f : ι → AddChar G ℂ) (z : ι → ℂ)
    (hf : Set.InjOn f (↑s : Set ι)) :
    (∑ x, ‖∑ i ∈ s, z i * f i x‖^2) = (Fintype.card G:ℝ) * ∑ i ∈ s, ‖z i‖^2 := by
  have hh (i : ι) (hi : i ∈ s) :
      (∑ j ∈ s, ∑ x, z i * f i x * conj (z j * f j x)) =
        (Fintype.card G:ℂ) * (‖z i‖^2:ℝ) := by
    rw [sum_eq_single_of_mem i hi]
    · have he (x : G) : z i * f i x * conj (z i * f i x) = (↑(‖z i‖^2) : ℂ) := by
        rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,norm_mul,AddChar.norm_apply,mul_one]
      rw [sum_congr rfl (fun x _ => he x),sum_const,card_univ,nsmul_eq_mul]
    · intro j hj hji
      have hz : f i / f j ≠ 1 := div_ne_one.mpr fun e => hji (hf hj hi e.symm)
      have he (x : G) :
          z i * f i x * conj (z j * f j x) = (z i * conj (z j)) * (f i / f j) x := by
        rw [map_mul,AddChar.div_apply,AddChar.map_neg_eq_conj]
        ring
      rw [sum_congr rfl (fun x _ => he x),← mul_sum,AddChar.sum_eq_zero_of_ne_one hz,mul_zero]
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum,Complex.ofReal_mul,Complex.ofReal_sum,Complex.ofReal_natCast,mul_sum]
  conv_lhs =>
    arg 2
    ext x
    rw [← Complex.normSq_eq_norm_sq,← Complex.mul_conj,map_sum,sum_mul]
    simp only [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro i hi
  rw [sum_comm,hh i hi]

def riesz (S : Finset (AddChar G ℂ)) (z : AddChar G ℂ → ℂ) (x : G) :=
  ∏ χ ∈ S, (1 + z χ * χ x)

omit [DecidableEq G] in
theorem riesz_energy {S : Finset (AddChar G ℂ)} (z : AddChar G ℂ → ℂ)
    (hs : MulDissociated (↑S : Set (AddChar G ℂ))) :
    ∑ x, ‖riesz S z x‖^2 = (Fintype.card G:ℝ) * ∏ χ ∈ S, (1+‖z χ‖^2) := by
  have h : Set.InjOn (fun t : Finset (AddChar G ℂ) => ∏ χ ∈ t, χ) (↑S.powerset) := by
    intro x hx y hy he
    exact hs (show (↑x : Set (AddChar G ℂ)) ⊆ S from mem_powerset.mp hx)
      (show (↑y : Set (AddChar G ℂ)) ⊆ S from mem_powerset.mp hy) he
  have e := eval_orth S.powerset _ (fun t => ∏ χ ∈ t, z χ) h
  simp only [riesz,prod_one_add,prod_mul_distrib]
  simpa only [AddChar.prod_apply,norm_prod,prod_pow] using e

end Erdos89.Additive
