module
public import Reusable.Topology.OddMonomials
public import Application.WallData

/-! # Bisection in three dimensions by polynomials of controlled degree -/

public section
open MvPolynomial PriceEntropy.Wall
namespace Real

/-- A cube of side length twice the dyadic scale in exponent space gives
twice as many coefficients as the maximum number of families to bisect. -/
theorem bisect_poly (k : ℕ)
    {J : Type} [Fintype J] (hj : Fintype.card J ≤ 4 * 8 ^ k) (P : J → Finset (ℂ × ℝ)) :
    ∃ F : MvPolynomial (Fin 3) ℝ, F ≠ 0 ∧ F.totalDegree ≤ 6 * 2 ^ k ∧ ∀ j,
      2 * ((P j).filter fun p => 0 < eval (coord p) F).card ≤ (P j).card ∧
      2 * ((P j).filter fun p => eval (coord p) F < 0).card ≤ (P j).card := by
  let I := Fin 3 → Fin (2 * 2 ^ k)
  have hi : Fintype.card J < Fintype.card I := by
    unfold I
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, mul_pow,
      ← pow_mul, Nat.mul_comm k 3, pow_mul, show (2:ℕ)^3 = 8 from rfl]
    exact hj.trans_lt (Nat.mul_lt_mul_of_pos_right (by decide) (pow_pos (by decide) _))
  let e (i : I) : Fin 3 →₀ ℕ := Finsupp.equivFunOnFinite.symm fun j => (i j).val
  have he : Function.Injective e := by
    intro i i' hh
    funext j
    exact Fin.ext (congrFun (Finsupp.equivFunOnFinite.symm.injective hh) j)
  apply exists_bisect_monomials hi e he _ P coord
  intro i
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
  calc
    _ ≤ ∑ _j : Fin 3, 2 * 2 ^ k := Finset.sum_le_sum fun j _ => (i j).isLt.le
    _ = 6 * 2 ^ k := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, ← mul_assoc]
      rfl

end Real
