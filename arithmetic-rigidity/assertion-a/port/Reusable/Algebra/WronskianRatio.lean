module

public import Mathlib.RingTheory.Polynomial.Wronskian
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Tactic.Ring

/-! # A zero Wronskian over a characteristic zero field -/
public section
namespace Polynomial
variable {K : Type*} [Field K] [CharZero K]

/-- If two polynomials have zero Wronskian and the first is nonzero,
the second is a constant multiple of the first. No coprimality is needed. -/
theorem exists_eq_C_mul_of_wronskian_eq_zero {p q : K[X]} (hp : p ≠ 0)
    (hw : wronskian p q = 0) : ∃ c : K, q = C c * p := by
  classical
  let d := EuclideanDomain.gcd p q
  obtain ⟨u, hu⟩ : d ∣ p := EuclideanDomain.gcd_dvd_left p q
  obtain ⟨v, hv⟩ : d ∣ q := EuclideanDomain.gcd_dvd_right p q
  have hd : d ≠ 0 := by intro h; apply hp; rw [hu, h, zero_mul]
  have hco : IsCoprime u v := by
    refine ⟨EuclideanDomain.gcdA p q, EuclideanDomain.gcdB p q, mul_left_cancel₀ hd ?_⟩
    calc
      _ = p * EuclideanDomain.gcdA p q + q * EuclideanDomain.gcdB p q := by
        conv_rhs => lhs; lhs; rw [hu]
        conv_rhs => rhs; lhs; rw [hv]
        ring
      _ = d * 1 := by rw [mul_one]; exact (EuclideanDomain.gcd_eq_gcd_ab p q).symm
  have h0 : wronskian u v = 0 := by
    apply mul_left_cancel₀ (mul_ne_zero hd hd)
    rw [mul_zero, ← hw, hu, hv]
    simp only [wronskian, derivative_mul]
    ring
  obtain ⟨ha,hb⟩ := hco.wronskian_eq_zero_iff.mp h0
  have ha' := eq_C_of_derivative_eq_zero ha
  have hb' := eq_C_of_derivative_eq_zero hb
  have hne : u.coeff 0 ≠ 0 := by
    intro hz
    apply hp
    rw [hu, ha', hz, map_zero, mul_zero]
  refine ⟨v.coeff 0 / u.coeff 0, ?_⟩
  calc
    q = d * C (v.coeff 0 / u.coeff 0 * u.coeff 0) := by
      rw [div_mul_cancel₀ _ hne, ← hb', hv]
    _ = _ := by rw [map_mul, ← ha', hu]; ring

end Polynomial
