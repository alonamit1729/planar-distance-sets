module

public import Reusable.NumberTheory.LocalOrder

/-!
# Denominator ideals and intersections in a Dedekind domain

For a nonzero fractional ideal `J`, the integral ideal `1 ⊓ J⁻¹` has precisely
the negative part of the exponent vector of `J`. Multiplication by it clears the
denominators of `J` and gives the numerator, coprime to it.

To compute exponents of intersections, first divide two ideals by their sum.
The resulting integral ideals have sum one, so at each prime at least one has
exponent zero.
-/

public section

open scoped nonZeroDivisors
open IsDedekindDomain

namespace FractionalIdeal

variable {R K : Type*} [CommRing R] [IsDedekindDomain R] [Field K] [Algebra R K]
  [IsFractionRing R K] (v : HeightOneSpectrum R) {I J : FractionalIdeal R⁰ K}

private theorem le_asIdeal_of_count_ne_zero (hI : I ≤ 1) (h : count K v I ≠ 0) :
    I ≤ (v.asIdeal : FractionalIdeal R⁰ K) := by
  classical
  obtain ⟨A, rfl⟩ := le_one_iff_exists_coeIdeal.mp hI
  have hA : A ≠ 0 := by
    rintro rfl
    exact h (by rw [Ideal.zero_eq_bot, coeIdeal_bot, count_zero])
  rw [count_coeIdeal K v hA, Ne, Int.natCast_eq_zero] at h
  exact (coeIdeal_le_coeIdeal K).mpr
    (Ideal.dvd_iff_le.mp ((Associates.count_ne_zero_iff_dvd hA v.irreducible).mp h))

/-- The exponent of a prime in the sum of two nonzero fractional ideals is the
minimum of its exponents. -/
theorem count_sup (hI : I ≠ 0) (hJ : J ≠ 0) :
    count K v (I ⊔ J) = min (count K v I) (count K v J) := by
  have h : I ⊔ J ≠ 0 := fun he => hI (le_zero_iff.mp (le_sup_left.trans he.le))
  have hsum : I / (I ⊔ J) ⊔ J / (I ⊔ J) = 1 := by
    rw [sup_eq_add, div_eq_mul_inv, div_eq_mul_inv, ← add_mul, ← sup_eq_add,
      mul_inv_cancel₀ h]
  refine (le_min (count_mono K v hI le_sup_left) (count_mono K v hJ le_sup_right)).eq_or_lt
    |>.resolve_right ?_
  intro hlt
  obtain ⟨hi, hj⟩ := lt_min_iff.mp hlt
  have hle : (1 : FractionalIdeal R⁰ K) ≤ v.asIdeal := by
    have hi' := le_asIdeal_of_count_ne_zero v (le_sup_left.trans hsum.le)
      (by rw [count_div v hI h]; exact (sub_pos.mpr hi).ne')
    have hj' := le_asIdeal_of_count_ne_zero v (le_sup_right.trans hsum.le)
      (by rw [count_div v hJ h]; exact (sub_pos.mpr hj).ne')
    exact hsum.ge.trans (sup_le hi' hj')
  have hc := count_mono K v one_ne_zero hle
  rw [count_self, count_one] at hc
  exact (not_le_of_gt Int.zero_lt_one) hc

/-- The exponent of a prime in an intersection of nonzero fractional ideals is
the maximum of its exponents. -/
theorem count_inf (hI : I ≠ 0) (hJ : J ≠ 0) :
    count K v (I ⊓ J) = max (count K v I) (count K v J) := by
  have h : (I ⊓ J) * (I ⊔ J) ≠ 0 := by rw [sup_mul_inf]; exact mul_ne_zero hI hJ
  have he := congrArg (count K v) (sup_mul_inf I J)
  rw [count_mul K v (left_ne_zero_of_mul h) (right_ne_zero_of_mul h),
    count_mul K v hI hJ, count_sup v hI hJ] at he
  exact add_right_cancel (he.trans (max_add_min _ _).symm)

/-- The integral denominator of a fractional ideal, defined to be zero at zero. -/
@[expose] noncomputable def denominatorPart (J : FractionalIdeal R⁰ K) : FractionalIdeal R⁰ K :=
  1 ⊓ J⁻¹

/-- The denominator is integral. -/
theorem denominatorPart_le_one (J : FractionalIdeal R⁰ K) : denominatorPart J ≤ 1 :=
  inf_le_left

/-- Exponents in the denominator ideal are the negative parts of the original exponents. -/
theorem count_denominatorPart (hJ : J ≠ 0) :
    count K v (denominatorPart J) = max 0 (-count K v J) := by
  rw [denominatorPart, count_inf v one_ne_zero (inv_ne_zero hJ), count_one, count_inv]

/-- Clearing denominators gives the numerator ideal. -/
theorem mul_denominatorPart (hJ : J ≠ 0) :
    J * denominatorPart J = J ⊓ 1 := by
  rw [denominatorPart, mul_inf, mul_one, mul_inv_cancel₀ hJ]

/-- The numerator and denominator have sum one. -/
theorem denominatorPart_sup_mul (hJ : J ≠ 0) :
    denominatorPart J ⊔ J * denominatorPart J = 1 := by
  calc
    _ = (J ⊔ 1) * denominatorPart J := by
      rw [sup_comm, sup_eq_add, sup_eq_add, add_mul, one_mul]
    _ = 1 := by
      apply mul_left_cancel₀ hJ
      rw [mul_left_comm, mul_denominatorPart hJ, mul_comm (J ⊔ 1), sup_mul_inf]

/-- The denominator of a nonzero fractional ideal is nonzero. -/
theorem denominatorPart_ne_zero (hJ : J ≠ 0) : denominatorPart J ≠ 0 := by
  have he := denominatorPart_sup_mul hJ
  intro h
  rw [h, mul_zero, sup_idem] at he
  exact zero_ne_one he

/-- The intersection of an ideal with an inverse multiple of another ideal
is given by the denominator of the relative multiplier. -/
theorem inf_inv_mul_eq_mul_denominatorPart (hI : I ≠ 0) (U J : FractionalIdeal R⁰ K) :
    I ⊓ U⁻¹ * J = I * denominatorPart (U * I / J) := by
  rw [denominatorPart, mul_inf, mul_one, inv_div, div_mul_eq_div_div, mul_div_cancel₀ _ hI,
    inv_mul_eq_div]

/-- If multiplication by a nonzero scalar takes one difference to a second, then
clearing the four denominators of their endpoints puts the first difference in
the intersection described by the denominator of the relative multiplier. -/
theorem sub_mem_mul_denominatorPart_of_clear {x x' y y' u : K} {r r' s s' : R}
    (hI : I ≠ 0) (hu : u ≠ 0)
    (hx : algebraMap R K r * x ∈ I) (hx' : algebraMap R K r' * x' ∈ I)
    (hy : algebraMap R K s * y ∈ J) (hy' : algebraMap R K s' * y' ∈ J)
    (he : u * (x - x') = y - y') :
    algebraMap R K (r * r' * (s * s')) * (x - x') ∈
      I * denominatorPart (spanSingleton R⁰ u * I / J) := by
  rw [← inf_inv_mul_eq_mul_denominatorPart hI, spanSingleton_inv]
  refine ⟨?_, mem_singleton_mul.mpr ⟨u * _, ?_, (inv_mul_cancel_left₀ hu _).symm⟩⟩
  · rw [map_mul, mul_comm (algebraMap R K (r * r')), mul_assoc, ← Algebra.smul_def]
    exact (I : Submodule R K).smul_mem _ (sub_mem_of_clear hx hx')
  · rw [map_mul, mul_assoc, mul_left_comm u, mul_left_comm u, he, ← Algebra.smul_def]
    exact (J : Submodule R K).smul_mem _ (sub_mem_of_clear hy hy')

end FractionalIdeal
