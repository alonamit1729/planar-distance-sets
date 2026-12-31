module

public import Mathlib.RingTheory.DedekindDomain.Factorization

/-!
# Local orders and denominators over a Dedekind domain

The order of a nonzero field element at a height-one prime is the exponent of
that prime in its principal fractional ideal. Clearing a denominator outside the
prime preserves the order. This lets us bound the order of a difference even
when its terms have different denominators.
-/

public section

open scoped nonZeroDivisors
open IsDedekindDomain

namespace FractionalIdeal

/-- Clearing the product of two denominators puts the difference in the same ideal. -/
theorem sub_mem_of_clear {R K : Type*} [CommRing R] [CommRing K] [Algebra R K]
    {S : Submonoid R} {I : FractionalIdeal S K} {x y : K} {r s : R}
    (hx : algebraMap R K r * x ∈ I) (hy : algebraMap R K s * y ∈ I) :
    algebraMap R K (r * s) * (x - y) ∈ I := by
  rw [map_mul, mul_sub, mul_assoc _ _ y, mul_comm (algebraMap R K r), mul_assoc,
    ← Algebra.smul_def s, ← Algebra.smul_def r (algebraMap R K s * y)]
  exact (I : Submodule R K).sub_mem ((I : Submodule R K).smul_mem s hx)
    ((I : Submodule R K).smul_mem r hy)

variable {R K : Type*} [CommRing R] [IsDedekindDomain R] [Field K] [Algebra R K]
  [IsFractionRing R K] (v : HeightOneSpectrum R)

/-- The order at `v` of an element of the fraction field. As for `count`, its value
at zero is zero. -/
@[expose] noncomputable def localOrder (x : K) : ℤ :=
  count K v (spanSingleton R⁰ x)

/-- Division of nonzero fractional ideals subtracts their exponents. -/
theorem count_div {I J : FractionalIdeal R⁰ K} (hI : I ≠ 0) (hJ : J ≠ 0) :
    count K v (I / J) = count K v I - count K v J := by
  rw [div_eq_mul_inv, count_mul K v hI (inv_ne_zero hJ), count_inv, sub_eq_add_neg]

/-- The local order is additive on products of nonzero elements. -/
theorem localOrder_mul {x y : K} (hx : x ≠ 0) (hy : y ≠ 0) :
    localOrder v (x * y) = localOrder v x + localOrder v y := by
  unfold localOrder
  rw [map_mul, count_mul K v (spanSingleton_ne_zero_iff.mpr hx)
    (spanSingleton_ne_zero_iff.mpr hy)]

/-- The local order of a quotient of nonzero elements is the difference of their orders. -/
theorem localOrder_div {x y : K} (hx : x ≠ 0) (hy : y ≠ 0) :
    localOrder v (x / y) = localOrder v x - localOrder v y := by
  unfold localOrder
  rw [map_div₀, count_div v (spanSingleton_ne_zero_iff.mpr hx)
    (spanSingleton_ne_zero_iff.mpr hy)]

/-- A nonzero element of the base ring has order zero precisely away from its prime divisors. -/
theorem localOrder_algebraMap_eq_zero_iff {r : R} (hr : r ≠ 0) :
    localOrder v (algebraMap R K r) = 0 ↔ r ∉ v.asIdeal := by
  classical
  have h : (Ideal.span {r} : Ideal R) ≠ 0 := by
    rwa [Ne, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot]
  rw [localOrder, ← coeIdeal_span_singleton, count_coeIdeal K v h, Int.natCast_eq_zero,
    ← not_ne_iff, Associates.count_ne_zero_iff_dvd h v.irreducible, Ideal.dvd_iff_le,
    Ideal.span_singleton_le_iff_mem]

/-- Membership in a fractional ideal after clearing a denominator outside `v`
gives a lower bound for the local order. -/
theorem localOrder_ge_of_clear {I : FractionalIdeal R⁰ K} {x : K} {r : R}
    (hr : r ∉ v.asIdeal) (hx : algebraMap R K r * x ∈ I) (hne : x ≠ 0) :
    count K v I ≤ localOrder v x := by
  have hr₀ : r ≠ 0 := fun h => hr (h.symm ▸ v.asIdeal.zero_mem)
  have hr' := (map_ne_zero_iff (algebraMap R K) (IsFractionRing.injective R K)).mpr hr₀
  have h : count K v I ≤ localOrder v (algebraMap R K r * x) :=
    count_mono K v (spanSingleton_ne_zero_iff.mpr (mul_ne_zero hr' hne))
      (spanSingleton_le_iff_mem.mpr hx)
  rwa [localOrder_mul v hr' hne, (localOrder_algebraMap_eq_zero_iff v hr₀).mpr hr, zero_add] at h

/-- Two unrelated denominators outside `v` suffice for the local order bound on a
nonzero difference. Either individual element may vanish. -/
theorem localOrder_sub_ge_of_clear {I : FractionalIdeal R⁰ K} {x y : K} {r s : R}
    (hr : r ∉ v.asIdeal) (hs : s ∉ v.asIdeal) (hx : algebraMap R K r * x ∈ I)
    (hy : algebraMap R K s * y ∈ I) (hne : x ≠ y) :
    count K v I ≤ localOrder v (x - y) := by
  have hrs : r * s ∉ v.asIdeal :=
    mt v.isPrime.mul_mem_iff_mem_or_mem.mp (not_or.mpr ⟨hr, hs⟩)
  apply localOrder_ge_of_clear v hrs _ (sub_ne_zero.mpr hne)
  exact sub_mem_of_clear hx hy

end FractionalIdeal
