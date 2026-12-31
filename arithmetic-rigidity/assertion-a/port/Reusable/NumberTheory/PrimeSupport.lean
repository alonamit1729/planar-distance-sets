module

public import Mathlib.Basic.Real.Basic
public import Mathlib.RingTheory.DedekindDomain.Factorization
public import Mathlib.RingTheory.FractionalIdeal.Norm

/-!
# An absolute norm bound on prime support

A nonzero fractional ideal contained in the unit ideal is integral. Each prime
in its support therefore has norm dividing the positive norm of that ideal.
-/

public section

open scoped nonZeroDivisors
open IsDedekindDomain

namespace FractionalIdeal

/-- A prime occurring in a nonzero integral ideal has norm at most that of
the ideal. The bound uses the real casts of the two absolute norms. -/
theorem absNorm_prime_le {R K : Type*} [CommRing R] [IsDedekindDomain R]
    [Module.Free ℤ R] [Module.Finite ℤ R] [Field K] [Algebra R K] [IsFractionRing R K]
    (B : FractionalIdeal R⁰ K) (hB : B ≠ 0) (hint : B ≤ 1)
    (v : HeightOneSpectrum R) (he : count K v B ≠ 0) :
    (v.asIdeal.absNorm : ℝ) ≤ (B.absNorm : ℝ) := by
  classical
  obtain ⟨A, rfl⟩ := le_one_iff_exists_coeIdeal.mp hint
  have hA : A ≠ 0 := coeIdeal_ne_zero.mp hB
  rw [count_coeIdeal K v hA, Ne, Int.natCast_eq_zero] at he
  have hd : v.asIdeal ∣ A := (Associates.count_ne_zero_iff_dvd hA v.irreducible).mp he
  have hn : A.absNorm ≠ 0 := by
    have h := absNorm_eq_zero_iff.not.mpr hB
    rwa [coeIdeal_absNorm, Nat.cast_eq_zero] at h
  rw [coeIdeal_absNorm, Rat.cast_natCast]
  exact_mod_cast Nat.le_of_dvd (Nat.pos_of_ne_zero hn) (map_dvd Ideal.absNorm hd)

end FractionalIdeal
