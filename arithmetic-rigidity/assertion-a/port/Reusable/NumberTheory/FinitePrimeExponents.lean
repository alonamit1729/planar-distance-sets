module

public import Mathlib.Basic.Real.Basic
public import Mathlib.RingTheory.DedekindDomain.Factorization
public import Mathlib.RingTheory.FractionalIdeal.Norm

/-!
# Recording integral ideals by their prime exponents

If a nonzero integral fractional ideal is supported on a specified family
of height-one primes, its natural exponents on that family determine it.
For a finite family without repetitions these exponents also give its norm.
-/

public section

open scoped nonZeroDivisors
open IsDedekindDomain Finset

namespace FractionalIdeal

variable {R K J : Type*} [CommRing R] [IsDedekindDomain R]
  [Field K] [Algebra R K] [IsFractionRing R K]

private theorem count_toNat_of_le_one (w : HeightOneSpectrum R)
    {B : FractionalIdeal R⁰ K} (hB : B ≠ 0) (hB' : B ≤ 1) :
    ((count K w B).toNat : ℤ) = count K w B := by
  have h := count_mono K w hB hB'
  rw [count_one] at h
  exact Int.toNat_of_nonneg h

/-- The natural exponents determine a nonzero integral ideal on any family
containing its prime support. Repeated indices are allowed. -/
theorem eq_of_count_toNat (v : J → HeightOneSpectrum R)
    (B : FractionalIdeal R⁰ K) (hB : B ≠ 0) (hB' : B ≤ 1)
    (hs : ∀ w : HeightOneSpectrum R, w ∉ Set.range v → count K w B = 0)
    (C : FractionalIdeal R⁰ K) (hC : C ≠ 0) (hC' : C ≤ 1)
    (hs' : ∀ w : HeightOneSpectrum R, w ∉ Set.range v → count K w C = 0)
    (he : (fun j => (count K (v j) B).toNat) = (fun j => (count K (v j) C).toNat)) :
    B = C := by
  rw [← finprod_heightOneSpectrum_factorization' K hB,
    ← finprod_heightOneSpectrum_factorization' K hC]
  apply finprod_congr
  intro w
  apply congrArg fun n : ℤ => (w.asIdeal : FractionalIdeal R⁰ K) ^ n
  by_cases hw : w ∈ Set.range v
  · obtain ⟨j, rfl⟩ := hw
    rw [← count_toNat_of_le_one (v j) hB hB', ← count_toNat_of_le_one (v j) hC hC']
    exact congrArg Nat.cast (congrFun he j)
  · rw [hs w hw, hs' w hw]

/-- A nonzero integral ideal supported on finitely many distinct primes has
absolute norm equal to the product of their norms with the recorded exponents. -/
theorem absNorm_eq_prod_count [Module.Free ℤ R] [Module.Finite ℤ R] [Fintype J]
    (v : J → HeightOneSpectrum R) (hv : Function.Injective v)
    (B : FractionalIdeal R⁰ K) (hB : B ≠ 0) (hB' : B ≤ 1)
    (hs : ∀ w : HeightOneSpectrum R, w ∉ Set.range v → count K w B = 0) :
    (B.absNorm : ℝ) = ∏ j, ((v j).asIdeal.absNorm : ℝ) ^ (count K (v j) B).toNat := by
  classical
  have hf : B = ∏ j, ((v j).asIdeal : FractionalIdeal R⁰ K) ^ (count K (v j) B).toNat := by
    conv_lhs => rw [← finprod_heightOneSpectrum_factorization' K hB]
    rw [finprod_eq_finsetProd_of_mulSupport_subset _ (s := univ.image v), prod_image hv.injOn]
    · refine prod_congr rfl fun j _ => ?_
      rw [← zpow_natCast, count_toNat_of_le_one (v j) hB hB']
    · intro w hw
      by_contra he
      have hn : w ∉ Set.range v := by
        rintro ⟨j, rfl⟩
        exact he (mem_image_of_mem _ (mem_univ j))
      exact (Function.mem_mulSupport.mp hw) (by rw [hs w hn, zpow_zero])
  conv_lhs => rw [hf]
  simp only [map_prod, map_pow, coeIdeal_absNorm, Rat.cast_prod, Rat.cast_pow, Rat.cast_natCast]

/-- Every height-one prime in a Dedekind domain finite over the integers
has absolute norm strictly greater than one, hence reciprocal below one. -/
theorem recip_absNorm_lt_one [Module.Finite ℤ R] (v : HeightOneSpectrum R) :
    (1 : ℝ) / v.asIdeal.absNorm < 1 := by
  have : Ring.HasFiniteQuotients R := .of_module_finite ℤ R
  have hn : 1 < v.asIdeal.absNorm :=
    Nat.one_lt_iff_ne_zero_and_ne_one.mpr
      ⟨Ideal.absNorm_eq_zero_iff.not.mpr v.ne_bot, Ideal.absNorm_eq_one_iff.not.mpr v.isPrime.ne_top⟩
  have h : (1 : ℝ) < v.asIdeal.absNorm := by exact_mod_cast hn
  rwa [div_lt_iff₀ (zero_lt_one.trans h), one_mul]

end FractionalIdeal
