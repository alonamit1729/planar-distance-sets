module
public import Application.PrimeBudget
public import Application.DenominatorSize
import Application.PrimeTailScale
import Reusable.NumberTheory.PrimeSupport
import Reusable.NumberTheory.PrimeMultiplicity
import Reusable.Combinatorics.ReciprocalSquares
import Mathlib.LinearAlgebra.Dimension.Localization

/-! # A prime list independent of all motion labels -/
@[expose] public noncomputable section
open Real Finset IsDedekindDomain FractionalIdeal
open scoped ComplexConjugate nonZeroDivisors
open Classical
namespace PriceEntropy

variable {R ι Y : Type*} [CommRing R] [IsDedekindDomain R] [Module.Finite ℤ R]
  {K : Subfield ℂ} [Algebra R K] [IsFractionRing R K]
  {I : FractionalIdeal R⁰ K} {T : ℝ}

namespace PrimePairs
variable (P : PrimePairs I T ι)

variable {κ : Type*} [Fintype ι] [Fintype κ] {v : κ → HeightOneSpectrum R}

/-- Extend the test list by distinct primes covering all norms up to
exp(2L). Only a first-moment estimate is needed on this enlarged list. -/
structure PrimeCover (v : κ → HeightOneSpectrum R) (L : ℝ) : Prop where
  inj : Function.Injective (P.pairPrime v)
  covers : ∀ w : HeightOneSpectrum R, (w.asIdeal.absNorm:ℝ) ≤ exp (2*L) →
    w ∈ Set.range (P.pairPrime v)
  degreeOne : ∀ i c, (P.side c i).asIdeal.absNorm = P.p i
  large : ∀ i, exp (T^1000) < (P.p i:ℝ)
  first : (∑ j, P.reciprocal v j) ≤ log L + T^3/2

open Module
variable [Module.Free ℤ R] [Module.Finite ℚ K] [Fintype Y]
variable {x : Y → ℂ} {z : Y → K} {A B : ℂ} {ρ : (K →ₐ[ℚ] ℂ) → ℝ}

/-- The numerical norm cutoff covers every prime in every actual
denominator, including those of the reversing orientation. -/
theorem covers_of_size (h : Placement I T x z A B) (hρ : ∀ σ, 0 < ρ σ)
    (hpt : ∀ i, ∀ σ : K →ₐ[ℚ] ℂ, ‖σ (z i)‖ ≤ ρ σ)
    (hv : (∏ σ, ρ σ) ≤ (Fintype.card Y:ℝ) * exp T * (I.absNorm:ℝ))
    (hT : 100 ≤ T) (hd : (finrank ℚ K:ℝ) ≤ (log T)^3)
    (hn : 2 ≤ (Fintype.card Y:ℝ))
    (hs : T^(100000000:ℕ) ≤ (log (2*(Fintype.card Y:ℝ)))^(1/1000:ℝ))
    (hp : P.PrimeCover v (log (2*(Fintype.card Y:ℝ)))) (b : Bool) :
    P.Covers x A b v := by
  refine ⟨hp.inj, ?_⟩
  intro a ha w hw
  by_contra he
  have hj := denominatorPart_ne_zero (div_ne_zero
    (mul_ne_zero (spanSingleton_ne_zero_iff.mpr (P.slope_ne h b ha)) (P.inputIdeal_ne b))
    P.nonzero)
  exact hw (hp.covers w ((absNorm_prime_le _ hj (denominatorPart_le_one _) w he).trans
    (P.denom_size h hρ hpt hv hT hd hn hs b ha)))

omit [Module.Finite ℚ K] in
/-- The reciprocal squares of all primes and the stronger tail on tested
primes follow by telescoping with multiplicity at most the degree. -/
theorem budget_of_cover {L : ℝ} (hT : 10000 ≤ T) (hd : (finrank ℚ K:ℝ) ≤ (log T)^3)
    (hp : P.PrimeCover v L) : P.Budget v L := by
  let m := fun j => (P.pairPrime v j).asIdeal.absNorm
  have hf (n : ℕ) : (univ.filter fun j => m j = n).card ≤ finrank ℚ K := by
    rw [IsFractionRing.finrank_eq ℤ ℚ R K]
    exact card_prime_norm_le _ hp.inj n
  obtain ⟨h₁,h₂,h₃⟩ := prime_tail_scale hT hd
  refine ⟨hp.degreeOne,hp.first,?_,?_⟩
  · have hm (j) (_ : j ∈ univ) : (1:ℝ) + 1 ≤ (m j:ℝ) := by
      have : Ring.HasFiniteQuotients R := .of_module_finite ℤ R
      have hn : 1 < m j := Nat.one_lt_iff_ne_zero_and_ne_one.mpr
        ⟨Ideal.absNorm_eq_zero_iff.not.mpr (P.pairPrime v j).ne_bot,
         Ideal.absNorm_eq_one_iff.not.mpr (P.pairPrime v j).isPrime.ne_top⟩
      exact_mod_cast (show 1 + 1 ≤ m j from hn)
    have hs := sum_recip_squares_le univ m hf le_rfl hm
    rw [_root_.div_one] at hs
    exact (mul_le_mul_of_nonneg_left hs (by norm_num : (0:ℝ) ≤ 100)).trans h₁
  · let s := univ.filter (fun j : (ι × Bool) ⊕ κ => P.pairCost j ≠ 0)
    have hm (j) (hj : j ∈ s) :
        exp (T^7) + 1 ≤ (m j:ℝ) ∧ P.pairCost j = (1:ℝ)/m j := by
      rcases j with ⟨i,c⟩ | j
      · change exp (T^7) + 1 ≤ ((P.side c i).asIdeal.absNorm:ℝ) ∧
          1/(P.p i:ℝ) = 1/((P.side c i).asIdeal.absNorm:ℝ)
        rw [hp.degreeOne]
        exact ⟨h₃.trans (hp.large i).le,rfl⟩
      · exact ((mem_filter.mp hj).2 rfl).elim
    have ht := sum_recip_squares_le s m hf
      (one_le_exp (pow_nonneg (by linarith only [hT] : 0 ≤ T) 7)) (fun j hj => (hm j hj).1)
    have hh : (∑ j : (ι × Bool) ⊕ κ, P.pairCost j ^ 2) =
        ∑ j ∈ s, ((1:ℝ) / m j)^2 := by
      rw [← sum_subset (subset_univ s) (f := fun j => (P.pairCost j)^2) (by
        intro j hj hjs
        have he : P.pairCost j = 0 := by
          by_contra h
          exact hjs (mem_filter.mpr ⟨hj,h⟩)
        rw [he, zero_pow (by decide : 2 ≠ 0)])]
      exact sum_congr rfl fun j hj => by rw [(hm j hj).2]
    rw [hh]
    exact (mul_le_mul_of_nonneg_left ht (by norm_num : (0:ℝ) ≤ 100)).trans
      ((mul_div_assoc _ _ _).symm.le.trans h₂)

end PrimePairs
end PriceEntropy
