module
public import Application.MarkedFactors
public import Application.VolumeIdentity
public import Application.RatioRigidity
public import Reusable.NumberTheory.FinitePrimeExponents
import Mathlib.Tactic.Ring

/-! # Exact local factors after grouping multipliers in Price §28.5 -/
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

open Module
variable [Module.Free ℤ R] [Fintype ι] [Module.Finite ℚ K] [Fintype Y]
variable {x : Y → ℂ} {z : Y → K} {A B : ℂ} {ρ : (K →ₐ[ℚ] ℂ) → ℝ}

variable {κ : Type*} [Fintype κ] {v : κ → HeightOneSpectrum R}

/-- The support need only include the primes actually occurring, and both
sides of all tests. Each prime ideal appears just once. -/
structure Covers (x : Y → ℂ) (A : ℂ) (b : Bool) (v : κ → HeightOneSpectrum R) : Prop where
  inj : Function.Injective (P.pairPrime v)
  outside : ∀ a ∈ orientLabels x b, ∀ w : HeightOneSpectrum R,
    w ∉ Set.range (P.pairPrime v) → count K w (denominatorPart (P.ratio A b a)) = 0

/-- The reciprocal prime ideal norm, including at untested places. -/
def reciprocal (v : κ → HeightOneSpectrum R) (j : (ι × Bool) ⊕ κ) : ℝ :=
  1 / ((P.pairPrime v j).asIdeal.absNorm:ℝ)

/-- The product of geometric factors with one mark per positive exponent. -/
def idealProduct (v : κ → HeightOneSpectrum R) (α : ℝ) (A : ℂ) (b : Bool) (u : ℂ) :=
  ∏ j, if P.exponents v A b u j = 0 then (1:ℝ)
    else P.pairFactor α j * P.reciprocal v j ^ P.exponents v A b u j

/-- Geometric loss at infinity from intersecting the two boxes. -/
def heightWeight (ρ : (K →ₐ[ℚ] ℂ) → ℝ) (A : ℂ) (b : Bool) (u : ℂ) :=
  exp (-(∑ σ : K →ₐ[ℚ] ℂ,
    max (log (‖σ (fieldSlope K A b (u,0))‖ * (ρ (P.inputEmbedding b σ) / ρ σ))) 0))

/-- Capacity cost before summing over distinct multipliers. -/
def capacityFactor (I : FractionalIdeal R⁰ K) (ρ : (K →ₐ[ℚ] ℂ) → ℝ) (T : ℝ) :=
  exp ((finrank ℚ K:ℝ) * (8*T+4)) * ((∏ σ, ρ σ)/(I.absNorm:ℝ))

/-- Use either the unweighted or the marked exceptional sum. -/
def markPower (A : ℂ) (b : Bool) (α : ℝ) (u : ℂ) :=
  α ^ (univ.filter fun i => P.shift A b (u,0) i ≠ 0).card

omit [Module.Free ℤ R] [Module.Finite ℚ K] [Fintype ι] [Fintype κ] in
private theorem denom_ne (h : Placement I T x z A B) (b : Bool)
    {a : ℂ × ℂ} (ha : a ∈ orientLabels x b) :
    denominatorPart (P.ratio A b a) ≠ 0 :=
  denominatorPart_ne_zero (div_ne_zero
    (mul_ne_zero (spanSingleton_ne_zero_iff.mpr (P.slope_ne h b ha)) (P.inputIdeal_ne b))
    P.nonzero)

omit [Module.Free ℤ R] [Module.Finite ℚ K] [Fintype ι] [Fintype κ] in
/-- An exponent vector determines the multiplier up to a unit. -/
theorem principal_eq (h : Placement I T x z A B) (b : Bool)
    (hc : P.Covers x A b v) {a a' : ℂ × ℂ}
    (ha : a ∈ orientLabels x b) (ha' : a' ∈ orientLabels x b)
    (he : P.exponents v A b a.1 = P.exponents v A b a'.1) :
    spanSingleton R⁰ (fieldSlope K A b a) = spanSingleton R⁰ (fieldSlope K A b a') := by
  exact P.spanSingleton_fieldSlope_eq_of_denominatorPart_eq h b ha ha'
    (eq_of_count_toNat (P.pairPrime v) _ (P.denom_ne h b ha) (denominatorPart_le_one _)
      (hc.outside a ha) _ (P.denom_ne h b ha') (denominatorPart_le_one _)
      (hc.outside a' ha') he)

omit [Module.Finite ℚ K] in
/-- Exact factorization including arbitrary powers of prime ideals. -/
theorem ideal_product (h : Placement I T x z A B) (b : Bool)
    (hc : P.Covers x A b v) {a : ℂ × ℂ}
    (ha : a ∈ orientLabels x b) (α : ℝ) :
    P.idealProduct v α A b a.1 =
      P.markPower A b α a.1 * exp (10*P.markMass A b a.1) /
        ((denominatorPart (P.ratio A b a)).absNorm:ℝ) := by
  have hq := absNorm_eq_prod_count (P.pairPrime v) hc.inj _ (P.denom_ne h b ha)
    (denominatorPart_le_one _) (hc.outside a ha)
  rw [hq, markPower, ← (P.marked_factors h b ha v α).1, ← prod_div_distrib]
  refine prod_congr rfl fun j _ => ?_
  change (if P.exponents v A b a.1 j = 0 then (1:ℝ)
    else P.pairFactor α j * P.reciprocal v j ^ P.exponents v A b a.1 j) =
    (if P.exponents v A b a.1 j = 0 then (1:ℝ) else P.pairFactor α j) /
      ((P.pairPrime v j).asIdeal.absNorm:ℝ) ^ P.exponents v A b a.1 j
  by_cases he : P.exponents v A b a.1 j = 0
  · simp [he]
  · simp [he, reciprocal, div_eq_mul_inv]

/-- Rewriting the contribution of a slope as an archimedean factor and a
designated-prime product, with equality before enlargement of the index set. -/
theorem charge_eq (h : Placement I T x z A B) (hρ : ∀ σ, 0 < ρ σ)
    (hpt : ∀ i, ∀ σ : K →ₐ[ℚ] ℂ, ‖σ (z i)‖ ≤ ρ σ)
    (b : Bool) (hc : P.Covers x A b v) {a : ℂ × ℂ}
    (ha : a ∈ orientLabels x b) (α : ℝ) :
    P.markPower A b α a.1 * P.charge ρ A b a.1 =
      capacityFactor I ρ T * (P.heightWeight ρ A b a.1 *
        (P.idealProduct v α A b a.1 *
          (exp (-(T^10)/2) + ∑ j with P.exponents v A b a.1 j ≠ 0, P.pairCost j))) := by
  dsimp only [charge]
  rw [P.ideal_product h b hc ha α, (P.marked_factors h b ha v α).2,
    max_eq_left (P.volume_bound h hρ hpt b ha).1.le, P.volume_identity h hρ b ha]
  have hw : P.heightWeight ρ A b a.1 = exp (-(∑ σ : K →ₐ[ℚ] ℂ,
      max (log (‖σ (fieldSlope K A b a)‖ * ρ (P.inputEmbedding b σ) / ρ σ)) 0)) := by
    unfold heightWeight
    congr 2
    exact sum_congr rfl fun σ _ => by rw [← mul_div_assoc]; rfl
  rw [hw, capacityFactor]
  ring

end PrimePairs
end PriceEntropy
