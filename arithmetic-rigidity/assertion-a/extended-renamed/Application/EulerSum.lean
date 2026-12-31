module
public import Application.UnitMass
import Reusable.Combinatorics.GroupedExponentProduct
import Mathlib.Tactic.Positivity

/-! # A finite Euler bound including the marked-prime error term -/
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

/-- Geometric tail at a single prime, with the charge applied only once. -/
def geom (v : κ → HeightOneSpectrum R) (α : ℝ) (j : (ι × Bool) ⊕ κ) :=
  P.pairFactor α j * P.reciprocal v j / (1 - P.reciprocal v j)

/-- Euler product over the finite covering list. -/
def eulerProd (v : κ → HeightOneSpectrum R) (α : ℝ) :=
  ∏ j, (1 + P.geom v α j)

/-- Cost of designating one prime in the support of the ideal. -/
def designated (v : κ → HeightOneSpectrum R) (α : ℝ) :=
  ∑ j, P.pairCost j * P.pairFactor α j * P.reciprocal v j / (1 - P.reciprocal v j)

omit [Fintype ι] [Module.Free ℤ R] [Module.Finite ℚ K] [Fintype κ] in
theorem pairFactor_nonneg {α : ℝ} (hα : 0 ≤ α) (j : (ι × Bool) ⊕ κ) :
    0 ≤ P.pairFactor α j := by
  cases j
  · exact mul_nonneg hα (exp_pos _).le
  · exact zero_le_one

omit [Fintype ι] [Module.Free ℤ R] [Module.Finite ℚ K] [Fintype κ] in
theorem pairCost_nonneg (j : (ι × Bool) ⊕ κ) : 0 ≤ P.pairCost j := by
  cases j
  · exact div_nonneg zero_le_one (Nat.cast_nonneg _)
  · exact le_rfl

/-- For the two weights in (28.9) take α equal to one and one quarter.
The same estimate holds for any nonnegative marking parameter. -/
theorem slope_euler (h : Placement I T x z A B) (hρ : ∀ σ, 0 < ρ σ)
    (hpt : ∀ i, ∀ σ : K →ₐ[ℚ] ℂ, ‖σ (z i)‖ ≤ ρ σ)
    (b : Bool) (hc : P.Covers x A b v) {α : ℝ} (hα : 0 ≤ α) :
    ∑ u ∈ (orientLabels x b).image Prod.fst, P.markPower A b α u * P.charge ρ A b u ≤
      capacityFactor I ρ T * (360 ^ finrank ℚ K *
        (P.eulerProd v α * (exp (-(T^10)/2) + P.designated v α))) := by
  have hi : 0 ≤ (I.absNorm:ℝ) := by exact_mod_cast absNorm_nonneg I
  have hf : 0 ≤ capacityFactor I ρ T :=
    mul_nonneg (exp_pos _).le (div_nonneg (prod_nonneg fun σ _ => (hρ σ).le) hi)
  have he := sum_grouped_exponent_product_mul_le ((orientLabels x b).image Prod.fst)
    (P.exponents v A b) (P.pairFactor α) (P.reciprocal v) P.pairCost
    (exp (-(T^10)/2)) (P.heightWeight ρ A b) (360 ^ finrank ℚ K)
    (P.unit_mass h hρ b hc) (by positivity) (P.pairFactor_nonneg hα)
    (fun _ => div_nonneg zero_le_one (Nat.cast_nonneg _))
    (fun j => recip_absNorm_lt_one (P.pairPrime v j)) P.pairCost_nonneg (exp_pos _).le
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left he hf)
  rw [mul_sum]
  apply sum_congr rfl
  intro u hu
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hu
  exact P.charge_eq h hρ hpt b hc ha α

end PrimePairs
end PriceEntropy
