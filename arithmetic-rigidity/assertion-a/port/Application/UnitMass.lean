module
public import Application.EulerFactors
public import Application.SlopeHeight
import Reusable.Combinatorics.LogBinSum
import Reusable.NumberTheory.PrincipalBin
import Mathlib.Tactic.Positivity

/-! # Archimedean summation with a fixed vector of denominator exponents -/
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

/-- Uniform unit bound in §28.5, with an explicit single exponential in
the degree. Packing in bins uses the ideal of one generator. Separable
geometric sums over the signed log bins avoid a shell count. -/
theorem unit_mass (h : Placement I T x z A B) (hρ : ∀ σ, 0 < ρ σ)
    (b : Bool) (hc : P.Covers x A b v)
    (e : (ι × Bool) ⊕ κ → ℕ)
    (he : e ∈ ((orientLabels x b).image Prod.fst).image (P.exponents v A b)) :
    ∑ u ∈ (orientLabels x b).image Prod.fst with P.exponents v A b u = e,
      P.heightWeight ρ A b u ≤ 360 ^ finrank ℚ K := by
  obtain ⟨u,hu,rfl⟩ := mem_image.mp he
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hu
  let s := ((orientLabels x b).image Prod.fst).filter fun u =>
    P.exponents v A b u = P.exponents v A b a.1
  let f := fun u : ℂ => fieldSlope K A b (u,0)
  let r := fun σ => ρ (P.inputEmbedding b σ) / ρ σ
  let l := fun (u : ℂ) (σ : K →ₐ[ℚ] ℂ) => log (‖σ (f u)‖ * r σ)
  have hz : ∀ u ∈ s, ∑ σ, l u σ = 0 := by
    intro u hu
    obtain ⟨a',ha',rfl⟩ := mem_image.mp (mem_filter.mp hu).1
    exact P.log_sum_zero (a := a') h hρ b ha'
  have hbin (y : (K →ₐ[ℚ] ℂ) → ℤ) :
      ((s.filter fun u => (fun σ => ⌊l u σ⌋) = y).card:ℝ) ≤ 18 ^ finrank ℚ K := by
    refine card_le_of_log_bin _ f r (spanSingleton R⁰ (fieldSlope K A b a)) y
      ((P.slope_inj h b).mono ?_) ?_ (fun σ => div_pos (hρ _) (hρ _)) ?_ ?_
    · intro u hu
      exact (mem_filter.mp (mem_filter.mp hu).1).1
    · intro u hu
      obtain ⟨a',ha',rfl⟩ := mem_image.mp (mem_filter.mp (mem_filter.mp hu).1).1
      exact P.slope_ne (a := a') h b ha'
    · intro u hu
      obtain ⟨hu',hu''⟩ := mem_filter.mp (mem_filter.mp hu).1
      obtain ⟨a',ha',rfl⟩ := mem_image.mp hu'
      exact P.principal_eq (a := a') (a' := a) h b hc ha' ha hu''
    · exact fun u hu σ => congrFun (mem_filter.mp hu).2 σ
  have hr := sum_exp_neg_posPart_le s l (18 ^ finrank ℚ K) (by positivity) hz hbin
  rw [AlgHom.card, ← mul_pow, show (18:ℝ)*20 = 360 by norm_num] at hr
  exact hr

end PrimePairs
end PriceEntropy
