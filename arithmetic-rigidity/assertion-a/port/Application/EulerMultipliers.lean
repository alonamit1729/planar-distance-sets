module
public import Application.PrimeBudget
public import Application.PrimeProducts
import Application.EulerScale
import Mathlib.Tactic.Linarith

/-! # The exceptional estimates from prime-only reciprocal sums -/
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

/-- For every marking parameter between zero and one the exceptional
multiplier sum obeys the required bound with no loss in its exponential. -/
theorem multiplier_bound (h : Placement I T x z A B) (hρ : ∀ σ, 0 < ρ σ)
    (hpt : ∀ i, ∀ σ : K →ₐ[ℚ] ℂ, ‖σ (z i)‖ ≤ ρ σ)
    (hv : (∏ σ, ρ σ) ≤ (Fintype.card Y:ℝ) * exp T * (I.absNorm:ℝ))
    (hT : 100 ≤ T) (hd : (finrank ℚ K:ℝ) ≤ (log T)^3)
    (hn : 2 ≤ (Fintype.card Y:ℝ)) (b : Bool) (hc : P.Covers x A b v)
    (hb : P.Budget v (log (2*(Fintype.card Y:ℝ))))
    {α C : ℝ} (hα : 0 ≤ α) (hα' : α ≤ 1) (hC : 1 ≤ C) :
    P.MultiplierBound x ρ A b C (exp (-(1-α)*P.mass)) (P.markPower A b α) := by
  obtain ⟨he,he',hj,hj'⟩ := P.euler_estimates hT hb hα hα'
  have hi : 0 < (I.absNorm:ℝ) := by
    exact_mod_cast (absNorm_nonneg I).lt_of_ne (Ne.symm (mt absNorm_eq_zero_iff.mp P.nonzero))
  have hp := div_nonneg (prod_nonneg (s := univ) fun σ _ => (hρ σ).le) hi.le
  have hl := zero_lt_one.trans_le (one_le_log_twice hn)
  have hs := euler_scale hT (Nat.cast_nonneg _) hl hp ((div_le_iff₀ hi).mpr hv)
    hd he he' hj hj'
  refine (P.slope_euler h hρ hpt b hc hα).trans (hs.trans ?_)
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (le_mul_of_one_le_left (mul_nonneg (Nat.cast_nonneg _) hl.le) hC)
    (exp_pos _).le) (exp_pos _).le

/-- The two multiplier hypotheses of the whole-square comparison follow
from the same finite cover and prime bounds. -/
theorem multipliers (h : Placement I T x z A B) (hρ : ∀ σ, 0 < ρ σ)
    (hpt : ∀ i, ∀ σ : K →ₐ[ℚ] ℂ, ‖σ (z i)‖ ≤ ρ σ)
    (hv : (∏ σ, ρ σ) ≤ (Fintype.card Y:ℝ) * exp T * (I.absNorm:ℝ))
    (hT : 100 ≤ T) (hd : (finrank ℚ K:ℝ) ≤ (log T)^3)
    (hn : 2 ≤ (Fintype.card Y:ℝ)) (hc : ∀ b, P.Covers x A b v)
    (hb : P.Budget v (log (2*(Fintype.card Y:ℝ)))) {C : ℝ} (hC : 1 ≤ C) :
    P.Multipliers x ρ A C := by
  have hsq : 1 ≤ C^2 := by nlinarith only [hC]
  constructor
  · intro b
    have he := P.multiplier_bound h hρ hpt hv hT hd hn b (hc b) hb
      zero_le_one le_rfl hsq
    simpa only [sub_self, neg_zero, zero_mul, exp_zero, MultiplierBound, markPower, one_pow] using he
  · intro b
    have he := P.multiplier_bound h hρ hpt hv hT hd hn b (hc b) hb
      (by norm_num : (0:ℝ) ≤ 1/4) (by norm_num) hsq
    rw [show -(1-1/4)*P.mass = -3*P.mass/4 by ring] at he
    exact he

end PrimePairs
end PriceEntropy
