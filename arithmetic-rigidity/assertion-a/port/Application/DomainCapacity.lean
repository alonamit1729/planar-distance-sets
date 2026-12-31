module

public import Reusable.NumberTheory.IdealCapacity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Capacity of a motion domain in Price §28

Apply the varying-denominator packing estimate to the translated input points.
The domain ideal, embedding bounds and denominator witnesses are inputs.
-/

public section
open Finset Module Real
open scoped nonZeroDivisors
namespace PriceEntropy

/-- Price (28.7) with explicit constants. The radius at each embedding may
be chosen separately. The lower bound uses a single nonzero point of the
translated domain, the upper bound permits different denominators. -/
theorem domain_capacity {R K Y : Type*} [CommRing R] [IsDedekindDomain R]
    [Module.Free ℤ R] [Module.Finite ℤ R] [Field K] [Algebra R K] [IsFractionRing R K]
    [Algebra ℚ K] [Module.Finite ℚ K] [Fintype Y]
    (z : Y → K) (I : FractionalIdeal R⁰ K) (r : (K →ₐ[ℚ] ℂ) → ℝ) {T : ℝ}
    (hk : 2 ≤ Fintype.card Y) (hz : Function.Injective z)
    (hI : I ≠ 0) (hr : ∀ σ, 0 < r σ)
    (hden : ∀ i, ∃ m : ℕ, 0 < m ∧ (m:ℝ) ≤ exp (4*T) ∧ (m:K)*z i ∈ I)
    (hpt : ∀ i, ∀ σ : K →ₐ[ℚ] ℂ, ‖σ (z i)‖ ≤ 2*r σ) :
    let d := (finrank ℚ K:ℝ)
    let M := (∏ σ, r σ) / (I.absNorm:ℝ)
    exp (-(d*(4*T+1))) ≤ M ∧ (Fintype.card Y:ℝ) ≤ exp (d*(8*T+4))*M := by
  intro d M
  have hp := FractionalIdeal.embedding_capacity (s := univ) (B := exp (4*T)) z
    (fun σ => 2*r σ) (by rwa [card_univ]) hz.injOn hI
    (fun σ => mul_pos (by norm_num) (hr σ)) (fun i _ => hden i) (fun i _ => hpt i)
  dsimp only at hp
  rw [card_univ, prod_mul_distrib, prod_const, card_univ, AlgHom.card, mul_div_assoc] at hp
  have hM : 0 ≤ M := div_nonneg (prod_nonneg (fun σ _ => (hr σ).le))
    (by exact_mod_cast FractionalIdeal.absNorm_nonneg I)
  have h₂ : 2 ≤ exp 1 := by linarith only [add_one_le_exp 1]
  constructor
  · have hl := (inv_le_iff_one_le_mul₀' (by positivity)).mp hp.1
    rw [← mul_assoc, ← mul_pow] at hl
    unfold d
    rw [exp_neg, exp_nat_mul, inv_le_iff_one_le_mul₀' (by positivity)]
    refine hl.trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) ?_ _) hM)
    rw [exp_add]
    exact mul_le_mul_of_nonneg_left h₂ (exp_pos _).le
  · have hu := hp.2
    rw [← mul_assoc, ← mul_pow] at hu
    unfold d
    rw [exp_nat_mul]
    refine hu.trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) ?_ _) hM)
    have h₁₂ : 12 ≤ exp 4 := by
      have h := pow_le_pow_left₀ (by norm_num) h₂ 4
      rw [← exp_nat_mul, Nat.cast_ofNat, mul_one] at h
      exact le_trans (by norm_num) h
    rw [show (6:ℝ) * exp (4*T)^2 * 2 = exp (8*T) * 12 by
      rw [sq, ← exp_add, show 4*T+4*T = 8*T by ring]
      ring, exp_add]
    exact mul_le_mul_of_nonneg_left h₁₂ (exp_pos _).le

end PriceEntropy
