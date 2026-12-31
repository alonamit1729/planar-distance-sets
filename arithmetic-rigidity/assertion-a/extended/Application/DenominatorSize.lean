module

public import Application.VolumeIdentity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Size of the denominator ideal for a realized slope in Price §28

The lower capacity estimate and the domain volume identity restrict the
support needed in the Euler product, uniformly in the orientation.
-/

public section
open Real Finset Module FractionalIdeal
open scoped nonZeroDivisors
namespace PriceEntropy.PrimePairs

private theorem denominator_scale {n d T : ℝ} (hT : 100 ≤ T) (hd : d ≤ (log T)^3)
    (hn : 2 ≤ n) (hs : T^(100000000:ℕ) ≤ (log (2*n))^(1/1000:ℝ)) :
    n * exp T ≤ exp (-(d*(4*T+1))) * exp (2 * log (2*n)) := by
  have h₁ : 1 ≤ T := by linarith only [hT]
  have h₀ := zero_le_one.trans h₁
  have h₅ : T^5 ≤ log (2*n) :=
    (pow_le_pow_right₀ h₁ (by decide : 5 ≤ 100000000)).trans
      (hs.trans (rpow_le_self_of_one_le (one_le_log_twice hn) (by norm_num)))
  have hg : 100*T^4 ≤ T^5 := by
    rw [pow_succ' T 4]
    exact mul_le_mul_of_nonneg_right hT (by positivity)
  have h₃ : T^3 ≤ T^4 := pow_le_pow_right₀ h₁ (by decide)
  have h₄ : T ≤ T^4 := le_self_pow₀ h₁ (by decide)
  have hd' := hd.trans (pow_le_pow_left₀ (log_nonneg h₁) (log_le_self h₀) _)
  have hx := mul_le_mul_of_nonneg_right hd' (show 0 ≤ 4*T+1 by positivity)
  calc
    _ ≤ exp (log (2*n)) * exp T := by
      rw [exp_log (by linarith only [hn] : 0 < 2*n)]
      exact mul_le_mul_of_nonneg_right (by linarith only [hn]) (exp_pos _).le
    _ ≤ _ := by
      rw [← exp_add, ← exp_add, exp_le_exp]
      linarith only [h₃, h₄, h₅, hg, hx, pow_nonneg h₀ 4]

variable {R ι Y : Type*} [CommRing R] [IsDedekindDomain R] [Module.Finite ℤ R]
  {K : Subfield ℂ} [Algebra R K] [IsFractionRing R K]
  {I : FractionalIdeal R⁰ K} {T : ℝ} (P : PrimePairs I T ι)
  [Module.Free ℤ R] [Module.Finite ℚ K] [Fintype Y]
  {x : Y → ℂ} {z : Y → K} {A B : ℂ} {ρ : (K →ₐ[ℚ] ℂ) → ℝ}

/-- The denominator of any realized label has norm at most `exp (2L)`,
as required in the transition from (28.10) to (28.11). -/
theorem denom_size (h : Placement I T x z A B) (hρ : ∀ σ, 0 < ρ σ)
    (hpt : ∀ i, ∀ σ : K →ₐ[ℚ] ℂ, ‖σ (z i)‖ ≤ ρ σ)
    (hv : (∏ σ, ρ σ) ≤ (Fintype.card Y:ℝ) * exp T * (I.absNorm:ℝ))
    (hT : 100 ≤ T) (hd : (finrank ℚ K:ℝ) ≤ (log T)^3)
    (hn : 2 ≤ (Fintype.card Y:ℝ))
    (hs : T^(100000000:ℕ) ≤ (log (2*(Fintype.card Y:ℝ)))^(1/1000:ℝ))
    (b : Bool) {a : ℂ × ℂ} (ha : a ∈ orientLabels x b) :
    ((denominatorPart (P.ratio A b a)).absNorm:ℝ) ≤ exp (2 * log (2*(Fintype.card Y:ℝ))) := by
  have hi : 0 < (I.absNorm:ℝ) := by
    exact_mod_cast (absNorm_nonneg I).lt_of_ne (Ne.symm (mt absNorm_eq_zero_iff.mp P.nonzero))
  have hj := denominatorPart_ne_zero (div_ne_zero
    (mul_ne_zero (spanSingleton_ne_zero_iff.mpr (P.slope_ne h b ha))
      (P.inputIdeal_ne b)) P.nonzero)
  have hj' : 0 < ((denominatorPart (P.ratio A b a)).absNorm:ℝ) := by
    exact_mod_cast (absNorm_nonneg _).lt_of_ne (Ne.symm (mt absNorm_eq_zero_iff.mp hj))
  have hlow : exp (-((finrank ℚ K:ℝ)*(4*T+1))) ≤ P.volume ρ A b a.1 :=
    (P.domain_estimates h ρ hρ hpt b ha).1
  rw [P.volume_identity h hρ b ha, le_div_iff₀ hj'] at hlow
  apply le_of_mul_le_mul_left _ (exp_pos (-((finrank ℚ K:ℝ)*(4*T+1))))
  refine hlow.trans (le_trans ?_ (denominator_scale hT hd hn hs))
  apply le_trans _ ((div_le_iff₀ hi).mpr hv)
  exact mul_le_of_le_one_right
    (div_nonneg (prod_nonneg (fun σ _ => (hρ σ).le)) hi.le)
    (exp_le_one_iff.mpr (neg_nonpos.mpr (sum_nonneg fun _ _ => le_max_right _ _)))

end PriceEntropy.PrimePairs
