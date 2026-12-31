module
public import Application.MotionVolume
public import Application.TranslationMass
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! # Reduction of both exceptional motion moments to multiplier sums -/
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

variable {C : ℝ}

/-- A large loss necessarily has large slack or a large reciprocal mark sum.
This estimate retains the extra saving in the former case. -/
theorem exceptional_charge (h : Placement I T x z A B)
    (hρ : ∀ σ, 0 < ρ σ) (hpt : ∀ i, ∀ σ : K →ₐ[ℚ] ℂ, ‖σ (z i)‖ ≤ ρ σ)
    (hT : 2 ≤ T) (hc : exp 10 ≤ C) (b : Bool) {a : ℂ × ℂ}
    (ha : a ∈ orientLabels x b) (he : C < P.loss x ρ A b a) :
    (orientCount x b a:ℝ) * P.loss x ρ A b a ^ 5 ≤ P.charge ρ A b a.1 := by
  have hk : 0 < (orientCount x b a:ℝ) := by
    exact_mod_cast lt_of_lt_of_le (by decide : 0 < 2) (orient_fiber h.inj ha).1
  obtain ⟨hv,hk'⟩ := P.volume_bound h hρ hpt b ha
  dsimp only [charge]
  rw [max_eq_left hv.le]
  have hH : 0 ≤ (finrank ℚ K:ℝ) * (8*T+4) :=
    mul_nonneg (Nat.cast_nonneg _) (by linarith only [hT])
  refine domain_loss_fifth hT hk hv hH hk' (P.markMass_nonneg A b a.1) ?_
  by_contra! hsmall
  exact he.not_ge ((domain_error_le hT (le_max_right _ _) hsmall.1 hsmall.2).trans hc)

/-- A translation-free form of the estimate sufficient for both versions of
(28.9). The tests of a slope are independent of the translation. -/
def MultiplierBound (x : Y → ℂ) (ρ : (K →ₐ[ℚ] ℂ) → ℝ) (A : ℂ) (b : Bool)
    (C W : ℝ) (β : ℂ → ℝ) : Prop :=
  ∑ u ∈ (orientLabels x b).image Prod.fst, β u * P.charge ρ A b u ≤
    C * ((Fintype.card Y:ℝ) * log (2 * (Fintype.card Y:ℝ))) * W * exp (-(T^4))

/-- Both exceptional fifth moments on the actual labels. No estimate for the
number of translations is required. -/
theorem exceptional_moment (h : Placement I T x z A B)
    (hρ : ∀ σ, 0 < ρ σ) (hpt : ∀ i, ∀ σ : K →ₐ[ℚ] ℂ, ‖σ (z i)‖ ≤ ρ σ)
    (hT : 2 ≤ T) (hc : exp 10 ≤ C) (b : Bool) (β : ℂ → ℝ) {W : ℝ}
    (hβ : ∀ u, 0 ≤ β u) (hb : P.MultiplierBound x ρ A b C W β) :
    ∑ a ∈ orientLabels x b with C < P.loss x ρ A b a,
      (orientCount x b a:ℝ)^2 * β a.1 * P.loss x ρ A b a ^ 5 ≤
    C * ((Fintype.card Y:ℝ)^3 * log (2 * (Fintype.card Y:ℝ))) * W * exp (-(T^4)) := by
  let F := fun a : ℂ × ℂ =>
    if C < P.loss x ρ A b a then β a.1 * P.loss x ρ A b a ^ 5 else 0
  have hl (u : ℂ) := mul_nonneg (hβ u) (P.charge_nonneg ρ A b u)
  have hf (a : ℂ × ℂ) (ha : a ∈ orientLabels x b) :
      (orientCount x b a:ℝ) * F a ≤ β a.1 * P.charge ρ A b a.1 := by
    unfold F
    split
    · rename_i he
      rw [mul_left_comm]
      exact mul_le_mul_of_nonneg_left (P.exceptional_charge h hρ hpt hT hc b ha he) (hβ _)
    · rw [mul_zero]
      exact hl _
  have e := sum_sq_orientCount_mul_le x b (fun u => β u * P.charge ρ A b u) F hl hf
  have e' := e.trans (mul_le_mul_of_nonneg_left hb (sq_nonneg _))
  rw [sum_filter]
  simp only [F, mul_ite, mul_zero, ← mul_assoc] at e'
  exact e'.trans (by apply le_of_eq; ring)

end PrimePairs
end PriceEntropy
