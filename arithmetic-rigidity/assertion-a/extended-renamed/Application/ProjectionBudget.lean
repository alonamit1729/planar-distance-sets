module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Projection and diameter costs for the scale transition in §7.2 -/

public section

open Real
namespace PriceEntropy

/-- Allow one cluster-cover factor per coordinate and then a product
over all chosen rows. A quadratic increase in the logarithmic scale
absorbs the resulting count and the diameter loss from row sampling. -/
theorem projection_budget {d : ℕ} {h H H₁ : ℝ} (hd : 1 ≤ d) (hh : 10 ≤ h)
    (hH : h ≤ H) (hdh : (d : ℝ) ≤ H) (hH₁ : 100 * (d : ℝ)^2 * H ≤ H₁) :
    let N := (1600 * exp h * exp (H+h)) * (1600 * exp h * exp (5*h))^d
    1 ≤ N ∧ (N^d)^4 * exp (-100*H₁) ≤ 1 ∧
      (2 : ℝ)^d * (4000 * (2 : ℝ)^d * (1+exp H₁) / exp (-1035*H₁))^d ≤
        exp (1100 * (d : ℝ) * H₁) := by
  intro N
  have hd' : 1 ≤ (d : ℝ) := by exact_mod_cast hd
  have hpos : 0 < H := by linarith only [hh,hH]
  have hsq : H ≤ (d : ℝ)^2 * H := le_mul_of_one_le_left hpos.le (one_le_pow₀ hd')
  have h₁ : 100 * H ≤ H₁ := by linarith only [hsq,hH₁]
  have hlarge : 1000 ≤ H₁ := by linarith only [hh,hH,h₁]
  let u := log 1600 + h + (H+h)
  let v := log 1600 + h + 5*h
  have he : N = exp (u + d * v) := by
    rw [exp_add u _,exp_nat_mul]
    unfold N u v
    simp only [exp_add,exp_log (by norm_num : (0 : ℝ) < 1600)]
  have hl : 0 ≤ log 1600 := log_nonneg (by norm_num)
  have hu : 0 ≤ u := by unfold u; linarith only [hl,hh,hH]
  have hv : 0 ≤ v := by unfold v; linarith only [hl,hh]
  refine ⟨he.symm ▸ one_le_exp (add_nonneg hu (mul_nonneg (Nat.cast_nonneg _) hv)), ?_, ?_⟩
  · have hlog := log_le_self (by norm_num : (0 : ℝ) ≤ 1600)
    have hleft : u ≤ 200 * H := by unfold u; linarith only [hh,hH,hlog]
    have hright : v ≤ 200 * H := by unfold v; linarith only [hh,hH,hlog]
    have hcost : u + d * v ≤ 400 * d * H := by
      linarith only [hleft,mul_le_mul_of_nonneg_left hright (Nat.cast_nonneg d),
        le_mul_of_one_le_left hpos.le hd']
    rw [he,← exp_nat_mul,← exp_nat_mul,← exp_add,exp_le_one_iff,Nat.cast_ofNat]
    linarith only [mul_le_mul_of_nonneg_left hcost (Nat.cast_nonneg d),hH₁,hsq,hpos]
  have h₁pos : 0 ≤ H₁ := by linarith only [hlarge]
  have htwo : (2 : ℝ)^d ≤ exp H₁ := by
    have h2 : 2 ≤ exp 1 := by linarith only [add_one_le_exp 1]
    refine (pow_le_pow_left₀ zero_le_two h2 d).trans ?_
    rw [← exp_nat_mul,mul_one,exp_le_exp]
    linarith only [hdh,h₁,hpos]
  have hc : 4000 ≤ exp (4 * H₁) := by linarith only [hlarge,add_one_le_exp (4*H₁)]
  have ha : 1 + exp H₁ ≤ exp (2*H₁) := by
    have h2 : 2 ≤ exp H₁ := by linarith only [hlarge,add_one_le_exp H₁]
    rw [two_mul,exp_add]
    nlinarith only [h2]
  have hstep : 4000 * (2 : ℝ)^d * (1 + exp H₁) / exp (-1035*H₁) ≤ exp (1042*H₁) := by
    calc
      _ ≤ exp (4*H₁) * exp H₁ * exp (2*H₁) / exp (-1035*H₁) := by gcongr
      _ = _ := by rw [← exp_add,← exp_add,← exp_sub]; congr 1; ring
  refine (mul_le_mul htwo (pow_le_pow_left₀ (by positivity) hstep d)
    (by positivity) (exp_pos _).le).trans ?_
  rw [← exp_nat_mul,← exp_add,exp_le_exp]
  linarith only [le_mul_of_one_le_left h₁pos hd',h₁pos]

end PriceEntropy
