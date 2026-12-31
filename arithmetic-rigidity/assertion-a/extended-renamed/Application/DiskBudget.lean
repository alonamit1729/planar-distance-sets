module

public import Application.UniformSegmentsCondition
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Cost of the forbidden disks relative to the comparison population -/
public section
open Finset Real
namespace PriceEntropy

set_option maxHeartbeats 850000

/-- The retained comparison mass pays for both the complex mesh and the union over
coordinates. The population counts comparisons with full multiplicity. -/
theorem disk_budget {Y : Type} [Fintype Y] [DecidableEq Y]
    {x : Y → ℂ} {s : Finset ((Y × Y) × (Y × Y))} {n J : ℕ}
    (hcard : Fintype.card Y = n) (hx : Function.Injective x) (hn : (2:ℝ) ≤ n)
    (hc : ∀ q ∈ s, IsComparison x q)
    (hd : ((segmentLengths x).card : ℝ) ≤ (n : ℝ) / ((log (2 * n))^(9/20:ℝ)))
    (hw : 1/2 ≤ ∑ q ∈ s, uniformSegmentWeight x q)
    (hl : 65537 ≤ log (2 * (n : ℝ))) {Q : ℝ} (hq : 100 ≤ Q)
    (hj : (J : ℝ) ≤ 40 * Q ^ 2) :
    exp (30 * J * Q ^ 300) * J * (⌊(n:ℝ)^3 * exp (-(Q ^ 304))⌋₊ : ℝ) < (Fintype.card ↥s : ℝ) := by
  have h := uniformSegmentWeight_count_le hx (by rw [hcard]; exact hn)
    (by rw [hcard]; exact hd) hc
  rw [hcard] at h
  let L := log (2 * (n : ℝ))
  change 65537 ≤ L at hl
  have hl₀ : 0 < L := by linarith only [hl]
  have hn₀ : 0 < (n : ℝ) := by linarith only [hn]
  have hs : 1/4 ≤ √((s.card : ℝ) / ((n:ℝ)^3 * (L^(9/20:ℝ)))) := by
    change _ ≤ 2 * √((s.card : ℝ) / ((n:ℝ)^3 * (L^(9/20:ℝ)))) at h
    linarith only [hw,h]
  have hh := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/4) hs 2
  rw [Real.sq_sqrt (by positivity), le_div_iff₀ (by positivity)] at hh
  have h₁₆ : 16 ≤ (L^(9/20:ℝ)) := (threshold_gt_sixteen hl).le
  have hpop : (n:ℝ)^3 ≤ (s.card:ℝ) := by
    linarith only [hh,mul_le_mul_of_nonneg_left h₁₆ (by positivity : 0 ≤ (n:ℝ)^3)]
  have hq₁ : 1 ≤ Q := by linarith only [hq]
  have h₁ : 30 * J * Q^300 ≤ 1200 * Q^302 := by
    refine (mul_le_mul_of_nonneg_right (show 30 * J ≤ 1200 * Q^2 by linarith only [hj])
      (by positivity : 0 ≤ Q^300)).trans_eq ?_
    rw [mul_assoc,← pow_add]
  have h₂ : (J:ℝ) ≤ 40 * Q^302 :=
    hj.trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hq₁ (by decide)) (by norm_num))
  have h₃ : 10000 * Q^302 ≤ Q^304 := by
    refine (mul_le_mul_of_nonneg_right (show 10000 ≤ Q^2 by
      nlinarith only [hq]) (by positivity : 0 ≤ Q^302)).trans_eq ?_
    rw [← pow_add]
  have h₄ : 30 * J * Q^300 + J + -(Q^304) < 0 := by
    linarith only [h₁,h₂,h₃,show 0 < Q^302 by positivity]
  rw [Fintype.card_coe]
  apply lt_of_lt_of_le _ hpop
  calc
    _ ≤ exp (30 * J * Q^300) * exp J * ((n:ℝ)^3 * exp (-(Q^304))) :=
      mul_le_mul (mul_le_mul_of_nonneg_left (by linarith only [add_one_le_exp (J:ℝ)])
        (exp_pos _).le) (Nat.floor_le (by positivity)) (by positivity) (by positivity)
    _ = exp (30 * J * Q^300 + J + -(Q^304)) * (n:ℝ)^3 := by
      rw [exp_add,exp_add]
      ring
    _ < _ := mul_lt_of_lt_one_left (by positivity) (exp_lt_one_iff.mpr h₄)

end PriceEntropy
