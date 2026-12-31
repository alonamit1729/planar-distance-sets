module

public import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Stationarity of a finite weighted power sum on the hyperboloid

In the chart `x ↦ (√(1 + ‖x‖²), x)`, a coercive sum of powers of linear
forms attains a minimum. The derivative along every chart direction vanishes.
-/

public section

open scoped RealInnerProductSpace
open Real Finset

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private theorem deriv_hyperbolic_power (x d u : E) (w : ℝ) (β : ℕ) :
    HasDerivAt (fun t : ℝ => w * (√(1 + ‖x + t • d‖ ^ 2) + ⟪x + t • d, u⟫) ^ β)
      ((β : ℝ) * (w * (√(1 + ‖x‖ ^ 2) + ⟪x, u⟫) ^ (β - 1) *
        (⟪x, d⟫ / √(1 + ‖x‖ ^ 2) + ⟪d, u⟫))) 0 := by
  have hd : HasDerivAt (fun t : ℝ => x + t • d) d 0 := by
    simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const d).const_add x
  have h₁ : HasDerivAt (fun t : ℝ => √(1 + ‖x + t • d‖ ^ 2))
      (⟪x, d⟫ / √(1 + ‖x‖ ^ 2)) 0 := by
    simpa only [zero_smul, add_zero, mul_div_mul_left _ _ (two_ne_zero' ℝ)] using
      (hd.norm_sq.const_add 1).sqrt (by dsimp; positivity)
  have h₂ : HasDerivAt (fun t : ℝ => ⟪x + t • d, u⟫) ⟪d, u⟫ 0 := by
    simpa using hd.inner ℝ (hasDerivAt_const 0 u)
  convert ((h₁.add h₂).pow β).const_mul w using 1
  simp only [Pi.add_apply, zero_smul, add_zero]
  ring

variable [FiniteDimensional ℝ E] [Fintype ι] {w : ι → ℝ} {u : ι → E} {ε : ℝ} {β : ℕ}

/-- A finite sum of weighted powers of the chart functions on the upper unit
hyperboloid admits a stationary point with cost at most the cost at the origin,
provided the sum dominates a positive multiple of the corresponding power of
the time coordinate. The weights can have either sign. -/
theorem exists_hyperbolic_balance (hε : 0 < ε) (hβ : 1 ≤ β)
    (hl : ∀ x : E, ε * (√(1 + ‖x‖ ^ 2)) ^ β ≤ ∑ i, w i * (√(1 + ‖x‖ ^ 2) + ⟪x, u i⟫) ^ β) :
    ∃ x : E, (∑ i, w i * (√(1 + ‖x‖ ^ 2) + ⟪x, u i⟫) ^ β) ≤ ∑ i, w i ∧
      ∀ d : E, ∑ i, w i * (√(1 + ‖x‖ ^ 2) + ⟪x, u i⟫) ^ (β - 1) *
        (⟪x, d⟫ / √(1 + ‖x‖ ^ 2) + ⟪d, u i⟫) = 0 := by
  let F := fun x : E => ∑ i, w i * (√(1 + ‖x‖ ^ 2) + ⟪x, u i⟫) ^ β
  have hc : Continuous F := by unfold F; fun_prop
  have hb (y : E) : ε * ‖y‖ ≤ F y := by
    have h₁ : 1 ≤ √(1 + ‖y‖ ^ 2) := Real.le_sqrt_of_sq_le (by nlinarith)
    have h₂ : ‖y‖ ≤ √(1 + ‖y‖ ^ 2) := Real.le_sqrt_of_sq_le (by linarith)
    have hy := h₂.trans (le_self_pow₀ h₁ (Nat.one_le_iff_ne_zero.mp hβ))
    exact (mul_le_mul_of_nonneg_left hy hε.le).trans (hl y)
  let R := F 0 / ε
  have hR : 0 ≤ R := div_nonneg (by simpa using hb 0) hε.le
  have := FiniteDimensional.proper_real E
  have h0 : (0 : E) ∈ Metric.closedBall 0 R := Metric.mem_closedBall_self hR
  obtain ⟨x, _, hm⟩ := (isCompact_closedBall (0 : E) R).exists_isMinOn ⟨0, h0⟩ hc.continuousOn
  have hzero : F x ≤ F 0 := isMinOn_iff.mp hm 0 h0
  have hg (y : E) : F x ≤ F y := by
    rcases le_total (F 0) (F y) with hy|hy
    · exact hzero.trans hy
    · apply isMinOn_iff.mp hm
      rw [Metric.mem_closedBall, dist_zero_right]
      exact (le_div_iff₀' hε).mpr ((hb y).trans hy)
  refine ⟨x, ?_, fun d => ?_⟩
  · simpa [F] using hzero
  have ht : IsLocalMin (fun t : ℝ => F (x + t • d)) 0 := by
    refine Filter.Eventually.of_forall fun t => ?_
    simpa using hg (x + t • d)
  have dh := HasDerivAt.fun_sum (u := univ) fun i _ => deriv_hyperbolic_power x d (u i) (w i) β
  have h := ht.hasDerivAt_eq_zero dh
  rw [← mul_sum] at h
  exact (mul_eq_zero.mp h).resolve_left (by positivity)
