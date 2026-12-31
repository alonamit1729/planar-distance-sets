module

public import Application.TangentFrame
public import Reusable.Analysis.NormPerturbation
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A contracting difference of two motions, §8.5

This is the operator estimate conditional on picking a pair of motions
with sufficiently separated multipliers and a sufficiently small upper
gap after replacement. It applies to mixed blocks and takes the error
bounds on each motion separately.
-/

public section
open Real

namespace PriceEntropy

set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 120000
set_option maxHeartbeats 2000000

variable {K : ℕ → Type} [∀ n, RCLike (K n)] {L : ℕ} {Q : ℝ}
    {Y γ : Type} (p : ∀ n, PointBlock (K n) Y γ Q) (j l : γ)
    (M N E : γ → TangentSum K L →L[ℝ] TangentSum K L)

/-- Exact perturbation bound for the difference of two motions when
all block differences obey the same lower and upper estimates. Only
the norms of the smaller terms in (8.2) are needed here. -/
theorem exists_comparisonDifference_equiv {c C η δ : ℝ}
    (hM : ∀ t, M t = comparisonSlope p L t + N t + E t)
    (hN : ∀ t, ‖N t‖ ≤ η) (hE : ∀ t, ‖E t‖ ≤ δ)
    (hc : 2 * (η + δ) < c) (hC : 0 ≤ C)
    (hgap : ∀ i : Fin L, ∀ v,
      c * ‖v‖ ≤ ‖(p i).comparisonMap j v - (p i).comparisonMap l v‖ ∧
      ‖(p i).comparisonMap j v - (p i).comparisonMap l v‖ ≤ C * ‖v‖) :
    ∃ e : TangentSum K L ≃L[ℝ] TangentSum K L,
      e.toContinuousLinearMap = M j - M l ∧
      ‖M j - M l‖ ≤ C + 2 * (η + δ) ∧
      ‖e.symm.toContinuousLinearMap‖ ≤ (c - 2 * (η + δ))⁻¹ := by
  apply ContinuousLinearMap.exists_equiv_of_norm_sub_le
    (A := comparisonSlope p L j - comparisonSlope p L l) hc hC
  · have hη := (norm_nonneg _).trans (hN j)
    have hδ := (norm_nonneg _).trans (hE j)
    intro x
    apply PiLp.norm_bounds_of_forall_coord (le_trans (by positivity) hc.le) hC
    exact fun i => hgap i (x i)
  · rw [hM j, hM l]
    have he :
        comparisonSlope p L j + N j + E j - (comparisonSlope p L l + N l + E l) -
          (comparisonSlope p L j - comparisonSlope p L l) = (N j + E j) - (N l + E l) := by
      abel
    rw [he, two_mul]
    exact (norm_sub_le _ _).trans (add_le_add
      ((norm_add_le _ _).trans (add_le_add (hN j) (hE j)))
      ((norm_add_le _ _).trans (add_le_add (hN l) (hE l))))

private theorem exp_gap_scale {x G : ℝ} (hx : G + 4 ≤ x) :
    exp (-x) ≤ exp (-G) / 16 := by
  have h4 : 16 ≤ exp 4 := by
    rw [show (4 : ℝ) = 2 + 2 by norm_num, exp_add, show (2 : ℝ) = 1 + 1 by norm_num,
      exp_add]
    have h1 : 2 ≤ exp 1 := by linarith only [add_one_le_exp 1]
    have h2 := mul_self_le_mul_self (by norm_num : (0 : ℝ) ≤ 2) h1
    exact le_trans (by norm_num) (mul_self_le_mul_self (by norm_num : (0 : ℝ) ≤ 2 * 2) h2)
  calc
    exp (-x) ≤ exp (-G - 4) := exp_le_exp.mpr (by linarith only [hx])
    _ ≤ exp (-G) / 16 := by
      rw [exp_sub]
      exact div_le_div_of_nonneg_left (exp_pos _).le (by norm_num) h4

/-- A contracting difference with an arbitrary inverse norm budget
`exp J`. The lower gap exponent must leave room for the loss from
rounding and the norm perturbations. -/
theorem exists_contracting_difference_bound {H G A T J : ℝ}
    (hH : 3 ≤ H) (hG : 2 * H ≤ G) (hJ : G + 2 ≤ J)
    (hA : G + 4 ≤ A / 2) (hT : G + 4 ≤ 10 * T)
    (hM : ∀ t, M t = comparisonSlope p L t + N t + E t)
    (hN : ∀ t, ‖N t‖ ≤ exp (-(A / 2))) (hE : ∀ t, ‖E t‖ ≤ exp (-(10 * T)))
    (hgap : ∀ i : Fin L, ∀ v,
      exp (-G) / 2 * ‖v‖ ≤ ‖(p i).comparisonMap j v - (p i).comparisonMap l v‖ ∧
      ‖(p i).comparisonMap j v - (p i).comparisonMap l v‖ ≤ 3 * exp (-(2 * H)) * ‖v‖) :
    ∃ e : TangentSum K L ≃L[ℝ] TangentSum K L,
      e.toContinuousLinearMap = M j - M l ∧
      ‖M j - M l‖ ≤ exp (-H) ∧ ‖e.symm.toContinuousLinearMap‖ ≤ exp J := by
  let ε := 2 * (exp (-(A / 2)) + exp (-(10 * T)))
  have hε : ε ≤ exp (-G) / 4 := by
    dsimp [ε]
    linarith only [exp_gap_scale hA, exp_gap_scale hT]
  have hc : ε < exp (-G) / 2 := by linarith only [hε, exp_pos (-G)]
  obtain ⟨e, he, hu, hl⟩ := exists_comparisonDifference_equiv p j l M N E
    hM hN hE hc (by positivity : 0 ≤ 3 * exp (-(2 * H))) hgap
  refine ⟨e, he, hu.trans ?_, hl.trans ?_⟩
  · change 3 * exp (-(2 * H)) + ε ≤ exp (-H)
    have h₁ : 4 ≤ exp H := by linarith only [hH, add_one_le_exp H]
    have h₂ := mul_le_mul_of_nonneg_left h₁ (exp_pos (-(2 * H))).le
    rw [← exp_add, show -(2 * H) + H = -H by ring] at h₂
    linarith only [hε, h₂, exp_le_exp.mpr (neg_le_neg hG), exp_pos (-(2 * H))]
  · have h₁ : 4 ≤ exp 2 := by
      rw [show (2 : ℝ) = 1 + 1 by norm_num, exp_add]
      have h : 2 ≤ exp 1 := by linarith only [add_one_le_exp 1]
      exact le_trans (by norm_num) (mul_self_le_mul_self (by norm_num : (0 : ℝ) ≤ 2) h)
    rw [inv_le_comm₀ (sub_pos.mpr hc) (exp_pos _), ← exp_neg]
    calc
      exp (-J) ≤ exp (-G - 2) := exp_le_exp.mpr (by linarith only [hJ])
      _ ≤ exp (-G) / 4 := by
        rw [exp_sub]
        exact div_le_div_of_nonneg_left (exp_pos _).le (by norm_num) h₁
      _ ≤ exp (-G) / 2 - ε := by linarith only [hε]

/-- The two estimates in (8.5) for a given pair of motions, with explicit
sufficient scale inequalities. Here H is the mesh exponent, G the exponent
of the original scalar separation. The gap assumption allows a factor of
two loss below and a factor of 3/2 above for the scalar replacements. -/
theorem exists_contracting_difference {H G A T W : ℝ}
    (hH : 3 ≤ H) (hG : 2 * H ≤ G) (hW : G + 2 ≤ W ^ 2010)
    (hA : G + 4 ≤ A / 2) (hT : G + 4 ≤ 10 * T)
    (hM : ∀ t, M t = comparisonSlope p L t + N t + E t)
    (hN : ∀ t, ‖N t‖ ≤ exp (-(A / 2))) (hE : ∀ t, ‖E t‖ ≤ exp (-(10 * T)))
    (hgap : ∀ i : Fin L, ∀ v,
      exp (-G) / 2 * ‖v‖ ≤ ‖(p i).comparisonMap j v - (p i).comparisonMap l v‖ ∧
      ‖(p i).comparisonMap j v - (p i).comparisonMap l v‖ ≤ 3 * exp (-(2 * H)) * ‖v‖) :
    ∃ e : TangentSum K L ≃L[ℝ] TangentSum K L,
      e.toContinuousLinearMap = M j - M l ∧
      ‖M j - M l‖ ≤ exp (-H) ∧ ‖e.symm.toContinuousLinearMap‖ ≤ exp (W ^ 2010) :=
  exists_contracting_difference_bound p j l M N E hH hG hW hA hT hM hN hE hgap

end PriceEntropy

