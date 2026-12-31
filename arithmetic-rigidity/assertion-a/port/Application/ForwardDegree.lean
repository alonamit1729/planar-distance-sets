module

public import Reusable.Analysis.GridDegree
public import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Forward incidence degree for the affine comparison action

The estimate is uniform in the translation, origin, scale, and sample.
It concerns distinct incident label pairs, ignoring multiplicity within a cell.
-/

public section
open Finset Real
namespace PriceEntropy

private theorem forward_cost {Q : ℝ} {d : ℕ} (hQ : 100 ≤ Q) (hd : (d : ℝ) ≤ 40 * Q^2) :
    (2 * (3 * exp (Q^4) * d) + 2)^d ≤ exp (Q^100 / 100) := by
  have hq : 1 ≤ Q := by linarith
  have h₂ : 10000 ≤ Q^2 := by
    nlinarith only [hQ]
  have h₄ : 6 * d + 2 ≤ Q^4 + 1 := by
    have h := mul_le_mul_of_nonneg_right h₂ (sq_nonneg Q)
    linarith only [h,hd,h₂]
  have h₀ : 2 * (3 * exp (Q^4) * d) + 2 ≤ exp (2 * Q^4) := by
    rw [two_mul (Q^4), exp_add]
    calc
      _ ≤ (6 * d + 2) * exp (Q^4) := by
        linarith only [one_le_exp (show 0 ≤ Q^4 by positivity)]
      _ ≤ _ := mul_le_mul_of_nonneg_right (h₄.trans (add_one_le_exp _)) (exp_pos _).le
  refine (pow_le_pow_left₀ (by positivity) h₀ d).trans ?_
  rw [← exp_nat_mul, exp_le_exp]
  have h₉₄ := h₂.trans (pow_le_pow_right₀ hq (show 2 ≤ 94 by decide))
  have h₆ := mul_le_mul_of_nonneg_right h₉₄ (show 0 ≤ Q^6 by positivity)
  have hm := mul_le_mul_of_nonneg_right hd (show 0 ≤ Q^4 by positivity)
  linarith only [hm,h₆,show 0 ≤ Q^6 by positivity]

/-- One source grid label has at most `exp (Q^100 / 100)` distinct target
labels among matches of a single affine action. No inverse estimate is needed. -/
theorem forward_degree {Y E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {d : ℕ} {Q : ℝ} (D : Finset (Y × Y)) (z : Y → E)
    (e : E ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d)) (o : EuclideanSpace ℝ (Fin d))
    (T : ℝ) (M : E →L[ℝ] E) (b : E)
    (hQ : 100 ≤ Q) (hd : (d : ℝ) ≤ 40 * Q^2)
    (hm : ‖M‖ ≤ 3 * exp (Q^4)) (ha : ∀ p ∈ D, z p.2 = M (z p.1) + b) :
    let cell := fun y => gridIndex o (exp (-T)) (e (z y))
    ∀ i : Fin d → ℤ, (((D.image fun p => (cell p.1,cell p.2)).filter
      fun v => v.1 = i).card : ℝ) ≤ exp (Q^100/100) := by
  intro cell i
  have h (p) (hp : p ∈ D) (q) (hq : q ∈ D) :
      ‖e (z p.2) - e (z q.2)‖ ≤ 3 * exp (Q^4) * ‖e (z p.1) - e (z q.1)‖ := by
    rw [← map_sub, e.norm_map, ← map_sub, e.norm_map, ha p hp, ha q hq,
      add_sub_add_right_eq_sub, ← map_sub]
    exact (M.le_opNorm _).trans (mul_le_mul_of_nonneg_right hm (norm_nonneg _))
  refine (card_gridIndex_fst_le_of_lipschitz D (fun p => e (z p.1))
    (fun p => e (z p.2)) o o (exp_pos (-T)) (by positivity) h i).trans ?_
  rw [Fintype.card_fin]
  exact forward_cost hQ hd

end PriceEntropy
