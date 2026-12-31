module

public import Application.ProgressionCost
public import Application.ProgressionCover
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Terminal grid bound with shorter progressions

The shorter contraction length permits a box with d generators of
moderate length. The saving is weaker than (8.8) but the grid entropy
error per level, at steps of logarithmic size on the order of Q^12,
still tends to zero.
-/

public section

open Finset Real Filter
open scoped RealInnerProductSpace Pointwise
namespace PriceEntropy

/-- Uniform grid-size estimate in the shorter contraction regime.
The inputs concern only the grid, one-step covers, contraction, and
an integer box with width in all directions contained in the sum
of two thickened grid difference sets. No properness is needed. -/
theorem eventually_short_grid_size (M : ℝ) (hM : 1 ≤ M) :
    ∀ᶠ L : ℝ in atTop, let Q := log L
      ∀ {d : ℕ} (X : Finset (Fin d → ℤ)) {T : ℝ}
        (D : EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d))
        (N : Fin d → ℕ) (β : Fin d → EuclideanSpace ℝ (Fin d))
        (A B : Finset (EuclideanSpace ℝ (Fin d))),
        let C := thickGrid X T
        0 < d → (d : ℝ) ≤ 40 * Q ^ 2 → L ^ (1/20000 : ℝ) ≤ T → T ≤ L ^ (1/1000 : ℝ) →
        X.Nonempty → ((X - X).card : ℝ) ≤ exp (Q ^ 100 / 100) * X.card →
        ‖D.toContinuousLinearMap‖ ≤ exp (-(Q ^ 300)) →
        ‖D.symm.toContinuousLinearMap‖ ≤ exp (Q ^ 310) →
        (∀ i, exp (Q ^ 315) ≤ N i) →
        (∀ i, (N i : ℝ) * ‖β i‖ ≤ exp T) →
        (∀ u : EuclideanSpace ℝ (Fin d), ‖u‖ ≠ 0 →
          ∃ i, exp (-(Q ^ 5100)) * ‖u‖ ≤ (N i : ℝ) * |⟪u, β i⟫|) →
        (∀ e : Fin d → ℤ, (∀ i, |e i| ≤ N i) → ∑ i, (e i : ℝ) • β i ∈ C + C) →
        (∀ x ∈ C + C, ∃ a ∈ A, x - a ∈ C) →
        (∀ x ∈ C, ∃ b ∈ B, D x - b ∈ C) →
        ((A.card ^ 2 * B.card : ℕ) : ℝ) ≤ exp (M * Q ^ 100) →
        d * T - T / Q ^ 150 ≤ log (X.card : ℝ) := by
  classical
  filter_upwards [tendsto_log_atTop.eventually (eventually_ge_atTop (100 : ℝ)),
    eventually_progression_cost_of_powers 300 100 (by decide) M hM,
    eventually_degree_grid_size_of_powers 40 150 110 (by decide) (by decide) (M+1)
      (by linarith only [hM])] with L hQ hcost hsize
  intro Q d X T D N β A B C hd hd' ht hT hx hX hD hR hN hβ hl hg ha hb hn
  have h₀ : 100 ≤ Q := hQ
  have hk : (d : ℝ) ≤ Q ^ 100 := by
    refine hd'.trans (le_trans ?_
      (pow_le_pow_right₀ (by linarith only [h₀] : 1 ≤ Q) (by decide : 3 ≤ 100)))
    rw [pow_succ' Q 2]
    exact mul_le_mul_of_nonneg_right (by linarith only [h₀]) (sq_nonneg _)
  let p := ⌈100 * d * T⌉₊
  let q := ⌈3 * T / Q ^ 300⌉₊
  let U (j : Fin (q+1)) := D.toLinearEquiv.toLinearMap ^ j.val
  obtain ⟨F,hF,hc⟩ := progression_sample_cover X T D.toLinearEquiv.toLinearMap N β p q
    A B hx ha hb hg
  rw [Fintype.card_fin] at hF
  have hf : (F.card : ℝ) ≤ exp ((M + 1) * ((q : ℝ) + 1) * Q ^ 110) := by
    refine (Nat.cast_le.mpr hF).trans ?_
    rw [Nat.cast_mul, Nat.cast_pow (A.card ^ 2 * B.card)]
    refine (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)).trans (hcost hd' hk ht hT)
    refine (pow_le_pow_left₀ (Nat.cast_nonneg _) hn (q+1)).trans_eq ?_
    rw [← exp_nat_mul]
    push_cast
    change exp (((q : ℝ) + 1) * (M * Q ^ 100)) = exp (M * ((q : ℝ) + 1) * Q ^ 100)
    congr 1
    ring
  exact hsize X F (progressionImage N β U p) hd hd' ht (Nat.le_ceil _) hX hf hc
    (progression_band_short D N β hQ hd' hD hR hN hβ hl p)

end PriceEntropy
