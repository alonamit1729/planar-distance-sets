module

public import Application.ProgressionCost
public import Application.ProgressionCover
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# From the additive input of §8.5 to the terminal count of (8.8)
-/

@[expose] public section

open Finset Module Real WithLp Filter
open scoped RealInnerProductSpace Pointwise
namespace PriceEntropy
variable {d : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin d)

/-- The data before sampling independent sums. X is a set of grid indices,
not a multiset of points. Require the one-step covers, contraction, length
and spread conditions and the inclusion of a long subprogression. -/
def LongProgression (X : Finset (Fin d → ℤ)) (Q T M : ℝ) : Prop :=
  let C := thickGrid X T
  ∃ (k : ℕ) (N : Fin k → ℕ) (β : Fin k → V)
    (D : V ≃L[ℝ] V) (A B : Finset V),
    (k : ℝ) ≤ Q ^ 700 ∧
    ‖D.toContinuousLinearMap‖ ≤ exp (-(Q^2000)) ∧
    ‖D.symm.toContinuousLinearMap‖ ≤ exp (Q^2010) ∧
    (∀ i, exp (Q ^ 2200) ≤ N i) ∧
    (∀ i, (N i : ℝ) * ‖β i‖ ≤ exp T) ∧
    (∀ u : V, ‖u‖ ≠ 0 → ∃ i, exp (-(Q ^ 5100)) * ‖u‖ ≤ (N i : ℝ) * |⟪u, β i⟫|) ∧
    (∀ e : Fin k → ℤ, (∀ i, |e i| ≤ N i) → ∑ i, (e i : ℝ) • β i ∈ C + C) ∧
    (∀ x ∈ C + C, ∃ a ∈ A, x - a ∈ C) ∧
    (∀ x ∈ C, ∃ b ∈ B, D x - b ∈ C) ∧
    ((A.card ^ 2 * B.card : ℕ) : ℝ) ≤ exp (M * Q ^ 100)

/-- Uniform terminal size bound in both regimes. The empirical sample
counts all representations. No Fourier or entropy hypothesis is used. -/
theorem eventually_long_grid_size (M : ℝ) (hM : 1 ≤ M) :
    ∀ᶠ L : ℝ in atTop, let Q := log L
      ∀ {d : ℕ} (X : Finset (Fin d → ℤ)) {T : ℝ},
        0 < d → (d : ℝ) ≤ 40 * Q ^ 2 → L ^ (1/20000 : ℝ) ≤ T → T ≤ L ^ (1/1000 : ℝ) →
        X.Nonempty → ((X - X).card : ℝ) ≤ exp (Q ^ 100 / 100) * X.card →
        LongProgression X Q T M → d * T - T / Q ^ 1200 ≤ log (X.card : ℝ) := by
  classical
  filter_upwards [tendsto_log_atTop.eventually (eventually_ge_atTop (100 : ℝ)),
    eventually_progression_cost M hM, eventually_degree_grid_size (M+1) (by linarith)]
    with L hQ hcost hsize
  intro Q d X T hd hd' ht hT hx hX data
  obtain ⟨k,N,β,D,A,B,hk,hD,hR,hN,hβ,hl,hg,ha,hb,hn⟩ := data
  let p := ⌈100 * d * T⌉₊
  let q := ⌈3 * T / Q ^ 2000⌉₊
  let U (j : Fin (q+1)) := D.toLinearEquiv.toLinearMap ^ j.val
  obtain ⟨F,hF,hc⟩ := progression_sample_cover X T D.toLinearEquiv.toLinearMap N β p q
    A B hx ha hb hg
  rw [Fintype.card_fin] at hF
  refine hsize X F (progressionImage N β U p) hd hd' ht (Nat.le_ceil _) hX ?_ hc
    (progression_band D N β hQ hd' hD hR hN hβ hl p)
  refine (Nat.cast_le.mpr hF).trans ?_
  rw [Nat.cast_mul,Nat.cast_pow (A.card ^ 2 * B.card)]
  refine (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)).trans (hcost hd' hk ht hT)
  refine (pow_le_pow_left₀ (Nat.cast_nonneg _) hn (q+1)).trans_eq ?_
  rw [← exp_nat_mul]
  push_cast
  change exp (((q : ℝ) + 1) * (M * Q ^ 100)) = exp (M * ((q : ℝ) + 1) * Q ^ 100)
  congr 1
  ring

end PriceEntropy
