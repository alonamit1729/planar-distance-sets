module

public import Reusable.Analysis.BackwardOrbit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# The last large observation in §8.6

Fix just one generator that witnesses the initial lower bound. Taking
its own last crossing avoids a sequence of maxima over generators.
-/

public section

open Finset Module Real
open scoped RealInnerProductSpace
namespace PriceEntropy

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- A quantitative resonance without any condition number on the generators.
The linear observation need not be a unit vector. -/
theorem exists_last_reading (D : E ≃L[ℝ] E) (ξ : E →ₗ[ℝ] ℝ) (β : E)
    {R : ℝ} {N q : ℕ} (hR : 1 ≤ R) (hD : ‖D.symm.toContinuousLinearMap‖ ≤ R)
    (hN : (finrank ℝ E : ℝ) * (((finrank ℝ E + 1 : ℝ) * R) ^ finrank ℝ E * 10)
      ≤ (N : ℝ) / 4)
    (h0 : 10 ≤ (N : ℝ) * |ξ β|)
    (hq : ∀ n ≥ q, (N : ℝ) * |ξ ((D.toLinearEquiv.toLinearMap ^ n) β)| < 10) :
    ∃ j : Fin (q + 1),
      10 ≤ (N : ℝ) * |ξ ((D.toLinearEquiv.toLinearMap ^ j.val) β)| ∧
      |ξ ((D.toLinearEquiv.toLinearMap ^ j.val) β)| ≤ 1 / 4 := by
  classical
  let x (n : ℕ) := (D.toLinearEquiv.toLinearMap ^ n) β
  let P (n : ℕ) := 10 ≤ (N : ℝ) * |ξ (x n)|
  let j := Nat.findGreatest P q
  have hj : P j := Nat.findGreatest_spec (P := P) (Nat.zero_le q) (by simpa [P,x] using h0)
  have hm (n : ℕ) (h : j < n) : (N : ℝ) * |ξ (x n)| < 10 := by
    by_cases hq' : n ≤ q
    · exact lt_of_not_ge (Nat.findGreatest_is_greatest (P := P) h hq')
    · exact hq n (le_of_not_ge hq')
  have hn : (0 : ℝ) < N := by
    by_contra! h
    rw [le_antisymm h (Nat.cast_nonneg _),zero_mul] at h0
    norm_num at h0
  refine ⟨⟨j,Nat.lt_succ_of_le (Nat.findGreatest_le q)⟩,hj,?_⟩
  have hb := D.symm.toContinuousLinearMap.norm_of_backward_orbit_le
    (fun n => x (j+n)) ((N : ℝ) • ξ) (B := 10) hR hD (by
      intro n _
      unfold x
      rw [← Nat.add_assoc,pow_succ',mul_apply_eq_comp]
      exact D.symm_apply_apply _) (by
      intro n hn' _
      rw [LinearMap.smul_apply,norm_smul,Real.norm_of_nonneg hn.le,Real.norm_eq_abs]
      exact (hm (j+n) (by omega)).le)
  rw [Nat.add_zero,LinearMap.smul_apply,norm_smul,Real.norm_of_nonneg hn.le,Real.norm_eq_abs] at hb
  apply le_of_mul_le_mul_left _ hn
  exact hb.trans (hN.trans_eq (by ring))

end PriceEntropy
