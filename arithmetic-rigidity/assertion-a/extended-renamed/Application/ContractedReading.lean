module

public import Application.LastReading
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Terminal frequency bound for the contracted long generators
-/

public section

open Module Real
open scoped RealInnerProductSpace
namespace PriceEntropy

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- All observations after the prescribed cutoff are small, even at the
upper edge of the frequency band. The coordinate size is charged on
the whole step vector Nβ. -/
theorem contracted_reading_lt (D : E ≃L[ℝ] E) (u β : E)
    {T H : ℝ} {N : ℕ} (hH : 0 < H) (hD : ‖D.toContinuousLinearMap‖ ≤ exp (-H))
    (hu : ‖u‖ ≤ exp (2 * T)) (hb : (N : ℝ) * ‖β‖ ≤ exp T)
    (n : ℕ) (hn : ⌈3 * T / H⌉₊ ≤ n) :
    (N : ℝ) * |⟪u, (D.toLinearEquiv.toLinearMap ^ n) β⟫| < 10 := by
  let A := D.toLinearEquiv.toLinearMap
  have hpow (j : ℕ) : ‖(A ^ j) β‖ ≤ exp (-(j * H)) * ‖β‖ := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ',mul_apply_eq_comp,Nat.cast_succ,add_mul,one_mul,neg_add_rev,exp_add,mul_assoc]
      exact (D.toContinuousLinearMap.le_opNorm ((A ^ j) β)).trans
        (mul_le_mul hD ih (norm_nonneg _) (exp_pos _).le)
  have hn' := (div_le_iff₀ hH).mp (le_trans (Nat.le_ceil (3 * T / H)) (Nat.cast_le.mpr hn))
  calc
    _ ≤ (N : ℝ) * (exp (2 * T) * (exp (-(n * H)) * ‖β‖)) :=
      mul_le_mul_of_nonneg_left ((abs_real_inner_le_norm _ _).trans
        (mul_le_mul hu (hpow n) (norm_nonneg _) (exp_pos _).le)) (Nat.cast_nonneg _)
    _ = exp (2 * T) * exp (-(n * H)) * ((N : ℝ) * ‖β‖) := by ring
    _ ≤ exp (2 * T) * exp (-(n * H)) * exp T := mul_le_mul_of_nonneg_left hb (by positivity)
    _ ≤ 1 := by rw [← exp_add,← exp_add,exp_le_one_iff]; linarith only [hn']
    _ < 10 := by norm_num

end PriceEntropy
