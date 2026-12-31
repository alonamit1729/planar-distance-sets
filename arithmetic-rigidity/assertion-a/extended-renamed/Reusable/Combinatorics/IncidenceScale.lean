module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Choosing an integral interpolation scale from an incidence excess -/

public section
namespace Real

/-- If an incidence count exceeds the two-thirds-power bound with constant
`32`, one third of each average degree still leaves room for an integral
interpolation parameter. The second average controls the degree budget and
the first supplies the square factor in the dimension comparison. -/
theorem exists_incidence_scale {m n I : ℝ} (hm : 0 < m) (hn : 0 < n)
    (h : 32 * ((n * m) ^ (2 / 3 : ℝ) + n + m) < I) :
    1 < I / (3 * n) ∧ ∃ t : ℕ, 0 < t ∧ 4 * (t : ℝ) ≤ I / (3 * m) ∧
      32 * m < (t : ℝ) * (I / (3 * n)) ^ 2 := by
  have hp : 0 < (n * m) ^ (2 / 3 : ℝ) := by positivity
  have hs : 8 < I / (3 * m) := by
    apply (lt_div_iff₀ (by positivity)).mpr
    linarith
  refine ⟨(lt_div_iff₀ (by positivity)).mpr (by linarith), ?_⟩
  let t := ⌊I / (3 * m) / 4⌋₊
  have ht : I / (3 * m) / 8 < t := by
    unfold t
    linarith [Nat.lt_floor_add_one (I / (3 * m) / 4)]
  refine ⟨t, Nat.cast_pos (α := ℝ) |>.mp (by linarith), ?_, ?_⟩
  · unfold t
    linarith [Nat.floor_le (show 0 ≤ I / (3 * m) / 4 by linarith)]
  have hc : 32 * (n * m) ^ (2 / 3 : ℝ) < I := by linarith
  have hcube := pow_lt_pow_left₀ hc (by positivity) (show (3 : ℕ) ≠ 0 by decide)
  rw [mul_pow, ← rpow_mul_natCast (by positivity), show (2 / 3 : ℝ) * ↑(3 : ℕ) = 2 by
    norm_num, rpow_two] at hcube
  apply lt_of_lt_of_le _ (mul_le_mul_of_nonneg_right ht.le (sq_nonneg _))
  field_simp
  linarith only [hcube, sq_nonneg (n * m)]

end Real
