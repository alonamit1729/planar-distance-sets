module

public import Application.EventMoment
import Reusable.Combinatorics.DyadicWeights
import Reusable.Combinatorics.SuperlevelMoment
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Weighted incidence bound for the smoothing test

Square the sum of weights along each motion before averaging over motions.
The price of passing from restricted moments to general weights is quadratic
in the number of levels. The lower order term retains the full cutoff decay.
-/

public section

open Finset Real

namespace PriceEntropy.MiddleGeometry

private theorem sum_sq_levels {G : Type*} [Fintype G] {U : ℝ} {m : ℕ}
    {v x : G → ℝ} {f : ℕ → G → ℝ}
    (hv : ∀ g, 0 ≤ v g) (hb : ∀ g, v g ≤ x g + ∑ i ∈ range m, f i g)
    (hx : ∑ g, x g ^ 2 ≤ U) (hf : ∀ i, ∑ g, f i g ^ 2 ≤ U) :
    ∑ g, v g ^ 2 ≤ ((m : ℝ) + 1) ^ 2 * U := by
  let a : ℕ → G → ℝ := fun i => Nat.casesOn i x f
  have ha (i) : ∑ g, a i g ^ 2 ≤ U := by
    cases i with
    | zero => exact hx
    | succ i => exact hf i
  calc
    _ ≤ ∑ g, ((m : ℝ) + 1) * ∑ i ∈ range (m + 1), a i g ^ 2 := by
      refine sum_le_sum fun g _ => ?_
      have hg : v g ≤ ∑ i ∈ range (m + 1), a i g := by
        rw [sum_range_succ', add_comm]
        exact hb g
      refine (pow_le_pow_left₀ (hv g) hg 2).trans ?_
      simpa using sum_mul_sq_le_sq_mul_sq (range (m + 1)) (fun _ => (1 : ℝ)) (fun i => a i g)
    _ ≤ _ := by
      rw [← mul_sum, sum_comm, sq, mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      simpa [nsmul_eq_mul] using sum_le_card_nsmul (range (m+1)) (fun i => ∑ g, a i g ^ 2)
        U (fun i _ => ha i)

variable {G Y : Type*} [Fintype G] [DecidableEq G] [Fintype Y] [DecidableEq Y]
  {M : G → Finset Y} {T : Finset G} {n K C R B : ℝ} {w : Y → ℝ}

/-- The weighted square bound in dyadic form. Use m at least twice the desired
logarithmic depth. For the cutoff take R equal to the square root of K. -/
theorem weighted_moment_dyadic (h : MiddleGeometry M T n K C)
    (hr : 8 * C ≤ R) (hrk : R ^ 2 ≤ K) (hB : 0 < B) (hw : ∀ y, 0 ≤ w y)
    (hu : ∀ y, w y ≤ B) (m : ℕ) :
    ∑ g, (∑ y ∈ M g, w y) ^ 2 ≤
      ((m : ℝ) + 1) ^ 2 * (100 * (8 * C) ^ 3 * (n ^ 3 * log (2 * n)) *
        (4 * ((∑ y, w y ^ (4 / 3 : ℝ)) / n ^ 2) ^ (3 / 2 : ℝ) +
          B ^ 2 / R + (B / 2 ^ m) ^ 2)) := by
  have hc := h.constant
  have hn : 0 < n := by linarith [h.size]
  have hL := one_le_log_twice h.size
  have hp : 0 < R := by linarith
  have hs : 0 ≤ ∑ y, w y ^ (4 / 3 : ℝ) := sum_nonneg fun y _ => rpow_nonneg (hw y) _
  let Z := 100 * (8 * C) ^ 3 * (n ^ 3 * log (2 * n))
  have hz : 0 ≤ Z := by unfold Z; positivity
  let b (i : ℕ) := B / 2 ^ i
  let E (i : ℕ) := univ.filter fun y => b i / 2 ≤ w y
  let f (i : ℕ) (g : G) := b i * ((M g ∩ E i).card : ℝ)
  let x (g : G) := b m * ((M g).card : ℝ)
  apply sum_sq_levels (f := f) (x := x) (fun _ => sum_nonneg fun y _ => hw y)
  · intro g
    refine (sum_le_dyadic_superlevels (m := m) hB hu (M g)).trans_eq ?_
    refine congrArg (x g + ·) (sum_congr rfl fun i _ => ?_)
    have hE : (M g).filter (fun y => B / 2 ^ (i + 1) ≤ w y) = M g ∩ E i := by
      ext y
      simp [E, b, pow_succ, div_div]
    rw [hE]
  · simp only [x, mul_pow (b m), ← mul_sum]
    have hZ : 80 * C ^ 2 * (n ^ 3 * log (2 * n)) ≤ Z := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      nlinarith [mul_le_mul_of_nonneg_right hc (sq_nonneg C)]
    refine (mul_le_mul_of_nonneg_left ((h.sum_sq_le (S := M) fun _ => Subset.rfl).trans hZ)
      (sq_nonneg _)).trans ?_
    rw [mul_comm _ Z]
    apply mul_le_mul_of_nonneg_left _ hz
    exact le_add_of_nonneg_left (by positivity)
  · intro i
    simp only [f, mul_pow (b i), ← mul_sum]
    have hbi : 0 < b i := by unfold b; positivity
    have hle : b i ≤ B := div_le_self hB.le (one_le_pow₀ one_le_two)
    refine (mul_le_mul_of_nonneg_left (h.event_second_moment hr hrk (E i)) (sq_nonneg _)).trans ?_
    rw [mul_left_comm]
    apply mul_le_mul_of_nonneg_left _ hz
    rw [mul_add, ← mul_div_assoc, mul_one]
    exact (add_le_add (superlevel_rpow_le hbi (by positivity : 0 < n ^ 2) hw)
      (div_le_div_of_nonneg_right (pow_le_pow_left₀ hbi.le hle 2) hp.le)).trans
        (le_add_of_nonneg_right (sq_nonneg _))

/-- A finite version of (2.3) for large cutoffs with the error K^(-1/2).
Use the common constant of the middle geometry, not the spatial constant. -/
theorem weighted_moment (h : MiddleGeometry M T n K C)
    (hk : (8 * C) ^ 2 ≤ K) (hB : 0 < B) (hw : ∀ y, 0 ≤ w y)
    (hu : ∀ y, w y ≤ B) {H : ℝ} (hH : 0 ≤ H) :
    ∑ g, (∑ y ∈ M g, w y) ^ 2 ≤
      (2 * (1 + H)) ^ 2 * (100 * (8 * C) ^ 3 * (n ^ 3 * log (2 * n)) *
        (4 * ((∑ y, w y ^ (4 / 3 : ℝ)) / n ^ 2) ^ (3 / 2 : ℝ) +
          B ^ 2 / √K + B ^ 2 * exp (-2 * H))) := by
  have hc := h.constant
  have hn : 0 < n := by linarith [h.size]
  have hL := one_le_log_twice h.size
  have hp := (sq_nonneg _).trans hk
  have hs : 0 ≤ ∑ y, w y ^ (4 / 3 : ℝ) := sum_nonneg fun y _ => rpow_nonneg (hw y) _
  let m : ℕ := ⌈2 * H⌉₊
  have hm : 2 * H ≤ (m : ℝ) := Nat.le_ceil _
  have hml : (m : ℝ) + 1 ≤ 2 * (1 + H) := by
    have hm' : (m : ℝ) < 2 * H + 1 := Nat.ceil_lt_add_one (by positivity)
    linarith
  have hlog : 1 / 2 ≤ log 2 := by
    convert Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2) using 1
    norm_num
  have he : exp H ≤ 2 ^ m := by
    rw [← log_le_log_iff (exp_pos _) (by positivity), log_exp, log_pow]
    linarith [mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg m)]
  have hsq : (B / 2 ^ m) ^ 2 ≤ B ^ 2 * exp (-2 * H) := by
    refine (pow_le_pow_left₀ (by positivity)
      (div_le_div_of_nonneg_left hB.le (exp_pos _) he) 2).trans_eq ?_
    rw [div_pow, div_eq_mul_inv, ← exp_nat_mul, ← exp_neg]
    push_cast
    rw [neg_mul]
  refine (h.weighted_moment_dyadic (le_sqrt_of_sq_le hk) (sq_sqrt hp).le hB hw hu m).trans ?_
  exact mul_le_mul (pow_le_pow_left₀ (by positivity) hml 2)
    (mul_le_mul_of_nonneg_left (add_le_add_right hsq _) (by positivity))
    (by positivity) (by positivity)

end PriceEntropy.MiddleGeometry
