module

public import Application.WeightedMoment
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The pointwise denominator in the integrated incidence estimate

The match mean uses the restricted matches. The counting theorem sees
full matches with zero weights off the endpoint square.
-/

@[expose] public section

open Finset Real

namespace PriceEntropy

variable {G Y : Type*} [Fintype G] [DecidableEq G] [Fintype Y] [DecidableEq Y]
  {M : G → Finset Y} {T : Finset G} {n K C B H δ : ℝ} {w : Y → ℝ}

/-- The function b at a fixed output pair, using the ambient square size. -/
noncomputable def testPower (n : ℝ) (w : Y → ℝ) : ℝ :=
  (∑ y, w y ^ (4 / 3 : ℝ)) / n ^ 2

/-- The integral of a test under a uniform match law. Empty sets give zero. -/
noncomputable def matchMean (S : Finset Y) (w : Y → ℝ) : ℝ :=
  (∑ y ∈ S, w y) / (S.card : ℝ)

/-- Motion reference weight for the tests, using restricted cardinalities. -/
noncomputable def refMass (n : ℝ) (S : Finset Y) : ℝ :=
  (S.card : ℝ) ^ 2 / (n ^ 3 * log (2 * n))

/-- Explicit weighted incidence constant at logarithmic test depth H. -/
noncomputable def testConstant (C H : ℝ) : ℝ :=
  (2 * (1 + H)) ^ 2 * (100 * (8 * C) ^ 3)

omit [Fintype Y] in
private theorem cancel_mean (M V : Finset Y) (hw : ∀ y ∉ V, w y = 0) :
    ((M ∩ V).card : ℝ) ^ 2 * matchMean (M ∩ V) w ^ 2 = (∑ y ∈ M, w y) ^ 2 := by
  have he : ∑ y ∈ M ∩ V, w y = ∑ y ∈ M, w y :=
    sum_subset inter_subset_left (fun y hy h => hw y fun hv => h (mem_inter.mpr ⟨hy, hv⟩))
  rw [← he, ← mul_pow, matchMean]
  by_cases h : M ∩ V = ∅
  · simp [h]
  · rw [mul_div_cancel₀ _ (by exact_mod_cast card_ne_zero.mpr (nonempty_iff_ne_empty.mpr h))]

private theorem divide_floor {b e : ℝ} (hb : 0 ≤ b) (hd : 0 < δ) (he : 0 ≤ e) :
    (4 * b ^ (3 / 2 : ℝ) + e) / √(b + δ) ≤ 4 * b + e / √δ := by
  rw [add_div]
  refine add_le_add ?_ (div_le_div_of_nonneg_left he (sqrt_pos_of_pos hd)
    (sqrt_le_sqrt (le_add_of_nonneg_left hb)))
  rw [div_le_iff₀ (by positivity), show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num,
    rpow_add_of_nonneg hb (by norm_num) (by norm_num), rpow_one, ← sqrt_eq_rpow, ← mul_assoc]
  exact mul_le_mul_of_nonneg_left (sqrt_le_sqrt (le_add_of_nonneg_right hd.le)) (by positivity)

/-- The pointwise estimate of §4.3 on the common support of the tests.
The main term is proportional to b even if b vanishes. -/
theorem MiddleGeometry.pointwise_test (h : MiddleGeometry M T n K C)
    (hk : (8 * C) ^ 2 ≤ K) (hB : 0 < B) (hH : 0 ≤ H) (hd : 0 < δ)
    (V : Finset Y) (hw : ∀ y, 0 ≤ w y) (hu : ∀ y, w y ≤ B) (hv : ∀ y ∉ V, w y = 0) :
    (∑ g, refMass n (M g ∩ V) * (matchMean (M g ∩ V) w ^ 2 / √(testPower n w + δ))) ≤
      testConstant C H * (4 * testPower n w + (B ^ 2 / √K + B ^ 2 * exp (-2 * H)) / √δ) := by
  have hn : 0 < n := by linarith [h.size]
  have hL := one_le_log_twice h.size
  have hb : 0 ≤ testPower n w :=
    div_nonneg (sum_nonneg fun y _ => rpow_nonneg (hw y) _) (sq_nonneg _)
  have hc := h.constant
  have hz : 0 ≤ testConstant C H := by unfold testConstant; positivity
  have hp : 0 < n ^ 3 * log (2 * n) := by positivity
  have hi := h.weighted_moment hk hB hw hu hH
  let e := B ^ 2 / √K + B ^ 2 * exp (-2 * H)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (divide_floor hb hd
    (show 0 ≤ e by unfold e; positivity)) hz)
  simp only [refMass, div_mul_div_comm, cancel_mean _ V hv]
  conv_lhs => simp only [div_eq_mul_inv, ← sum_mul]
  rw [← div_eq_mul_inv]
  rw [← div_div, ← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [div_le_iff₀ hp]
  unfold testConstant testPower
  exact hi.trans_eq (by ring)

end PriceEntropy
