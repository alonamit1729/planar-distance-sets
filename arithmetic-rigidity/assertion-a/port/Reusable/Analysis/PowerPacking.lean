module

public import Reusable.Analysis.ProjectionNet
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Packing with a lower bound on a power of separation

For an indexed family in a normed space, a product of coordinate
differences may give a lower bound on the dimension-th power of its
separation. Expressing the volume estimate in the same power avoids
taking roots in applications.
-/

public section
open Module
namespace Metric

/-- For a positive exponent bounding the dimension, use that exponent
both to measure point separation and to estimate the packing cost. -/
theorem card_mul_le_of_pow_separation_of_finrank_le {α E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {s : Finset α} {x : α → E} {D R : ℝ}
    (d : ℕ) (hd : 0 < d) (he : finrank ℝ E ≤ d) (hD : 0 < D) (hR : 0 < R) (hDR : D ≤ R ^ d)
    (hdiam : ∀ i ∈ s, ∀ j ∈ s, ‖x i - x j‖ ≤ R)
    (hsep : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → D ≤ ‖x i - x j‖ ^ d) :
    (s.card : ℝ) * D ≤ (3 * R) ^ d := by
  rcases s.eq_empty_or_nonempty with rfl | ⟨k,hk⟩
  · simp only [Finset.card_empty, Nat.cast_zero, zero_mul]
    positivity
  let r := D ^ (d : ℝ)⁻¹
  have hr : 0 < r := Real.rpow_pos_of_pos hD _
  have hrpow : r ^ d = D := Real.rpow_inv_natCast_pow hD.le hd.ne'
  have hle : r ≤ R := le_of_pow_le_pow_left₀ hd.ne' hR.le (hrpow.le.trans hDR)
  have hp : (s : Set α).PairwiseDisjoint (fun i => ball (x i - x k) (r/2)) := by
    intro i hi j hj hij
    apply ball_disjoint_ball
    rw [add_halves, dist_sub_right, dist_eq_norm]
    exact le_of_pow_le_pow_left₀ hd.ne' (norm_nonneg _) (hrpow.le.trans (hsep i hi j hj hij))
  have hc := card_le_of_disjoint_ball_family (s := s) (x := fun i => x i - x k) hR.le
    (half_pos hr) (fun i hi => hdiam i hi k hk) hp
  have hbase : 1 ≤ 1 + R / (r/2) := le_add_of_nonneg_right (by positivity)
  have hc' := hc.trans (pow_le_pow_right₀ hbase he)
  refine (mul_le_mul_of_nonneg_right hc' hD.le).trans ?_
  rw [← hrpow, ← mul_pow]
  apply pow_le_pow_left₀ (by positivity)
  rw [add_mul, one_mul, div_div_eq_mul_div, div_mul_cancel₀ _ hr.ne']
  linarith only [hle]

/-- A family of diameter at most `R` and separation at least the
dimension-th root of `D` has cardinality at most `(3 * R)^d / D`
when that root is at most `R`. The dimension must be positive since
in dimension zero the power bound permits repeated points. -/
theorem card_mul_le_of_pow_separation {α E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {s : Finset α} {x : α → E} {D R : ℝ}
    (hd : 0 < finrank ℝ E) (hD : 0 < D) (hR : 0 < R) (hDR : D ≤ R ^ finrank ℝ E)
    (hdiam : ∀ i ∈ s, ∀ j ∈ s, ‖x i - x j‖ ≤ R)
    (hsep : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → D ≤ ‖x i - x j‖ ^ finrank ℝ E) :
    (s.card : ℝ) * D ≤ (3 * R) ^ finrank ℝ E :=
  card_mul_le_of_pow_separation_of_finrank_le (x := x) (finrank ℝ E) hd le_rfl
    hD hR hDR hdiam hsep

end Metric
