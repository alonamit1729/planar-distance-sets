module

public import Application.GramChart
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.Linarith

/-!
# Smooth Frobenius-radial truncations in the two-column chart

The transition takes place on the shell between squared radii `n ^ 2` and
`n ^ 2 + 1`. This also works at index zero without a separate definition.
-/

@[expose] public section

open Filter Metric
open scoped Topology ContDiff

namespace PriceEntropy

variable {K : Type*} [RCLike K]
local notation "V" => EuclideanSpace K (Fin 2)

/-- A smooth radial cutoff equal to one on the closed Frobenius ball of radius `n`. -/
noncomputable def gramCutoff (n : ℕ) (y : V × V) : ℝ :=
  Real.smoothTransition ((n : ℝ) ^ 2 + 1 - frobSq y)

/-- The squared norms make the cutoff smooth at zero as well as off the origin. -/
theorem contDiff_gramCutoff (K : Type*) [RCLike K] (n : ℕ) :
    ContDiff ℝ ∞ (gramCutoff (K := K) n) := by
  apply Real.smoothTransition.contDiff.comp
  exact contDiff_const.sub ((contDiff_fst.norm_sq K).add (contDiff_snd.norm_sq K))

/-- Continuity of the Gram cutoff. -/
theorem continuous_gramCutoff (K : Type*) [RCLike K] (n : ℕ) :
    Continuous (gramCutoff (K := K) n) :=
  (contDiff_gramCutoff K n).continuous

/-- The support fits inside a compact ball in the product norm. -/
theorem compact_gramCutoff (K : Type*) [RCLike K] (n : ℕ) :
    HasCompactSupport (gramCutoff (K := K) n) := by
  apply HasCompactSupport.intro (isCompact_closedBall 0 (Real.sqrt ((n : ℝ) ^ 2 + 1)))
  intro y hy
  apply Real.smoothTransition.zero_of_nonpos
  apply sub_nonpos.mpr
  by_contra! h
  apply hy
  rw [mem_closedBall, dist_zero_right, Prod.norm_def]
  unfold frobSq at h
  exact max_le (Real.le_sqrt_of_sq_le (le_trans (le_add_of_nonneg_right (sq_nonneg _)) h.le))
    (Real.le_sqrt_of_sq_le (le_trans (le_add_of_nonneg_left (sq_nonneg _)) h.le))

/-- The cutoff is a nonnegative multiplier bounded by one. -/
theorem gramCutoff_bounds (n : ℕ) (y : V × V) :
    0 ≤ gramCutoff n y ∧ gramCutoff n y ≤ 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

/-- Below the inner squared radius, the cutoff is exactly one. -/
theorem gramCutoff_eq_one {n : ℕ} {y : V × V} (h : frobSq y ≤ (n : ℝ) ^ 2) :
    gramCutoff n y = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

/-- The cutoff is unchanged under any variation preserving the Frobenius norm. -/
theorem gramCutoff_radial (n : ℕ) {y z : V × V} (h : frobSq y = frobSq z) :
    gramCutoff n y = gramCutoff n z := by
  rw [gramCutoff, gramCutoff, h]

/-- At every fixed matrix the cutoffs converge to one. -/
theorem tendsto_gramCutoff (y : V × V) :
    Tendsto (fun n => gramCutoff n y) atTop (𝓝 1) := by
  have ht : Tendsto (fun n : ℕ => (n : ℝ) ^ 2) atTop atTop :=
    (tendsto_pow_atTop (by decide : 2 ≠ 0)).comp tendsto_natCast_atTop_atTop
  apply tendsto_const_nhds.congr'
  filter_upwards [ht.eventually (eventually_ge_atTop (frobSq y))] with n hn
  exact (gramCutoff_eq_one hn).symm

end PriceEntropy
