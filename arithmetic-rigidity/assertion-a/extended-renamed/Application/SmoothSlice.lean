module

public import Application.GramTruncation
public import Application.SliceEnvelope
public import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.Positivity

/-!
# Smooth admissible slice tests

Every test constructed here satisfies the compact support, Lipschitz,
positivity near zero and normalization requirements in Price §3.
-/

@[expose] public section

open MeasureTheory Real Filter Topology

namespace PriceEntropy

variable {K : Type*} [RCLike K]
local notation "V" => EuclideanSpace K (Fin 2)
local notation "Y" => V × V
local notation "β" => (Module.finrank ℝ K : ℝ)
open scoped ContDiff

/-- A smooth test with all the conditions of §3. -/
structure SmoothSliceTest (w : Y → ℝ) : Prop extends IsSliceTest w where
  smooth : ContDiff ℝ ∞ w
  positive : 0 < w 0

/-- Smooth compact tests have a finite Lipschitz constant and are positive
on a neighborhood of zero when they are positive there. -/
theorem SmoothSliceTest.regularity {w : Y → ℝ} (h : SmoothSliceTest w) :
    (∃ C, LipschitzWith C w) ∧ ∀ᶠ y in 𝓝 0, 0 < w y :=
  ⟨ContDiff.lipschitzWith_of_hasCompactSupport h.compact h.smooth (by simp),
    h.cont.continuousAt.eventually_const_lt h.positive⟩

/-- Smoothness of the compact truncation also at zero and on singular matrices. -/
theorem contDiff_cutGram (K : Type*) [RCLike K] (n : ℕ) :
    ContDiff ℝ ∞ (cutGram (K := K) n) := by
  have h (i : Fin 2) : ContDiff ℝ ∞ (fun x : EuclideanSpace K (Fin 2) => x i) :=
    ((EuclideanSpace.proj (𝕜 := K) i).restrictScalars ℝ).contDiff
  have hd : ContDiff ℝ ∞ (fun y : EuclideanSpace K (Fin 2) × EuclideanSpace K (Fin 2) =>
      y.1 0 * y.2 1 - y.1 1 * y.2 0) :=
    (((h 0).comp contDiff_fst).mul ((h 1).comp contDiff_snd)).sub
      (((h 1).comp contDiff_fst).mul ((h 0).comp contDiff_snd))
  have hg : ContDiff ℝ ∞ (gramWeight (K := K)) :=
    ((contDiff_const.add (contDiff_fst.norm_sq K)).add
      (contDiff_snd.norm_sq K)).add (hd.norm_sq K)
  exact (contDiff_gramCutoff K n).mul (hg.rpow_const_of_ne fun y => (gramWeight_pos y).ne')

/-- Normalization preserves the full admissible class. -/
theorem smoothSliceTest_normalize {w : Y → ℝ} (hd : ContDiff ℝ ∞ w)
    (hs : HasCompactSupport w) (hp : ∀ y, 0 ≤ w y) (h0 : 0 < w 0) :
    SmoothSliceTest (normalizeSliceTest w) := by
  have hc : Continuous (fun y => |w y| ^ (4/3:ℝ)) :=
    hd.continuous.abs.rpow_const (fun _ => Or.inr (by positivity))
  have hc' : HasCompactSupport (fun y => |w y| ^ (4/3:ℝ)) := by
    refine HasCompactSupport.intro (K := tsupport w) hs ?_
    intro y hy
    have : w y = 0 := by_contra fun h => hy (subset_tsupport _ h)
    simp [this, zero_rpow (by norm_num : (4/3:ℝ) ≠ 0)]
  have hz : 0 < slicePower w :=
    integral_pos_of_integrable_nonneg_ne_zero (x := 0) hc
      (hc.integrable_of_hasCompactSupport hc') (fun _ => rpow_nonneg (abs_nonneg _) _)
      (rpow_pos_of_pos (abs_pos.mpr h0.ne') _).ne'
  let c := slicePower w ^ (-(3 / 4) : ℝ)
  have hc0 : 0 < c := rpow_pos_of_pos hz _
  exact ⟨⟨continuous_const.mul hd.continuous, hs.mul_left (f := fun _ => c),
    fun y => mul_nonneg hc0.le (hp y), normalizeSliceTest_power hp hz⟩,
    contDiff_const.mul hd, mul_pos hc0 h0⟩

/-- The base test is strictly positive at zero for every cutoff. -/
theorem cutGram_zero (K : Type*) [RCLike K] (n : ℕ) :
    cutGram (K := K) n 0 = gramTest (K := K) 0 := by
  have h : frobSq (K := K) 0 ≤ (n:ℝ)^2 := by simp [frobSq]
  rw [cutGram, Pi.mul_apply, gramCutoff_eq_one h, one_mul]

/-- Every normalized base truncation is admissible. -/
theorem smoothSliceTest_cutGram (K : Type*) [RCLike K] (n : ℕ) :
    SmoothSliceTest (normalizeSliceTest (cutGram (K := K) n)) :=
  smoothSliceTest_normalize (contDiff_cutGram K n) (compact_gramCutoff K n).mul_right
    (fun y => (cutGram_bounds n y).1) (by rw [cutGram_zero]; exact gramTest_pos _)

end PriceEntropy
