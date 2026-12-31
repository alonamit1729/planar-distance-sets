module

public import Application.GramChart
import Reusable.MeasureTheory.BoundedMarginal
import Reusable.Analysis.Matrix.DetStretch
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Uniform logarithmic bounds for the slice scores

Compact support bounds the two chart variables in a common ball, independently
of the unit direction. Normalization and boundedness then give a strictly positive
lower bound and a finite upper bound for the squared marginal. Applying (3.2)
costs at most the real row dimension times the logarithmic operator-norm cap.
-/

public section

open MeasureTheory Real Metric Matrix

namespace PriceEntropy

variable {K : Type*} [RCLike K]
local notation "V" => EuclideanSpace K (Fin 2)
local notation "Mat" => Matrix (Fin 2) (Fin 2) K

/-- Positive marginal and bounded logarithm, uniformly over the unit sphere. -/
theorem bounded_log_sliceC_unit {w : V × V → ℝ}
    (hw : Continuous w) (hc : HasCompactSupport w) (hn : ∀ y, 0 ≤ w y)
    (h1 : (∫ y, w y ^ (4 / 3 : ℝ)) = 1) :
    ∃ L : ℝ, ∀ u : V, ‖u‖ = 1 → 0 < sliceC u w ∧ |log (sliceC u w)| ≤ L := by
  obtain ⟨m, hm⟩ := hc.exists_bound_of_continuous hw
  let M := max m 1
  have hM : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hb (y : V × V) : w y ≤ M := by
    rw [← Real.norm_of_nonneg (hn y)]
    exact (hm y).trans (le_max_left _ _)
  have hf : Continuous (frobSq (K := K)) :=
    (continuous_fst.norm.pow 2).add (continuous_snd.norm.pow 2)
  obtain ⟨R, hR⟩ := (IsCompact.image (s := tsupport w) hc hf).bddAbove
  let S := closedBall (0 : V) (√R)
  let a := volume.real S
  have ha : 0 ≤ a := measureReal_nonneg
  let c := 1 / ((M ^ (1 / 3 : ℝ)) ^ 2 * (a + 1))
  let d := a * (a * M) ^ 2
  have hc' : 0 < c := by unfold c; positivity
  refine ⟨max (-log c) (log d), fun u hu => ?_⟩
  let g := offsetChart u ∘ Prod.swap
  have hg : MeasurePreserving g (volume.prod volume) volume := by
    let : MeasurableSpace K := borel K
    have : BorelSpace K := ⟨rfl⟩
    exact (measurePreserving_offsetChart hu).comp Measure.measurePreserving_swap
  have hs (z : V × V) (hz : (w ∘ g) z ≠ 0) : z.1 ∈ S ∧ z.2 ∈ S := by
    have hr : frobSq (g z) ≤ R := hR ⟨g z, subset_tsupport w hz, rfl⟩
    change frobSq (offsetChart u (z.2, z.1)) ≤ R at hr
    rw [frobSq_chart hu] at hr
    simp only [S, mem_closedBall, dist_zero_right]
    exact ⟨le_sqrt_of_sq_le ((le_add_of_nonneg_left (sq_nonneg _)).trans hr),
      le_sqrt_of_sq_le ((le_add_of_nonneg_right (sq_nonneg _)).trans hr)⟩
  have hpow : (∫ z, (w ∘ g) z ^ (1 + 1 / 3 : ℝ) ∂volume.prod volume) = 1 := by
    rw [show (1 + 1 / 3 : ℝ) = 4 / 3 by ring]
    have hf' : Measurable (fun y => w y ^ (4 / 3 : ℝ)) := hw.measurable.pow_const _
    exact (integral_map hg.measurable.aemeasurable hf'.aestronglyMeasurable).symm.trans
      (by rw [hg.map_eq]; exact h1)
  have h : c ≤ sliceC u w ∧ sliceC u w ≤ d :=
    (squared_marginal_bounds (S := S) measurableSet_closedBall measure_closedBall_lt_top.ne
      hM (by positivity : (0 : ℝ) ≤ 1 / 3) (hw.measurable.comp hg.measurable)
      (fun z => hn (g z)) (fun z => hb (g z)) hs hpow).2
  have hp := hc'.trans_le h.1
  refine ⟨hp, abs_le.mpr ⟨?_, (log_le_log hp h.2).trans (le_max_right _ _)⟩⟩
  exact neg_le.mpr ((neg_le_neg (log_le_log hc' h.1)).trans (le_max_left _ _))

/-- A normalized continuous compact test has positive squared marginals with
uniformly bounded logarithms under all the allowed determinant-one changes
in Price §3. The bound is independent of the direction and the matrix. -/
theorem bounded_log_sliceC (D : ℝ) {w : V × V → ℝ}
    (hw : Continuous w) (hc : HasCompactSupport w) (hn : ∀ y, 0 ≤ w y)
    (h1 : (∫ y, w y ^ (4 / 3 : ℝ)) = 1) :
    ∃ L : ℝ, ∀ u : V, ‖u‖ = 1 → ∀ B : Mat, B.det = 1 →
      ‖B.toEuclideanLin.toContinuousLinearMap‖ ≤ exp (10 * D) →
      0 < sliceC u (w ∘ leftColumns B) ∧ |log (sliceC u (w ∘ leftColumns B))| ≤ L := by
  obtain ⟨L, hL⟩ := bounded_log_sliceC_unit hw hc hn h1
  let n := 2 * Module.finrank ℝ K
  refine ⟨(n : ℝ) * (10 * D) + L, fun u hu B hdet hB => ?_⟩
  have hlow : exp (-(10 * D)) ≤ ‖B.toEuclideanLin u‖ := by
    rw [exp_neg, ← one_div, div_le_iff₀ (exp_pos _)]
    have h := B.norm_det_mul_norm_le_norm_apply_mul_opNorm_fin_two u
    rw [hdet, norm_one, hu, mul_one] at h
    exact h.trans (mul_le_mul_of_nonneg_left hB (norm_nonneg _))
  have hhigh : ‖B.toEuclideanLin u‖ ≤ exp (10 * D) := by
    have h := B.toEuclideanLin.toContinuousLinearMap.le_opNorm u
    rw [hu, mul_one] at h
    exact h.trans hB
  have hp := (exp_pos _).trans_le hlow
  have hlog : |log ‖B.toEuclideanLin u‖| ≤ 10 * D := by
    have hl := log_le_log (exp_pos _) hlow
    have hh := log_le_log hp hhigh
    rw [log_exp] at hl hh
    exact abs_le.mpr ⟨hl, hh⟩
  obtain ⟨hc', hl⟩ := hL _ (directionImage_unit hp)
  rw [sliceC_map hu hdet hp hw hc]
  refine ⟨mul_pos (inv_pos.mpr (pow_pos hp _)) hc', ?_⟩
  rw [log_mul (inv_ne_zero (pow_pos hp _).ne') hc'.ne', log_inv, log_pow]
  apply (abs_add_le _ _).trans
  rw [abs_neg, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
  exact add_le_add (mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg _)) hl

end PriceEntropy
