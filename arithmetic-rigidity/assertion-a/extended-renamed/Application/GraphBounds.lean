module

public import Application.GraphSections
public import Reusable.MeasureTheory.BoundedMarginal
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Bounds for graph normalizations and the Gaussian error

These estimates give integrability uniformly over the choice of test and
plane at fixed parameters. No regularity in the first coordinate besides
measurability is necessary. No comparison with a nearby plane is used here.
-/

public section

open MeasureTheory Real

namespace PriceEntropy

/-- The tangent error is negligible even after the exponential loss in the
ambient dimension used in the crude Gaussian moment bound. -/
theorem tangentError_le {Q J : ℝ} {D : ℕ} (hQ : 4 ≤ Q) (hJ : Q ^ 12 ≤ J)
    (hd : (D : ℝ) ≤ 80 * Q ^ 2) :
    tangentError D (exp (J / 8)) (exp (Q ^ 8)) ≤ exp (-Q) := by
  have hq : 1 ≤ Q := by linarith
  have h₁ : 256 ≤ Q ^ 4 :=
    le_trans (by norm_num : (256 : ℝ) ≤ 4 ^ 4) (pow_le_pow_left₀ (by norm_num) hQ 4)
  have h₂ : 4096 ≤ Q ^ 6 :=
    le_trans (by norm_num : (4096 : ℝ) ≤ 4 ^ 6) (pow_le_pow_left₀ (by norm_num) hQ 6)
  have h₃ : 256 * Q ^ 8 ≤ Q ^ 12 := by
    rw [show (12:ℕ) = 4 + 8 from rfl, pow_add]
    exact mul_le_mul_of_nonneg_right h₁ (by positivity)
  have h₄ : 4096 * Q ^ 2 ≤ Q ^ 8 := by
    rw [show (8:ℕ) = 6 + 2 from rfl, pow_add]
    exact mul_le_mul_of_nonneg_right h₂ (sq_nonneg _)
  have h₅ : Q ^ 8 ≤ J / 8 := by linarith only [hJ,h₃, show 0 ≤ Q ^ 8 by positivity]
  let r := exp (Q ^ 8) / exp (J / 8)
  have hr : r ≤ 1 := (div_le_one (exp_pos _)).mpr (exp_le_exp.mpr h₅)
  have hr' : 0 ≤ r := by unfold r; positivity
  refine le_trans (b := 48 * r * 2 ^ D) ?_ ?_
  · change 6 * (r + r ^ 2) * _ ≤ _
    linarith only [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hr hr')
      (show 0 ≤ (2:ℝ) ^ D by positivity)]
  unfold r
  rw [← log_le_log_iff (by positivity) (exp_pos _), log_mul (by positivity) (by positivity),
    log_mul (by positivity) (by positivity), log_div (by positivity) (by positivity),
    log_pow, log_exp, log_exp, log_exp]
  have hlog := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2))
    (Nat.cast_nonneg (α := ℝ) D)
  linarith only [hlog, log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 48),
    hJ, hd, h₃, h₄, hQ, le_self_pow₀ hq (by decide : (2:ℕ) ≠ 0)]

variable {X T : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]
  [NormedAddCommGroup T] [InnerProductSpace ℝ T] [FiniteDimensional ℝ T]
  [MeasurableSpace T] [BorelSpace T]

/-- Quantitative bounds for the factors in (4.4), valid for every tangent.
In particular no positivity assumption on the squared marginal mass is needed. -/
theorem graph_factor_bounds {M R : ℝ} (hM : 0 < M)
    (e : X ≃ₗᵢ[ℝ] WithLp 2 (T × T)) (W : X × X → ℝ)
    (hm : Measurable W) (hw : ∀ u, 0 ≤ W u) (hu : ∀ u, W u ≤ M)
    (hsupp : ∀ u, W u ≠ 0 → ‖u.2‖ ≤ R)
    (h₁ : ∀ x, (∫ y, W (x,y) ^ (4 / 3 : ℝ)) = 1) (x : X) :
    let r := fun s => ∫ t, W (x, e.symm (WithLp.toLp 2 (t,s)))
    let V := volume.real (Metric.closedBall (0 : T) R)
    (∀ s, r s ≤ V * M) ∧
      1 / ((M ^ (1/3 : ℝ)) ^ 2 * (V + 1)) ≤ (∫ s, r s ^ 2) ∧
      (∫ s, r s ^ 2) ≤ V * (V * M) ^ 2 := by
  let a (v : T × T) := e.symm (WithLp.toLp 2 v)
  have ha : MeasurePreserving a (volume.prod volume) volume :=
    e.symm.measurePreserving.comp (WithLp.volume_preserving_toLp T T)
  let f := fun v => W (x, a v)
  have hf : Measurable f := hm.comp (measurable_const.prodMk ha.measurable)
  have ho (v) (h : f v ≠ 0) : v.1 ∈ Metric.closedBall (0:T) R ∧ v.2 ∈ Metric.closedBall (0:T) R := by
    have hR : ‖a v‖ ≤ R := hsupp (x,a v) h
    unfold a at hR
    rw [e.symm.norm_map] at hR
    rw [Metric.mem_closedBall, dist_zero_right, Metric.mem_closedBall, dist_zero_right]
    exact ⟨(WithLp.norm_fst_le T (WithLp.toLp 2 v)).trans hR,
      (WithLp.norm_snd_le T (WithLp.toLp 2 v)).trans hR⟩
  have h : (∫ v, f v ^ (1 + 1 / 3 : ℝ) ∂volume.prod volume) = 1 := by
    have hF : Measurable (fun y => W (x,y) ^ (4/3 : ℝ)) :=
      (hm.comp (measurable_const.prodMk measurable_id)).pow_const _
    rw [show (1 + 1 / 3 : ℝ) = 4/3 by norm_num]
    exact (integral_map ha.aemeasurable hF.aestronglyMeasurable).symm.trans
      (by rw [ha.map_eq]; exact h₁ x)
  exact squared_marginal_bounds Metric.isClosed_closedBall.measurableSet
    measure_closedBall_lt_top.ne hM (by norm_num : (0:ℝ) ≤ 1/3) hf
    (fun _ => hw _) (fun _ => hu _) ho h

end PriceEntropy
