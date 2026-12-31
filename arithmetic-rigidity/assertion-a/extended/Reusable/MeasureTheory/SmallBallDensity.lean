module

public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.Tactic.FieldSimp

/-!
# A critical obstruction for inverse-power densities

A positive lower bound on the mass of every sufficiently small ball at
a point contradicts absolute continuity with respect to Haar measure.
Here the dimension exactly cancels the growth of the density.
-/

public section

open Metric

namespace MeasureTheory

/-- In real dimension twice the exponent, an inverse-power probability density
cannot have a denominator with uniform quadratic decay at a point. The law
need only be finite, and the denominator need not be measurable everywhere. -/
theorem no_inverse_pow_quadratic_zero {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [Nontrivial E] {μ ν : Measure E} [μ.IsAddHaarMeasure] [IsFiniteMeasure ν]
    {k : ℕ} {c : ℝ} {p : E → ℝ} (hd : Module.finrank ℝ E = 2 * k)
    (hν : ν ≪ μ) (hc : 0 < c)
    (h : ∀ᵐ y ∂μ, 0 < p y ∧ (ν.rnDeriv μ y).toReal = c * (p y ^ k)⁻¹)
    (x : E) {C : ℝ} (hC : 0 < C)
    (hb : ∀ v : E, ‖v‖ < 1 → ∀ t : ℝ, 0 < t → t ≤ 1 → p (x + t • v) ≤ C * t ^ 2) :
    False := by
  let m := μ.real (ball (0 : E) 1) * (c * (C ^ k)⁻¹)
  have hm : 0 < m := mul_pos
    (ENNReal.toReal_pos (measure_ball_pos μ 0 one_pos).ne' measure_ball_lt_top.ne)
    (mul_pos hc (inv_pos.mpr (pow_pos hC _)))
  have hz : ν {x} < ENNReal.ofReal m := by
    rw [hν (measure_singleton x)]
    exact ENNReal.ofReal_pos.mpr hm
  obtain ⟨U, hu, ho, hlt⟩ := Set.exists_isOpen_lt_of_lt _ _ hz
  obtain ⟨r, hr, hs⟩ := Metric.isOpen_iff.mp ho x (hu (Set.mem_singleton x))
  let t := min r 1
  have ht : 0 < t := lt_min hr one_pos
  have hsmall : ν.real (ball x t) < m :=
    (measureReal_mono ((ball_subset_ball (min_le_left r 1)).trans hs)).trans_lt
      ((ENNReal.lt_ofReal_iff_toReal_lt (measure_ne_top ν U)).mp hlt)
  have hp (y : E) (hy : y ∈ ball x t) : p y ≤ C * t ^ 2 := by
    have hv : ‖t⁻¹ • (y - x)‖ < 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ht), inv_mul_lt_iff₀ ht,
        mul_one, ← dist_eq_norm]
      exact mem_ball.mp hy
    simpa only [smul_inv_smul₀ ht.ne', add_sub_cancel] using
      hb _ hv t ht (min_le_right r 1)
  apply hsmall.not_ge
  rw [← Measure.setIntegral_toReal_rnDeriv hν]
  calc
    m = ∫ _ in ball x t, c * ((C * t ^ 2) ^ k)⁻¹ ∂μ := by
      rw [setIntegral_const, smul_eq_mul, measureReal_def, Measure.addHaar_ball μ x ht.le,
        ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg ht.le _), hd, pow_mul, mul_pow]
      unfold m
      rw [measureReal_def]
      field_simp
    _ ≤ _ := by
      refine setIntegral_mono_ae_restrict (integrableOn_const measure_ball_lt_top.ne)
        (Measure.integrableOn_toReal_rnDeriv (measure_ne_top ν _)) ?_
      filter_upwards [ae_restrict_of_ae h, ae_restrict_mem measurableSet_ball] with y hy hym
      change c * ((C * t ^ 2) ^ k)⁻¹ ≤ (ν.rnDeriv μ y).toReal
      rw [hy.2]
      exact mul_le_mul_of_nonneg_left
        (inv_anti₀ (pow_pos hy.1 _) (pow_le_pow_left₀ hy.1.le (hp y hym) k)) hc.le

end MeasureTheory
