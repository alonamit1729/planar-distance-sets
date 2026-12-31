module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Reusable.Analysis.LogPerturbation
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
# First variation of the logarithm of a squared integral norm

A pointwise dominated perturbation controls both coefficients of the exact
quadratic expansion, independently of the measure and the unperturbed mass.
-/

public section

open Real

namespace MeasureTheory

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {a b : X → ℝ} {t : ℝ}

/-- The log of the squared integral norm has a quadratic remainder under
a dominated perturbation. Strict positivity of the original integral
already ensures the integrability required for the expansion. -/
theorem log_square_variation (ha : Measurable a) (hb : Measurable b)
    (h : ∀ x, |b x| ≤ a x) (hc : 0 < ∫ x, (a x) ^ 2 ∂μ) (ht : |t| ≤ 1 / 8) :
    let C := ∫ x, (a x) ^ 2 ∂μ
    let Ct := ∫ x, (a x + t * b x) ^ 2 ∂μ
    let d := (∫ x, a x * b x ∂μ) / C
    |d| ≤ 1 ∧ 0 < Ct ∧ |log Ct - log C - 2 * d * t| ≤ 6 * t ^ 2 := by
  intro C Ct d
  have hi : Integrable (fun x => (a x) ^ 2) μ := Integrable.of_integral_ne_zero hc.ne'
  change 0 < C at hc
  have hprod (x : X) : |a x * b x| ≤ (a x) ^ 2 := by
    have hn := (abs_nonneg _).trans (h x)
    rw [abs_mul, abs_of_nonneg hn, sq]
    exact mul_le_mul_of_nonneg_left (h x) hn
  have hip : Integrable (fun x => a x * b x) μ := by
    refine hi.mono' (ha.mul hb).aestronglyMeasurable (ae_of_all _ fun x => ?_)
    exact (Real.norm_eq_abs _).trans_le (hprod x)
  have hd : |d| ≤ 1 := by
    unfold d
    rw [abs_div, abs_of_pos hc, div_le_one hc]
    exact abs_integral_le_integral_abs.trans (integral_mono hip.abs hi hprod)
  let e := (∫ x, (b x) ^ 2 ∂μ) / C
  have hsq (x : X) : (b x) ^ 2 ≤ (a x) ^ 2 :=
    sq_le_sq.mpr ((h x).trans (le_abs_self _))
  have hib : Integrable (fun x => (b x) ^ 2) μ :=
    hi.mono_nonneg (hb.pow_const 2).aestronglyMeasurable
      (ae_of_all _ fun _ => sq_nonneg _) (ae_of_all _ hsq)
  have he : 0 ≤ e := div_nonneg (integral_nonneg fun _ => sq_nonneg _) hc.le
  have he' : e ≤ 1 := (div_le_one hc).mpr (integral_mono hib hi hsq)
  have hCt : Ct = (1 + 2 * d * t + e * t ^ 2) * C := by
    calc
      Ct = ∫ x, (a x) ^ 2 + (2 * t) * (a x * b x) + t ^ 2 * (b x) ^ 2 ∂μ := by
        apply integral_congr_ae
        exact ae_of_all _ fun x => by ring
      _ = C + (2 * t) * (∫ x, a x * b x ∂μ) + t ^ 2 * (∫ x, (b x) ^ 2 ∂μ) := by
        have hisum : Integrable (fun x => (a x) ^ 2 + (2 * t) * (a x * b x)) μ :=
          hi.add (hip.const_mul (2 * t))
        rw [integral_add hisum (hib.const_mul (t ^ 2)),
          integral_add hi (hip.const_mul (2 * t)), integral_const_mul, integral_const_mul]
      _ = _ := by
        unfold d e
        field_simp
  have hpos : 0 < Ct := by
    have hlin : |2 * d * t| ≤ 1 / 4 := by
      rw [abs_mul, abs_mul, abs_of_pos zero_lt_two]
      linarith only [ht, mul_le_mul_of_nonneg_right hd (abs_nonneg t)]
    rw [hCt]
    exact mul_pos (by linarith only [(abs_le.mp hlin).1, mul_nonneg he (sq_nonneg t)]) hc
  refine ⟨hd, hpos, ?_⟩
  rw [← log_div hpos.ne' hc.ne', hCt, mul_div_cancel_right₀ _ hc.ne']
  exact abs_log_quadratic_sub_le hd he he' ht

end MeasureTheory
