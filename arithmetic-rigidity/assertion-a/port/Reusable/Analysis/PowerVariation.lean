module

public import Reusable.Analysis.LogPerturbation
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
# Variation of the four-thirds power integral

Domination of the perturbation by the base controls both the first-order
integral and the remainder by the same integrable weight. No finiteness
hypothesis on the ambient measure or differentiability in measure is needed.
-/

public section

open Real
namespace MeasureTheory

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {a b : X → ℝ} {t : ℝ}

/-- A first-order expansion of a four-thirds power integral with a uniform
quadratic bound, allowing the base to vanish. -/
theorem four_thirds_variation (ha : Measurable a) (hb : Measurable b) (h : ∀ x, |b x| ≤ a x)
    (hi : Integrable (fun x => a x ^ (4 / 3 : ℝ)) μ) (ht : |t| ≤ 1) :
    let Z := ∫ x, a x ^ (4 / 3 : ℝ) ∂μ
    let Zt := ∫ x, |a x + t * b x| ^ (4 / 3 : ℝ) ∂μ
    let D := ∫ x, a x ^ (1 / 3 : ℝ) * b x ∂μ
    |D| ≤ Z ∧ |Zt - Z - 4 / 3 * D * t| ≤ Z * t ^ 2 := by
  let A := fun x => a x ^ (4 / 3 : ℝ)
  let B := fun x => a x ^ (1 / 3 : ℝ) * b x
  let P := fun x => |a x + t * b x| ^ (4 / 3 : ℝ)
  have hA : Integrable A μ := hi
  have hB : ∀ᵐ x ∂μ, ‖B x‖ ≤ A x := by
    refine ae_of_all _ fun x => ?_
    have hp := (abs_nonneg _).trans (h x)
    unfold A B
    rw [norm_eq_abs, abs_mul, abs_of_nonneg (rpow_nonneg hp _),
      show (4 / 3 : ℝ) = 1 / 3 + 1 by norm_num,
      rpow_add_of_nonneg hp (by norm_num) zero_le_one, rpow_one]
    exact mul_le_mul_of_nonneg_left (h x) (rpow_nonneg hp _)
  refine ⟨by simpa only [norm_eq_abs] using norm_integral_le_of_norm_le hA hB, ?_⟩
  have hiB : Integrable B μ :=
    hA.mono' (((ha.pow_const (1 / 3 : ℝ)).mul hb).aestronglyMeasurable) hB
  have hiL := (hiB.const_mul (4 / 3)).mul_const t
  have hm : Measurable P := by
    simpa only [norm_eq_abs, Pi.add_apply] using
      (ha.add (hb.const_mul t)).norm.pow_const (4 / 3 : ℝ)
  have hr : ∀ᵐ x ∂μ, ‖P x - A x - 4 / 3 * B x * t‖ ≤ A x * t ^ 2 := by
    refine ae_of_all _ fun x => ?_
    rw [norm_eq_abs]
    unfold B
    rw [← mul_assoc (4 / 3 : ℝ)]
    exact abs_rpow_four_thirds_perturb_le (h x) ht
  have hiR := (hA.mul_const (t ^ 2)).mono'
    ((hm.aestronglyMeasurable.sub hA.aestronglyMeasurable).sub hiL.aestronglyMeasurable) hr
  have hiP : Integrable P μ := by
    apply ((hiR.add hiL).add hA).congr
    exact ae_of_all _ fun x => by simp
  have he := norm_integral_le_of_norm_le (hA.mul_const (t ^ 2)) hr
  rw [norm_eq_abs, integral_sub (f := fun x => P x - A x) (hiP.sub hA) hiL,
    integral_sub hiP hA, integral_mul_const, integral_const_mul, integral_mul_const] at he
  exact he

/-- The log of the four-thirds power integral admits a uniform quadratic
error under pointwise domination. The comparison also proves positivity
of the perturbed power integral. -/
theorem log_four_thirds_variation (ha : Measurable a) (hb : Measurable b)
    (h : ∀ x, |b x| ≤ a x) (hz : 0 < ∫ x, a x ^ (4 / 3 : ℝ) ∂μ) (ht : |t| ≤ 1 / 8) :
    let Z := ∫ x, a x ^ (4 / 3 : ℝ) ∂μ
    let Zt := ∫ x, |a x + t * b x| ^ (4 / 3 : ℝ) ∂μ
    let d := (∫ x, a x ^ (1 / 3 : ℝ) * b x ∂μ) / Z
    |d| ≤ 1 ∧ 0 < Zt ∧ |log Zt - log Z - 4 / 3 * d * t| ≤ 4 * t ^ 2 := by
  intro Z Zt d
  let D := ∫ x, a x ^ (1 / 3 : ℝ) * b x ∂μ
  change 0 < Z at hz
  obtain ⟨hD, hE⟩ := four_thirds_variation ha hb h (Integrable.of_integral_ne_zero hz.ne')
    (ht.trans (by norm_num : (1 / 8 : ℝ) ≤ 1))
  change |D| ≤ Z at hD
  change |Zt - Z - 4 / 3 * D * t| ≤ Z * t ^ 2 at hE
  have hd : |d| ≤ 1 := by
    change |D / Z| ≤ 1
    rw [abs_div, abs_of_pos hz, div_le_iff₀ hz, one_mul]
    exact hD
  have hr : |Zt / Z - 1 - 4 / 3 * d * t| ≤ t ^ 2 := by
    have he : Zt / Z - 1 - 4 / 3 * d * t = (Zt - Z - 4 / 3 * D * t) / Z := by
      change Zt / Z - 1 - 4 / 3 * (D / Z) * t = _
      field_simp
    rw [he, abs_div, abs_of_pos hz, div_le_iff₀ hz, mul_comm _ Z]
    exact hE
  have hp : 0 < Zt := by
    have hdt : |d * t| ≤ 1 / 8 := by
      rw [abs_mul]
      exact (mul_le_mul_of_nonneg_right hd (abs_nonneg t)).trans (by simpa using ht)
    have hs := sq_le_sq' (abs_le.mp ht).1 (abs_le.mp ht).2
    apply (div_pos_iff_of_pos_right hz).mp
    linarith only [hs, (abs_le.mp hr).1, (abs_le.mp hdt).1]
  refine ⟨hd, hp, ?_⟩
  rw [← log_div hp.ne' hz.ne']
  exact abs_log_approx_sub_le hd ht hr

end MeasureTheory
