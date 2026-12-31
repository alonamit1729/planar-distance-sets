module

public import Reusable.InformationTheory.Subdensity
public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Linarith

/-!
# Bounded tests of a law against a reference of finite relative entropy

Integrate a scalar quadratic perturbation of the relative entropy
inequality against the denominator. For an independent reference, the
same estimate also controls the discrepancy from the product of the
actual marginals by replacing the two coordinates separately.
-/

public section

open MeasureTheory Real

namespace InformationTheory

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]

private theorem test_integrable {f : α → ℝ} (hm : Measurable f) (hb : ∀ x, |f x| ≤ 1)
    (μ : Measure α) [IsFiniteMeasure μ] : Integrable f μ :=
  Integrable.of_bound hm.aestronglyMeasurable 1 (ae_of_all _ fun x =>
    (Real.norm_eq_abs _).trans_le (hb x))

/-- Pinsker's inequality for any measurable real test of absolute value
at most one. No topological structure is needed on the sample space. -/
theorem abs_integral_sub_le_sqrt_two_mul_klDiv {μ ν : Measure α}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (hk : klDiv μ ν ≠ ⊤)
    {f : α → ℝ} (hm : Measurable f) (hb : ∀ x, |f x| ≤ 1) :
    |(∫ x, f x ∂μ) - ∫ x, f x ∂ν| ≤ √(2 * (klDiv μ ν).toReal) := by
  obtain ⟨hac,hl⟩ := klDiv_ne_top_iff.mp hk
  let t := (∫ x, f x ∂μ) - ∫ x, f x ∂ν
  have hi := (integrable_toReal_rnDeriv_mul_iff hac).mpr (test_integrable hm hb μ)
  have hj := (integrable_rnDeriv_mul_log_iff hac).mpr hl
  have hp : Integrable (fun x => (μ.rnDeriv ν x).toReal) ν := Measure.integrable_toReal_rnDeriv
  have hc := integrable_const (μ := ν) (1 + t ^ 2 / 3)
  have hf := (test_integrable hm hb ν).const_mul t
  have h := integral_mono ((hi.const_mul t).sub hj)
    ((hc.add hf).add (hp.const_mul (t ^ 2 / 6 - 1))) (fun x => by
      simpa only [div_one, one_mul, Pi.add_apply, Pi.sub_apply] using
        test_mul_sub_le_relEntropy (p := (μ.rnDeriv ν x).toReal)
          ENNReal.toReal_nonneg zero_le_one (fun _ => zero_lt_one) (hb x) t)
  simp only [Pi.add_apply, Pi.sub_apply] at h
  erw [integral_sub (hi.const_mul t) hj,
    integral_add (hc.add hf) (hp.const_mul (t ^ 2 / 6 - 1)), integral_add hc hf,
    integral_const_mul, integral_const_mul, integral_const_mul, integral_const,
    integral_toReal_rnDeriv_mul hac, integral_rnDeriv_mul_log hac,
    Measure.integral_toReal_rnDeriv hac] at h
  simp only [measureReal_def, measure_univ, ENNReal.toReal_one, one_smul, mul_one] at h
  apply le_sqrt_of_sq_le
  rw [sq_abs, toReal_klDiv_of_measure_eq hac (by simp)]
  unfold t at h
  linarith only [h]

private theorem test_integral_bound {f : α → ℝ} (h : ∀ x, |f x| ≤ 1)
    (μ : Measure α) [IsProbabilityMeasure μ] : |∫ x, f x ∂μ| ≤ 1 := by
  have hb : ∀ᵐ x ∂μ, ‖f x‖ ≤ 1 := ae_of_all _ fun x => (Real.norm_eq_abs _).trans_le (h x)
  simpa [measureReal_def] using norm_integral_le_of_norm_le_const hb

/-- A small relative entropy against any product reference controls
bounded tests against the product of the actual marginals, without
hypotheses on the individual relative entropies. -/
theorem abs_integral_sub_prod_marginals_le {P : Measure (α × β)}
    {μ : Measure α} {ν : Measure β}
    [IsProbabilityMeasure P] [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hk : klDiv P (μ.prod ν) ≠ ⊤)
    {H : α × β → ℝ} (hm : Measurable H) (hb : ∀ z, |H z| ≤ 1) :
    |(∫ z, H z ∂P) - ∫ z, H z ∂(P.map Prod.fst).prod (P.map Prod.snd)| ≤
      3 * √(2 * (klDiv P (μ.prod ν)).toReal) := by
  let p := P.map Prod.fst
  let q := P.map Prod.snd
  have : IsProbabilityMeasure p := ⟨by simp [p, Measure.map_apply measurable_fst]⟩
  have : IsProbabilityMeasure q := ⟨by simp [q, Measure.map_apply measurable_snd]⟩
  let F := fun x => ∫ y, H (x,y) ∂ν
  let G := fun y => ∫ x, H (x,y) ∂p
  have hF : Measurable F := hm.stronglyMeasurable.integral_prod_right'.measurable
  have hG : Measurable G := hm.stronglyMeasurable.integral_prod_left'.measurable
  let d := √(2 * (klDiv P (μ.prod ν)).toReal)
  have h₁ := abs_integral_sub_le_sqrt_two_mul_klDiv hk hm hb
  have h₂ : |(∫ z, H z ∂p.prod ν) - ∫ z, H z ∂μ.prod ν| ≤ d := by
    have h := abs_integral_sub_le_sqrt_two_mul_klDiv hk (hF.comp measurable_fst)
      (fun z => test_integral_bound (fun y => hb (z.1,y)) ν)
    rw [integral_prod H (test_integrable hm hb _), integral_prod H (test_integrable hm hb _)]
    change |(∫ x, F x ∂P.map Prod.fst) - ∫ x, F x ∂μ| ≤ d
    rw [integral_map measurable_fst.aemeasurable hF.aestronglyMeasurable]
    rw [show (F ∘ Prod.fst : α × β → ℝ) = (fun z => F z.1) from rfl,
      integral_fun_fst F] at h
    simpa only [measureReal_def, measure_univ, ENNReal.toReal_one, one_smul] using h
  have h₃ : |(∫ z, H z ∂p.prod q) - ∫ z, H z ∂p.prod ν| ≤ d := by
    have h := abs_integral_sub_le_sqrt_two_mul_klDiv hk (hG.comp measurable_snd)
      (fun z => test_integral_bound (fun x => hb (x,z.2)) p)
    rw [integral_prod_symm H (test_integrable hm hb _), integral_prod_symm H (test_integrable hm hb _)]
    change |(∫ y, G y ∂P.map Prod.snd) - ∫ y, G y ∂ν| ≤ d
    rw [integral_map measurable_snd.aemeasurable hG.aestronglyMeasurable]
    rw [show (G ∘ Prod.snd : α × β → ℝ) = (fun z => G z.2) from rfl,
      integral_fun_snd G] at h
    simpa only [measureReal_def, measure_univ, ENNReal.toReal_one, one_smul] using h
  change |(∫ z, H z ∂P) - ∫ z, H z ∂p.prod q| ≤ 3 * d
  exact (abs_le.mpr (by constructor <;>
    linarith only [(abs_le.mp h₁).1, (abs_le.mp h₁).2,
      (abs_le.mp h₂).1, (abs_le.mp h₂).2, (abs_le.mp h₃).1, (abs_le.mp h₃).2]))

end InformationTheory
