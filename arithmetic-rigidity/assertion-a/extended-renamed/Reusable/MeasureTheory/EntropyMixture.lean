module

public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.Tactic.Ring

/-!
# Absolute convergence of entropy integrals under domination and finite mixtures

A bounded density ratio controls both parts of the relative entropy
integrand. Applying this fact to each summand and its sum proves finite
absolute entropy for a finite mixture. The component densities may vanish
and need not be bounded or normalized.
-/

public section

open Real Finset

namespace MeasureTheory

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {p q : Ω → ℝ}

/-- Integrable nonnegative densities with essentially bounded ratio have
an absolutely integrable relative entropy integrand. -/
theorem integrable_mul_log_div_of_le_const_mul {B : ℝ}
    (hp : Integrable p μ) (hq : Integrable q μ)
    (hp₀ : ∀ᵐ x ∂μ, 0 ≤ p x) (hq₀ : ∀ᵐ x ∂μ, 0 ≤ q x)
    (hb : ∀ᵐ x ∂μ, p x ≤ B * q x) :
    Integrable (fun x => p x * log (p x / q x)) μ := by
  refine integrable_of_le_of_le
    (hp.aemeasurable.mul (hp.aemeasurable.div hq.aemeasurable).log).aestronglyMeasurable
    ?_ ?_ (hp.sub hq) (hp.mul_const (log B))
  · filter_upwards [hp₀, hq₀, hb] with x hx hy hz
    change p x - q x ≤ p x * log (p x / q x)
    rcases hx.eq_or_lt with h | h
    · simp [← h, hy]
    have hq' := hy.lt_of_ne fun he => by simp [← he, h.not_ge] at hz
    simpa only [mul_sub, mul_one, inv_div, mul_div_cancel₀ _ h.ne'] using
      mul_le_mul_of_nonneg_left (one_sub_inv_le_log_of_pos (div_pos h hq')) h.le
  · filter_upwards [hp₀, hq₀, hb] with x hx hy hz
    change p x * log (p x / q x) ≤ p x * log B
    rcases hx.eq_or_lt with h | h
    · simp [← h]
    have hq' := hy.lt_of_ne fun he => by simp [← he, h.not_ge] at hz
    exact mul_le_mul_of_nonneg_left (log_le_log (div_pos h hq') ((div_le_iff₀ hq').mpr hz)) h.le

/-- A finite sum of nonnegative integrable functions with absolutely
integrable entropy integrands again has absolutely integrable entropy. -/
theorem integrable_mul_log_finsetSum {ι : Type*} {s : Finset ι} {f : ι → Ω → ℝ}
    (hf : ∀ i ∈ s, Integrable (f i) μ) (hn : ∀ i ∈ s, ∀ᵐ x ∂μ, 0 ≤ f i x)
    (hl : ∀ i ∈ s, Integrable (fun x => f i x * log (f i x)) μ) :
    let P := fun x => ∑ i ∈ s, f i x
    Integrable (fun x => P x * log (P x)) μ := by
  intro P
  have hP : Integrable P μ := integrable_finsetSum _ hf
  have he : ∀ᵐ x ∂μ, ∀ i ∈ s, 0 ≤ f i x := (ae_ball_iff s.countable_toSet).mpr hn
  have hpos : ∀ᵐ x ∂μ, 0 ≤ P x := he.mono fun _ h => sum_nonneg h
  unfold P
  simp_rw [sum_mul]
  refine integrable_finsetSum _ fun i hi => ?_
  have hdom : ∀ᵐ x ∂μ, f i x ≤ 1 * P x := by
    filter_upwards [he] with x hx
    rw [one_mul]
    exact single_le_sum hx hi
  have h := integrable_mul_log_div_of_le_const_mul (hf i hi) hP (hn i hi) hpos hdom
  refine ((hl i hi).sub' h).congr ?_
  filter_upwards [he] with x hx
  change f i x * log (f i x) - f i x * log (f i x / P x) = f i x * log (P x)
  rcases (hx i hi).eq_or_lt with hz | hp
  · simp [← hz]
  rw [log_div hp.ne' (hp.trans_le (single_le_sum hx hi)).ne']
  ring

/-- Multiplying an integrable density by a scalar preserves absolute
integrability of its entropy integrand. -/
theorem integrable_mul_log_const_mul (hp : Integrable p μ)
    (hl : Integrable (fun x => p x * log (p x)) μ) (c : ℝ) :
    Integrable (fun x => c * p x * log (c * p x)) μ := by
  refine Integrable.congr (((hp.mul_const (log c)).add hl).const_mul c) (ae_of_all _ ?_)
  intro x
  change c * (p x * log c + p x * log (p x)) = c * p x * log (c * p x)
  by_cases hc : c = 0
  · simp [hc]
  by_cases hx : p x = 0
  · simp [hx]
  rw [log_mul hc hx]
  ring

/-- Product densities preserve absolute integrability of the entropy
integrand, without any pointwise positivity assumptions. -/
theorem integrable_mul_log_mul_prod {Γ : Type*} [MeasurableSpace Γ]
    {ν : Measure Γ} [SFinite ν] {r : Γ → ℝ}
    (hp : Integrable p μ) (hr : Integrable r ν)
    (hl : Integrable (fun x => p x * log (p x)) μ)
    (hl' : Integrable (fun y => r y * log (r y)) ν) :
    Integrable (fun z : Ω × Γ => p z.1 * r z.2 * log (p z.1 * r z.2)) (μ.prod ν) := by
  refine Integrable.congr ((hl.mul_prod hr).add (hp.mul_prod hl')) (ae_of_all _ ?_)
  intro z
  change p z.1 * log (p z.1) * r z.2 + p z.1 * (r z.2 * log (r z.2)) =
    p z.1 * r z.2 * log (p z.1 * r z.2)
  by_cases h : p z.1 = 0
  · simp [h]
  by_cases h' : r z.2 = 0
  · simp [h']
  rw [log_mul h h']
  ring

end MeasureTheory
