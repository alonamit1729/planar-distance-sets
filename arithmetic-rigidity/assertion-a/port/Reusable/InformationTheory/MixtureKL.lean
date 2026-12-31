module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic

/-!
# Relative entropy contraction for finite mixtures of densities

`InformationTheory.mixture_kl` is a real integral version of data processing for
a common family of normalized densities. The weights need not have unit or
equal total mass. Both sides omit the same linear mass correction that occurs
in the measure-theoretic KL divergence. The conclusion includes integrability,
even for kernels of unbounded density and infinite ambient measure.
-/

@[expose] public section

open MeasureTheory Finset Real

namespace InformationTheory

variable {ι Ω : Type*} {s : Finset ι} {p q : ι → ℝ} {k : ι → Ω → ℝ}

/-- Weighted sum of a finite family of densities with respect to a common measure. -/
noncomputable def mixtureDensity (s : Finset ι) (p : ι → ℝ) (k : ι → Ω → ℝ) (x : Ω) :=
  ∑ i ∈ s, p i * k i x

private theorem log_tangent {a b t : ℝ} (ha : 0 ≤ a) (hb : 0 < b) (ht : 0 < t) :
    a * log t - a * log (a / b) ≤ t * b - a := by
  rcases ha.eq_or_lt with h | h
  · simpa [← h] using (mul_pos ht hb).le
  rw [← mul_sub, ← log_div ht.ne' (div_pos h hb).ne']
  refine (mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (div_pos ht (div_pos h hb))) ha).trans_eq ?_
  rw [mul_sub, div_div_eq_mul_div, mul_div_cancel₀ _ h.ne', mul_one]

private theorem mixture_log_sum (hp : ∀ i ∈ s, 0 ≤ p i) (hq : ∀ i ∈ s, 0 < q i)
    (hk : ∀ i ∈ s, ∀ x, 0 ≤ k i x) (x : Ω) :
    let P := mixtureDensity s p k x
    let Q := mixtureDensity s q k x
    0 ≤ P ∧ (0 < P → 0 < Q) ∧ P - Q ≤ P * log (P / Q) ∧
      P * log (P / Q) ≤ mixtureDensity s (fun i ↦ p i * log (p i / q i)) k x := by
  intro P Q
  have h₁ : ∀ i ∈ s, 0 ≤ p i * k i x := fun i hi ↦ mul_nonneg (hp i hi) (hk i hi x)
  have h₂ : ∀ i ∈ s, 0 ≤ q i * k i x := fun i hi ↦ mul_nonneg (hq i hi).le (hk i hi x)
  have hP : 0 ≤ P := sum_nonneg h₁
  have hQ : 0 ≤ Q := sum_nonneg h₂
  have hac : 0 < P → 0 < Q := by
    intro h
    by_contra! hh
    have hn := (sum_eq_zero_iff_of_nonneg h₂).mp (le_antisymm hh hQ)
    apply h.ne'
    exact sum_eq_zero fun i hi ↦ by
      rw [(mul_eq_zero.mp (hn i hi)).resolve_left (hq i hi).ne', mul_zero]
  refine ⟨hP, hac, ?_⟩
  rcases hP.eq_or_lt with h | h
  · have hn := (sum_eq_zero_iff_of_nonneg h₁).mp h.symm
    rw [← h, zero_mul]
    refine ⟨sub_nonpos.mpr hQ, le_of_eq (Eq.symm (sum_eq_zero fun i hi ↦ ?_))⟩
    rw [mul_right_comm, hn i hi, zero_mul]
  have hq' := hac h
  constructor
  · simpa only [mul_sub, mul_one, inv_div, mul_div_cancel₀ _ h.ne'] using
      mul_le_mul_of_nonneg_left (one_sub_inv_le_log_of_pos (div_pos h hq')) h.le
  apply sub_nonpos.mp
  calc
    _ ≤ P / Q * Q - P := by
      change (∑ i ∈ s, p i * k i x) * log (P / Q) -
          (∑ i ∈ s, p i * log (p i / q i) * k i x) ≤
        P / Q * (∑ i ∈ s, q i * k i x) - (∑ i ∈ s, p i * k i x)
      rw [sum_mul, mul_sum, ← sum_sub_distrib, ← sum_sub_distrib]
      refine sum_le_sum fun i hi ↦ ?_
      rw [mul_right_comm, ← mul_assoc (P / Q), ← sub_mul, ← sub_mul]
      exact mul_le_mul_of_nonneg_right (log_tangent (hp i hi) (hq i hi) (div_pos h hq'))
        (hk i hi x)
    _ = 0 := by rw [div_mul_cancel₀ _ hq'.ne', sub_self]

variable [MeasurableSpace Ω] {μ : Measure Ω}

private theorem mixture_integral (hk₁ : ∀ i ∈ s, (∫ x, k i x ∂μ) = 1) (w : ι → ℝ) :
    Integrable (mixtureDensity s w k) μ ∧
      (∫ x, mixtureDensity s w k x ∂μ) = ∑ i ∈ s, w i := by
  have hi : ∀ i ∈ s, Integrable (fun x ↦ w i * k i x) μ := fun i h ↦
    (Integrable.of_integral_ne_zero ((hk₁ i h).trans_ne one_ne_zero)).const_mul _
  refine ⟨integrable_finsetSum s hi, (integral_finsetSum s hi).trans ?_⟩
  exact sum_congr rfl fun i h ↦ by rw [integral_const_mul, hk₁ i h, mul_one]

/-- Mixing with common nonnegative normalized densities contracts relative entropy.
The reference weights are positive on the index set. The other weights may vanish.
The integral of the real log ratio against the first mixture is absolutely convergent,
and values where both densities vanish make no contribution. -/
theorem mixture_kl (hp : ∀ i ∈ s, 0 ≤ p i) (hq : ∀ i ∈ s, 0 < q i)
    (hk : ∀ i ∈ s, ∀ x, 0 ≤ k i x) (hk₁ : ∀ i ∈ s, (∫ x, k i x ∂μ) = 1) :
    let P := mixtureDensity s p k
    let Q := mixtureDensity s q k
    Integrable P μ ∧ (∫ x, P x ∂μ) = ∑ i ∈ s, p i ∧ (∀ x, 0 ≤ P x) ∧
      (∀ x, 0 < P x → 0 < Q x) ∧ Integrable (fun x ↦ P x * log (P x / Q x)) μ ∧
      (∫ x, P x * log (P x / Q x) ∂μ) ≤ ∑ i ∈ s, p i * log (p i / q i) := by
  intro P Q
  obtain ⟨hP, hP₁⟩ := mixture_integral hk₁ p
  have hQ := (mixture_integral hk₁ q).1
  obtain ⟨hU, hU₁⟩ := mixture_integral hk₁ (fun i ↦ p i * log (p i / q i))
  have bounds := mixture_log_sum hp hq hk
  have hi : Integrable (fun x ↦ P x * log (P x / Q x)) μ :=
    integrable_of_le_of_le
      (hP.aemeasurable.mul (hP.aemeasurable.div hQ.aemeasurable).log).aestronglyMeasurable
      (Filter.Eventually.of_forall fun x ↦ (bounds x).2.2.1)
      (Filter.Eventually.of_forall fun x ↦ (bounds x).2.2.2) (hP.sub hQ) hU
  exact ⟨hP, hP₁, fun x ↦ (bounds x).1, fun x ↦ (bounds x).2.1, hi,
    (integral_mono hi hU fun x ↦ (bounds x).2.2.2).trans_eq hU₁⟩

end InformationTheory
