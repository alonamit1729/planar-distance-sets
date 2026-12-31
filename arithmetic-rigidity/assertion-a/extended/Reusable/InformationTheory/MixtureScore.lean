module

public import Reusable.InformationTheory.MixtureKL
import Reusable.MeasureTheory.EntropyMixture

/-!
# Logarithmic and linear scores of a normalized mixture

The logarithmic term belongs to the entire mixture. The linear term can
instead be integrated component by component. We use real integrals and
derive absolute convergence from hypotheses on the individual components.
-/

public section

open MeasureTheory Finset Real

namespace InformationTheory

/-- Evaluate a sum of a log-density score and a test against a rescaled
mixture. The test may be unbounded, the weights may vanish, and the
component functions need not have unit integral. In the probability case
one takes `m` to be the sum of the weights. -/
theorem mixture_integral_log_add {α X : Type*} [MeasurableSpace X] {μ : Measure X}
    {s : Finset α} {d : α → ℝ} {k : α → X → ℝ} {m : ℝ} {y W : X → ℝ}
    (hd : ∀ i ∈ s, 0 ≤ d i) (hk : ∀ i ∈ s, ∀ᵐ x ∂μ, 0 ≤ k i x)
    (hi : ∀ i ∈ s, Integrable (k i) μ)
    (hl : ∀ i ∈ s, Integrable (fun x => k i x * log (k i x)) μ)
    (hw : ∀ i ∈ s, Integrable (fun x => k i x * W x) μ)
    (hm : 0 < m) (hy : ∀ x, m * y x = mixtureDensity s d k x) :
    let p := mixtureDensity s d k
    Integrable (fun x => p x * log (p x / m)) μ ∧
      Integrable (fun x => y x * (log (y x) + W x)) μ ∧
      m * (∫ x, y x * (log (y x) + W x) ∂μ) =
        (∫ x, p x * log (p x / m) ∂μ) + ∑ i ∈ s, d i * ∫ x, k i x * W x ∂μ := by
  intro p
  change ∀ x, m * y x = p x at hy
  have h (i) (he : i ∈ s) := (hi i he).const_mul (d i)
  have hp : Integrable p μ := integrable_finsetSum _ h
  have hp' : Integrable (fun x => p x * log (p x)) μ :=
    integrable_mul_log_finsetSum (f := fun i x => d i * k i x) h
      (fun i he => (hk i he).mono fun _ hx => mul_nonneg (hd i he) hx)
      (fun i he => integrable_mul_log_const_mul (hi i he) (hl i he) _)
  have hdiv (x) : p x / m = y x := by rw [← hy, mul_div_cancel_left₀ _ hm.ne']
  have he : y = fun x => m⁻¹ * p x :=
    funext fun x => by rw [← hy, inv_mul_cancel_left₀ hm.ne']
  have hy' : Integrable (fun x => y x * log (y x)) μ := by
    rw [he]
    exact integrable_mul_log_const_mul hp hp' _
  have ha : Integrable (fun x => p x * log (p x / m)) μ := by
    refine (hy'.const_mul m).congr (ae_of_all _ fun x => ?_)
    dsimp only
    rw [← mul_assoc, hy, hdiv]
  have hb (i) (he : i ∈ s) := (hw i he).const_mul (d i)
  have hscore (x) : m * (y x * (log (y x) + W x)) =
      p x * log (p x / m) + ∑ i ∈ s, d i * (k i x * W x) := by
    rw [← mul_assoc, hy, hdiv, mul_add]
    simp only [p, mixtureDensity, sum_mul, mul_assoc]
  have hsum := integrable_finsetSum _ hb
  refine ⟨ha, ?_, ?_⟩
  · refine Integrable.congr (Integrable.const_mul (ha.add hsum) (m⁻¹)) (ae_of_all _ fun x => ?_)
    dsimp only [Pi.add_apply]
    rw [← hscore, inv_mul_cancel_left₀ hm.ne']
  rw [← integral_const_mul]
  simp_rw [hscore]
  rw [integral_add ha hsum, integral_finsetSum _ hb]
  simp_rw [integral_const_mul]

end InformationTheory
