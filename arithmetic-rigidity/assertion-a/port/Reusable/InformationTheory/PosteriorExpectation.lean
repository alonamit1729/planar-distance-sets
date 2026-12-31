module

public import Reusable.InformationTheory.MixturePosterior

/-!
# Integrating losses under finite posteriors

A state-dependent loss can be unbounded and signed. Measurability and
integrability are required only after multiplying by the state likelihood.
-/

public section

open MeasureTheory Finset

namespace InformationTheory

variable {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {s : Finset ι} {p : ι → ℝ} {k L : ι → Ω → ℝ}

/-- Expectation of posterior loss equals prior-weighted expectation under
the corresponding kernels. The mixture need not have unit total mass.
At a point of zero evidence all state contributions vanish. -/
theorem integral_mixturePosterior (hp : ∀ i ∈ s, 0 ≤ p i)
    (hk : ∀ i ∈ s, ∀ x, 0 ≤ k i x) (hm : ∀ i ∈ s, Measurable (k i))
    (hi : ∀ i ∈ s, Integrable (fun x => k i x * L i x) μ) :
    let ν := μ.withDensity (fun x => ENNReal.ofReal (mixtureDensity s p k x))
    let f := fun x => ∑ i ∈ s, mixturePosterior s p k x i * L i x
    Integrable f ν ∧
      (∫ x, f x ∂ν) = ∑ i ∈ s, p i * ∫ x, k i x * L i x ∂μ := by
  intro ν f
  let d := mixtureDensity s p k
  have h₀ (x : Ω) (i : ι) (h : i ∈ s) := mul_nonneg (hp i h) (hk i h x)
  have h₁ (x : Ω) : 0 ≤ d x := sum_nonneg (h₀ x)
  have hd : Measurable d := Finset.measurable_fun_sum _ fun i h =>
    measurable_const.mul (hm i h)
  have he (x : Ω) : d x * f x = ∑ i ∈ s, p i * (k i x * L i x) := by
    unfold f
    rw [mul_sum]
    refine sum_congr rfl fun i h => ?_
    change d x * (p i * k i x / d x * L i x) = _
    rw [← mul_assoc, ← mul_assoc (p i)]
    by_cases hx : d x = 0
    · rw [(sum_eq_zero_iff_of_nonneg (h₀ x)).mp hx i h, hx, zero_mul,zero_mul]
    rw [mul_div_cancel₀ _ hx]
  have hi' (i) (h : i ∈ s) := (hi i h).const_mul (p i)
  constructor
  · change Integrable f (μ.withDensity fun x => ((d x).toNNReal : ENNReal))
    rw [integrable_withDensity_iff_integrable_smul hd.real_toNNReal]
    simp only [NNReal.smul_def, Real.coe_toNNReal _ (h₁ _), smul_eq_mul, he]
    exact integrable_finsetSum s hi'
  · unfold ν
    rw [integral_withDensity_eq_integral_toReal_smul hd.ennreal_ofReal
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    simp only [ENNReal.toReal_ofReal (h₁ _), smul_eq_mul, he]
    rw [integral_finsetSum _ hi']
    simp_rw [integral_const_mul]

end InformationTheory
