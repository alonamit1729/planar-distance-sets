module

public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.WithDensity

/-!
# Marginal densities and integrable test functions in product coordinates

A measure-preserving parametrization need not be injective for the
pushforward calculation. An integrable real density suffices, including
on fibres where the marginal vanishes.
-/

public section

namespace MeasureTheory

variable {S T Y : Type*} [MeasurableSpace S] [MeasurableSpace T] [MeasurableSpace Y]
  {μ : Measure S} {ν : Measure T} {ρ : Measure Y}

/-- Transfer an integrable test of a real density through a map between
the weighted measures. No boundedness assumption is needed for the test. -/
theorem integral_mul_comp_of_map_withDensity {p : S → ℝ} {q : Y → ℝ} {f : Y → S}
    (hf : Measurable f) (hp : Integrable p μ) (hq : Integrable q ρ)
    (hp₀ : ∀ s, 0 ≤ p s) (hq₀ : ∀ y, 0 ≤ q y)
    (hm : (ρ.withDensity (fun y => ENNReal.ofReal (q y))).map f =
      μ.withDensity (fun s => ENNReal.ofReal (p s))) {g : S → ℝ}
    (hg : Integrable (fun s => p s * g s) μ) :
    Integrable (fun y => q y * g (f y)) ρ ∧
      (∫ y, q y * g (f y) ∂ρ) = ∫ s, p s * g s ∂μ := by
  have h : Integrable g ((ρ.withDensity (fun y => ENNReal.ofReal (q y))).map f) := by
    rw [hm, integrable_withDensity_iff_integrable_smul₀' hp.aemeasurable.ennreal_ofReal
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    simpa only [ENNReal.toReal_ofReal (hp₀ _), smul_eq_mul] using hg
  constructor
  · have hi := h.comp_measurable hf
    rw [integrable_withDensity_iff_integrable_smul₀' hq.aemeasurable.ennreal_ofReal
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)] at hi
    simpa only [ENNReal.toReal_ofReal (hq₀ _), smul_eq_mul, Function.comp_apply] using hi
  · have he := integral_map hf.aemeasurable h.aestronglyMeasurable
    rw [hm, integral_withDensity_eq_integral_toReal_smul₀ hp.aemeasurable.ennreal_ofReal
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top),
      integral_withDensity_eq_integral_toReal_smul₀ hq.aemeasurable.ennreal_ofReal
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)] at he
    simpa only [ENNReal.toReal_ofReal (hp₀ _), ENNReal.toReal_ofReal (hq₀ _), smul_eq_mul] using he.symm

/-- A measurable projection which is the first coordinate of a
measure-preserving parametrization has density obtained by integrating
the original density along the second coordinate. -/
theorem MeasurePreserving.map_withDensity_fst [SFinite μ] [SFinite ν]
    {e : S × T → Y} (he : MeasurePreserving e (μ.prod ν) ρ)
    {f : Y → S} (hf : Measurable f) (hfe : ∀ s t, f (e (s,t)) = s)
    {q : Y → ℝ} (hq : Integrable q ρ) (hn : ∀ y, 0 ≤ q y) :
    (ρ.withDensity (fun y => ENNReal.ofReal (q y))).map f =
      μ.withDensity (fun s => ENNReal.ofReal (∫ t, q (e (s,t)) ∂ν)) := by
  let p : S → ℝ := fun s => ∫ t, q (e (s,t)) ∂ν
  have hp : Integrable p μ := (he.integrable_comp_of_integrable hq).integral_prod_left
  have hp₀ : ∀ s, 0 ≤ p s := fun _ => integral_nonneg fun _ => hn _
  ext s hs
  rw [Measure.map_apply hf hs, withDensity_apply _ (hf hs), withDensity_apply _ hs,
    ← ofReal_integral_eq_lintegral_ofReal hq.restrict (ae_of_all _ hn),
    ← ofReal_integral_eq_lintegral_ofReal hp.restrict (ae_of_all _ hp₀),
    ← integral_indicator (hf hs), ← integral_indicator hs]
  have hi : Integrable ((f ⁻¹' s).indicator q) ((μ.prod ν).map e) := by
    rw [he.map_eq]
    exact hq.indicator (hf hs)
  have ht := integral_map he.aemeasurable hi.aestronglyMeasurable
  rw [he.map_eq] at ht
  rw [ht, integral_prod (fun x => (f ⁻¹' s).indicator q (e x)) (he.integrable_comp_of_integrable (hq.indicator (hf hs)))]
  congr 1
  apply integral_congr_ae
  refine ae_of_all μ fun x => ?_
  by_cases hx : x ∈ s <;> simp [Set.indicator, hfe, hx, p]

end MeasureTheory
