module

public import Application.OffsetEndpoint
public import Reusable.MeasureTheory.MarginalDensity

/-!
# The graph-label density in §3.3

For a fixed direction the joint density may be unnormalized. Integrating
along the tangent gives the density of the normal offset with exactly the
same mass. The test identity includes logarithms of the resulting marginal
when its entropy integral exists.
-/

@[expose] public section

open MeasureTheory Real

namespace PriceEntropy

variable {K : Type*} [RCLike K] [MeasurableSpace K] [BorelSpace K]
local notation "V" => EuclideanSpace K (Fin 2)

/-- Density on one graph-label slice obtained by integrating along its
tangent coordinate. -/
noncomputable def offsetMarginal (u : V) (q : V × V → ℝ) (s : V) : ℝ :=
  ∫ t, q (offsetChart u (s,t))

variable {u : EuclideanSpace K (Fin 2)} {q : EuclideanSpace K (Fin 2) × EuclideanSpace K (Fin 2) → ℝ}

/-- Nonnegativity requires no pointwise assumption on fibre integrability. -/
theorem offsetMarginal_nonneg (hn : ∀ y, 0 ≤ q y) (s : V) :
    0 ≤ offsetMarginal u q s := integral_nonneg fun _ => hn _

/-- If a positive density is integrable on the fibre, its marginal
at the selected point is strictly positive. -/
theorem offsetMarginal_pos (hn : ∀ y, 0 < q y) {s : V}
    (hi : Integrable (fun t => q (offsetChart u (s,t)))) :
    0 < offsetMarginal u q s := by
  rw [offsetMarginal, integral_pos_iff_support_of_nonneg (fun _ => (hn _).le) hi]
  have hs : Function.support (fun t => q (offsetChart u (s,t))) = Set.univ :=
    Set.eq_univ_of_forall fun _ => (hn _).ne'
  rw [hs]
  exact isOpen_univ.measure_pos volume Set.univ_nonempty


/-- A graph-label marginal is a measurable density for measurable input. -/
theorem measurable_offsetMarginal (hu : ‖u‖ = 1) (hm : Measurable q) :
    Measurable (offsetMarginal u q) :=
  (hm.comp (measurePreserving_offsetChart hu).measurable).stronglyMeasurable.integral_prod_right'.measurable

/-- A single direction contributes the same mass before and after projection. -/
theorem offsetMarginal_mass (hu : ‖u‖ = 1) (hq : Integrable q) :
    Integrable (offsetMarginal u q) ∧
      (∫ s, offsetMarginal u q s) = ∫ y, q y := by
  have h := measurePreserving_offsetChart hu
  have hi := h.integrable_comp_of_integrable hq
  refine ⟨hi.integral_prod_left, ?_⟩
  have he : Integrable q ((volume.prod volume).map (offsetChart u)) := by
    rw [h.map_eq]
    exact hq
  have ht := integral_map h.aemeasurable he.aestronglyMeasurable
  rw [h.map_eq] at ht
  exact ((integral_prod _ hi).symm.trans ht.symm)

/-- The image measure under the actual normal projection has the
specified density, including in the presence of zero-mass directions. -/
theorem map_withDensity_offset (hu : ‖u‖ = 1) (hq : Integrable q) (hn : ∀ y, 0 ≤ q y) :
    (volume.withDensity (fun y => ENNReal.ofReal (q y))).map (offset u) =
      volume.withDensity (fun s => ENNReal.ofReal (offsetMarginal u q s)) :=
  (measurePreserving_offsetChart hu).map_withDensity_fst (continuous_offset u).measurable
    (offset_offsetChart hu) hq hn

/-- Pulling a test back from graph labels preserves its expectation
against the given density for every integrable weighted test. -/
theorem offsetMarginal_test (hu : ‖u‖ = 1) (hq : Integrable q) (hn : ∀ y, 0 ≤ q y)
    {g : V → ℝ} (hg : Integrable (fun s => offsetMarginal u q s * g s)) :
    Integrable (fun y => q y * g (offset u y)) ∧
      (∫ y, q y * g (offset u y)) = ∫ s, offsetMarginal u q s * g s :=
  integral_mul_comp_of_map_withDensity (continuous_offset u).measurable
    (offsetMarginal_mass hu hq).1 hq (offsetMarginal_nonneg hn) hn
    (map_withDensity_offset hu hq hn) hg

/-- Tangent entropy contribution as a difference of joint and marginal
entropy integrals, without dividing by zero on zero-density fibres. -/
theorem offsetMarginal_entropy (hu : ‖u‖ = 1) (hq : Integrable q) (hn : ∀ y, 0 ≤ q y)
    (hqlog : Integrable (fun y => q y * log (q y)))
    (hplog : Integrable (fun s => offsetMarginal u q s * log (offsetMarginal u q s))) :
    let p := offsetMarginal u q
    Integrable (fun y => q y * (log (p (offset u y)) - log (q y))) ∧
      (∫ y, q y * (log (p (offset u y)) - log (q y))) =
        (∫ s, p s * log (p s)) - ∫ y, q y * log (q y) := by
  intro p
  obtain ⟨hi,he⟩ := offsetMarginal_test hu hq hn (g := fun s => log (p s)) hplog
  simp_rw [mul_sub]
  exact ⟨hi.sub hqlog, by rw [integral_sub hi hqlog,he]⟩

/-- Almost surely under the joint density, the offset marginal does
not vanish. No fibre integrability hypothesis at exceptional offsets is
required. -/
theorem offsetMarginal_support (hu : ‖u‖ = 1) (hq : Integrable q) (hn : ∀ y, 0 ≤ q y) :
    ∀ᵐ y ∂volume, q y ≠ 0 → offsetMarginal u q (offset u y) ≠ 0 := by
  let g := fun s => if offsetMarginal u q s = 0 then (1 : ℝ) else 0
  have hz : (fun s => offsetMarginal u q s * g s) = 0 := by
    funext s
    by_cases h : offsetMarginal u q s = 0 <;> simp [g, h]
  have hi : Integrable (fun s => offsetMarginal u q s * g s) := by
    rw [hz]
    exact integrable_zero _ _ _
  obtain ⟨hi',he⟩ := offsetMarginal_test hu hq hn hi
  simp [hz] at he
  have hn' : 0 ≤ (fun y => q y * g (offset u y)) := by
    intro y
    apply mul_nonneg (hn _)
    unfold g
    split <;> simp
  filter_upwards [(integral_eq_zero_iff_of_nonneg hn' hi').mp he] with y hy
  intro hyq hy0
  exact hyq (by simpa [g,hy0] using hy)

/-- Conditional tangent entropy in log-ratio form. Vanishing marginals
outside the joint support have no effect on this identity. -/
theorem offsetMarginal_logRatio (hu : ‖u‖ = 1) (hq : Integrable q) (hn : ∀ y, 0 ≤ q y)
    (hqlog : Integrable (fun y => q y * log (q y)))
    (hplog : Integrable (fun s => offsetMarginal u q s * log (offsetMarginal u q s))) :
    let p := offsetMarginal u q
    Integrable (fun y => q y * log (p (offset u y) / q y)) ∧
      (∫ y, q y * log (p (offset u y) / q y)) =
        (∫ s, p s * log (p s)) - ∫ y, q y * log (q y) := by
  intro p
  obtain ⟨hi, he⟩ := offsetMarginal_entropy hu hq hn hqlog hplog
  have h : (fun y => q y * (log (p (offset u y)) - log (q y))) =ᵐ[volume]
      fun y => q y * log (p (offset u y) / q y) := by
    filter_upwards [offsetMarginal_support hu hq hn] with y hy
    by_cases hyq : q y = 0
    · simp [hyq]
    · rw [log_div (hy hyq) hyq]
  exact ⟨hi.congr h, (integral_congr_ae h.symm).trans he⟩

/-- The normalized tangent densities integrate to one on positive-mass
fibres. Their weighted differential entropy is exactly the contribution
of this direction to the entropy calculation in (3.8). -/
theorem tangent_entropy_identity (hu : ‖u‖ = 1) (hq : Integrable q) (hn : ∀ y, 0 ≤ q y)
    (hqlog : Integrable (fun y => q y * log (q y)))
    (hplog : Integrable (fun s => offsetMarginal u q s * log (offsetMarginal u q s))) :
    let p := offsetMarginal u q
    let r := fun s t => q (offsetChart u (s,t)) / p s
    (∀ s, 0 < p s → (∫ t, r s t) = 1) ∧
      Integrable (fun s => p s * (∫ t, -(r s t * log (r s t)))) ∧
      (∫ s, p s * (∫ t, -(r s t * log (r s t)))) =
        ∫ y, q y * (log (p (offset u y)) - log (q y)) := by
  intro p r
  constructor
  · intro s hs
    unfold r
    rw [integral_div]
    exact div_self hs.ne'
  let φ := fun y => q y * log (p (offset u y) / q y)
  have h := measurePreserving_offsetChart hu
  obtain ⟨hi, he⟩ := offsetMarginal_logRatio hu hq hn hqlog hplog
  have hic : Integrable (φ ∘ offsetChart u) (volume.prod volume) :=
    h.integrable_comp_of_integrable hi
  have eq : (fun s => ∫ t, (φ ∘ offsetChart u) (s,t)) =
      fun s => p s * (∫ t, -(r s t * log (r s t))) := by
    funext s
    rw [← integral_const_mul]
    apply integral_congr_ae
    refine ae_of_all _ fun t => ?_
    simp only [Function.comp_apply,φ,r,offset_offsetChart hu]
    by_cases hs : p s = 0
    · simp [hs]
    rw [← inv_div, log_inv, mul_neg, mul_neg, ← mul_assoc, mul_div_cancel₀ _ hs]
  rw [← eq]
  refine ⟨hic.integral_prod_left, (integral_prod _ hic).symm.trans ?_⟩
  have hi' : Integrable φ ((volume.prod volume).map (offsetChart u)) := by
    rw [h.map_eq]
    exact hi
  have ht := integral_map h.aemeasurable hi'.aestronglyMeasurable
  rw [h.map_eq] at ht
  exact ht.symm.trans (he.trans (offsetMarginal_entropy hu hq hn hqlog hplog).2.symm)

end PriceEntropy
