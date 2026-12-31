module

public import Reusable.InformationTheory.MixtureKL
public import Reusable.MeasureTheory.BoundedEntropy

/-!
# Fine-cell entropy in Price v1 §4

Fix the conditioning labels. All fine cells, including those with zero actual
weight, carry a normalized output kernel. The comparison law samples these
same kernels with uniform weights. No independence of the output coordinates
is needed. The upper estimate (4.7) on the comparison density is an input.
-/

public section

open MeasureTheory InformationTheory Real Finset

namespace PriceEntropy

variable {ι Ω : Type*} {s : Finset ι} {p : ι → ℝ} {k : ι → Ω → ℝ}
  [MeasurableSpace Ω] {μ : Measure Ω}

/-- The output divergence from the uniform-cell mixture costs at most the exact
input entropy deficit. Both output densities have mass one. The pointwise ratio
bound also gives absolute continuity without requiring strictly positive kernels. -/
theorem fine_cell_contraction (hp : ∀ i ∈ s, 0 ≤ p i) (hp₁ : ∑ i ∈ s, p i = 1)
    (hk : ∀ i ∈ s, ∀ x, 0 ≤ k i x) (hk₁ : ∀ i ∈ s, (∫ x, k i x ∂μ) = 1) :
    let P := mixtureDensity s p k
    let Q := mixtureDensity s (fun _ ↦ (s.card : ℝ)⁻¹) k
    Integrable P μ ∧ (∫ x, P x ∂μ) = 1 ∧ (∫ x, Q x ∂μ) = 1 ∧
      (∀ x, 0 ≤ P x) ∧ (∀ x, P x ≤ (s.card : ℝ) * Q x) ∧
      (∀ x, 0 < P x → 0 < Q x) ∧ Integrable (fun x ↦ P x * log (P x / Q x)) μ ∧
      (∫ x, P x * log (P x / Q x) ∂μ) ≤ log s.card + ∑ i ∈ s, p i * log (p i) := by
  intro P Q
  have hn : 0 < (s.card : ℝ) :=
    Nat.cast_pos.mpr (card_pos.mpr (nonempty_of_sum_ne_zero (hp₁.trans_ne one_ne_zero)))
  have hq : ∀ i ∈ s, 0 < (fun _ : ι ↦ (s.card : ℝ)⁻¹) i := fun _ _ ↦ inv_pos.mpr hn
  obtain ⟨hP, hP₁, hpos, hac, hi, hkl⟩ := mixture_kl hp hq hk hk₁
  have hQ₁ := (mixture_kl (fun i hi ↦ (hq i hi).le) hq hk hk₁).2.1
  refine ⟨hP, hP₁.trans hp₁, hQ₁.trans ?_, hpos, ?_, hac, hi, hkl.trans_eq ?_⟩
  · rw [sum_const, nsmul_eq_mul, mul_inv_cancel₀ hn.ne']
  · intro x
    unfold P Q mixtureDensity
    rw [mul_sum]
    refine sum_le_sum fun i hi ↦ ?_
    rw [← mul_assoc, mul_inv_cancel₀ hn.ne']
    exact mul_le_mul_of_nonneg_right
      ((single_le_sum hp hi).trans_eq hp₁) (hk i hi x)
  · calc
      _ = ∑ i ∈ s, (p i * log s.card + p i * log (p i)) := by
        refine sum_congr rfl fun i _ ↦ ?_
        by_cases h : p i = 0
        · simp [h]
        rw [div_inv_eq_mul, log_mul h hn.ne', add_comm, mul_add]
      _ = _ := by rw [sum_add_distrib, ← sum_mul, hp₁, one_mul]

/-- Conditional entropy lower bound at fixed coarser labels, using a comparison
of the form (4.7). Positivity of the reference factor is only needed on the
actual support, where it follows from the comparison. No global integrability
of that factor under the ambient measure is assumed. -/
theorem fine_cell_entropy {φ e : Ω → ℝ} {M : ℝ}
    (hp : ∀ i ∈ s, 0 ≤ p i) (hp₁ : ∑ i ∈ s, p i = 1)
    (hk : ∀ i ∈ s, ∀ x, 0 ≤ k i x) (hk₁ : ∀ i ∈ s, (∫ x, k i x ∂μ) = 1)
    (hb : ∀ᵐ x ∂μ, mixtureDensity s (fun _ ↦ (s.card : ℝ)⁻¹) k x ≤ exp (-M + e x) * φ x)
    (hh : Integrable (fun x ↦ mixtureDensity s p k x * log (mixtureDensity s p k x)) μ)
    (hφ : Integrable (fun x ↦ mixtureDensity s p k x * log (φ x)) μ)
    (he : Integrable (fun x ↦ mixtureDensity s p k x * e x) μ) :
    let P := mixtureDensity s p k
    M - (∫ x, P x * log (φ x) ∂μ) - (∫ x, P x * e x ∂μ) -
      (log s.card + ∑ i ∈ s, p i * log (p i)) ≤ -(∫ x, P x * log (P x) ∂μ) := by
  intro P
  let Q := mixtureDensity s (fun _ ↦ (s.card : ℝ)⁻¹) k
  obtain ⟨hP, hP₁, _, hpos, _, hac, hi, hkl⟩ := fine_cell_contraction hp hp₁ hk hk₁
  have hm := hP.mul_const M
  have hl := hh.add hm
  have h := (integral_mono_ae ((hl.sub hφ).sub he) hi (by
    filter_upwards [hb] with x hx
    change P x * log (P x) + P x * M - P x * log (φ x) - P x * e x ≤
      P x * log (P x / Q x)
    rcases (hpos x).eq_or_lt with h | h
    · change 0 = P x at h
      simp [← h]
    have hq : 0 < Q x := hac x h
    have hv := pos_of_mul_pos_right (hq.trans_le hx) (exp_pos _).le
    have hlog := log_le_log hq hx
    rw [log_mul (exp_pos _).ne' hv.ne', log_exp] at hlog
    rw [log_div h.ne' hq.ne']
    linarith only [mul_le_mul_of_nonneg_left hlog h.le])).trans hkl
  rw [integral_sub' (hl.sub hφ) he, integral_sub' hl hφ, integral_add' hh hm,
    integral_mul_const, hP₁, one_mul] at h
  dsimp [P]
  linarith only [h]

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]

/-- The Gaussian form of (4.7) and a joint second moment suffice for the conditional
entropy estimate. The comparison itself controls the actual density by completing
the square. Even the two weighted error integrals are proved absolutely convergent.
Here `b` is the log of the multiplicative error and `t` the coefficient of the distance. -/
theorem fine_cell_entropy_gaussian {k : ι → X × X → ℝ} {C σ M b t : ℝ}
    (hp : ∀ i ∈ s, 0 ≤ p i) (hp₁ : ∑ i ∈ s, p i = 1)
    (hk : ∀ i ∈ s, ∀ x, 0 ≤ k i x) (hk₁ : ∀ i ∈ s, (∫ x, k i x) = 1)
    (hc : 0 < C) (hs : 0 < σ)
    (hb : ∀ᵐ x, mixtureDensity s (fun _ ↦ (s.card : ℝ)⁻¹) k x ≤
      exp (-M + (b + t * ‖x.1 - x.2‖)) * (C * exp (-(‖x.1 - x.2‖ ^ 2) / (2 * σ ^ 2))))
    (hm : Integrable (fun x ↦ (‖x.1‖ ^ 2 + ‖x.2‖ ^ 2) * mixtureDensity s p k x)) :
    let P := mixtureDensity s p k
    let φ := fun x : X × X ↦ C * exp (-(‖x.1 - x.2‖ ^ 2) / (2 * σ ^ 2))
    let e := fun x : X × X ↦ b + t * ‖x.1 - x.2‖
    Integrable (fun x ↦ P x * log (P x)) ∧
      Integrable (fun x ↦ P x * log (φ x)) ∧ Integrable (fun x ↦ P x * e x) ∧
      M - (∫ x, P x * log (φ x)) - (∫ x, P x * e x) -
        (log s.card + ∑ i ∈ s, p i * log (p i)) ≤ -(∫ x, P x * log (P x)) := by
  intro P φ e
  let r := fun x : X × X ↦ ‖x.1 - x.2‖
  obtain ⟨hP, _, _, hpos, hratio, _⟩ := fine_cell_contraction hp hp₁ hk hk₁
  have hcap : ∀ᵐ x, P x ≤ (s.card : ℝ) * (C * exp (-M + b + t ^ 2 * σ ^ 2 / 2)) := by
    filter_upwards [hb] with x hx
    refine (hratio x).trans (mul_le_mul_of_nonneg_left (hx.trans ?_) (Nat.cast_nonneg _))
    rw [mul_left_comm, ← exp_add]
    apply mul_le_mul_of_nonneg_left _ hc.le
    apply exp_le_exp.mpr
    have hsq : -(r x ^ 2) / (2 * σ ^ 2) ≤ t ^ 2 * σ ^ 2 / 2 - t * r x := by
      rw [div_le_iff₀ (by positivity)]
      linarith only [sq_nonneg (r x - t * σ ^ 2)]
    dsimp [r] at hsq
    linarith only [hsq]
  have hh := integrable_mul_log_of_bounded_secondMoment_prod (ae_of_all _ hpos) hcap hP hm
  have hr : Measurable r := (measurable_fst.sub measurable_snd).norm
  have hr₂ : Integrable (fun x ↦ P x * r x ^ 2) := by
    refine (hm.mul_const 2).mono_nonneg
      (hP.aemeasurable.mul (hr.pow_const 2).aemeasurable).aestronglyMeasurable
      (ae_of_all _ fun x ↦ mul_nonneg (hpos x) (sq_nonneg _)) ?_
    apply ae_of_all
    intro x
    change P x * r x ^ 2 ≤ (‖x.1‖ ^ 2 + ‖x.2‖ ^ 2) * P x * 2
    rw [mul_right_comm, mul_comm (P x)]
    apply mul_le_mul_of_nonneg_right _ (hpos x)
    dsimp [r]
    linarith only [pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le x.1 x.2) 2,
      sq_nonneg (‖x.1‖ - ‖x.2‖)]
  have hr₁ : Integrable (fun x ↦ P x * r x) := by
    refine (hP.add hr₂).mono_nonneg (hP.aemeasurable.mul hr.aemeasurable).aestronglyMeasurable
      (ae_of_all _ fun x ↦ mul_nonneg (hpos x) (norm_nonneg _)) ?_
    apply ae_of_all
    intro x
    change P x * r x ≤ P x + P x * r x ^ 2
    have h : r x ≤ 1 + r x ^ 2 := by linarith only [sq_nonneg (r x - 1 / 2)]
    simpa only [mul_add, mul_one] using mul_le_mul_of_nonneg_left h (hpos x)
  have hφ : Integrable (fun x ↦ P x * log (φ x)) := by
    refine ((hP.mul_const (log C)).sub (hr₂.div_const (2 * σ ^ 2))).congr (ae_of_all _ ?_)
    intro x
    change P x * log C - P x * r x ^ 2 / (2 * σ ^ 2) =
      P x * log (C * exp (-(r x ^ 2) / (2 * σ ^ 2)))
    rw [log_mul hc.ne' (exp_pos _).ne', log_exp, mul_add, neg_div, mul_neg, ← mul_div_assoc,
      sub_eq_add_neg]
  have he : Integrable (fun x ↦ P x * e x) := by
    refine ((hP.mul_const b).add (hr₁.mul_const t)).congr (ae_of_all _ ?_)
    intro x
    change P x * b + P x * r x * t = P x * (b + t * r x)
    rw [mul_add, mul_assoc, mul_comm (r x)]
  exact ⟨hh, hφ, he, fine_cell_entropy hp hp₁ hk hk₁ hb hh hφ he⟩

end PriceEntropy
