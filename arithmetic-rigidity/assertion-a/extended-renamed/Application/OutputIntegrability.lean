module

public import Application.MatchChannel
public import Reusable.MeasureTheory.BoundedEntropy
public import Reusable.Analysis.GaussianMomentBound

/-!
# Entropy of a finite mixture of noisy outputs

The second component may use any bounded, measurable conditional density
depending on the first observation. Localization is required only in the
second component. The centers and the total mass may be arbitrary.
-/

public section

open MeasureTheory Real Finset

namespace PriceEntropy

variable {ι X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]

/-- Absolute integrability of the differential entropy integrand for the joint
output in §4. A Gaussian second moment and the support condition give a joint
second moment. No entropy or moment condition on the mixture is assumed. -/
theorem integrable_output_mul_log {s : Finset ι} {p : ι → ℝ} {Z : ι → X}
    {k : ι → X × X → ℝ} {σ R B : ℝ}
    (hs : 0 < σ) (hp : ∀ i ∈ s, 0 ≤ p i)
    (hk : ∀ i ∈ s, Measurable (k i)) (hn : ∀ i ∈ s, ∀ u, 0 ≤ k i u)
    (hb : ∀ i ∈ s, ∀ u, k i u ≤ B)
    (hsupp : ∀ i ∈ s, ∀ u, k i u ≠ 0 → ‖u.2 - Z i‖ ≤ R)
    (hk₁ : ∀ i ∈ s, ∀ x, (∫ y, k i (x,y)) = 1) :
    let L := fun u : X × X ↦ ∑ i ∈ s, p i * (gaussianDifference σ (u.1, Z i) * k i u)
    Integrable (fun u ↦ L u * log (L u)) (volume.prod volume) := by
  intro L
  let D := Module.finrank ℝ X
  let A := (2 * π) ^ (-(D : ℝ) / 2) / σ ^ D
  let φ := fun i (x : X) ↦ gaussianDifference σ (x, Z i)
  let N := fun u : X × X ↦ ‖u.1‖ ^ 2 + ‖u.2‖ ^ 2
  have hm (i : ι) : Measurable (fun u : X × X ↦ φ i u.1) :=
    (gaussianDifference_measurable σ).comp (measurable_fst.prodMk measurable_const)
  have hφ (i : ι) (x : X) : 0 ≤ φ i x := gaussianDifference_nonneg hs _
  have hL : Measurable L := by
    refine Finset.measurable_fun_sum s fun i hi ↦ ?_
    exact measurable_const.mul ((hm i).mul (hk i hi))
  have hpos (u : X × X) : 0 ≤ L u :=
    sum_nonneg fun i hi ↦ mul_nonneg (hp i hi) (mul_nonneg (hφ i u.1) (hn i hi u))
  have hcap (u : X × X) : L u ≤ ∑ i ∈ s, p i * (A * B) := by
    refine sum_le_sum fun i hi ↦ mul_le_mul_of_nonneg_left
      (mul_le_mul ?_ (hb i hi u) (hn i hi u) (by unfold A; positivity)) (hp i hi)
    change A * exp (-(‖u.1 - Z i‖ ^ 2) / (2 * σ ^ 2)) ≤ A
    exact mul_le_of_le_one_right (by unfold A; positivity)
      (exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _))
        (by positivity)))
  have hi (i : ι) (hi : i ∈ s) :
      Integrable (fun u ↦ (1 + N u) * (φ i u.1 * k i u)) (volume.prod volume) := by
    let C := 1 + 4 * ‖Z i‖ ^ 2 + 2 * R ^ 2
    let g := fun x : X ↦ φ i x * (1 + (‖x - Z i‖ / σ) ^ 2)
    have hg : Integrable g volume := (integral_radialGaussian_quadratic (Z i) hs).1
    have hf : Measurable (fun u : X × X ↦ (1 + N u) * (φ i u.1 * k i u)) := by
      refine Measurable.mul ?_ ((hm i).mul (hk i hi))
      unfold N
      fun_prop
    refine (integrable_prod_of_kernel_majorant (k := fun x y ↦ k i (x,y))
      (c := C + 2 * σ ^ 2) hf.aestronglyMeasurable (ae_of_all _ fun u ↦ ?_)
      hg (ae_of_all _ (hk₁ i hi)) (ae_of_all _ fun u ↦ ?_)).1
    · exact mul_nonneg (by unfold N; positivity) (mul_nonneg (hφ i u.1) (hn i hi u))
    change (1 + N u) * (φ i u.1 * k i u) ≤ (C + 2 * σ ^ 2) * g u.1 * k i u
    by_cases h : k i u = 0
    · simp [h]
    rw [← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (hn i hi u)
    unfold g
    rw [mul_left_comm (C + _), mul_comm (1 + N u)]
    apply mul_le_mul_of_nonneg_left _ (hφ i u.1)
    have hsq (x : X) : ‖x‖ ^ 2 ≤ 2 * ‖x - Z i‖ ^ 2 + 2 * ‖Z i‖ ^ 2 := by
      linarith only [pow_le_pow_left₀ (norm_nonneg _) (norm_le_norm_sub_add x (Z i)) 2,
        sq_nonneg (‖x - Z i‖ - ‖Z i‖)]
    have hx : 1 + N u ≤ C + 2 * ‖u.1 - Z i‖ ^ 2 := by
      unfold N C
      linarith only [hsq u.1, hsq u.2,
        pow_le_pow_left₀ (norm_nonneg _) (hsupp i hi u h) 2]
    have ht : σ ^ 2 * (‖u.1 - Z i‖ / σ) ^ 2 = ‖u.1 - Z i‖ ^ 2 := by
      rw [← mul_pow, mul_div_cancel₀ _ hs.ne']
    have hc : 0 ≤ C := by unfold C; positivity
    linarith only [hx, ht, sq_nonneg σ,
      mul_nonneg hc (sq_nonneg (‖u.1 - Z i‖ / σ))]
  have hw : Integrable (fun u ↦ (1 + N u) * L u) (volume.prod volume) := by
    unfold L
    simp_rw [mul_sum, mul_left_comm (1 + N _) (p _)]
    exact integrable_finsetSum s fun i h ↦ (hi i h).const_mul (p i)
  have hI : Integrable L (volume.prod volume) := by
    refine hw.mono_nonneg hL.aestronglyMeasurable (ae_of_all _ hpos) (ae_of_all _ fun u ↦ ?_)
    exact le_mul_of_one_le_left (hpos u) (le_add_of_nonneg_right (by unfold N; positivity))
  refine integrable_mul_log_of_bounded_secondMoment_prod (ae_of_all _ hpos)
    (ae_of_all _ hcap) hI ?_
  simpa only [N, add_mul, one_mul, add_sub_cancel_left] using! hw.sub' hI

end PriceEntropy
