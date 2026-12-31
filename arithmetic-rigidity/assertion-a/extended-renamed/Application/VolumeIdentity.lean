module

public import Application.MotionVolume
import Reusable.NumberTheory.FractionalNormEquiv

/-!
# Exact factorization of the domain volume in Price §28

Reversing the input orientation preserves its ideal norm and permutes its
embedding radii. The loss from intersecting the two boxes is therefore the
exponential of a sum of positive logarithms, in either orientation.
-/

public section
open Real Finset FractionalIdeal
open scoped nonZeroDivisors
namespace PriceEntropy.PrimePairs

variable {R ι Y : Type*} [CommRing R] [IsDedekindDomain R] [Module.Finite ℤ R]
  {K : Subfield ℂ} [Algebra R K] [IsFractionRing R K]
  {I : FractionalIdeal R⁰ K} {T : ℝ} (P : PrimePairs I T ι)

/-- Both possible input orientations have the original absolute ideal norm. -/
theorem inputIdeal_absNorm [Module.Free ℤ R] (b : Bool) :
    (P.inputIdeal b).absNorm = I.absNorm := by
  cases b
  · rfl
  · exact absNorm_eq_of_equiv ((onField P.stable).onIntegralModel R) (onField P.stable)
      (RingEquiv.algebraMap_onIntegralModel R _) P.conjugateIdeal_spec.2.1

/-- Changing the input orientation preserves the product of radii. -/
theorem prod_inputEmbedding [Module.Finite ℚ K] (b : Bool) (ρ : (K →ₐ[ℚ] ℂ) → ℝ) :
    ∏ σ, ρ (P.inputEmbedding b σ) = ∏ σ, ρ σ := by
  have hi : Function.Involutive (P.inputEmbedding b) := by
    intro σ
    cases b
    · rfl
    · apply AlgHom.ext
      intro y
      exact congrArg σ ((onField P.stable).left_inv y)
  exact Equiv.prod_comp (hi.toPerm _) ρ

private theorem min_radius {u r s : ℝ} (hu : 0 < u) (hr : 0 < r) (hs : 0 < s) :
    min r (s/u) = r * exp (-max (log (u*r/s)) 0) := by
  have hq := div_pos (mul_pos hu hr) hs
  rcases le_total (u*r) s with h | h
  · rw [min_eq_left ((le_div_iff₀' hu).mpr h),
      max_eq_right (log_nonpos hq.le ((div_le_one hs).mpr h)), neg_zero, exp_zero, mul_one]
  · rw [min_eq_right ((div_le_iff₀' hu).mpr h), max_eq_left (log_nonneg ((one_le_div hs).mpr h)),
      exp_neg, exp_log hq, inv_div, ← mul_div_assoc, mul_comm u r, mul_div_mul_left _ _ hr.ne']

variable [Module.Free ℤ R] [Module.Finite ℚ K] [Fintype Y]
  {x : Y → ℂ} {z : Y → K} {A B : ℂ} {ρ : (K →ₐ[ℚ] ℂ) → ℝ}

/-- Price (28.6). The volume at a realized label equals the original normalized
volume times the archimedean factor, divided by the absolute norm of the
denominator ideal. All complex embeddings are counted separately. -/
theorem volume_identity (h : Placement I T x z A B) (hρ : ∀ σ, 0 < ρ σ)
    (b : Bool) {a : ℂ × ℂ} (ha : a ∈ orientLabels x b) :
    P.volume ρ A b a.1 = (∏ σ, ρ σ) / (I.absNorm:ℝ) *
      exp (-(∑ σ : K →ₐ[ℚ] ℂ,
        max (log (‖σ (fieldSlope K A b a)‖ * ρ (P.inputEmbedding b σ) / ρ σ)) 0)) /
        ((denominatorPart (P.ratio A b a)).absNorm:ℝ) := by
  let u := fieldSlope K A b a
  have hu (σ : K →ₐ[ℚ] ℂ) : 0 < ‖σ u‖ :=
    norm_pos_iff.mpr ((map_ne_zero_iff σ σ.injective).mpr (P.slope_ne h b ha))
  have hp : (∏ σ : K →ₐ[ℚ] ℂ, min (ρ (P.inputEmbedding b σ)) (ρ σ / ‖σ u‖)) =
      (∏ σ, ρ σ) * exp (-(∑ σ : K →ₐ[ℚ] ℂ,
        max (log (‖σ u‖ * ρ (P.inputEmbedding b σ) / ρ σ)) 0)) := by
    rw [← sum_neg_distrib, exp_sum, ← P.prod_inputEmbedding b ρ, ← prod_mul_distrib]
    exact prod_congr rfl fun σ _ => min_radius (hu σ) (hρ _) (hρ σ)
  change (∏ σ : K →ₐ[ℚ] ℂ, min (ρ (P.inputEmbedding b σ)) (ρ σ / ‖σ u‖)) /
    ((P.inputIdeal b * denominatorPart (P.ratio A b a)).absNorm:ℝ) = _
  rw [hp, map_mul, P.inputIdeal_absNorm, Rat.cast_mul, div_mul_eq_div_div, div_mul_eq_mul_div]

end PriceEntropy.PrimePairs
