module

public import Application.TangentDisplacement
public import Reusable.Analysis.GaussianMomentBound
public import Reusable.MeasureTheory.RadialSymmetry
public import Reusable.MeasureTheory.SectionComparison
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Controlling the tangent term without a conditional entropy chain rule

For the original Gaussian, exchanging the two orthogonal factors makes the
quadratic difference antisymmetric. The second coordinate may subsequently
be randomized by a kernel that depends on the first observed coordinate.
-/

@[expose] public section

open Real MeasureTheory

namespace PriceEntropy

variable {X T : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [NormedAddCommGroup T] [InnerProductSpace ℝ T]

/-- Tangent part of a choice of orthogonal coordinates. -/
noncomputable def tangentMap (e : X ≃ₗᵢ[ℝ] WithLp 2 (T × T)) : X →L[ℝ] T :=
  (WithLp.fstL 2 ℝ T T).comp e.toContinuousLinearEquiv.toContinuousLinearMap

/-- Gaussian part of the log score after comparison with the tangent law. -/
noncomputable def tangentTerm (e : X ≃ₗᵢ[ℝ] WithLp 2 (T × T)) (σ R : ℝ) (u : X × X) :=
  log (gaussianDifference σ (tangentMap e u.1, tangentMap e u.2)) -
    log (gaussianDifference σ u) / 2 - 2 * shiftError σ R u

/-- Uniform bound with ambient dimension `D`. -/
noncomputable def tangentError (D : ℕ) (σ R : ℝ) :=
  (6 * (R / σ + (R / σ) ^ 2)) * (4 * 2 ^ D)

variable [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]
    [FiniteDimensional ℝ T] [MeasurableSpace T] [BorelSpace T]
    {σ R : ℝ} {k : X × X → ℝ}

/-- The mean of the tangent term, with its explicit shift correction, is
small for a bounded displacement. The conditional law may depend on the
first output in an arbitrary measurable way. -/
theorem tangent_average (e : X ≃ₗᵢ[ℝ] WithLp 2 (T × T))
    (hs : 0 < σ) (hr : 0 ≤ R) (z : X) (hk : Measurable k) (hn : ∀ u, 0 ≤ k u)
    (hk₁ : ∀ x, (∫ y, k (x,y)) = 1)
    (hsupp : ∀ u, k u ≠ 0 → ‖u.2 - z‖ ≤ R) :
    let F := fun u : X × X => gaussianDifference σ (u.1,z) * k u * tangentTerm e σ R u
    Integrable F (volume.prod volume) ∧
      |∫ u, F u ∂volume.prod volume| ≤ tangentError (Module.finrank ℝ X) σ R := by
  intro F
  let D := Module.finrank ℝ X
  let P := tangentMap e
  have hp (x) : ‖P x‖ ≤ ‖x‖ := (WithLp.norm_fst_le T (e x)).trans_eq (e.norm_map _)
  have hd : Module.finrank ℝ X = 2 * Module.finrank ℝ T := by
    rw [e.toLinearEquiv.finrank_eq, (WithLp.linearEquiv 2 ℝ (T × T)).finrank_eq,
      Module.finrank_prod, two_mul]
  let φ := fun x => gaussianDifference σ (x,z)
  have hφ : Measurable φ := (gaussianDifference_measurable σ).comp
    (measurable_id.prodMk measurable_const)
  have hpφ (x) : 0 ≤ φ x := gaussianDifference_nonneg hs _
  let a := fun x => φ x * ((‖x - z‖ ^ 2 - 2 * ‖P (x - z)‖ ^ 2) / (4 * σ ^ 2))
  let B := fun x => φ x * (1 + (‖x - z‖ / σ) ^ 2)
  let d := 6 * (R / σ + (R / σ) ^ 2)
  have hd' : 0 ≤ d := by unfold d; positivity
  obtain ⟨hi,hI⟩ := integral_radialGaussian_quadratic z hs
  have hB : Integrable B volume := hi
  have ha : Integrable a volume := by
    refine hB.mono' ?_ (ae_of_all _ fun x => ?_)
    · unfold a
      have h := P.continuous.measurable
      fun_prop
    · unfold a B
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hpφ x)]
      apply mul_le_mul_of_nonneg_left _ (hpφ x)
      have hj := pow_le_pow_left₀ (norm_nonneg _) (hp (x - z)) 2
      rw [abs_le]
      constructor <;> field_simp <;> linarith only [hj, sq_nonneg ‖P (x-z)‖, sq_nonneg σ]
  have hzero : (∫ x, a x) = 0 := by
    let w := fun r => radialGaussian D ((2 * π) ^ (-(D : ℝ) / 2)) σ r / (4 * σ ^ 2)
    have hw : Measurable w := by unfold w radialGaussian; fun_prop
    refine Eq.trans ?_ (integral_radial_sub_two_mul_sq_fst e z hw)
    apply integral_congr_ae
    refine ae_of_all _ fun x => ?_
    change φ x * ((‖x-z‖ ^ 2 - 2 * ‖P (x-z)‖ ^ 2) / (4 * σ ^ 2)) = φ x / (4 * σ ^ 2) *
      (‖x - z‖ ^ 2 - 2 * ‖P (x-z)‖ ^ 2)
    ring
  let f := fun u : X × X => φ u.1 * tangentTerm e σ R u
  have hf : Measurable f := by
    have hP := (tangentMap e).continuous.measurable
    have hτ := (gaussianDifference_measurable σ).comp
      ((hP.comp measurable_fst).prodMk (hP.comp measurable_snd))
    apply (hφ.comp measurable_fst).mul
    unfold tangentTerm shiftError
    exact (hτ.log.sub ((gaussianDifference_measurable σ).log.div_const _)).sub
      (measurable_const.mul (((measurable_const.mul (measurable_fst.sub measurable_snd).norm).add
        measurable_const).div_const _))
  have hpt (u : X × X) (hu : k u ≠ 0) : |f u - a u.1| ≤ d * B u.1 := by
    unfold f a B
    rw [← mul_sub, abs_mul, abs_of_nonneg (hpφ _), mul_left_comm d]
    exact mul_le_mul_of_nonneg_left (tangent_displacement hs hr P hp hd u z (hsupp u hu)) (hpφ _)
  have heq : F = fun u => f u * k u := by
    ext u
    exact mul_right_comm _ _ _
  obtain ⟨hFi,hF⟩ := integral_prod_mul_sub_bound ha (hB.const_mul d) hk hn hk₁ hf hpt
  rw [hzero, sub_zero, integral_const_mul d] at hF
  rw [heq]
  exact ⟨hFi,hF.trans (mul_le_mul_of_nonneg_left hI hd')⟩

end PriceEntropy
