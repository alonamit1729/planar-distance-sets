module

public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Linarith

/-!
# Radial balance under orthogonal splitting into two equal dimensions
-/

public section

namespace MeasureTheory

variable {X T : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]
  [NormedAddCommGroup T] [InnerProductSpace ℝ T] [FiniteDimensional ℝ T]
  [MeasurableSpace T] [BorelSpace T]

/-- The difference of the two projected squared lengths integrates to zero
against any radial weight. The identity also holds with the convention of
zero integral in the nonintegrable case. Check integrability separately when
using the result as an expectation. -/
theorem integral_radial_sub_two_mul_sq_fst
    (e : X ≃ₗᵢ[ℝ] WithLp 2 (T × T)) (z : X) {w : ℝ → ℝ} (hw : Measurable w) :
    (∫ x, w ‖x - z‖ * (‖x - z‖ ^ 2 - 2 * ‖(e (x - z)).fst‖ ^ 2)) = 0 := by
  let f (u : T × T) := w (Real.sqrt (‖u.1‖ ^ 2 + ‖u.2‖ ^ 2)) * (‖u.2‖ ^ 2 - ‖u.1‖ ^ 2)
  have h₁ : Measurable (fun u : T × T => ‖u.1‖ ^ 2) := measurable_fst.norm.pow_const _
  have h₂ : Measurable (fun u : T × T => ‖u.2‖ ^ 2) := measurable_snd.norm.pow_const _
  have hf : Measurable f := (hw.comp (h₁.add h₂).sqrt).mul (h₂.sub h₁)
  have hsplit : MeasurePreserving (fun x => (e (x - z)).ofLp) volume (volume.prod volume) :=
    (WithLp.volume_preserving_ofLp T T).comp (e.measurePreserving.comp
      (measurePreserving_sub_right volume z))
  have hswap : ∀ u : T × T, f u.swap = -f u := by
    intro u
    simp only [f, Prod.fst_swap, Prod.snd_swap, add_comm (‖u.2‖ ^ 2)]
    rw [← mul_neg, neg_sub]
  calc
    _ = ∫ x, f (e (x - z)).ofLp := by
      apply integral_congr_ae
      apply ae_of_all
      intro x
      change _ = w (Real.sqrt (‖(e (x - z)).fst‖ ^ 2 + ‖(e (x - z)).snd‖ ^ 2)) *
        (‖(e (x - z)).snd‖ ^ 2 - ‖(e (x - z)).fst‖ ^ 2)
      rw [← WithLp.prod_norm_eq_of_L2, e.norm_map]
      apply congrArg (fun t : ℝ => w ‖x - z‖ * t)
      have h := WithLp.prod_norm_sq_eq_of_L2 (e (x - z))
      rw [e.norm_map] at h
      linarith only [h]
    _ = ∫ u, f u ∂volume.prod volume := by
      rw [← integral_map hsplit.aemeasurable hf.aestronglyMeasurable, hsplit.map_eq]
    _ = 0 := by
      have h := integral_prod_swap (μ := volume) (ν := volume) f
      simp only [hswap, integral_neg] at h
      linarith only [h]

end MeasureTheory
