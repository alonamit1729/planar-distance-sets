module

public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# Weighted lower sums on disjoint cells

A family of lower bounds on disjoint cells can be summed using cell volumes
as weights. A translated probability density with a localized additive
error gives a bound independent of the number and shapes of the cells.
-/

public section

namespace MeasureTheory

/-- The lower sum on a finite disjoint family of measurable cells is at most
the integral of any nonnegative integrable majorant. No covering hypothesis
is needed. -/
theorem sum_measureReal_mul_le_integral_of_disjoint {ι X : Type*} [MeasurableSpace X]
    {μ : Measure X} {s : Finset ι} {cell : ι → Set X} {v : ι → ℝ} {h : X → ℝ}
    (hi : Integrable h μ) (hh : 0 ≤ᵐ[μ] h)
    (hmeas : ∀ i ∈ s, MeasurableSet (cell i)) (hfin : ∀ i ∈ s, μ (cell i) ≠ ⊤)
    (hdis : Set.PairwiseDisjoint (↑s : Set ι) cell)
    (hv : ∀ i ∈ s, ∀ x ∈ cell i, v i ≤ h x) :
    ∑ i ∈ s, μ.real (cell i) * v i ≤ ∫ x, h x ∂μ := by
  refine le_trans ?_ (setIntegral_le_integral (s := ⋃ i ∈ s, cell i) hi hh)
  rw [integral_biUnion_finset s hmeas hdis (fun _ _ => hi.integrableOn)]
  exact Finset.sum_le_sum fun i hi' =>
    setIntegral_ge_of_const_le (hmeas i hi') (hfin i hi') (hv i hi') hi.integrableOn

/-- Bound a weighted lower sum for a translated and reflected probability
density with pointwise error at most `δ` on a closed ball and zero outside.
The error is paid once on the whole ball. -/
theorem sum_volume_mul_le_one_add_ball {ι X : Type*}
    [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
    [MeasurableSpace X] [BorelSpace X]
    {s : Finset ι} {cell : ι → Set X} {v : ι → ℝ} {h : X → ℝ} {δ R : ℝ}
    (z : X) (hδ : 0 ≤ δ) (hh : ∀ x, 0 ≤ h x) (h1 : (∫ x, h x) = 1)
    (hmeas : ∀ i ∈ s, MeasurableSet (cell i)) (hfin : ∀ i ∈ s, volume (cell i) ≠ ⊤)
    (hdis : Set.PairwiseDisjoint (↑s : Set ι) cell)
    (hv : ∀ i ∈ s, ∀ x ∈ cell i, v i ≤ h (z-x) +
      (Metric.closedBall (0:X) R).indicator (fun _ => δ) (z-x)) :
    ∑ i ∈ s, volume.real (cell i) * v i ≤ 1 + δ * volume.real (Metric.closedBall (0:X) R) := by
  let B := Metric.closedBall (0:X) R
  let e := B.indicator (fun _ => δ)
  have hm : MeasurableSet B := Metric.isClosed_closedBall.measurableSet
  have he : Integrable e volume := (integrable_indicator_iff hm).2
    (integrableOn_const measure_closedBall_lt_top.ne)
  have hi := Integrable.of_integral_ne_zero (h1.trans_ne one_ne_zero)
  let f := fun x => h x + e x
  have hf : Integrable (fun x => f (z-x)) volume :=
    ((volume : Measure X).measurePreserving_sub_left z).integrable_comp_of_integrable (hi.add he)
  have hp : 0 ≤ᵐ[volume] fun x => f (z-x) :=
    ae_of_all _ fun x => add_nonneg (hh _) (Set.indicator_nonneg (fun _ _ => hδ) _)
  refine (sum_measureReal_mul_le_integral_of_disjoint hf hp hmeas hfin hdis hv).trans_eq ?_
  rw [integral_sub_left_eq_self f volume z]
  unfold f e
  rw [integral_add hi he, h1, integral_indicator_const δ hm, smul_eq_mul, mul_comm _ δ]

end MeasureTheory
