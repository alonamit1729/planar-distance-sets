module

public import Application.GramTruncation
import Reusable.MeasureTheory.MarginalDifference
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-!
# Uniform logarithmic convergence in §3.1

The unperturbed error is independent of the direction. A difference of
squares then controls the perturbed numerator without a net of directions.
-/

@[expose] public section

open MeasureTheory Real Filter Topology

namespace PriceEntropy

variable {K : Type*} [RCLike K]
local notation "V" => EuclideanSpace K (Fin 2)
local notation "Y" => V × V
local notation "β" => (Module.finrank ℝ K : ℝ)

/-- The entire truncated marginal is direction independent. -/
theorem sliceC_cutGram_eq {u v : V} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (n : ℕ) :
    sliceC u (cutGram n) = sliceC v (cutGram n) := by
  have he (s t : V) : cutGram n (offsetChart u (s,t)) = cutGram n (offsetChart v (s,t)) := by
    have hf := (frobSq_chart hu s t).trans (frobSq_chart hv s t).symm
    simp only [cutGram, Pi.mul_apply, gramCutoff_radial n hf, gramTest,
      gramWeight_chart hu, gramWeight_chart hv]
  change (∫ s : V, (∫ t, cutGram n (offsetChart u (s,t)))^2) =
    ∫ s : V, (∫ t, cutGram n (offsetChart v (s,t)))^2
  simp_rw [he]

/-- The numerator is bounded below uniformly and its absolute error
is bounded by four times the same unperturbed deficit in every direction. -/
theorem gram_perturb_slice_bounds {u : V} (hu : ‖u‖ = 1) {φ : Y → ℝ} (hm : Measurable φ)
    (hb : ∀ y, |φ y| ≤ gramTest y / 2) (n : ℕ) :
    sliceC u gramTest / 4 ≤ sliceC u (gramTest + φ) ∧
      |sliceC u (gramTest + φ) - sliceC u (cutGram n + φ)| ≤
        4 * (sliceC u gramTest - sliceC u (cutGram n)) := by
  let : MeasurableSpace K := borel K
  have : BorelSpace K := ⟨rfl⟩
  have hchart := (measurePreserving_offsetChart hu).measurable
  have hf := (continuous_gramTest K).measurable.comp hchart
  have hi : Integrable (fun s : V => (∫ t, gramTest (offsetChart u (s,t)))^2) :=
    Integrable.of_integral_ne_zero (sliceC_gramTest_pos hu).ne'
  have he (w : Y → ℝ) : sliceC u w = squaredMarginal volume volume (w ∘ offsetChart u) := rfl
  have he' (w : Y → ℝ) : (w + φ) ∘ offsetChart u = w ∘ offsetChart u + φ ∘ offsetChart u := rfl
  rw [he, he, he, he', he']
  refine ⟨squaredMarginal_div_four_le_add hf (hm.comp hchart) (fun z => hb (offsetChart u z))
    (integrable_gramTest_row hu) hi, ?_⟩
  exact abs_sub_squaredMarginal_add_le hf ((continuous_cutGram K n).measurable.comp hchart)
    (hm.comp hchart) (fun z => (cutGram_bounds n _).1) (fun z => (cutGram_bounds n _).2)
    (fun z => (hb _).trans (half_le_self (gramTest_pos _).le))
    (integrable_gramTest_row hu) hi

private theorem log_control {a ε : ℝ} (ha : 0 < a) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x y : ℝ, a ≤ x → |x - y| < δ →
      0 < y ∧ |log y - log x| < ε := by
  obtain ⟨d,hd,he⟩ := Metric.continuousAt_iff.mp (continuousAt_log one_ne_zero) ε hε
  refine ⟨min d 1 * a, by positivity, fun x y hx hxy => ?_⟩
  have hx' := ha.trans_le hx
  have hy : 0 < y := by
    have hl := mul_le_mul_of_nonneg_right (min_le_right d 1) ha.le
    linarith [(abs_lt.mp hxy).2]
  have hd' : dist (y / x) 1 < d := by
    rw [Real.dist_eq, div_sub_one hx'.ne', abs_div, abs_of_pos hx', abs_sub_comm, div_lt_iff₀ hx']
    exact hxy.trans_le (mul_le_mul (min_le_left _ _) hx ha.le hd.le)
  have h := he hd'
  rw [Real.dist_eq, log_one, sub_zero, log_div hy.ne' hx'.ne'] at h
  exact ⟨hy, h⟩

variable (K)

/-- The cutoff index depends only on the field and tolerance. This gives
uniform convergence of the normalized log scores for the unperturbed test
and all allowed additive perturbations, including signed perturbations. -/
theorem gram_log_uniform {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ φ : Y → ℝ, Measurable φ → (∀ y, |φ y| ≤ gramTest y / 2) →
      0 < slicePower (cutGram n + φ) ∧ ∀ u : V, ‖u‖ = 1 →
        0 < sliceC u (normalizeSliceTest (cutGram n + φ)) ∧
        |log (sliceC u (normalizeSliceTest (cutGram n + φ))) -
          log (sliceC u (normalizeSliceTest (gramTest + φ)))| < ε := by
  let v := !₂[(1 : K),0]
  have hv : ‖v‖ = 1 := by simp [v, EuclideanSpace.norm_eq, Fin.sum_univ_two]
  have ht : Tendsto (fun n => sliceC v (cutGram n)) atTop (𝓝 (sliceC v gramTest)) := by
    refine tendsto_sliceC_gramTest hv (fun n => (continuous_cutGram K n).measurable)
      (fun n y => (abs_of_nonneg (cutGram_bounds n y).1).trans_le (cutGram_bounds n y).2) ?_
    intro y
    simpa only [cutGram, Pi.mul_apply, one_mul] using (tendsto_gramCutoff y).mul_const (gramTest y)
  have hc := sliceC_gramTest_pos hv
  have hz : 0 < (1 / 2 : ℝ) ^ (4 / 3 : ℝ) * slicePower (gramTest (K := K)) :=
    mul_pos (by positivity) (slicePower_gramTest_pos K)
  obtain ⟨δ,hδ,hp⟩ := log_control hz (show 0 < ε / 3 by positivity)
  obtain ⟨η,hη,hc'⟩ := log_control (div_pos hc (by norm_num : (0:ℝ) < 4))
    (show 0 < ε / 3 by positivity)
  have he : ∀ᶠ n in atTop, 4 * (sliceC v gramTest - sliceC v (cutGram n)) < η := by
    have ho : Tendsto (fun n => 4 * (sliceC v gramTest - sliceC v (cutGram n))) atTop
        (𝓝 (4 * (sliceC v gramTest - sliceC v gramTest))) :=
      (tendsto_const_nhds.sub ht).const_mul _
    exact ho.eventually_lt_const (by simpa using hη)
  filter_upwards [gram_perturb_power_uniform K hδ, he] with n hn he'
  intro φ hm hb
  have hl := gram_perturb_power_lower hm hb
  obtain ⟨hz',hlz⟩ := hp _ _ hl (hn φ hm hb)
  refine ⟨hz', fun u hu => ?_⟩
  obtain ⟨hlc,hb'⟩ := gram_perturb_slice_bounds hu hm hb n
  have eq : sliceC u gramTest = sliceC v gramTest := by
    rw [sliceC_gramTest hu, sliceC_gramTest hv]
  rw [eq] at hlc
  rw [eq, sliceC_cutGram_eq hu hv] at hb'
  obtain ⟨hk,hlk⟩ := hc' _ _ hlc (hb'.trans_lt he')
  constructor
  · rw [sliceC_normalize]
    exact mul_pos (pow_pos (rpow_pos_of_pos hz' _) _) hk
  · rw [log_sliceC_normalize hz' hk, log_sliceC_normalize (hz.trans_le hl)
      ((div_pos hc (by norm_num)).trans_le hlc)]
    obtain ⟨h₁,h₂⟩ := abs_lt.mp hlz
    obtain ⟨h₃,h₄⟩ := abs_lt.mp hlk
    exact abs_lt.mpr (by constructor <;> linarith only [hε,h₁,h₂,h₃,h₄])

end PriceEntropy
