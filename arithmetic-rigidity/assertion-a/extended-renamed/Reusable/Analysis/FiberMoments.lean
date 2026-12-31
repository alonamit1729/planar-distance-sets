module
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Finite conditional averages and scaled fifth moments -/
public section
open Real
namespace Finset

/-- Integrate an upper bound on fiber averages against a nonnegative test on the base. -/
theorem sum_mul_le_of_fiber_average {ι α : Type*} [DecidableEq α]
    (s : Finset ι) (m : ι → α) (z : ι → ℝ) (u h : α → ℝ)
    (hh : ∀ a ∈ s.image m, 0 ≤ h a)
    (hf : ∀ a ∈ s.image m, ∑ i ∈ s with m i = a, z i ≤
      u a * ((s.filter fun i => m i = a).card : ℝ)) :
    ∑ i ∈ s, h (m i) * z i ≤ ∑ i ∈ s, h (m i) * u (m i) := by
  have hm : ∀ i ∈ s, m i ∈ s.image m := fun i hi => mem_image_of_mem m hi
  rw [← sum_fiberwise_of_maps_to hm (fun i => h (m i) * z i),
      ← sum_fiberwise_of_maps_to hm (fun i => h (m i) * u (m i))]
  refine sum_le_sum fun a ha => ?_
  let t := s.filter fun i => m i = a
  calc
    _ = h a * ∑ i ∈ t, z i := by
      rw [mul_sum]
      exact sum_congr rfl fun i hi => by rw [(mem_filter.mp hi).2]
    _ ≤ h a * (u a * (t.card : ℝ)) := mul_le_mul_of_nonneg_left (hf a ha) (hh a ha)
    _ = ∑ _i ∈ t, h a * u a := by rw [sum_const, nsmul_eq_mul]; ring
    _ = _ := sum_congr rfl fun i hi => by rw [(mem_filter.mp hi).2]

/-- A scaled Hölder estimate, uniform also for vanishing moments. -/
theorem sum_mul_le_of_fifth_moment {ι : Type*} (s : Finset ι) (q e : ι → ℝ)
    {δ A B : ℝ} (hd : 0 < δ) (hq : ∀ i ∈ s, 0 ≤ q i) (he : ∀ i ∈ s, 0 ≤ e i)
    (ha : ∑ i ∈ s, q i ^ (5/4:ℝ) ≤ A) (hb : ∑ i ∈ s, e i ^ 5 ≤ B * δ ^ 5) :
    ∑ i ∈ s, q i * e i ≤ (A+B) * δ := by
  apply le_of_mul_le_mul_left _ (show 0 < δ^4 by positivity)
  calc
    _ = ∑ i ∈ s, δ^4 * (q i * e i) := mul_sum ..
    _ ≤ ∑ i ∈ s, (δ^5 * q i ^ (5/4:ℝ) + e i^5) := by
      refine sum_le_sum fun i hi => ?_
      have h := hq i hi
      have h' := he i hi
      by_cases h₁ : e i ≤ δ * q i ^ (1/4:ℝ)
      · refine le_add_of_le_of_nonneg ?_ (by positivity)
        calc
          _ ≤ δ^4 * (q i * (δ * q i ^ (1/4:ℝ))) := by gcongr
          _ = _ := by
            rw [show (5/4:ℝ) = 1/4+1 by norm_num, Real.rpow_add_of_nonneg h
              (by norm_num) (by norm_num), Real.rpow_one]; ring
      · refine le_add_of_nonneg_of_le (by positivity) ?_
        have hp := pow_le_pow_left₀ (by positivity) (le_of_not_ge h₁) 4
        rw [mul_pow, ← Real.rpow_mul_natCast h] at hp
        norm_num at hp
        calc
          _ = (δ^4 * q i) * e i := by ring
          _ ≤ e i^4 * e i := by gcongr
          _ = _ := by ring
    _ ≤ δ^5 * A + B * δ^5 := by rw [sum_add_distrib, ← mul_sum]; gcongr
    _ = _ := by ring

end Finset
