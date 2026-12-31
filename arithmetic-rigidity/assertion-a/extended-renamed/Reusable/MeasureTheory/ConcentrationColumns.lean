module

public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Concentration of columns of a random linear map

Suppose the difference of two independent copies is injective almost surely.
If a ball of radius `r` captures a fixed positive fraction of the law of
`A y v`, then `‖v‖` is bounded by a constant times `r`. Conversely, for
any fraction below one and positive radius the corresponding set of vectors
contains a neighborhood of zero.

The argument works with measurable evaluations. The uniform operator bounds
below only need outer measure, so no measurable structure on the space of
operators or separability assumption on the target is needed.
-/

public section

open Filter Set Topology

namespace MeasureTheory

variable {Ω K E F : Type*} [MeasurableSpace Ω] [NontriviallyNormedField K]
  [NormedAddCommGroup E] [NormedSpace K E] [NormedAddCommGroup F] [NormedSpace K F]
  (μ : Measure Ω) [IsProbabilityMeasure μ] {A : Ω → E →L[K] F} {q r : ℝ}

private theorem exists_large_outer_measure {s : ℕ → Set Ω} (hs : Monotone s)
    (h : ∀ᵐ y ∂μ, ∃ n, y ∈ s n) (hq : q < 1) :
    ∃ n : ℕ, q < μ.real (s n) := by
  have he : (⋃ n, s n) =ᵐ[μ] univ := by
    filter_upwards [h] with y hy
    exact ⟨fun _ => mem_univ _, fun _ => mem_iUnion.mpr hy⟩
  have ht : Tendsto (fun n => μ.real (s n)) atTop (𝓝 (μ.real (⋃ n, s n))) :=
    (ENNReal.tendsto_toReal (measure_ne_top μ _)).comp (tendsto_measure_iUnion_atTop hs)
  rw [measureReal_congr he, probReal_univ] at ht
  exact (ht.eventually_const_lt hq).exists

/-- For any fixed positive radius, all sufficiently small input vectors have
a fraction at least `q < 1` of their images inside a ball of that radius.
In fact the ball may be centered at zero. -/
theorem concentrationColumns_mem_nhds_zero (A : Ω → E →L[K] F) (hq : q < 1) (hr : 0 < r) :
    {v : E | ∃ c : F, q ≤ μ.real {y | ‖A y v - c‖ ≤ r}} ∈ 𝓝 0 := by
  let s (n : ℕ) := {y | ‖A y‖ ≤ (n : ℝ)}
  have hs : Monotone s := by
    intro m n h y hy
    exact le_trans (show ‖A y‖ ≤ (m : ℝ) from hy) (Nat.cast_le.mpr h)
  obtain ⟨n, hn⟩ := exists_large_outer_measure μ hs
    (ae_of_all _ fun y => exists_nat_ge ‖A y‖) hq
  have ht : Continuous (fun v : E => (n : ℝ) * ‖v‖) := continuous_const.mul continuous_norm
  have h₀ : (n : ℝ) * ‖(0 : E)‖ < r := by simpa using hr
  filter_upwards [(ht.continuousAt (x := 0)).eventually_lt_const h₀] with v hv
  refine ⟨0, hn.le.trans (measureReal_mono ?_)⟩
  intro y hy
  change ‖A y v - 0‖ ≤ r
  rw [sub_zero]
  exact (A y).le_opNorm v |>.trans
    ((mul_le_mul_of_nonneg_right hy (norm_nonneg _)).trans hv.le)

variable [CompleteSpace K] [FiniteDimensional K E] [MeasurableSpace F] [OpensMeasurableSpace F]

/-- If independent copies of a random linear map differ by an injection almost
surely, a ball capturing a fixed fraction of the law of a column must have
radius at least proportional to the norm of the input vector. The constant
is uniform in the center, radius and vector. -/
theorem exists_norm_le_of_concentrated_columns
    (hm : ∀ v, Measurable (fun y => A y v))
    (hi : ∀ᵐ p ∂μ.prod μ, Function.Injective (A p.1 - A p.2)) (hq : 0 < q) :
    ∃ C : ℝ, ∀ (v : E) (c : F) (r : ℝ),
      q ≤ μ.real {y | ‖A y v - c‖ ≤ r} → ‖v‖ ≤ C * r := by
  let s (n : ℕ) := {p : Ω × Ω | ∀ v : E, ‖v‖ ≤ (n : ℝ) * ‖A p.1 v - A p.2 v‖}
  have hs : Monotone s := by
    intro m n h p hp v
    exact (hp v).trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h) (norm_nonneg _))
  have ha : ∀ᵐ p ∂μ.prod μ, ∃ n, p ∈ s n := by
    filter_upwards [hi] with p hp
    let L := (A p.1 - A p.2).toLinearMap
    obtain ⟨k, _, hk⟩ := L.injective_iff_antilipschitz.mp hp
    obtain ⟨n, hn⟩ := exists_nat_ge (k : ℝ)
    refine ⟨n, fun v => ?_⟩
    have hv := hk.le_mul_dist v 0
    rw [map_zero, dist_zero_right, dist_zero_right] at hv
    exact hv.trans (mul_le_mul_of_nonneg_right hn (norm_nonneg _))
  obtain ⟨n, hn⟩ := exists_large_outer_measure (μ.prod μ) hs ha
    (sub_lt_self 1 (mul_pos hq hq))
  refine ⟨(n : ℝ) * 2, fun v c r h => ?_⟩
  let t := {y | ‖A y v - c‖ ≤ r}
  have ht : MeasurableSet t := by
    simpa only [t, preimage, Metric.mem_closedBall, dist_eq_norm] using
      (hm v) (measurableSet_closedBall (x := c) (ε := r))
  have hp : (s n ∩ (t ×ˢ t)).Nonempty := by
    by_contra he
    have hsub : s n ⊆ (t ×ˢ t)ᶜ := fun p hs' ht' => he ⟨p, hs', ht'⟩
    have hne := hn.trans_le (measureReal_mono hsub)
    rw [measureReal_compl (ht.prod ht), probReal_univ, measureReal_prod_prod] at hne
    exact (not_lt_of_ge (sub_le_sub_left (mul_self_le_mul_self hq.le h) 1)) hne
  obtain ⟨p, hpn, hp₁, hp₂⟩ := hp
  apply (hpn v).trans
  rw [mul_assoc, two_mul]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  apply (norm_sub_le_norm_sub_add_norm_sub _ c _).trans
  rw [norm_sub_rev c]
  exact add_le_add hp₁ hp₂

/-- At fixed radius, vectors whose images admit a common positive threshold
of concentration in some ball form a bounded set. -/
theorem isBounded_concentrationColumns (hm : ∀ v, Measurable (fun y => A y v))
    (hi : ∀ᵐ p ∂μ.prod μ, Function.Injective (A p.1 - A p.2)) (hq : 0 < q) (r : ℝ) :
    Bornology.IsBounded {v : E | ∃ c : F, q ≤ μ.real {y | ‖A y v - c‖ ≤ r}} := by
  obtain ⟨C, hC⟩ := exists_norm_le_of_concentrated_columns μ hm hi hq
  refine isBounded_iff_forall_norm_le.mpr ⟨C * r, ?_⟩
  rintro v ⟨c, hc⟩
  exact hC v c r hc

end MeasureTheory
