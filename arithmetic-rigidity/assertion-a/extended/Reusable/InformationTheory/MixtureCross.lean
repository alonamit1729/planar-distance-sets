module

public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic

/-!
# Cross entropy for finite mixtures with varying weights

For a convex combination of positive functions, the logarithm lies between
the smallest and largest logarithms of the individual functions. Thus the
sum of absolute cross scores is an integrable majorant independent of the
weights, even if some weights vanish.
-/

public section

open MeasureTheory Finset Real

namespace InformationTheory

private theorem abs_log_sum_le {β : Type*} [Fintype β] {v x : β → ℝ}
    (hv : ∀ j, 0 ≤ v j) (h1 : ∑ j, v j = 1) (hx : ∀ j, 0 < x j) :
    |log (∑ j, v j * x j)| ≤ ∑ j, |log (x j)| := by
  have hne : (univ : Finset β).Nonempty := by
    apply nonempty_of_ne_empty
    intro h
    rw [h, sum_empty] at h1
    exact zero_ne_one h1
  obtain ⟨a, ha, hmin⟩ := univ.exists_min_image x hne
  obtain ⟨b, hb, hmax⟩ := univ.exists_max_image x hne
  have hlo : x a ≤ ∑ j, v j * x j := by
    calc
      x a = ∑ j, v j * x a := by rw [← sum_mul, h1, one_mul]
      _ ≤ _ := sum_le_sum fun j hj => mul_le_mul_of_nonneg_left (hmin j hj) (hv j)
  have hhi : (∑ j, v j * x j) ≤ x b := by
    calc
      _ ≤ ∑ j, v j * x b := sum_le_sum fun j hj => mul_le_mul_of_nonneg_left (hmax j hj) (hv j)
      _ = x b := by rw [← sum_mul, h1, one_mul]
  have hs (j : β) (hj : j ∈ univ) : |log (x j)| ≤ ∑ k, |log (x k)| :=
    single_le_sum (f := fun k => |log (x k)|) (fun _ _ => abs_nonneg _) hj
  refine abs_le'.mpr ⟨?_, ?_⟩
  · exact (log_le_log ((hx a).trans_le hlo) hhi).trans ((le_abs_self _).trans (hs b hb))
  · exact (neg_le_neg (log_le_log (hx a) hlo)).trans ((neg_le_abs _).trans (hs a ha))

/-- Integrability of a finite weighted sum times the log of a second mixture
with weights depending measurably on a parameter in a finite measure space.
Only pairwise integrability is needed. The first family may be signed,
and its weights need only lie in the unit interval. The second family is
positive and its weights form probability vectors. -/
theorem integrable_mixture_mul_log_mixture
    {Ω Y α β : Type*} [MeasurableSpace Ω] [MeasurableSpace Y] [Fintype α] [Fintype β]
    {μ : Measure Ω} {ν : Measure Y} [IsFiniteMeasure μ] [SFinite ν]
    {φ : α → Y → ℝ} {ψ : β → Y → ℝ} {w : Ω → α → ℝ} {v : Ω → β → ℝ}
    (hφ : ∀ i, Measurable (φ i)) (hψ : ∀ j, Measurable (ψ j)) (hp : ∀ j y, 0 < ψ j y)
    (hi : ∀ i j, Integrable (fun y => φ i y * log (ψ j y)) ν)
    (hw : Measurable w) (hw₀ : ∀ z i, 0 ≤ w z i) (hw₁ : ∀ z i, w z i ≤ 1)
    (hv : Measurable v) (hv₀ : ∀ z j, 0 ≤ v z j) (hv₁ : ∀ z, ∑ j, v z j = 1) :
    Integrable (fun z : Ω × Y => (∑ i, w z.1 i * φ i z.2) *
      log (∑ j, v z.1 j * ψ j z.2)) (μ.prod ν) := by
  have hm : Integrable (fun y => (∑ i, |φ i y|) * ∑ j, |log (ψ j y)|) ν := by
    simp only [sum_mul]
    simp only [mul_sum, ← abs_mul]
    exact integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => (hi i j).abs
  have hm₁ : Measurable (fun z : Ω × Y => ∑ i, w z.1 i * φ i z.2) :=
    Finset.measurable_fun_sum _ fun i _ =>
      ((hw.eval (a := i)).comp measurable_fst).mul ((hφ i).comp measurable_snd)
  have hm₂ : Measurable (fun z : Ω × Y => ∑ j, v z.1 j * ψ j z.2) :=
    Finset.measurable_fun_sum _ fun j _ =>
      ((hv.eval (a := j)).comp measurable_fst).mul ((hψ j).comp measurable_snd)
  refine (hm.comp_snd μ).mono' (hm₁.mul hm₂.log).aestronglyMeasurable (ae_of_all _ ?_)
  rintro ⟨z, y⟩
  rw [norm_eq_abs, abs_mul]
  refine mul_le_mul ?_ (abs_log_sum_le (hv₀ z) (hv₁ z) (fun j => hp j y)) (abs_nonneg _)
    (sum_nonneg fun _ _ => abs_nonneg _)
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
  rw [abs_mul, abs_of_nonneg (hw₀ z i)]
  exact mul_le_of_le_one_left (abs_nonneg _) (hw₁ z i)

end InformationTheory

