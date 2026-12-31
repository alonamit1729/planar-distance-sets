module

public import Reusable.InformationTheory.ScalingData
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.Linarith

/-!
# Integrability of symmetric partial couplings and their dual values

The row constraint bounds the total mass. The box constraint on potentials
bounds the dual cost even when a reference entry is arbitrarily small.
-/

@[expose] public section

open MeasureTheory Real Finset

namespace InformationTheory

variable {ι : Type*} [Fintype ι]

/-- Density of the missing mass in the observation variable. -/
noncomputable def missingDensity {α : Type*} (f : α → ℝ) (γ : α → ι → ι → ℝ)
    (y : α) := f y * (1 - ∑ i, ∑ j, γ y i j)

variable {α : Type*} [MeasurableSpace α]

/-- A measurable family of partial pairings defines a subprobability
after integration. This also supplies integrability for every bounded
test weighted by a single entry. -/
theorem partialPair_integrable {μ : Measure α} {f : α → ℝ}
    {p : α → ι → ℝ} {γ : α → ι → ι → ℝ} {k : ι → ι → ℝ}
    (hf : Integrable f μ) (hf₀ : ∀ y, 0 < f y)
    (h1 : ∀ y, ∑ i, p y i = 1) (hm : Measurable γ) (hg : ∀ y, PartialPair (p y) k (γ y)) :
    Integrable (missingDensity f γ) μ ∧ (∀ y, 0 ≤ missingDensity f γ y) ∧
      ∀ i j, ∀ w : α → ℝ, Measurable w → (∀ y, |w y| ≤ 1) →
        Integrable (fun y => (f y * γ y i j) * w y) μ := by
  have hn y := sum_nonneg (s := univ) fun i _ =>
    sum_nonneg (s := univ) fun j _ => (hg y).nonneg i j
  have ht y : (∑ i, ∑ j, γ y i j) ≤ 1 :=
    (sum_le_sum fun i _ => (hg y).row i).trans_eq (h1 y)
  have hd y : 0 ≤ missingDensity f γ y := mul_nonneg (hf₀ y).le (sub_nonneg.mpr (ht y))
  refine ⟨hf.mono' ?_ (ae_of_all _ fun y => ?_), hd, ?_⟩
  · have h : Measurable fun y => 1 - ∑ i, ∑ j, γ y i j :=
      measurable_const.sub (measurable_fun_sum _ fun _ _ =>
        measurable_fun_sum _ fun _ _ => hm.eval.eval)
    exact (hf.aemeasurable.mul h.aemeasurable).aestronglyMeasurable
  · rw [Real.norm_eq_abs,abs_of_nonneg (hd y)]
    exact mul_le_of_le_one_right (hf₀ y).le (sub_le_self _ (hn y))
  intro i j w hw hle
  apply hf.mono' ((hf.aemeasurable.mul
    ((hm.eval (a := i)).eval (a := j)).aemeasurable).mul hw.aemeasurable).aestronglyMeasurable
  filter_upwards with y
  have he : γ y i j ≤ ∑ i, ∑ j, γ y i j :=
    (single_le_sum (fun j _ => (hg y).nonneg i j) (mem_univ j)).trans
      (single_le_sum (fun i _ => sum_nonneg fun j _ => (hg y).nonneg i j) (mem_univ i))
  change ‖(f y * γ y i j) * w y‖ ≤ f y
  rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (mul_nonneg (hf₀ y).le ((hg y).nonneg i j))]
  exact (mul_le_of_le_one_right (mul_nonneg (hf₀ y).le ((hg y).nonneg i j)) (hle y)).trans
    (mul_le_of_le_one_right (hf₀ y).le (he.trans (ht y)))

/-- A measurable bounded potential with a feasible scaling has integrable
dual value against any integrable weight. -/
theorem integrable_scalingCost {μ : Measure α} {D : ℝ} {f : α → ℝ}
    {p x : α → ι → ℝ} {k : ι → ι → ℝ} (hf : Integrable f μ)
    (hp : ∀ y i, 0 ≤ p y i) (h1 : ∀ y, ∑ i, p y i = 1)
    (hpm : Measurable p) (hxm : Measurable x)
    (hsm : Measurable fun y => scaledPair (p y) k (x y))
    (hc : ∀ y, CappedScaling D (p y) k (x y))
    (hγ : ∀ y, PartialPair (p y) k (scaledPair (p y) k (x y))) :
    Integrable (fun y => f y * scalingCost (p y) k (x y)) μ := by
  let g y := scalingCost (p y) k (x y)
  have hm : Measurable g := by
    unfold g scalingCost
    exact ((measurable_fun_sum _ fun _ _ => measurable_fun_sum _ fun _ _ => hsm.eval.eval).sub
      measurable_const).sub (measurable_const.mul (measurable_fun_sum _ fun _ _ =>
      hpm.eval.mul hxm.eval))
  have hb (y : α) : ‖g y‖ ≤ 1 + 2 * D := by
    have hu := (sum_le_sum fun i _ => (hc y).row i).trans_eq (h1 y)
    have hl := sum_nonneg (s := univ) fun i _ =>
      sum_nonneg (s := univ) fun j _ => (hγ y).nonneg i j
    have hi := sum_le_sum (s := univ) fun i _ =>
      mul_le_mul_of_nonneg_left ((hc y).upper i) (hp y i)
    have lo := sum_le_sum (s := univ) fun i _ =>
      mul_le_mul_of_nonneg_left ((hc y).lower i) (hp y i)
    rw [← sum_mul,h1,one_mul] at hi lo
    rw [Real.norm_eq_abs,abs_le]
    unfold g scalingCost
    constructor <;> linarith only [hu,hl,hi,lo]
  exact (hf.bdd_mul hm.aestronglyMeasurable (ae_of_all μ hb)).congr
    (ae_of_all μ fun y => mul_comm _ _)

end InformationTheory
