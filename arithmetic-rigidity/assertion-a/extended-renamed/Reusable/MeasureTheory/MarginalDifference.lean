module

public import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Stability of squared marginal integrals

A common signed perturbation of a nonnegative function and a minorant
changes the difference of their squared marginal integrals by a controlled
factor. Only the larger function needs an integrability hypothesis.
-/

@[expose] public section

namespace MeasureTheory

variable {S T : Type*} [MeasurableSpace S] [MeasurableSpace T]

/-- Integral of the square of the marginal over the second variable. -/
noncomputable def squaredMarginal (μ : Measure S) (ν : Measure T) (f : S × T → ℝ) : ℝ :=
  ∫ s, (∫ t, f (s, t) ∂ν) ^ 2 ∂μ

variable {μ : Measure S} {ν : Measure T} {f g h : S × T → ℝ}

private theorem abs_sq_diff_add {a b c : ℝ} (hb : 0 ≤ b) (hba : b ≤ a) (hc : |c| ≤ a) :
    |(a + c) ^ 2 - (b + c) ^ 2| ≤ 4 * (a ^ 2 - b ^ 2) := by
  have ht : |a + b + 2 * c| ≤ 4 * (a + b) := by
    obtain ⟨hl, hu⟩ := abs_le.mp hc
    apply abs_le.mpr
    constructor <;> linarith
  rw [show (a + c) ^ 2 - (b + c) ^ 2 = (a - b) * (a + b + 2 * c) by ring,
    abs_mul, abs_of_nonneg (sub_nonneg.mpr hba)]
  exact (mul_le_mul_of_nonneg_left ht (sub_nonneg.mpr hba)).trans_eq (by ring)

private theorem row_integrable (hi : ∀ s, Integrable (fun t => f (s, t)) ν)
    (hh : Measurable h) (hb : ∀ z, |h z| ≤ f z) (s : S) :
    Integrable (fun t => h (s, t)) ν := by
  refine (hi s).mono' (hh.comp measurable_prodMk_left).aestronglyMeasurable
    (ae_of_all _ fun t => ?_)
  exact (Real.norm_eq_abs _).trans_le (hb (s, t))

omit [MeasurableSpace S] in
private theorem abs_row_le (hi : ∀ s, Integrable (fun t => f (s, t)) ν)
    (hb : ∀ z, |h z| ≤ f z) (s : S) :
    |∫ t, h (s, t) ∂ν| ≤ ∫ t, f (s, t) ∂ν :=
  abs_integral_le_integral_abs.trans
    (integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _) (hi s)
      (ae_of_all _ fun t => hb (s, t)))

variable [SFinite ν]

private theorem sq_add_bound (hg : Measurable g) (hh : Measurable h)
    (hgf : ∀ z, |g z| ≤ f z) (hhf : ∀ z, |h z| ≤ f z)
    (hi : ∀ s, Integrable (fun t => f (s, t)) ν)
    (hi₂ : Integrable (fun s => (∫ t, f (s, t) ∂ν) ^ 2) μ) :
    Integrable (fun s => (∫ t, (g + h) (s, t) ∂ν) ^ 2) μ ∧
      squaredMarginal μ ν (g + h) ≤ 4 * squaredMarginal μ ν f := by
  have hm : Measurable (fun s => (∫ t, (g + h) (s, t) ∂ν) ^ 2) :=
    ((hg.add hh).stronglyMeasurable.integral_prod_right'.measurable).pow_const 2
  have hu (s : S) : (∫ t, (g + h) (s, t) ∂ν) ^ 2 ≤ 4 * (∫ t, f (s, t) ∂ν) ^ 2 := by
    simp only [Pi.add_apply, integral_add (row_integrable hi hg hgf s) (row_integrable hi hh hhf s)]
    have ht := (abs_add_le _ _).trans
      (add_le_add (abs_row_le hi hgf s) (abs_row_le hi hhf s))
    exact (sq_le_sq' (abs_le.mp ht).1 (abs_le.mp ht).2).trans_eq (by ring)
  have hi' := (hi₂.const_mul 4).mono_nonneg hm.aestronglyMeasurable
    (ae_of_all _ fun _ => sq_nonneg _) (ae_of_all _ hu)
  refine ⟨hi', ?_⟩
  unfold squaredMarginal
  rw [← integral_const_mul]
  exact integral_mono hi' (hi₂.const_mul 4) hu

/-- A signed perturbation dominated by the original function increases
its squared marginal integral by at most a factor of four. -/
theorem squaredMarginal_add_le (hf : Measurable f) (hh : Measurable h)
    (hhf : ∀ z, |h z| ≤ f z)
    (hi : ∀ s, Integrable (fun t => f (s, t)) ν)
    (hi₂ : Integrable (fun s => (∫ t, f (s, t) ∂ν) ^ 2) μ) :
    squaredMarginal μ ν (f + h) ≤ 4 * squaredMarginal μ ν f :=
  (sq_add_bound hf hh (fun z => (abs_of_nonneg ((abs_nonneg _).trans (hhf z))).le)
    hhf hi hi₂).2

/-- When the perturbation is bounded in magnitude by half of the original
function, at least one quarter of the squared marginal integral remains. -/
theorem squaredMarginal_div_four_le_add (hf : Measurable f) (hh : Measurable h)
    (hhf : ∀ z, |h z| ≤ f z / 2)
    (hi : ∀ s, Integrable (fun t => f (s, t)) ν)
    (hi₂ : Integrable (fun s => (∫ t, f (s, t) ∂ν) ^ 2) μ) :
    squaredMarginal μ ν f / 4 ≤ squaredMarginal μ ν (f + h) := by
  have hn (z : S × T) : 0 ≤ f z := by linarith [hhf z, abs_nonneg (h z)]
  have hb (z : S × T) : |h z| ≤ f z := by linarith [hhf z, hn z]
  have hi' := (sq_add_bound hf hh (fun z => (abs_of_nonneg (hn z)).le) hb hi hi₂).1
  have hm (z : S × T) : |(-h) z| ≤ (f + h) z := by
    rw [Pi.neg_apply, abs_neg, Pi.add_apply]
    linarith [hhf z, (abs_le.mp (hhf z)).1]
  have hl := squaredMarginal_add_le (hf.add hh) hh.neg hm
    (fun s => (hi s).add (row_integrable hi hh hb s)) hi'
  rw [add_neg_cancel_right] at hl
  linarith only [hl]

/-- Uniform comparison for adding the same signed perturbation to a
function and a nonnegative minorant. The perturbation may exceed the
minorant in absolute value. -/
theorem abs_sub_squaredMarginal_add_le (hf : Measurable f) (hg : Measurable g)
    (hh : Measurable h) (hg₀ : ∀ z, 0 ≤ g z) (hgf : ∀ z, g z ≤ f z)
    (hhf : ∀ z, |h z| ≤ f z)
    (hi : ∀ s, Integrable (fun t => f (s, t)) ν)
    (hi₂ : Integrable (fun s => (∫ t, f (s, t) ∂ν) ^ 2) μ) :
    |squaredMarginal μ ν (f + h) - squaredMarginal μ ν (g + h)| ≤
      4 * (squaredMarginal μ ν f - squaredMarginal μ ν g) := by
  have hf₀ (z) := (hg₀ z).trans (hgf z)
  have hg' (z) := (abs_of_nonneg (hg₀ z)).trans_le (hgf z)
  have hif := (sq_add_bound hf hh (fun z => (abs_of_nonneg (hf₀ z)).le) hhf hi hi₂).1
  have hig := (sq_add_bound hg hh hg' hhf hi hi₂).1
  have hig₂ : Integrable (fun s => (∫ t, g (s, t) ∂ν) ^ 2) μ := by
    have hm : Measurable (fun s => (∫ t, g (s, t) ∂ν) ^ 2) :=
      hg.stronglyMeasurable.integral_prod_right'.measurable.pow_const 2
    refine hi₂.mono_nonneg hm.aestronglyMeasurable (ae_of_all _ fun _ => sq_nonneg _)
      (ae_of_all _ fun s => ?_)
    exact sq_le_sq.mpr ((abs_row_le hi hg' s).trans (le_abs_self _))
  unfold squaredMarginal
  rw [← integral_sub hif hig, ← integral_sub hi₂ hig₂, ← integral_const_mul]
  refine abs_integral_le_integral_abs.trans (integral_mono_of_nonneg
    (ae_of_all _ fun _ => abs_nonneg _) ((hi₂.sub hig₂).const_mul 4) (ae_of_all _ fun s => ?_))
  have ih := row_integrable hi hh hhf s
  have ig := row_integrable hi hg hg' s
  simp only [Pi.add_apply, integral_add (hi s) ih, integral_add ig ih]
  exact abs_sq_diff_add (integral_nonneg fun t => hg₀ (s, t))
    (integral_mono ig (hi s) fun t => hgf (s, t)) (abs_row_le hi hhf s)

end MeasureTheory
