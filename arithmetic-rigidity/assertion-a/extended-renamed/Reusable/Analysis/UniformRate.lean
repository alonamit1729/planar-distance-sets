module

public import Mathlib.Analysis.Asymptotics.Basic
import Mathlib.Tactic.Linarith

/-!
# Uniform estimates by contradiction along diverging families
-/

public section
open Filter

namespace Asymptotics

/-- Suppose a predicate eventually holds along every family with scale
tending to infinity and cost negligible compared to size. One constant
then gives both a scale cutoff and a sufficient size-to-cost ratio.
The cost and size can take values in different seminormed groups. -/
theorem exists_uniform_cutoff_of_isLittleO {α E F : Type*}
    [SeminormedAddCommGroup E] [SeminormedAddCommGroup F]
    (b : α → ℝ) (g : α → E) (w : α → F) (P : α → Prop)
    (h : ∀ x : ℝ → α, Tendsto (b ∘ x) atTop atTop →
      (g ∘ x) =o[atTop] (w ∘ x) → ∀ᶠ t in atTop, P (x t)) :
    ∃ H : ℝ, 1 ≤ H ∧ ∀ a, H ≤ b a → H * ‖g a‖ < ‖w a‖ → P a := by
  classical
  by_contra! bad
  choose x hx hg hfail using fun t : ℝ => bad (max 1 t) (le_max_left _ _)
  have ht : Tendsto (b ∘ x) atTop atTop :=
    tendsto_atTop_mono (fun t => (le_max_right _ t).trans (hx t)) tendsto_id
  have ho : (g ∘ x) =o[atTop] (w ∘ x) := by
    refine isLittleO_iff.mpr fun c hc => ?_
    filter_upwards [eventually_ge_atTop (1/c)] with t hct
    have hct' := (div_le_iff₀ hc).mp (hct.trans (le_max_right 1 t))
    calc
      ‖g (x t)‖ ≤ max 1 t * c * ‖g (x t)‖ := le_mul_of_one_le_left (norm_nonneg _) hct'
      _ = c * (max 1 t * ‖g (x t)‖) := by rw [mul_comm _ c, mul_assoc]
      _ ≤ c * ‖w (x t)‖ := mul_le_mul_of_nonneg_left (hg t).le hc.le
  obtain ⟨t,ht'⟩ := (h x ht ho).exists
  exact hfail t ht'

end Asymptotics

