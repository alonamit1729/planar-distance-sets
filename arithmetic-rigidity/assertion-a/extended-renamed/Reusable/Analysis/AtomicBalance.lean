module

public import Reusable.Analysis.SphereBoost
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Normed.Group.Bounded
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Choose

/-!
# Balancing a finite probability on the unit sphere

If every atom has mass less than half, the mean logarithm of the time
component of a boosted configuration is coercive. At each boost choose
the point with smallest time component. All other distinct points have
time components bounded below by positive multiples of the time coordinate
of the boost. Thus only the mass at this single point can contribute a
negative logarithmic slope. Minimization and first variation give a boost
with vanishing barycenter.
-/

public section

open Real Finset Filter Bornology
open scoped RealInnerProductSpace

namespace EuclideanGeometry

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private theorem log_sphereFactor_lower [DecidableEq E] {u v : E}
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    ∃ C : ℝ, ∀ x : E, sphereFactor x u ≤ sphereFactor x v →
      C + (1 - if v = u then 2 else 0) * log (√(1 + ‖x‖ ^ 2)) ≤ log (sphereFactor x v) := by
  by_cases h : v = u
  · subst v
    refine ⟨log (1 / 2), fun x _ => ?_⟩
    let t := √(1 + ‖x‖ ^ 2)
    have ht : 0 < t := by unfold t; positivity
    have ht₂ : t ^ 2 = 1 + ‖x‖ ^ 2 := sq_sqrt (by positivity)
    have hi := abs_real_inner_le_norm x u
    rw [hu, mul_one] at hi
    have hb : 1 / 2 / t ≤ sphereFactor x u := by
      rw [div_le_iff₀ ht]
      change 1 / 2 ≤ (t + ⟪x, u⟫) * t
      nlinarith only [ht₂, sq_nonneg (t - ‖x‖),
        mul_le_mul_of_nonneg_right (neg_le_of_abs_le hi) ht.le]
    have hl := log_le_log (by positivity) hb
    rw [log_div (by positivity) ht.ne'] at hl
    rw [ite_eq_left rfl]
    change log (1 / 2) + (1 - 2) * log t ≤ _
    linarith only [hl]
  have hsep : ‖u + v‖ < 2 := by
    have hs := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm h)))
    have hp := norm_add_sq_real u v
    rw [norm_sub_sq_real, hu, hv] at hs
    rw [hu, hv] at hp
    nlinarith
  let c := (2 - ‖u + v‖) / 2
  have hc : 0 < c := half_pos (sub_pos.mpr hsep)
  refine ⟨log c, fun x hmin => ?_⟩
  let t := √(1 + ‖x‖ ^ 2)
  have ht : 0 < t := by unfold t; positivity
  have hr : ‖x‖ ≤ t := le_sqrt_of_sq_le (by linarith)
  have hb : c * t ≤ sphereFactor x v := by
    have hi := neg_le_of_abs_le (abs_real_inner_le_norm x (u + v))
    rw [inner_add_right] at hi
    change t + ⟪x, u⟫ ≤ t + ⟪x, v⟫ at hmin
    change (2 - ‖u + v‖) / 2 * t ≤ t + ⟪x, v⟫
    nlinarith only [hi, hmin, mul_le_mul_of_nonneg_right hr (norm_nonneg (u + v))]
  rw [ite_eq_right h, sub_zero, one_mul, ← log_mul hc.ne' ht.ne']
  exact log_le_log (mul_pos hc ht) hb

private theorem deriv_log_sphereFactor (x d : E) {u : E} (hu : ‖u‖ = 1) (w : ℝ) :
    let D := d + (⟪d, x⟫ / (1 + √(1 + ‖x‖ ^ 2))) • x
    HasDerivAt (fun t : ℝ => w * log (sphereFactor (x + t • D) u))
      (w * ⟪d, sphereBoost x u⟫) 0 := by
  intro D
  have hd : HasDerivAt (fun t : ℝ => x + t • D) D 0 := by
    simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const D).const_add x
  have h₁ : HasDerivAt (fun t : ℝ => √(1 + ‖x + t • D‖ ^ 2))
      (⟪x, D⟫ / √(1 + ‖x‖ ^ 2)) 0 := by
    simpa only [zero_smul, add_zero, mul_div_mul_left _ _ (two_ne_zero' ℝ)] using
      (hd.norm_sq.const_add 1).sqrt (by dsimp; positivity)
  have h₂ : HasDerivAt (fun t : ℝ => ⟪x + t • D, u⟫) ⟪D, u⟫ 0 := by
    simpa using hd.inner ℝ (hasDerivAt_const 0 u)
  have hf : HasDerivAt (fun t : ℝ => sphereFactor (x + t • D) u)
      (sphereFactor x u * ⟪d, sphereBoost x u⟫) 0 := by
    rw [sphereBoost_variation x d hu]
    exact h₁.add h₂
  have h₀ := (sphereFactor_pos x hu).ne'
  simpa only [zero_smul, add_zero, mul_div_cancel_left₀ _ h₀] using
    (hf.log (by simpa using h₀)).const_mul w

variable [Fintype ι] [DecidableEq E]

/-- For a probability supported on finitely many unit vectors, with every atom
of mass strictly below half, the expected logarithm of the boost factor tends
to infinity as the boost parameter escapes every bounded set. Repetitions and
zero weights are allowed. -/
theorem tendsto_sum_log_sphereFactor (u : ι → E) (w : ι → ℝ) (hu : ∀ i, ‖u i‖ = 1)
    (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1)
    (ha : ∀ x : E, ∑ i ∈ univ.filter (fun i => u i = x), w i < 1 / 2) :
    Tendsto (fun x : E => ∑ i, w i * log (sphereFactor x (u i))) (cobounded E) atTop := by
  choose C hC using fun i j => log_sphereFactor_lower (hu i) (hu j)
  let σ := fun i j => (1 : ℝ) - if u j = u i then 2 else 0
  have hσ (i : ι) : 0 < ∑ j, w j * σ i j := by
    simp only [σ, mul_sub, mul_one, sum_sub_distrib, hs, mul_ite, mul_zero]
    rw [← sum_filter, ← sum_mul]
    linarith only [ha (u i)]
  have ht : Tendsto (fun x : E => log (√(1 + ‖x‖ ^ 2))) (cobounded E) atTop :=
    tendsto_log_atTop.comp (tendsto_atTop_mono (fun x => le_sqrt_of_sq_le (by linarith))
      tendsto_norm_cobounded_atTop)
  refine tendsto_atTop.2 fun b => ?_
  have hb : ∀ᶠ x in cobounded E, ∀ i,
      b ≤ (∑ j, w j * C i j) + (∑ j, w j * σ i j) * log (√(1 + ‖x‖ ^ 2)) :=
    eventually_all.mpr fun i =>
      (tendsto_atTop_add_const_left _ _ (ht.const_mul_atTop (hσ i))).eventually_ge_atTop b
  obtain ⟨k, hk, _⟩ := exists_ne_zero_of_sum_ne_zero (hs.trans_ne one_ne_zero)
  filter_upwards [hb] with x hx
  obtain ⟨i, _, hi⟩ := univ.exists_min_image (fun i => sphereFactor x (u i)) ⟨k, hk⟩
  apply (hx i).trans
  rw [sum_mul, ← sum_add_distrib]
  refine sum_le_sum fun j _ => ?_
  rw [mul_assoc, ← mul_add]
  exact mul_le_mul_of_nonneg_left (hC i j x (hi j (mem_univ j))) (hw j)

/-- A finite probability on the unit sphere with all atom masses strictly below
half admits a Lorentz boost for which the boosted points, with their original
weights, have zero Euclidean mean. -/
theorem exists_sphereBoost_centered [FiniteDimensional ℝ E] (u : ι → E) (w : ι → ℝ)
    (hu : ∀ i, ‖u i‖ = 1) (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1)
    (ha : ∀ x : E, ∑ i ∈ univ.filter (fun i => u i = x), w i < 1 / 2) :
    ∃ x : E, ∑ i, w i • sphereBoost x (u i) = 0 := by
  let F := fun x : E => ∑ i, w i * log (sphereFactor x (u i))
  have hc : Continuous F := by
    refine continuous_finsetSum _ fun i _ => continuous_const.mul ?_
    apply Continuous.log _ (fun x => (sphereFactor_pos x (hu i)).ne')
    unfold sphereFactor
    fun_prop
  have := FiniteDimensional.proper_real E
  have hlim := tendsto_sum_log_sphereFactor u w hu hw hs ha
  rw [Metric.cobounded_eq_cocompact] at hlim
  obtain ⟨x, hx⟩ := hc.exists_forall_le hlim
  let d := ∑ i, w i • sphereBoost x (u i)
  let D := d + (⟪d, x⟫ / (1 + √(1 + ‖x‖ ^ 2))) • x
  have ht : IsLocalMin (fun t : ℝ => F (x + t • D)) 0 := by
    refine Eventually.of_forall fun t => ?_
    simpa using hx (x + t • D)
  have dh := HasDerivAt.fun_sum (u := univ) fun i _ =>
    deriv_log_sphereFactor x d (hu i) (w i)
  refine ⟨x, (inner_self_eq_zero (𝕜 := ℝ)).mp ?_⟩
  rw [inner_sum]
  simp_rw [real_inner_smul_right]
  exact ht.hasDerivAt_eq_zero dh

end EuclideanGeometry
