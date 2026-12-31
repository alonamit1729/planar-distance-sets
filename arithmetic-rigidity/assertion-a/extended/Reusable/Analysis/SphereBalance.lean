module

public import Reusable.Analysis.SphereBoost
public import Reusable.Analysis.SphereEnergy
public import Reusable.Analysis.HyperbolicBalance
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Chordal energy after balancing a finite weighted sphere configuration

Under a coercivity assumption, minimize a weighted sum of powers of the
time components. The first variation makes the corresponding boosted and
reweighted points centered. Apply the energy inequality in that frame,
then cancel the factors against the transformed chordal kernel.
-/

public section

open Real Finset EuclideanGeometry
open scoped RealInnerProductSpace

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Fintype ι] {w : ι → ℝ} {u : ι → E} {ε : ℝ} {β : ℕ}

/-- For weighted points on the circle or the two-sphere, a boost with
controlled time component normalizes the total reweighted mass so that its
square is bounded by the chordal energy times the ambient dimension.
The coercivity constant controls the boost, and can be supplied, for
example, by positive equal weights on an antipodal pair and nonnegative
weights elsewhere. -/
theorem sphere_balance (hε : 0 < ε) (hβ : 1 ≤ β) (hβ' : β ≤ 2)
    (hd : Module.finrank ℝ E = β + 1) (hu : ∀ i, ‖u i‖ = 1)
    (hl : ∀ x : E, ε * (√(1 + ‖x‖ ^ 2)) ^ β ≤ ∑ i, w i * sphereFactor x (u i) ^ β) :
    ∃ x : E, √(1 + ‖x‖ ^ 2) ≤ (∑ i, w i) / ε ∧
      (∑ i, w i * sphereFactor x (u i) ^ β) ^ 2 / ((β : ℝ) + 1) ≤
        ∑ i, ∑ j, ((1 - ⟪u i, u j⟫) / 2) ^ β * w i * w j := by
  obtain ⟨x, hx, hstat⟩ := exists_hyperbolic_balance (w := w) (u := u) hε hβ hl
  have hβ₀ := Nat.one_le_iff_ne_zero.mp hβ
  refine ⟨x, ?_, ?_⟩
  · rw [le_div_iff₀' hε]
    have hs : 1 ≤ √(1 + ‖x‖ ^ 2) := Real.le_sqrt_of_sq_le (by nlinarith)
    exact (mul_le_mul_of_nonneg_left (le_self_pow₀ hs hβ₀) hε.le).trans ((hl x).trans hx)
  let a := fun i => w i * sphereFactor x (u i) ^ β
  let v := fun i => sphereBoost x (u i)
  have hc (d : E) : ∑ i, a i * ⟪d, v i⟫ = 0 := by
    let D := d + (⟪d, x⟫ / (1 + √(1 + ‖x‖ ^ 2))) • x
    refine Eq.trans ?_ (hstat D)
    refine sum_congr rfl fun i _ => ?_
    have hp (t : ℝ) : t ^ β = t ^ (β - 1) * t := by
      rw [← pow_succ, Nat.sub_add_cancel hβ]
    unfold a v
    rw [hp, ← mul_assoc, mul_assoc, sphereBoost_variation x d (hu i)]
    rfl
  have he := sphere_energy_lower_bound a v (fun i => norm_sphereBoost x (hu i)) hc hβ hβ' hd
  refine he.trans_eq (sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_)
  have hij := sphereBoost_identity x (hu i) (hu j)
  unfold v a
  rw [← hij, div_pow, div_pow, mul_pow, mul_pow]
  ring
