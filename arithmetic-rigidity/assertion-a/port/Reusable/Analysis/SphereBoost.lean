module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Lorentz boosts of the unit sphere

Regard a point `u` of the unit sphere as the lightlike vector `(1, u)`.
A boost parametrized by its spatial translation of `(1, 0)` acts by a
fractional linear transformation on the sphere. Its time component gives
the scale factor for inner products and the first variation formula.
All identities hold in arbitrary real inner product spaces.
-/

@[expose] public section

open Real
open scoped RealInnerProductSpace

namespace EuclideanGeometry

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Time component of the image of `(1, u)` under the boost sending
`(1, 0)` to `(√(1 + ‖x‖^2), x)`. -/
noncomputable def sphereFactor (x u : E) : ℝ :=
  √(1 + ‖x‖ ^ 2) + ⟪x, u⟫

/-- The action of a Lorentz boost on a unit vector, given by normalizing
the spatial component of the transformed lightlike vector. -/
noncomputable def sphereBoost (x u : E) : E :=
  (sphereFactor x u)⁻¹ • (u + (1 + ⟪x, u⟫ / (1 + √(1 + ‖x‖ ^ 2))) • x)

/-- The factor of a unit vector is strictly positive. -/
theorem sphereFactor_pos (x : E) {u : E} (hu : ‖u‖ = 1) : 0 < sphereFactor x u := by
  have h := abs_real_inner_le_norm x u
  rw [hu, mul_one] at h
  have hs : ‖x‖ < √(1 + ‖x‖ ^ 2) := lt_sqrt_of_sq_lt (by linarith)
  unfold sphereFactor
  linarith only [hs, neg_le_of_abs_le h]

private theorem boost_inner (x u v : E) :
    sphereFactor x u * sphereFactor x v -
      ⟪u + (1 + ⟪x,u⟫ / (1 + √(1 + ‖x‖ ^ 2))) • x,
        v + (1 + ⟪x,v⟫ / (1 + √(1 + ‖x‖ ^ 2))) • x⟫ = 1 - ⟪u,v⟫ := by
  let s := √(1 + ‖x‖ ^ 2)
  have hx : ⟪x,x⟫ = s ^ 2 - 1 := by
    unfold s
    rw [real_inner_self_eq_norm_sq,sq_sqrt (by positivity)]
    ring
  simp only [sphereFactor, inner_add_left, inner_add_right, real_inner_smul_left,
    real_inner_smul_right, hx, real_inner_comm x u]
  unfold s
  field_simp
  ring

/-- The squared chordal distance transforms by the reciprocal product
of the two factors. -/
theorem sphereBoost_identity (x : E) {u v : E} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    (1 - ⟪sphereBoost x u, sphereBoost x v⟫) * sphereFactor x u * sphereFactor x v =
      1 - ⟪u,v⟫ := by
  have h₁ := sphereFactor_pos x hu
  have h₂ := sphereFactor_pos x hv
  rw [← boost_inner x u v, sphereBoost, sphereBoost, real_inner_smul_left, real_inner_smul_right]
  field_simp

/-- A boost preserves the unit sphere. -/
theorem norm_sphereBoost (x : E) {u : E} (hu : ‖u‖ = 1) : ‖sphereBoost x u‖ = 1 := by
  have h := sphereBoost_identity x hu hu
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hu, one_pow, sub_self] at h
  have h₀ := (sphereFactor_pos x hu).ne'
  have h₂ := sub_eq_zero.mp ((mul_eq_zero.mp ((mul_eq_zero.mp h).resolve_right h₀)).resolve_right h₀)
  exact (sq_eq_one_iff.mp h₂.symm).resolve_right (by linarith only [norm_nonneg (sphereBoost x u)])

/-- Weighted projection onto a boosted direction as the directional derivative
of the factor. The variation vector depends only on the boost and the test
direction, independently of the sphere point. -/
theorem sphereBoost_variation (x d : E) {u : E} (hu : ‖u‖ = 1) :
    let D := d + (⟪d,x⟫ / (1 + √(1 + ‖x‖ ^ 2))) • x
    sphereFactor x u * ⟪d, sphereBoost x u⟫ =
      ⟪x,D⟫ / √(1 + ‖x‖ ^ 2) + ⟪D,u⟫ := by
  intro D
  have h₀ := (sphereFactor_pos x hu).ne'
  have hs : 0 < √(1 + ‖x‖ ^ 2) := by positivity
  have hd : ⟪x,D⟫ = ⟪d,x⟫ * √(1 + ‖x‖ ^ 2) := by
    unfold D
    rw [inner_add_right, real_inner_smul_right,
      real_inner_comm d x, real_inner_self_eq_norm_sq]
    field_simp
    nlinarith only [congrArg (fun t => ⟪d,x⟫ * t)
      (sq_sqrt (show 0 ≤ 1 + ‖x‖ ^ 2 by positivity))]
  rw [hd, mul_div_cancel_right₀ _ hs.ne', sphereBoost, real_inner_smul_right, ← mul_assoc,
    mul_inv_cancel₀ h₀, one_mul]
  unfold D
  rw [inner_add_right, real_inner_smul_right, inner_add_left, real_inner_smul_left]
  ring

end EuclideanGeometry
