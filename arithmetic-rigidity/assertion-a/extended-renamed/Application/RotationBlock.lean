module

public import Application.TangentFrame
public import Reusable.Analysis.RotationGraph
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Compact blocks in Price §8.3

A unit complex multiplier can be used directly, without any restriction
on its argument. The basis for the pair of endpoints is chosen once for
all rotations, including the identity and the half turn.
-/

@[expose] public section

open Real WithLp EuclideanSpace

namespace PriceEntropy

local notation "V" => BlockCol ℝ
local notation "coord" => Complex.orthonormalBasisOneI.repr

/-- Direction of the matrix columns for an endpoint graph of angle θ. -/
noncomputable def rotationAxis (θ : ℝ) : V :=
  !₂[cos (θ / 2), sin (θ / 2)]

/-- The half-angle direction is a unit representative for every real angle. -/
theorem norm_rotationAxis (θ : ℝ) : ‖rotationAxis θ‖ = 1 := by
  refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
  simp [rotationAxis, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs,
    sq_abs, Real.cos_sq_add_sin_sq]

private noncomputable def halfUnit (θ : ℝ) : ℂ :=
  Complex.exp (((θ/2 : ℝ) : ℂ) * Complex.I)

private theorem halfUnit_norm (θ : ℝ) : ‖halfUnit θ‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

private theorem halfUnit_sq (θ : ℝ) :
    halfUnit θ ^ 2 = Complex.exp ((θ : ℂ) * Complex.I) := by
  rw [halfUnit, ← Complex.exp_nat_mul, Complex.ofReal_div]
  push_cast
  congr 1
  ring

private theorem rotation_endpoints (θ : ℝ) :
    endpointAlong (rotationAxis θ) (matrixLeft rotationGraphEquiv) =
      RotationGraph.projection (star (halfUnit θ)) ∧
    endpointAlong (rotationAxis θ) (matrixRight rotationGraphEquiv) =
      RotationGraph.projection (halfUnit θ) := by
  have h (x : V) := RotationGraph.endpoints_on_line (halfUnit θ) x
  have hu : (!₂[(halfUnit θ).re,(halfUnit θ).im] : V) = rotationAxis θ := by
    rw [halfUnit, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
    rfl
  constructor
  · apply LinearMap.ext
    intro x
    have hx := h x
    dsimp only at hx
    rw [hu] at hx
    exact congrArg WithLp.fst hx
  · apply LinearMap.ext
    intro x
    have hx := h x
    dsimp only at hx
    rw [hu] at hx
    exact congrArg WithLp.snd hx

/-- Both real endpoint determinants on the comparison plane are
positive and independent of the angle. -/
theorem rotation_endpoint_det (θ : ℝ) :
    LinearMap.det (endpointAlong (rotationAxis θ) (matrixLeft rotationGraphEquiv)) = 1/2 ∧
    LinearMap.det (endpointAlong (rotationAxis θ) (matrixRight rotationGraphEquiv)) = 1/2 := by
  obtain ⟨hl,hr⟩ := rotation_endpoints θ
  rw [hl,hr,RotationGraph.det_projection,RotationGraph.det_projection,norm_star,halfUnit_norm]
  simp

namespace PointBlock

variable {Y γ : Type} {Q : ℝ}

private theorem determinant_threshold (hQ : 1 ≤ Q) : exp (-(Q ^ 4)) ≤ |(1 : ℝ) / 2| := by
  rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), exp_neg, one_div]
  apply (inv_le_inv₀ (exp_pos _) (by norm_num : (0 : ℝ) < 2)).mpr
  linarith only [one_le_pow₀ hQ (n := 4), add_one_le_exp (Q ^ 4)]

/-- A point block whose comparison map rotates by the given angle for
each motion, with a single motion-independent identification. -/
noncomputable def rotation (x : Y → V) (θ : γ → ℝ) (hQ : 1 ≤ Q) : PointBlock ℝ Y γ Q where
  point := x
  basis := rotationGraphEquiv
  u j := rotationAxis (θ j)
  unit j := norm_rotationAxis (θ j)
  left_det j := by rw [(rotation_endpoint_det _).1]; exact determinant_threshold hQ
  right_det j := by rw [(rotation_endpoint_det _).2]; exact determinant_threshold hQ

/-- In complex coordinates, the induced comparison action is
multiplication by the unit at angle θ. -/
theorem comparisonMap_rotation (x : Y → V) (θ : γ → ℝ) (hQ : 1 ≤ Q) (j : γ) (y : V) :
    (coord).symm ((rotation x θ hQ).comparisonMap j y) =
      Complex.exp ((θ j : ℂ) * Complex.I) * (coord).symm y := by
  let p := rotation x θ hQ
  let D := endpointAlong (p.u j) (matrixLeft p.basis)
  let e := D.equivOfDetNeZero (abs_pos.mp ((exp_pos _).trans_le (p.left_det j)))
  let t := e.symm y
  have hl : endpointAlong (rotationAxis (θ j)) (matrixLeft rotationGraphEquiv) t = y :=
    e.apply_symm_apply y
  have hr : (rotation x θ hQ).comparisonMap j y =
      endpointAlong (rotationAxis (θ j)) (matrixRight rotationGraphEquiv) t := rfl
  rw [(rotation_endpoints _).1] at hl
  rw [hr, (rotation_endpoints _).2, RotationGraph.projection_eq_mul_sq (halfUnit_norm _),
    halfUnit_sq, hl]

/-- Construct the compact block directly from the argument of each
complex multiplier. The action theorem uses its unit norm. -/
noncomputable def compact (x : Y → V) (m : γ → ℂ) (hQ : 1 ≤ Q) : PointBlock ℝ Y γ Q :=
  rotation x (fun j => (m j).arg) hQ

/-- For a unit multiplier the affine graph has exactly the comparison
slope, with no error from the choice of argument or square root. -/
theorem comparisonMap_compact (x : Y → V) (m : γ → ℂ) (hQ : 1 ≤ Q) (j : γ)
    (hm : ‖m j‖ = 1) (y : V) :
    (coord).symm ((compact x m hQ).comparisonMap j y) = m j * (coord).symm y := by
  have h := Complex.norm_mul_exp_arg_mul_I (m j)
  rw [hm, Complex.ofReal_one, one_mul] at h
  rw [compact, comparisonMap_rotation, h]

/-- The two singular values of a compact block difference in §8.5 are
both the distance between the multipliers. This controls all vectors
from above and below, including when the multipliers coincide. -/
theorem norm_comparisonMap_compact_sub (x : Y → V) (m : γ → ℂ) (hQ : 1 ≤ Q)
    (i j : γ) (hi : ‖m i‖ = 1) (hj : ‖m j‖ = 1) (y : V) :
    ‖(compact x m hQ).comparisonMap i y - (compact x m hQ).comparisonMap j y‖ =
      ‖m i - m j‖ * ‖y‖ := by
  rw [← (coord).symm.norm_map (_ - _), map_sub, comparisonMap_compact _ _ _ _ hi,
    comparisonMap_compact _ _ _ _ hj, ← sub_mul, norm_mul, (coord).symm.norm_map]

/-- Coordinates of an arbitrary multiplier relative to the rotation
chosen by its argument. In particular this works for nearly compact
blocks without assuming the original multiplier has unit norm. -/
theorem mul_eq_smul_comparisonMap_compact (x : Y → V) (m : γ → ℂ) (hQ : 1 ≤ Q)
    (j : γ) (a : ℂ) :
    coord (m j * a) = ‖m j‖ • (compact x m hQ).comparisonMap j (coord a) := by
  apply (coord).symm.injective
  rw [(coord).symm_apply_apply, map_smul, compact, comparisonMap_rotation,
    (coord).symm_apply_apply, Complex.real_smul, ← mul_assoc,
    Complex.norm_mul_exp_arg_mul_I]

/-- Exact error in dropping the radial component of a nearly compact
multiplier. No branch cut estimate for the argument is needed. -/
theorem norm_mul_sub_comparisonMap_compact (x : Y → V) (m : γ → ℂ) (hQ : 1 ≤ Q)
    (j : γ) (a : ℂ) :
    ‖coord (m j * a) - (compact x m hQ).comparisonMap j (coord a)‖ =
      |‖m j‖ - 1| * ‖a‖ := by
  have h (y : V) : ‖m j‖ • y - y = (‖m j‖ - 1) • y := by rw [sub_smul, one_smul]
  rw [mul_eq_smul_comparisonMap_compact x m hQ j a, h, norm_smul, Real.norm_eq_abs]
  congr 1
  rw [← (coord).symm.norm_map ((compact x m hQ).comparisonMap j _),
    compact, comparisonMap_rotation, (coord).symm_apply_apply, norm_mul,
    Complex.norm_exp_ofReal_mul_I, one_mul]

end PointBlock
end PriceEntropy

