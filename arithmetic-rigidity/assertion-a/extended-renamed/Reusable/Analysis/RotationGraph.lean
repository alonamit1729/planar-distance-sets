module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Analysis.Normed.Lp.Matrix
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases
/-!
# Rotation graphs as a pencil of two-dimensional subspaces

In the Euclidean direct sum of two real planes there is a single orthogonal
change of coordinates turning every graph of a planar rotation into the
subspace of two columns on the same line. The angle of that line is half
the rotation angle. The two projections on this plane have the same signed
determinant, independent of the angle.
-/

@[expose] public section

open Real Matrix WithLp

namespace EuclideanSpace

local notation "V" => EuclideanSpace ℝ (Fin 2)
local notation "E" => WithLp 2 (V × V)

namespace RotationGraph

/-- Pair of endpoints in the orthogonal graph coordinates. -/
noncomputable def endpoints (z : E) : E :=
  toLp 2 (!₂[(z.fst 0 + z.snd 1) / √2, (z.snd 0 - z.fst 1) / √2],
          !₂[(z.fst 0 - z.snd 1) / √2, (z.snd 0 + z.fst 1) / √2])

/-- Inverse orthogonal graph coordinates. -/
noncomputable def columns (z : E) : E :=
  toLp 2 (!₂[(z.fst 0 + z.snd 0) / √2, (z.snd 1 - z.fst 1) / √2],
          !₂[(z.fst 1 + z.snd 1) / √2, (z.fst 0 - z.snd 0) / √2])

private theorem double_div (a : ℝ) : a / √2 / √2 = a / 2 := by
  rw [← div_mul_eq_div_div, mul_self_sqrt (by norm_num)]

private theorem norm_endpoints (z : E) : ‖endpoints z‖ = ‖z‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  simp [endpoints, prod_norm_sq_eq_of_L2, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two,
    Real.norm_eq_abs, sq_abs, div_pow, sq_sqrt]
  ring

end RotationGraph

open RotationGraph

/-- The fixed isometry from two matrix columns to a pair of points.
Its inverse takes the two points `a,c` in complex notation to the rows
`(a+c)/√2` and `-i(c-a)/√2` of a real matrix. -/
noncomputable def rotationGraphEquiv : E ≃ₗᵢ[ℝ] E where
  toFun := endpoints
  invFun := columns
  map_add' x y := by
    apply ofLp_injective
    ext i <;> fin_cases i <;> simp [endpoints] <;> ring
  map_smul' r x := by
    apply ofLp_injective
    ext i <;> fin_cases i <;> simp [endpoints] <;> ring
  left_inv x := by
    apply ofLp_injective
    ext i <;> fin_cases i <;> simp [columns, endpoints, add_div, sub_div, double_div]
  right_inv x := by
    apply ofLp_injective
    ext i <;> fin_cases i <;> simp [columns, endpoints, add_div, sub_div, double_div] <;> ring
  norm_map' := by exact norm_endpoints

namespace RotationGraph

/-- Scaled multiplication by a complex number in the standard real plane. -/
noncomputable def projection (z : ℂ) : V →ₗ[ℝ] V :=
  Matrix.toLpLin 2 2 !![z.re / √2, -z.im / √2; z.im / √2, z.re / √2]

/-- The real coordinates of scaled complex multiplication. -/
theorem projection_apply (z : ℂ) (x : V) :
    projection z x = !₂[(z.re * x 0 - z.im * x 1) / √2, (z.im * x 0 + z.re * x 1) / √2] := by
  ext i
  fin_cases i <;> simp [projection, Matrix.toLpLin_apply, dotProduct, Fin.sum_univ_two] <;>
    ring

/-- The restriction of the two endpoint projections to the plane of
columns along the complex direction `z`. -/
theorem endpoints_on_line (z : ℂ) (x : V) :
    let u : V := !₂[z.re,z.im]
    rotationGraphEquiv (toLp 2 (x 0 • u, x 1 • u)) =
      toLp 2 (projection (star z) x, projection z x) := by
  intro u
  rw [projection_apply,projection_apply]
  change endpoints _ = _
  apply ofLp_injective
  ext i <;> fin_cases i <;> simp [u,endpoints] <;> ring

/-- The signed determinant of a scaled complex multiplication. -/
theorem det_projection (z : ℂ) : LinearMap.det (projection z) = ‖z‖ ^ 2 / 2 := by
  rw [projection, LinearMap.det_toLpLin, det_fin_two_of, Complex.sq_norm]
  simp only [Complex.normSq_apply, div_mul_div_comm, mul_self_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  ring

local notation "coord" => Complex.orthonormalBasisOneI.repr

/-- In complex notation each endpoint on a line is a complex
multiplication with an additional scale factor of `1 / √2`. -/
theorem projection_complex (z : ℂ) (x : V) :
    (coord).symm (projection z x) = z * (coord).symm x / (√2 : ℝ) := by
  rw [projection_apply, Complex.orthonormalBasisOneI_repr_symm_apply,
    Complex.orthonormalBasisOneI_repr_symm_apply]
  apply Complex.ext <;> simp [div_eq_mul_inv]
  ring

/-- If the unit complex number `z` specifies the line containing the
matrix columns, the second endpoint is the first rotated by `z²`. -/
theorem projection_eq_mul_sq {z : ℂ} (hz : ‖z‖ = 1) (x : V) :
    (coord).symm (projection z x) = z ^ 2 * (coord).symm (projection (star z) x) := by
  rw [projection_complex, projection_complex, ← mul_div_assoc, ← mul_assoc, sq,
    mul_assoc z z, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hz]
  simp

/-- The inverse graph isometry computes the two real rows from
a pair of complex points. Here each row is read back as a complex
number in the standard orientation. -/
theorem columns_complex (a c : ℂ) :
    let M := rotationGraphEquiv.symm (toLp 2 (coord a, coord c))
    (coord).symm !₂[M.fst 0,M.snd 0] = (a + c) / (√2 : ℝ) ∧
    (coord).symm !₂[M.fst 1,M.snd 1] = -Complex.I * (c - a) / (√2 : ℝ) := by
  intro M
  have hM : M = columns (toLp 2 (coord a,coord c)) := rfl
  rw [hM]
  constructor <;> apply Complex.ext <;>
    simp [Complex.orthonormalBasisOneI_repr_symm_apply, columns,
      Complex.orthonormalBasisOneI_repr_apply, div_eq_mul_inv] <;> ring

end RotationGraph

end EuclideanSpace

