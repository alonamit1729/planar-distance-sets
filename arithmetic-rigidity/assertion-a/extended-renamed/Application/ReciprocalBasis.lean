module

public import Application.TangentFrame
public import Reusable.Analysis.RealDeterminant
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Paired endpoint coordinates for reciprocal blocks

The first endpoint reads the main diagonal of the two-column matrix.
The second endpoint reads its two other entries in column order.
-/

@[expose] public section
open Matrix Real
namespace PriceEntropy
namespace Reciprocal

set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 120000
set_option maxHeartbeats 2000000

variable {k : Type} [RCLike k]
local notation "V" => BlockCol k
local notation "E" => WithLp 2 (BlockPair k)

/-- The fixed column permutation in §8.3, written in the direction
from paired columns to the source and target endpoint coordinates. -/
noncomputable def basis (k : Type) [RCLike k] :
    WithLp 2 (BlockPair k) ≃ₗᵢ[ℝ] WithLp 2 (BlockPair k) where
  toFun x := WithLp.toLp 2 (!₂[x.fst 0,x.snd 1], !₂[x.fst 1,x.snd 0])
  invFun x := WithLp.toLp 2 (!₂[x.fst 0,x.snd 0], !₂[x.snd 1,x.fst 1])
  left_inv x := by
    apply WithLp.ofLp_injective
    ext i <;> fin_cases i <;> rfl
  right_inv x := by
    apply WithLp.ofLp_injective
    ext i <;> fin_cases i <;> rfl
  map_add' x y := by
    apply WithLp.ofLp_injective
    ext i <;> fin_cases i <;> rfl
  map_smul' r x := by
    apply WithLp.ofLp_injective
    ext i <;> fin_cases i <;> rfl
  norm_map' x := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    simp only [WithLp.prod_norm_sq_eq_of_L2, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    change (‖x.fst 0‖^2 + ‖x.snd 1‖^2) + (‖x.fst 1‖^2 + ‖x.snd 0‖^2) = _
    ring

/-- Matrix for a reciprocal block with given source and target. -/
theorem basis_symm_apply (x y : V) :
    (basis k).symm (WithLp.toLp 2 (x,y)) =
      WithLp.toLp 2 (!₂[x 0,y 0],!₂[y 1,x 1]) := rfl

/-- The left endpoint reads the main diagonal. -/
theorem matrixLeft_apply (z : BlockPair k) :
    matrixLeft (basis k) z = !₂[z.1 0,z.2 1] := rfl

/-- The right endpoint reads the other diagonal in column order. -/
theorem matrixRight_apply (z : BlockPair k) :
    matrixRight (basis k) z = !₂[z.1 1,z.2 0] := rfl

private theorem along_left (u : V) : endpointAlong u (matrixLeft (basis k)) =
    ((!![u 0,0;0,u 1] : Matrix (Fin 2) (Fin 2) k).toLpLin 2 2).restrictScalars ℝ := by
  apply LinearMap.ext
  intro t
  change matrixLeft (basis k) (alongDirection u t) = _
  rw [matrixLeft_apply, LinearMap.restrictScalars_apply, Matrix.toLpLin_apply]
  ext i
  fin_cases i <;>
    simp [alongDirection, Matrix.mulVec, dotProduct, Fin.sum_univ_two, mul_comm]

private theorem along_right (u : V) : endpointAlong u (matrixRight (basis k)) =
    ((!![u 1,0;0,u 0] : Matrix (Fin 2) (Fin 2) k).toLpLin 2 2).restrictScalars ℝ := by
  apply LinearMap.ext
  intro t
  change matrixRight (basis k) (alongDirection u t) = _
  rw [matrixRight_apply, LinearMap.restrictScalars_apply, Matrix.toLpLin_apply]
  ext i
  fin_cases i <;>
    simp [alongDirection, Matrix.mulVec, dotProduct, Fin.sum_univ_two, mul_comm]

/-- On the rank-one plane with direction u, the two tangent endpoint
maps have identical real absolute determinants. -/
theorem endpoint_det (u : V) :
    |LinearMap.det (endpointAlong u (matrixLeft (basis k)))| =
      (‖u 0‖ * ‖u 1‖) ^ Module.finrank ℝ k ∧
    |LinearMap.det (endpointAlong u (matrixRight (basis k)))| =
      (‖u 0‖ * ‖u 1‖) ^ Module.finrank ℝ k := by
  rw [along_left, along_right, LinearMap.abs_det_restrictScalars_real,
    LinearMap.abs_det_restrictScalars_real, LinearMap.det_toLpLin, LinearMap.det_toLpLin,
    det_fin_two_of, det_fin_two_of, mul_zero, sub_zero, sub_zero, mul_comm (u 1), norm_mul]
  exact ⟨rfl,rfl⟩

end Reciprocal
end PriceEntropy

