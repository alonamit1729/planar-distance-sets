module

public import Reusable.Analysis.ComplexGrid
public import Reusable.Analysis.AffineDegrees
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-! # Grid degrees for complex affine maps in orthonormal coordinates -/

public section
open Finset Real
namespace Complex

local notation "E" => EuclideanSpace ℝ (Fin 2)
local notation "coord" => Complex.orthonormalBasisOneI.repr

/-- The two real coordinates agree with the canonical orthonormal basis. -/
theorem ofLp_coord (w : ℂ) : (coord w).ofLp = planeCoords w := by
  funext i
  fin_cases i <;> rfl

/-- Complex multiplication represented in the real Euclidean plane. -/
@[expose] noncomputable def mulMap (w : ℂ) : E →L[ℝ] E :=
  (coord).toContinuousLinearEquiv.toContinuousLinearMap.comp
    ((ContinuousLinearMap.mul ℝ ℂ w).comp (coord).symm.toContinuousLinearEquiv.toContinuousLinearMap)

/-- Action in orthonormal coordinates. -/
theorem mulMap_apply (w : ℂ) (x : E) : mulMap w x = coord (w * (coord).symm x) := rfl

/-- Exact length scaling by the modulus of the multiplier. -/
theorem norm_mulMap (w : ℂ) (x : E) : ‖mulMap w x‖ = ‖w‖ * ‖x‖ := by
  rw [mulMap_apply, (coord).norm_map, norm_mul, (coord).symm.norm_map]

/-- If the absolute value of the multiplier and its reciprocal are at most
`U`, each cell in either grid meets at most `(4U + 2)²` cells across the graph. -/
theorem gridIndex_degrees_of_mul {X Y : Type*} (D : Finset (X × Y))
    (z : X → ℂ) (z' : Y → ℂ) (o o' : Fin 2 → ℝ)
    (r w : ℂ) {δ U : ℝ} (hδ : 0 < δ) (hr : ‖r‖ ≤ U) (hi : 1 ≤ U * ‖r‖)
    (ha : ∀ p ∈ D, z' p.2 = r * z p.1 + w) :
    let R := D.image fun p => (gridIndex o δ (planeCoords (z p.1)), gridIndex o' δ (planeCoords (z' p.2)))
    (∀ i, ((R.filter fun p => p.1 = i).card : ℝ) ≤ (4*U+2)^2) ∧
    (∀ i, ((R.filter fun p => p.2 = i).card : ℝ) ≤ (4*U+2)^2) := by
  have hM : ‖mulMap r‖ ≤ U := by
    refine ContinuousLinearMap.opNorm_le_bound _ ((norm_nonneg _).trans hr) fun x => ?_
    rw [norm_mulMap]
    exact mul_le_mul_of_nonneg_right hr (norm_nonneg _)
  have hm (x : E) : ‖x‖ ≤ U * ‖mulMap r x‖ := by
    rw [norm_mulMap, ← mul_assoc]
    exact le_mul_of_one_le_left (norm_nonneg _) hi
  have h := gridIndex_degrees_of_affine D (fun x => coord (z x)) (fun y => coord (z' y))
    o o' (mulMap r) (coord w) hδ hM hm (fun p hp => by
      rw [ha p hp, map_add, mulMap_apply, (coord).symm_apply_apply])
  simp only [ofLp_coord,Fintype.card_fin,Nat.cast_ofNat,show 2 * (U * 2) = 4 * U by ring] at h
  exact h

end Complex
