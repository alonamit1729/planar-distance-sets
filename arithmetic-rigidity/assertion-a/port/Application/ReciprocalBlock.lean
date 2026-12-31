module

public import Application.ReciprocalDirection
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Point blocks with reciprocal diagonal action

The construction for either field uses one coordinate identification
independent of the motion index.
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

variable {Y γ : Type} {Q : ℝ}

/-- Form a point block from the original point coordinates and the
multipliers of the retained motions. -/
noncomputable def block (z : Y → V) (a : γ → k) (ha : ∀ j, a j ≠ 0)
    (hb : ∀ j, ‖a j‖ + ‖(a j)⁻¹‖ ≤ exp (Q ^ 4 / 2)) : PointBlock k Y γ Q where
  point := z
  basis := basis k
  u := fun j => direction (a j)
  unit := fun _ => direction_unit _
  left_det := fun j => (det_lower (ha j) (hb j)).trans_eq (direction_det _).1.symm
  right_det := fun j => (det_lower (ha j) (hb j)).trans_eq (direction_det _).2.symm

/-- The linear action at a single reciprocal pair. -/
noncomputable def action (a : k) : V →ₗ[ℝ] V :=
  ((!![a,0;0,a⁻¹] : Matrix (Fin 2) (Fin 2) k).toLpLin 2 2).restrictScalars ℝ

/-- Explicit coordinate form of the reciprocal action. -/
theorem action_apply (a : k) (v : V) :
    action a v = !₂[a * v 0, a⁻¹ * v 1] := by
  rw [action, LinearMap.restrictScalars_apply, Matrix.toLpLin_apply]
  ext i
  fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- A reciprocal graph has zero normal coordinate in the specified chart. -/
theorem offset_action (a : k) (ha : a ≠ 0) (v : V) :
    offset (direction a) ((basis k).symm (WithLp.toLp 2 (v,action a v))).ofLp = 0 := by
  rw [basis_symm_apply,action_apply]
  ext i
  fin_cases i
  · change -(((‖(!₂[1,a] : V)‖ : ℝ) : k)⁻¹ * a) * v 0 +
      (((‖(!₂[1,a] : V)‖ : ℝ) : k)⁻¹ * 1) * (a * v 0) = 0
    ring
  · change -(((‖(!₂[1,a] : V)‖ : ℝ) : k)⁻¹ * a) * (a⁻¹ * v 1) +
      (((‖(!₂[1,a] : V)‖ : ℝ) : k)⁻¹ * 1) * v 1 = 0
    rw [neg_mul,mul_assoc _ a,mul_inv_cancel_left₀ ha,mul_one,neg_add_cancel]

/-- The abstract comparison map of the point block is precisely the
original reciprocal action, with no phase change on either endpoint. -/
theorem comparisonMap_block (z : Y → V) (a : γ → k) (ha : ∀ j, a j ≠ 0)
    (hb : ∀ j, ‖a j‖ + ‖(a j)⁻¹‖ ≤ exp (Q ^ 4 / 2)) (j : γ) :
    (block z a ha hb).comparisonMap j = action (a j) := by
  let p := block z a ha hb
  apply LinearMap.ext
  intro v
  let y := WithLp.toLp 2 (v,action (a j) v)
  have h := (p.offset_eq_zero_iff j (p.basis.symm y).ofLp).mp (offset_action (a j) (ha j) v)
  change (p.basis (p.basis.symm y)).snd =
    p.comparisonMap j (p.basis (p.basis.symm y)).fst at h
  rw [LinearIsometryEquiv.apply_symm_apply] at h
  exact h.symm

/-- The comparison map in scalar coordinates. -/
theorem comparisonMap_block_apply (z : Y → V) (a : γ → k) (ha : ∀ j, a j ≠ 0)
    (hb : ∀ j, ‖a j‖ + ‖(a j)⁻¹‖ ≤ exp (Q ^ 4 / 2)) (j : γ) (v : V) :
    (block z a ha hb).comparisonMap j v = !₂[a j * v 0, (a j)⁻¹ * v 1] := by
  rw [comparisonMap_block, action_apply]

end Reciprocal
end PriceEntropy

