module

public import Application.AffineCoordinates
import Mathlib.Tactic.Linarith

/-!
# Auxiliary point coordinates and paired observations

Each block has one point map and a fixed real orthogonal identification
of paired point coordinates with the matrix coordinates. The finite word
of fields is extended by its first symbol for the history API.
-/

@[expose] public section
open MeasureTheory Real Finset InformationTheory WithLp Filter Topology
namespace PriceEntropy

set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 120000
set_option maxHeartbeats 3800000

/-- Real dimension twice that of the tangent sum. -/
theorem paired_dimension (K : ℕ → Type) [∀ n, RCLike (K n)] (L : ℕ) :
    Module.finrank ℝ (Past K L) = 2 * Module.finrank ℝ (TangentSum K L) := by
  rw [(WithLp.linearEquiv 2 ℝ (∀ i : Fin L, WithLp 2 (BlockPair (K i.val)))).finrank_eq,
    (WithLp.linearEquiv 2 ℝ (∀ i : Fin L, BlockCol (K i.val))).finrank_eq,
    Module.finrank_pi_fintype, Module.finrank_pi_fintype, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  exact (WithLp.linearEquiv 2 ℝ (BlockPair (K i.val))).finrank_eq.trans
    ((Module.finrank_prod ..).trans (two_mul _).symm)

section One
variable {k : Type} [RCLike k] {Y γ : Type} {Q : ℝ}
local notation "V" => BlockCol k
local notation "E" => WithLp 2 (BlockPair k)

/-- First endpoint of the fixed isometry from matrices to paired points. -/
noncomputable def matrixLeft (U : E ≃ₗᵢ[ℝ] E) : BlockPair k →ₗ[ℝ] V :=
  (LinearMap.fst ℝ V V).comp (((WithLp.linearEquiv 2 ℝ (BlockPair k)).toLinearMap.comp
    U.toLinearEquiv.toLinearMap).comp (WithLp.linearEquiv 2 ℝ (BlockPair k)).symm.toLinearMap)

/-- Second endpoint of the same isometry. -/
noncomputable def matrixRight (U : E ≃ₗᵢ[ℝ] E) : BlockPair k →ₗ[ℝ] V :=
  (LinearMap.snd ℝ V V).comp (((WithLp.linearEquiv 2 ℝ (BlockPair k)).toLinearMap.comp
    U.toLinearEquiv.toLinearMap).comp (WithLp.linearEquiv 2 ℝ (BlockPair k)).symm.toLinearMap)

/-- One point coordinate and the direction for each motion. -/
structure PointBlock (k : Type) [RCLike k] (Y γ : Type) (Q : ℝ) where
  point : Y → BlockCol k
  basis : WithLp 2 (BlockPair k) ≃ₗᵢ[ℝ] WithLp 2 (BlockPair k)
  u : γ → BlockCol k
  unit : ∀ j, ‖u j‖ = 1
  left_det : ∀ j, exp (-(Q^4)) ≤ |LinearMap.det (endpointAlong (u j) (matrixLeft basis))|
  right_det : ∀ j, exp (-(Q^4)) ≤ |LinearMap.det (endpointAlong (u j) (matrixRight basis))|

namespace PointBlock

/-- Pull the two point coordinates into the matrix block. -/
noncomputable def pair (p : PointBlock k Y γ Q) (a : Y × Y) : BlockPair k :=
  (p.basis.symm (WithLp.toLp 2 (p.point a.1, p.point a.2))).ofLp

theorem pair_left (p : PointBlock k Y γ Q) (a : Y × Y) :
    matrixLeft p.basis (p.pair a) = p.point a.1 := by
  change (p.basis (p.basis.symm (WithLp.toLp 2 (p.point a.1, p.point a.2)))).fst = _
  rw [LinearIsometryEquiv.apply_symm_apply]
  rfl

theorem pair_right (p : PointBlock k Y γ Q) (a : Y × Y) :
    matrixRight p.basis (p.pair a) = p.point a.2 := by
  change (p.basis (p.basis.symm (WithLp.toLp 2 (p.point a.1, p.point a.2)))).snd = _
  rw [LinearIsometryEquiv.apply_symm_apply]
  rfl

theorem orthogonal (p : PointBlock k Y γ Q) (y : BlockPair k) :
    ‖matrixLeft p.basis y‖ ^ 2 + ‖matrixRight p.basis y‖ ^ 2 = ‖y.1‖ ^ 2 + ‖y.2‖ ^ 2 := by
  have h := congrArg (fun t : ℝ => t ^ 2) (p.basis.norm_map (WithLp.toLp 2 y))
  simp only [WithLp.prod_norm_sq_eq_of_L2] at h
  exact h

end PointBlock
end One

variable {K : ℕ → Type} [∀ n, RCLike (K n)] {Q : ℝ} {Y γ : Type}

/-- Truncate to a nonempty finite word, reusing the first block afterwards. -/
def blockIndex (L : ℕ) [NeZero L] (n : ℕ) : Fin L :=
  if h : n < L then ⟨n,h⟩ else 0

theorem blockIndex_val {L : ℕ} [NeZero L] (i : Fin L) : blockIndex L i.val = i := by
  simp [blockIndex,i.isLt]

/-- Point map before pairing the two endpoints. -/
noncomputable def pointPrefix (p : ∀ n, PointBlock (K n) Y γ Q) (L : ℕ)
    (x : Y) : TangentSum K L :=
  WithLp.toLp 2 fun i => (p i.val).point x

/-- Both coordinates in each observation are obtained from the same point map. -/
noncomputable def pairPrefix (p : ∀ n, PointBlock (K n) Y γ Q) (L : ℕ)
    (a : Y × Y) : Past K L :=
  packBlocks K L fun i => (p i.val).pair a

/-- The two point norm bounds imply the required bound on the paired center. -/
theorem pairPrefix_bound (p : ∀ n, PointBlock (K n) Y γ Q) (L : ℕ) (V : ℝ)
    (a : Y × Y) (h₁ : ‖pointPrefix p L a.1‖ ≤ exp V)
    (h₂ : ‖pointPrefix p L a.2‖ ≤ exp V) : ‖pairPrefix p L a‖ ≤ 2 * exp V := by
  have he : ‖pairPrefix p L a‖ ^ 2 = ‖pointPrefix p L a.1‖ ^ 2 + ‖pointPrefix p L a.2‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    change ‖(p i.val).basis.symm (WithLp.toLp 2 ((p i.val).point a.1, (p i.val).point a.2))‖ ^ 2 = _
    rw [LinearIsometryEquiv.norm_map, WithLp.prod_norm_sq_eq_of_L2]
    rfl
  nlinarith only [he,sq_nonneg (exp V), exp_pos V,
    pow_le_pow_left₀ (norm_nonneg _) h₁ 2,pow_le_pow_left₀ (norm_nonneg _) h₂ 2]

/-- The orthogonal product of the planes specified by the directions. -/
noncomputable def comparisonFrame (p : ∀ n, PointBlock (K n) Y γ Q) (L : ℕ) (j : γ) :
    AffineFrame K L :=
  LinearIsometryEquiv.sumSplittings (B := fun i : Fin L => BlockCol (K i.val))
    (C := fun i : Fin L => BlockCol (K i.val))
    (Z := fun i : Fin L => WithLp 2 (BlockPair (K i.val)))
    (fun i => sliceSplit ((p i.val).unit j))

end PriceEntropy
