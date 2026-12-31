module

public import Application.CubicalLayout
public import Reusable.Analysis.PlaneFrame
public import Reusable.Analysis.GraphProjection
import Mathlib.Tactic.Choose
import Mathlib.Tactic.FinCases

/-!
# Frames for affine translates of the paired tangent planes

Each motion has its own plane. It suffices to put pairwise differences of
the required observations in that plane. Empty match sets impose no constraint
on the normal coordinate.
-/

@[expose] public section

open Finset Module

namespace PriceEntropy

set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 120000
set_option maxHeartbeats 2000000

section One
variable {k : Type} [RCLike k] {Y γ : Type} {Q : ℝ}
local notation "V" => BlockCol k

namespace PointBlock

variable (p : PointBlock k Y γ Q) (j : γ)

private theorem chart_zero (u t : V) : offsetChart u (0, t) = alongDirection u t := by
  ext i <;> fin_cases i <;>
    simp [offsetChart, leftColumns, directionFrame, MeasureTheory.transposeColumns, alongDirection]

/-- The endpoint action on the comparison plane, obtained by solving the
first endpoint equation in the tangent coordinate. -/
noncomputable def comparisonMap : V →ₗ[ℝ] V :=
  let D := endpointAlong (p.u j) (matrixLeft p.basis)
  let e := D.equivOfDetNeZero (abs_pos.mp ((Real.exp_pos _).trans_le (p.left_det j)))
  (endpointAlong (p.u j) (matrixRight p.basis)).comp e.symm.toLinearMap

/-- Vanishing offset is exactly the graph equation of the comparison map.
The left determinant bound supplies the inverse on the tangent plane. -/
theorem offset_eq_zero_iff (y : BlockPair k) :
    offset (p.u j) y = 0 ↔ matrixRight p.basis y = p.comparisonMap j (matrixLeft p.basis y) := by
  let D := endpointAlong (p.u j) (matrixLeft p.basis)
  let e := D.equivOfDetNeZero (abs_pos.mp ((Real.exp_pos _).trans_le (p.left_det j)))
  have hf (t : V) : p.comparisonMap j (matrixLeft p.basis (alongDirection (p.u j) t)) =
      matrixRight p.basis (alongDirection (p.u j) t) := by
    change endpointAlong (p.u j) (matrixRight p.basis) (e.symm (e t)) = _
    rw [e.symm_apply_apply]
    rfl
  constructor
  · intro h
    have he := offsetChart_reconstruct (p.unit j) y
    rw [h, chart_zero] at he
    rw [← he]
    exact (hf _).symm
  · intro h
    let t := e.symm (matrixLeft p.basis y)
    let z := alongDirection (p.u j) t
    have h₁ : matrixLeft p.basis z = matrixLeft p.basis y := e.apply_symm_apply _
    have h₂ : matrixRight p.basis z = matrixRight p.basis y :=
      (hf t).symm.trans ((congrArg (p.comparisonMap j) h₁).trans h.symm)
    have he : z = y := by
      have hh : WithLp.toLp 2 z = WithLp.toLp 2 y := by
        apply p.basis.injective
        apply WithLp.ofLp_injective
        exact Prod.ext h₁ h₂
      exact congrArg WithLp.ofLp hh
    rw [← he]
    unfold z
    rw [← chart_zero, offset_offsetChart (p.unit j)]

end PointBlock
end One

variable {K : ℕ → Type} [∀ n, RCLike (K n)] {L : ℕ} {Q : ℝ}
  {Y γ : Type} [DecidableEq Y] (p : ∀ n, PointBlock (K n) Y γ Q)
  (M : γ → Finset (Y × Y)) (S : Finset Y) (T : γ → Submodule ℝ (Past K L))

/-- Construct the frames and offsets of a cubical layout from the tangent
planes alone and membership of all pairwise differences. This includes motions
with no matches in the specified endpoint set. -/
theorem CubicalLayout.exists_tangent_frame
    (hd : ∀ j, finrank ℝ (T j) = finrank ℝ (TangentSum K L))
    (ht : ∀ j, ∀ a ∈ M j ∩ (S ×ˢ S), ∀ a' ∈ M j ∩ (S ×ˢ S),
      pairPrefix p L a - pairPrefix p L a' ∈ T j) :
    ∃ (e : γ → AffineFrame K L) (b : γ → TangentSum K L),
      (∀ j, (e j).firstSubspace = T j) ∧
      ∀ j, ∀ a ∈ M j ∩ (S ×ˢ S), (e j (pairPrefix p L a)).snd = b j := by
  choose e he hf using fun j =>
    LinearIsometryEquiv.exists_plane_frame (T j) (paired_dimension K L) (hd j)
  have hb (j : γ) : ∃ b : TangentSum K L,
      ∀ a ∈ M j ∩ (S ×ˢ S), (e j (pairPrefix p L a)).snd = b := by
    by_cases h : (M j ∩ (S ×ˢ S)).Nonempty
    · obtain ⟨a',ha'⟩ := h
      exact ⟨(e j (pairPrefix p L a')).snd, fun a ha => (hf j _ _).mpr (ht j a ha a' ha')⟩
    · exact ⟨0, fun a ha => (h ⟨a,ha⟩).elim⟩
  choose b hb' using hb
  exact ⟨e,b,he,hb'⟩

/-- Return paired matrix observations to their two lists of endpoint coordinates. -/
noncomputable def pairedEndpoints (L : ℕ) : AffineFrame K L :=
  LinearIsometryEquiv.sumSplittings (B := fun i : Fin L => BlockCol (K i.val))
    (C := fun i : Fin L => BlockCol (K i.val))
    (Z := fun i : Fin L => WithLp 2 (BlockPair (K i.val)))
    (fun i => (p i.val).basis)

omit [DecidableEq Y] in
/-- This splitting recovers the two original point prefixes in order. -/
theorem pairedEndpoints_pairPrefix (L : ℕ) (a : Y × Y) :
    pairedEndpoints p L (pairPrefix p L a) =
      WithLp.toLp 2 (pointPrefix p L a.1, pointPrefix p L a.2) := by
  apply WithLp.ofLp_injective
  refine Prod.ext (PiLp.ext fun i => ?_) (PiLp.ext fun i => ?_)
  · exact (p i.val).pair_left a
  · exact (p i.val).pair_right a

omit [DecidableEq Y] in
/-- The block comparison plane has the concrete equations given by vanishing
of all offsets, in the phases used by the slice calculation. -/
theorem mem_comparisonFrame_iff (j : γ) (v : Past K L) :
    v ∈ (comparisonFrame p L j).firstSubspace ↔
      ∀ i : Fin L, offset ((p i.val).u j) (v i).ofLp = 0 := by
  rw [LinearIsometryEquiv.mem_firstSubspace]
  have he (i : Fin L) : (comparisonFrame p L j v).snd i = offset ((p i.val).u j) (v i).ofLp :=
    sliceSplit_snd ((p i.val).unit j) (v i)
  constructor
  · intro h i
    rw [← he, h]
    rfl
  · intro h
    exact PiLp.ext fun i => (he i).trans (h i)

/-- Block diagonal action of the comparison planes, on the original
point coordinates. -/
noncomputable def comparisonSlope (L : ℕ) (j : γ) :
    TangentSum K L →L[ℝ] TangentSum K L :=
  let A : TangentSum K L →ₗ[ℝ] TangentSum K L := {
    toFun x := WithLp.toLp 2 fun i => (p i.val).comparisonMap j (x i)
    map_add' x y := PiLp.ext fun i => ((p i.val).comparisonMap j).map_add (x i) (y i)
    map_smul' r x := PiLp.ext fun i => ((p i.val).comparisonMap j).map_smul r (x i)
  }
  A.toContinuousLinearMap

omit [DecidableEq Y] in
/-- Each comparison frame is the graph of the explicit block diagonal
action. The identification is independent of the matched points. -/
theorem mem_comparisonFrame_iff_graph (j : γ) (v : Past K L) :
    v ∈ (comparisonFrame p L j).firstSubspace ↔
      (pairedEndpoints p L v).snd = comparisonSlope p L j (pairedEndpoints p L v).fst := by
  rw [mem_comparisonFrame_iff]
  constructor
  · intro h
    exact PiLp.ext fun i => ((p i.val).offset_eq_zero_iff j (v i).ofLp).mp (h i)
  · intro h i
    exact ((p i.val).offset_eq_zero_iff j (v i).ofLp).mpr
      (congrArg (fun w : TangentSum K L => w i) h)

/-- Construct the exact tangent frames for affine graphs in the original
endpoint coordinates. Their pairwise projection distances are controlled by
the differences of the slopes. The difference from the explicit block diagonal
slope bounds the projection error relative to the comparison planes. -/
theorem CubicalLayout.exists_graph_frame
    (A : γ → TangentSum K L →L[ℝ] TangentSum K L) (c : γ → TangentSum K L)
    (ha : ∀ j, ∀ a ∈ M j ∩ (S ×ˢ S),
      pointPrefix p L a.2 = A j (pointPrefix p L a.1) + c j) :
    ∃ (e : γ → AffineFrame K L) (b : γ → TangentSum K L),
      (∀ j v, v ∈ (e j).firstSubspace ↔
        (pairedEndpoints p L v).snd = A j (pairedEndpoints p L v).fst) ∧
      (∀ j, ∀ a ∈ M j ∩ (S ×ˢ S), (e j (pairPrefix p L a)).snd = b j) ∧
      (∀ j k, ‖(e j).firstSubspace.starProjection - (e k).firstSubspace.starProjection‖ ≤
        ‖A j - A k‖) ∧
      ∀ j, ‖(e j).firstSubspace.starProjection -
        (comparisonFrame p L j).firstSubspace.starProjection‖ ≤ ‖A j - comparisonSlope p L j‖ := by
  let U := pairedEndpoints p L
  let W := (WithLp.linearEquiv 2 ℝ (TangentSum K L × TangentSum K L)).toLinearMap.comp
    U.toLinearEquiv.toLinearMap
  let P (j : γ) := (A j).toLinearMap.graph.comap W
  have hP (j : γ) (v) : v ∈ P j ↔ (U v).snd = A j (U v).fst := Iff.rfl
  have hd (j : γ) := (P j).finrank_eq_of_graph U (hP j)
  have ht (j : γ) (a : Y × Y) (h : a ∈ M j ∩ (S ×ˢ S))
      (a' : Y × Y) (h' : a' ∈ M j ∩ (S ×ˢ S)) :
      pairPrefix p L a - pairPrefix p L a' ∈ P j := by
    rw [hP, map_sub]
    unfold U
    rw [pairedEndpoints_pairPrefix, pairedEndpoints_pairPrefix]
    change pointPrefix p L a.2 - pointPrefix p L a'.2 =
      A j (pointPrefix p L a.1 - pointPrefix p L a'.1)
    rw [ha j a h, ha j a' h', map_sub, add_sub_add_right_eq_sub]
  obtain ⟨e,b,he,hb⟩ := CubicalLayout.exists_tangent_frame p M S P hd ht
  have hg (j : γ) (v) : v ∈ (e j).firstSubspace ↔ (U v).snd = A j (U v).fst := by
    rw [he, hP]
  refine ⟨e,b,hg,hb,fun j k =>
    Submodule.norm_starProjection_sub_le_of_graph _ _ U (hg j) (hg k) le_rfl, ?_⟩
  intro j
  exact Submodule.norm_starProjection_sub_le_of_graph _ _ U (hg j)
    (mem_comparisonFrame_iff_graph p j) le_rfl

end PriceEntropy
