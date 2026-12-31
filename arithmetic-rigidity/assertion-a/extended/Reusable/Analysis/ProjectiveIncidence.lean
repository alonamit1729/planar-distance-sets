module

public import Reusable.Analysis.HopfSphere
public import Reusable.Analysis.IncidenceDef
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Rigidity of the homogeneous projective incidence relation in dimension two

For an invertible matrix the incidence relation is injective on projective
directions. For a nonzero singular matrix, only one direction can be killed
and the image of the others is constant. Hopf coordinates allow distinct
unit lifts of a direction over either the real or complex field.
-/

public section

open Matrix

namespace EuclideanGeometry

variable {K : Type*} [RCLike K]
local notation "V" => EuclideanSpace K (Fin 2)
local notation "Mat" => Matrix (Fin 2) (Fin 2) K
variable {L : Matrix (Fin 2) (Fin 2) K} {z z' w w' : EuclideanSpace K (Fin 2)}

private noncomputable def bracket (u v : V) : K := u 0 * v 1 - u 1 * v 0

private theorem bracket_symm {u v : V} (h : bracket u v = 0) : bracket v u = 0 := by
  rw [show bracket v u = -bracket u v by unfold bracket; ring, h, neg_zero]

private theorem bracket_trans {u v x : V} (hv : v ≠ 0) (h : bracket u v = 0)
    (h' : bracket v x = 0) : bracket u x = 0 := by
  by_contra hx
  apply hv
  refine PiLp.ext fun i => ?_
  have e : v i * bracket u x = u i * bracket v x + x i * bracket u v := by
    fin_cases i <;> simp [bracket] <;> ring
  rw [h, h', mul_zero, mul_zero, add_zero] at e
  exact (mul_eq_zero.mp e).resolve_right hx

private theorem apply_coord (A : Mat) (u : V) (i : Fin 2) :
    A.toEuclideanLin u i = A i 0 * u 0 + A i 1 * u 1 := by
  change (A *ᵥ u.ofLp) i = _
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

private theorem bracket_image (A : Mat) (u v : V) :
    bracket (A.toEuclideanLin u) (A.toEuclideanLin v) = A.det * bracket u v := by
  simp only [bracket, apply_coord, det_fin_two]
  ring

private theorem hopfCoords_eq_iff_bracket_eq_zero (hu : ‖z‖ = 1) (hv : ‖w‖ = 1) :
    hopfCoords z = hopfCoords w ↔ bracket z w = 0 := by
  have hd := congrArg (· = 0) (dist_hopfCoords_sq hu hv)
  simpa [bracket, div_eq_zero_iff, sq] using hd

/-- A singular map has a single projective image away from its kernel. -/
theorem hopfCoords_eq_of_det_eq_zero (hd : L.det = 0) (hz : L.toEuclideanLin z ≠ 0)
    (hz' : L.toEuclideanLin z' ≠ 0) (hw : ‖w‖ = 1) (hw' : ‖w'‖ = 1)
    (h : projectiveIncidence L z w) (h' : projectiveIncidence L z' w') :
    hopfCoords w = hopfCoords w' := by
  apply (hopfCoords_eq_iff_bracket_eq_zero hw hw').mpr
  apply bracket_trans hz (bracket_symm h)
  refine bracket_trans hz' ?_ h'
  rw [bracket_image, hd, zero_mul]

/-- Two unit vectors whose images are both incident with a given nonzero
column have identical Hopf coordinates when the matrix is invertible. -/
theorem hopfCoords_eq_of_det_ne_zero (hd : L.det ≠ 0) (hz : ‖z‖ = 1)
    (hz' : ‖z'‖ = 1) (hw : w ≠ 0) (h : projectiveIncidence L z w)
    (h' : projectiveIncidence L z' w) : hopfCoords z = hopfCoords z' := by
  apply (hopfCoords_eq_iff_bracket_eq_zero hz hz').mpr
  have he : bracket (L.toEuclideanLin z) (L.toEuclideanLin z') = 0 :=
    bracket_trans hw h (bracket_symm h')
  rw [bracket_image] at he
  exact (mul_eq_zero.mp he).resolve_left hd

/-- The projective direction of an image determines the initial direction
when the matrix is invertible, even with distinct unit lifts of the image. -/
theorem hopfCoords_eq_of_det_ne_zero_of_hopfCoords (hd : L.det ≠ 0) (hz : ‖z‖ = 1)
    (hz' : ‖z'‖ = 1) (hw : ‖w‖ = 1) (hw' : ‖w'‖ = 1)
    (h : projectiveIncidence L z w) (h' : projectiveIncidence L z' w')
    (he : hopfCoords w = hopfCoords w') : hopfCoords z = hopfCoords z' := by
  have hn : w ≠ 0 := by intro e; simp [e] at hw
  have hn' : w' ≠ 0 := by intro e; simp [e] at hw'
  exact hopfCoords_eq_of_det_ne_zero hd hz hz' hn h
    (bracket_trans hn' h' (bracket_symm ((hopfCoords_eq_iff_bracket_eq_zero hw hw').mp he)))

/-- A nonzero two-by-two matrix annihilates at most one projective direction. -/
theorem hopfCoords_eq_of_ker (hL : L ≠ 0) (hz : ‖z‖ = 1) (hz' : ‖z'‖ = 1)
    (h : L.toEuclideanLin z = 0) (h' : L.toEuclideanLin z' = 0) :
    hopfCoords z = hopfCoords z' := by
  apply (hopfCoords_eq_iff_bracket_eq_zero hz hz').mpr
  by_contra he
  apply hL
  ext i j
  have hi : L i 0 * z 0 + L i 1 * z 1 = 0 := by rw [← apply_coord, h]; rfl
  have hi' : L i 0 * z' 0 + L i 1 * z' 1 = 0 := by rw [← apply_coord, h']; rfl
  suffices e : L i j * bracket z z' = 0 from (mul_eq_zero.mp e).resolve_right he
  fin_cases j
  · calc
      _ = (L i 0 * z 0 + L i 1 * z 1) * z' 1 - (L i 0 * z' 0 + L i 1 * z' 1) * z 1 := by
        simp [bracket]; ring
      _ = 0 := by rw [hi, hi']; simp
  · calc
      _ = (L i 0 * z' 0 + L i 1 * z' 1) * z 0 - (L i 0 * z 0 + L i 1 * z 1) * z' 0 := by
        simp [bracket]; ring
      _ = 0 := by rw [hi, hi']; simp

end EuclideanGeometry
