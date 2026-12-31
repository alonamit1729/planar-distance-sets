module

public import Application.OffsetEndpoint
public import Application.DirectionIdentification
import Reusable.Analysis.Matrix.GramFactorization
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Gram determinant in normal and tangential coordinates

In the chart used in Price §3.1 the first coordinate is normal and the
second is tangential. Written as a matrix, the frame acts on the left of
the matrix with first row tangent and second row normal. This preserves
both the squared Frobenius norm and the determinant.
-/

@[expose] public section

open MeasureTheory Matrix
open scoped ComplexConjugate

namespace PriceEntropy

variable {K : Type*} [RCLike K]
local notation "V" => EuclideanSpace K (Fin 2)

/-- Squared Frobenius norm in column coordinates. -/
noncomputable def frobSq (y : V × V) : ℝ := ‖y.1‖ ^ 2 + ‖y.2‖ ^ 2

/-- The shifted Gram determinant, expanded in column coordinates. -/
noncomputable def gramWeight (y : V × V) : ℝ :=
  1 + ‖y.1‖ ^ 2 + ‖y.2‖ ^ 2 + ‖y.1 0 * y.2 1 - y.1 1 * y.2 0‖ ^ 2

/-- The positive weight agrees with the determinant in (3.3). -/
theorem gramWeight_eq_det (y : V × V) :
    gramWeight y = RCLike.re (1 + (columnMatrix y)ᴴ * columnMatrix y).det := by
  have h := det_one_add_mul_conjTranspose_fin_two (columnMatrix y)ᴴ
  rw [conjTranspose_conjTranspose, det_conjTranspose] at h
  rw [h, RCLike.ofReal_re, norm_star]
  simp [gramWeight, columnMatrix, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two,
    det_fin_two_of, mul_comm (y.2 0), add_assoc]

/-- The Gram weight is everywhere strictly positive. -/
theorem gramWeight_pos (y : V × V) : 0 < gramWeight y := by
  unfold gramWeight
  positivity

/-- Continuity of the shifted Gram determinant in column coordinates. -/
theorem continuous_gramWeight (K : Type*) [RCLike K] : Continuous (gramWeight (K := K)) := by
  have h (i : Fin 2) : Continuous (fun v : EuclideanSpace K (Fin 2) => v i) :=
    PiLp.continuous_apply 2 _ i
  have hdet : Continuous (fun y : EuclideanSpace K (Fin 2) × EuclideanSpace K (Fin 2) =>
      y.1 0 * y.2 1 - y.1 1 * y.2 0) :=
    (((h 0).comp continuous_fst).mul ((h 1).comp continuous_snd)).sub
      (((h 1).comp continuous_fst).mul ((h 0).comp continuous_snd))
  exact ((continuous_const.add (continuous_fst.norm.pow 2)).add
    (continuous_snd.norm.pow 2)).add (hdet.norm.pow 2)

private theorem frame_sq {u : V} (hu : ‖u‖ = 1) (x y : K) :
    ‖(directionFrame u).toEuclideanLin !₂[x, y]‖ ^ 2 = ‖x‖ ^ 2 + ‖y‖ ^ 2 := by
  have h := EuclideanSpace.norm_sq_eq u
  rw [hu, one_pow, Fin.sum_univ_two] at h
  calc
    _ = (‖u 0‖ ^ 2 + ‖u 1‖ ^ 2) * (‖x‖ ^ 2 + ‖y‖ ^ 2) := by
      simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, directionFrame]
      apply RCLike.ofReal_injective (K := K)
      simp only [RCLike.ofReal_pow,
        ← RCLike.mul_conj, map_add, map_neg, map_mul, starRingEnd_self_apply]
      ring
    _ = _ := by rw [← h, one_mul]

/-- The unit frame preserves the squared Frobenius norm. -/
theorem frobSq_chart {u : V} (hu : ‖u‖ = 1) (s t : V) :
    frobSq (offsetChart u (s, t)) = ‖s‖ ^ 2 + ‖t‖ ^ 2 := by
  change ‖(directionFrame u).toEuclideanLin !₂[t 0, s 0]‖ ^ 2 +
    ‖(directionFrame u).toEuclideanLin !₂[t 1, s 1]‖ ^ 2 = _
  rw [frame_sq hu, frame_sq hu, EuclideanSpace.norm_sq_eq s, EuclideanSpace.norm_sq_eq t,
    Fin.sum_univ_two, Fin.sum_univ_two]
  ring

private theorem det_chart_columns {u : V} (hu : ‖u‖ = 1) (s t : V) :
    let y := offsetChart u (s, t)
    y.1 0 * y.2 1 - y.1 1 * y.2 0 = t 0 * s 1 - t 1 * s 0 := by
  have h := EuclideanSpace.norm_sq_eq u
  rw [hu, one_pow, Fin.sum_univ_two] at h
  have h' : u 0 * conj (u 0) + u 1 * conj (u 1) = 1 := by
    rw [RCLike.mul_conj, RCLike.mul_conj, ← RCLike.ofReal_pow, ← RCLike.ofReal_pow,
      ← RCLike.ofReal_add, ← h, RCLike.ofReal_one]
  dsimp only
  calc
    _ = (u 0 * conj (u 0) + u 1 * conj (u 1)) * (t 0 * s 1 - t 1 * s 0) := by
      simp [offsetChart, leftColumns, directionFrame, transposeColumns]
      ring
    _ = _ := by rw [h', one_mul]

/-- Normal and tangential coordinates give the same shifted Gram determinant. -/
theorem gramWeight_chart {u : V} (hu : ‖u‖ = 1) (s t : V) :
    gramWeight (offsetChart u (s, t)) = 1 + ‖s‖ ^ 2 + ‖t‖ ^ 2 + ‖t 0 * s 1 - t 1 * s 0‖ ^ 2 := by
  have hf := frobSq_chart hu s t
  unfold frobSq at hf
  rw [gramWeight, add_assoc 1, hf, det_chart_columns hu s t, add_assoc 1 (‖s‖ ^ 2)]

end PriceEntropy
