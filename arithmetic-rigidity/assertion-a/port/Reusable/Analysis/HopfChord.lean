module

public import Reusable.Analysis.SpinFactor
import Mathlib.Tactic.Ring

/-!
# Chordal distance in quadratic Hopf coordinates

The squared determinant of a pair of vectors is the homogeneous form
of the squared half-chord between their Hopf images. Both real and
complex cases use the same calculation.
-/

public section

open scoped RealInnerProductSpace ComplexConjugate

namespace EuclideanGeometry

variable {K : Type*} [RCLike K]

local notation "V" => EuclideanSpace K (Fin 2)

/-- The ambient real dimension of the Hopf sphere. -/
theorem finrank_hopf (K : Type*) [RCLike K] :
    Module.finrank ℝ (WithLp 2 (ℝ × K)) = Module.finrank ℝ K + 1 := by
  rw [(WithLp.linearEquiv 2 ℝ (ℝ × K)).finrank_eq, Module.finrank_prod,
    Module.finrank_self, add_comm]

private theorem hopf_cross (a b c d : K) :
    ⟪b * conj a, d * conj c⟫ = ⟪a * d, b * c⟫ := by
  rw [real_inner_comm (b * c) (a * d)]
  change RCLike.re (d * conj c * conj (b * conj a)) =
    RCLike.re (a * d * conj (b * c))
  rw [map_mul (starRingEnd K), starRingEnd_self_apply, map_mul (starRingEnd K)]
  congr 1
  ring

/-- The homogeneous determinant identity for two arbitrary vectors. -/
theorem hopf_chord_homogeneous (u v : V) :
    (‖u‖^2 * ‖v‖^2 - ⟪hopfCoords u, hopfCoords v⟫) / 2 =
      ‖u 0 * v 1 - u 1 * v 0‖^2 := by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two,
    Fin.sum_univ_two, WithLp.prod_inner_apply, Real.inner_apply]
  change ((‖u 0‖^2 + ‖u 1‖^2) * (‖v 0‖^2 + ‖v 1‖^2) -
    ((‖u 0‖^2 - ‖u 1‖^2) * (‖v 0‖^2 - ‖v 1‖^2) +
    ⟪(2 : ℝ) • (u 1 * conj (u 0)), (2 : ℝ) • (v 1 * conj (v 0))⟫)) / 2 = _
  rw [real_inner_smul_left, real_inner_smul_right, hopf_cross, norm_sub_sq_real,
    norm_mul, norm_mul]
  ring

/-- For unit vectors, the squared half-chord in Hopf coordinates equals the
squared norm of the determinant. -/
theorem hopf_chord {u v : V} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    (1 - ⟪hopfCoords u, hopfCoords v⟫) / 2 = ‖u 0 * v 1 - u 1 * v 0‖^2 := by
  simpa only [hu,hv,one_pow,one_mul] using hopf_chord_homogeneous u v

end EuclideanGeometry
