module

public import Application.ProjectiveChange
public import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Topology.Instances.Matrix

/-!
# Factoring the squared projective Jacobian through the Gram matrix

This is the weight used in the conditional pair identity in §3.5.
The formula and joint measurability hold even at singular matrices,
with the convention that inversion sends zero to zero.
-/

@[expose] public section

open MeasureTheory Metric Matrix
open scoped ComplexOrder

namespace PriceEntropy

variable {K : Type*} [RCLike K]
local notation "V" => EuclideanSpace K (Fin 2)
local notation "E" => WithLp 2 (ℝ × K)
local notation "Z" => (sphere (0 : E) 1)
local notation "S" => hopfSection K
local notation "Mat" => Matrix (Fin 2) (Fin 2) K
local notation "β" => Module.finrank ℝ K

/-- The inverse power of the form evaluated on a unit representative. -/
noncomputable def gramJacSq (G : Mat) (z : Z) : ℝ :=
  (RCLike.re (inner K (S z).val (G.toEuclideanLin (S z).val)) ^ (2 * β))⁻¹

/-- The weight in the dot-product convention of the conditional form identity. -/
theorem gramJacSq_eq_dotProduct (G : Mat) (z : Z) :
    gramJacSq G z =
    (RCLike.re (star (S z).val.ofLp ⬝ᵥ (G *ᵥ (S z).val.ofLp)) ^ (2 * β))⁻¹ := by
  rw [gramJacSq, EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
  rfl

/-- The Gram matrix retains the squared Jacobian without any choice of a
matrix square root. -/
theorem gramJacSq_eq (B : Mat) (z : Z) :
    gramJacSq (Bᴴ * B) z = projectiveJac B z ^ 2 := by
  have he : (Bᴴ * B).toEuclideanLin (S z).val =
      Bᴴ.toEuclideanLin (B.toEuclideanLin (S z).val) := by
    apply WithLp.ofLp_injective 2
    exact (mulVec_mulVec (S z).val.ofLp Bᴴ B).symm
  rw [gramJacSq, he, toEuclideanLin_conjTranspose_eq_adjoint,
    LinearMap.adjoint_inner_right, inner_self_eq_norm_sq, projectiveJac, inv_pow,
    ← pow_mul, ← pow_mul, Nat.mul_comm 2 (2 * β)]

/-- The Gram matrix of a determinant-one matrix has determinant one. -/
theorem gram_det {B : Mat} (hB : B.det = 1) : (Bᴴ * B).det = 1 := by
  rw [det_mul, det_conjTranspose, hB, star_one, one_mul]

/-- Positive definiteness needed for the conditional form identity. -/
theorem gram_posDef {B : Mat} (hB : B.det = 1) : (Bᴴ * B).PosDef :=
  (posSemidef_conjTranspose_mul_self B).posDef_iff_det_ne_zero.mpr
    ((gram_det hB).trans_ne one_ne_zero)

variable {Ω : Type*} [MeasurableSpace Ω]
local notation "D" => Fin 2 → Fin 2 → K

/-- Taking the Gram matrix preserves entrywise measurability. -/
theorem measurable_gram {G : Ω → Mat} (hm : Measurable (fun t => Matrix.of.symm (G t))) :
    Measurable (fun t => Matrix.of.symm ((G t)ᴴ * G t)) := by
  have hc : Continuous (fun a : D => Matrix.of a) := continuous_id
  have hd : Continuous (fun a : D => Matrix.of.symm ((Matrix.of a)ᴴ * Matrix.of a)) :=
    hc.matrix_conjTranspose.matrix_mul hc
  exact hd.measurable.comp hm

/-- Joint measurability for the weight on random forms and directions. -/
theorem measurable_gramJacSq {G : Ω → Mat} {z : Ω → Z}
    (hm : Measurable (fun t => Matrix.of.symm (G t))) (hz : Measurable z) :
    Measurable (fun t => gramJacSq (G t) (z t)) := by
  have hv : Measurable (fun t => (S (z t)).val) :=
    measurable_subtype_coe.comp ((measurable_hopfSection K).comp hz)
  have hi : Continuous (fun x : V × V => RCLike.re (inner K x.1 x.2)) :=
    RCLike.continuous_re.comp (continuous_fst.inner continuous_snd)
  exact ((hi.measurable.comp (hv.prodMk (measurable_section_action hm hz))).pow_const _).inv

end PriceEntropy
