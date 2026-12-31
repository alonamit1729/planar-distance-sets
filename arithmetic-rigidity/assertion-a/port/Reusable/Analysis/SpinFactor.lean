module

public import Reusable.Analysis.SphereBoost
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination

/-!
# A determinant-one realization of the spherical scale factor

In real and complex dimension two, the quadratic Hopf map of a unit vector
is a point on a real sphere. The positive square root of the associated
determinant-one Hermitian form realizes the boost factor as a squared norm.
-/

@[expose] public section

open Real Matrix
open scoped RealInnerProductSpace ComplexConjugate

namespace EuclideanGeometry

variable {K : Type*} [RCLike K]

local notation "V" => EuclideanSpace K (Fin 2)
local notation "E" => WithLp 2 (ℝ × K)

/-- The real or complex Hopf coordinates, homogeneous of degree two. -/
noncomputable def hopfCoords (u : V) : E :=
  WithLp.toLp 2 (‖u 0‖ ^ 2 - ‖u 1‖ ^ 2, (2 : ℝ) • (u 1 * conj (u 0)))

/-- The Hopf coordinates of a unit vector lie on the unit sphere. -/
theorem norm_hopfCoords (u : V) : ‖hopfCoords u‖ = ‖u‖ ^ 2 := by
  refine (sq_eq_sq₀ (norm_nonneg _) (sq_nonneg _)).mp ?_
  rw [WithLp.prod_norm_sq_eq_of_L2, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  change ‖‖u 0‖ ^ 2 - ‖u 1‖ ^ 2‖ ^ 2 + ‖(2 : ℝ) • (u 1 * conj (u 0))‖ ^ 2 =
    (‖u 0‖ ^ 2 + ‖u 1‖ ^ 2) ^ 2
  rw [norm_smul, norm_mul, RCLike.norm_conj, Real.norm_eq_abs, sq_abs, Real.norm_eq_abs,
    abs_of_pos (by norm_num : (0:ℝ) < 2)]
  ring

/-- The Hermitian matrix for the boost, with the positive real normalization. -/
noncomputable def spinFactor (x : E) : Matrix (Fin 2) (Fin 2) K :=
  let a := 1 + √(1 + ‖x‖ ^ 2)
  ((↑(√(2 * a)) : K)⁻¹) • !![↑(a + x.fst), conj x.snd; x.snd, ↑(a - x.fst)]

private lemma spin_diag (x : E) :
    (1 + √(1 + ‖x‖ ^ 2)) ^ 2 - x.fst ^ 2 - ‖x.snd‖ ^ 2 =
      2 * (1 + √(1 + ‖x‖ ^ 2)) := by
  have hx := WithLp.prod_norm_sq_eq_of_L2 x
  rw [Real.norm_eq_abs, sq_abs] at hx
  linarith only [hx, sq_sqrt (show 0 ≤ 1 + ‖x‖ ^ 2 by positivity)]

/-- The spin factor is a special linear matrix. -/
theorem det_spinFactor (x : E) : (spinFactor x).det = 1 := by
  let a := 1 + √(1 + ‖x‖ ^ 2)
  have ha : 0 < a := by unfold a; positivity
  have hdet : (↑(a + x.fst) : K) * ↑(a - x.fst) - conj x.snd * x.snd = ↑(2*a) := by
    rw [RCLike.conj_mul, ← RCLike.ofReal_pow, ← RCLike.ofReal_mul, ← RCLike.ofReal_sub]
    exact congrArg (fun t : ℝ => (t : K)) (by unfold a; linarith only [spin_diag x])
  change (((↑(√(2 * a)) : K)⁻¹) • !![↑(a + x.fst), conj x.snd; x.snd, ↑(a - x.fst)]).det = 1
  rw [Matrix.det_smul, Fintype.card_fin, inv_pow, ← RCLike.ofReal_pow, sq_sqrt (by positivity),
    Matrix.det_fin_two]
  change (↑(2 * a) : K)⁻¹ * (↑(a + x.fst) * ↑(a - x.fst) - conj x.snd * x.snd) = 1
  rw [hdet, inv_mul_cancel₀ (RCLike.ofReal_ne_zero.mpr (by positivity))]

/-- The spin factor equals its conjugate transpose. -/
theorem conjTranspose_spinFactor (x : E) : (spinFactor x)ᴴ = spinFactor x := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [spinFactor, RCLike.star_def]

private theorem real_inner_cross (a b z : K) :
    ⟪b, z * a⟫ = ⟪a, conj z * b⟫ := by
  change RCLike.re (z * a * conj b) = RCLike.re (conj z * b * conj a)
  rw [← RCLike.conj_re (z * a * conj b), map_mul (starRingEnd K), map_mul (starRingEnd K), starRingEnd_self_apply]
  congr 1
  ring

private theorem spin_cross (x : E) (u : V) :
    ⟪x, hopfCoords u⟫ = x.fst * (‖u 0‖ ^ 2 - ‖u 1‖ ^ 2) + 2 * ⟪u 0, conj x.snd * u 1⟫ := by
  rw [WithLp.prod_inner_apply, Real.inner_apply]
  change x.fst * (‖u 0‖ ^ 2 - ‖u 1‖ ^ 2) + ⟪x.snd, (2 : ℝ) • (u 1 * conj (u 0))⟫ = _
  rw [real_inner_smul_right]
  change _ + 2 * RCLike.re (u 1 * conj (u 0) * conj x.snd) =
    _ + 2 * RCLike.re (conj x.snd * u 1 * conj (u 0))
  rw [mul_comm _ (conj x.snd), mul_assoc (conj x.snd)]

private theorem norm_row (a : ℝ) (b c : K) :
    ‖(↑a : K) * b + c‖ ^ 2 = a ^ 2 * ‖b‖ ^ 2 + 2 * a * ⟪b,c⟫ + ‖c‖ ^ 2 := by
  rw [← RCLike.real_smul_eq_coe_mul, norm_add_sq_real, norm_smul, Real.norm_eq_abs,
    mul_pow, sq_abs, real_inner_smul_left]
  ring

private theorem norm_raw (x : E) (u : V) :
    let a := 1 + √(1 + ‖x‖ ^ 2)
    ‖(↑(a + x.fst) : K) * u 0 + conj x.snd * u 1‖ ^ 2 +
    ‖x.snd * u 0 + (↑(a - x.fst) : K) * u 1‖ ^ 2 =
    2 * a * (√(1 + ‖x‖ ^ 2) * ‖u‖ ^ 2 + ⟪x, hopfCoords u⟫) := by
  intro a
  rw [add_comm (x.snd * u 0), norm_row, norm_row, real_inner_cross (u 0) (u 1),
    norm_mul (conj x.snd), RCLike.norm_conj, norm_mul x.snd, spin_cross, EuclideanSpace.norm_sq_eq,
    Fin.sum_univ_two]
  have hx : ‖x.snd‖ ^ 2 = a ^ 2 - x.fst ^ 2 - 2 * a := by
    unfold a
    linarith only [spin_diag x]
  rw [mul_pow, mul_pow, hx]
  unfold a
  ring

/-- Squared norm of the transformed vector in homogeneous Hopf coordinates. -/
theorem norm_spinFactor_sq (x : E) (u : V) :
    ‖(spinFactor x).toEuclideanLin u‖ ^ 2 =
      √(1 + ‖x‖ ^ 2) * ‖u‖ ^ 2 + ⟪x, hopfCoords u⟫ := by
  let a := 1 + √(1 + ‖x‖ ^ 2)
  have ha : 0 < a := by unfold a; positivity
  let A : Matrix (Fin 2) (Fin 2) K := !![↑(a + x.fst), conj x.snd; x.snd, ↑(a - x.fst)]
  have hA : ‖A.toEuclideanLin u‖ ^ 2 =
      2 * a * (√(1 + ‖x‖ ^ 2) * ‖u‖ ^ 2 + ⟪x, hopfCoords u⟫) := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    change ‖(A *ᵥ u.ofLp) 0‖ ^ 2 + ‖(A *ᵥ u.ofLp) 1‖ ^ 2 = _
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    exact norm_raw x u
  change ‖Matrix.toEuclideanLin ((↑(√(2 * a)) : K)⁻¹ • A) u‖ ^ 2 = _
  rw [map_smul, LinearMap.smul_apply, norm_smul, mul_pow, norm_inv, RCLike.norm_ofReal,
    inv_pow, sq_abs, sq_sqrt (by positivity), hA, inv_mul_cancel_left₀ (by positivity)]

/-- On a unit vector the squared stretch agrees with the spherical factor. -/
theorem norm_spinFactor_sq_of_unit (x : E) {u : V} (hu : ‖u‖ = 1) :
    ‖(spinFactor x).toEuclideanLin u‖ ^ 2 = sphereFactor x (hopfCoords u) := by
  rw [norm_spinFactor_sq, hu, one_pow, mul_one, sphereFactor]

/-- Negating the parameter gives the inverse matrix. -/
theorem inv_spinFactor (x : E) : (spinFactor x)⁻¹ = spinFactor (-x) := by
  rw [Matrix.inv_def, det_spinFactor, Ring.inverse_one, one_smul, Matrix.adjugate_fin_two]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [spinFactor, show (-x).fst = -x.fst from rfl, show (-x).snd = -x.snd from rfl,
      sub_eq_add_neg]

/-- The operator norm is bounded by the maximum stretch on the sphere. -/
theorem opNorm_spinFactor_le (x : E) :
    ‖(spinFactor x).toEuclideanLin.toContinuousLinearMap‖ ≤ √(√(1 + ‖x‖ ^ 2) + ‖x‖) := by
  refine ContinuousLinearMap.opNorm_le_bound _ (sqrt_nonneg _) fun u => ?_
  change ‖(spinFactor x).toEuclideanLin u‖ ≤ _
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [norm_spinFactor_sq, mul_pow, sq_sqrt (by positivity), add_mul]
  apply add_le_add_right
  exact (le_abs_self _).trans ((abs_real_inner_le_norm x _).trans_eq (by rw [norm_hopfCoords]))

/-- The inverse satisfies the same bound as the forward map. -/
theorem opNorm_inv_spinFactor_le (x : E) :
    ‖((spinFactor x)⁻¹).toEuclideanLin.toContinuousLinearMap‖ ≤ √(√(1 + ‖x‖ ^ 2) + ‖x‖) := by
  rw [inv_spinFactor]
  simpa only [norm_neg] using opNorm_spinFactor_le (-x)

/-- In particular, multiplying by a unit scalar leaves the Hopf point unchanged. -/
theorem hopfCoords_smul (c : K) (u : V) :
    hopfCoords (c • u) = ‖c‖ ^ 2 • hopfCoords u := by
  apply WithLp.ofLp_injective 2
  apply Prod.ext
  · change ‖c * u 0‖ ^ 2 - ‖c * u 1‖ ^ 2 =
      ‖c‖ ^ 2 * (‖u 0‖ ^ 2 - ‖u 1‖ ^ 2)
    rw [norm_mul, norm_mul, mul_pow, mul_pow, mul_sub]
  · change (2 : ℝ) • (c * u 1 * conj (c * u 0)) =
      ‖c‖ ^ 2 • ((2 : ℝ) • (u 1 * conj (u 0)))
    rw [map_mul (starRingEnd K), RCLike.real_smul_eq_coe_mul, RCLike.real_smul_eq_coe_mul,
      RCLike.real_smul_eq_coe_mul, RCLike.ofReal_pow, ← RCLike.mul_conj]
    ring

private theorem hopf_raw_fst (x : E) (u : V) :
    let a := 1 + √(1 + ‖x‖ ^ 2)
    ‖(↑(a + x.fst) : K) * u 0 + conj x.snd * u 1‖ ^ 2 -
    ‖x.snd * u 0 + (↑(a - x.fst) : K) * u 1‖ ^ 2 =
    2 * a * (‖u 0‖ ^ 2 - ‖u 1‖ ^ 2) + 2 * (a * ‖u‖ ^ 2 + ⟪x, hopfCoords u⟫) * x.fst := by
  intro a
  rw [add_comm (x.snd * u 0), norm_row, norm_row, real_inner_cross (u 0) (u 1),
    norm_mul (conj x.snd), RCLike.norm_conj, norm_mul x.snd, spin_cross, EuclideanSpace.norm_sq_eq,
    Fin.sum_univ_two]
  have hx : ‖x.snd‖ ^ 2 = a ^ 2 - x.fst ^ 2 - 2 * a := by
    unfold a
    linarith only [spin_diag x]
  rw [mul_pow, mul_pow, hx]
  ring

private theorem hopf_raw_snd (x : E) (u : V) :
    let a := 1 + √(1 + ‖x‖ ^ 2)
    (2:ℝ) • ((x.snd * u 0 + (↑(a - x.fst) : K) * u 1) *
      conj ((↑(a + x.fst) : K) * u 0 + conj x.snd * u 1)) =
    (2*a : ℝ) • ((2:ℝ) • (u 1 * conj (u 0))) + (2 * (a * ‖u‖ ^ 2 + ⟪x, hopfCoords u⟫)) • x.snd := by
  intro a
  have hx : (↑a : K)^2 - ↑x.fst ^ 2 - x.snd * conj x.snd = 2 * ↑a := by
    rw [RCLike.mul_conj, ← RCLike.ofReal_pow, ← RCLike.ofReal_pow, ← RCLike.ofReal_pow,
      ← RCLike.ofReal_sub, ← RCLike.ofReal_sub, ← RCLike.ofReal_ofNat, ← RCLike.ofReal_mul]
    exact congrArg (fun y : ℝ => (y : K)) (spin_diag x)
  rw [spin_cross, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two,
    show ⟪u 0, conj x.snd * u 1⟫ = RCLike.re (conj x.snd * u 1 * conj (u 0)) from rfl]
  simp only [RCLike.real_smul_eq_coe_mul, RCLike.ofReal_mul, RCLike.ofReal_add,
    RCLike.ofReal_sub, RCLike.ofReal_pow, RCLike.ofReal_ofNat, ← RCLike.mul_conj,
    RCLike.re_eq_add_conj, map_add (starRingEnd K), map_mul (starRingEnd K),
    starRingEnd_self_apply, RCLike.conj_ofReal]
  linear_combination (2 * u 1 * conj (u 0)) * hx

/-- The spatial transformation law before division by the time coordinate. -/
theorem hopfCoords_spinFactor (x : E) (u : V) :
    hopfCoords ((spinFactor x).toEuclideanLin u) =
      hopfCoords u + (‖u‖^2 + ⟪x,hopfCoords u⟫ / (1 + √(1 + ‖x‖^2))) • x := by
  let a := 1 + √(1 + ‖x‖ ^ 2)
  have ha : 0 < a := by unfold a; positivity
  let A : Matrix (Fin 2) (Fin 2) K := !![↑(a + x.fst), conj x.snd; x.snd, ↑(a - x.fst)]
  have hA : hopfCoords (A.toEuclideanLin u) =
      (2 * a) • hopfCoords u + (2 * (a * ‖u‖ ^ 2 + ⟪x, hopfCoords u⟫)) • x := by
    apply WithLp.ofLp_injective 2
    apply Prod.ext
    · change ‖(A *ᵥ u.ofLp) 0‖ ^ 2 - ‖(A *ᵥ u.ofLp) 1‖ ^ 2 = _
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      exact hopf_raw_fst x u
    · change (2:ℝ) • ((A *ᵥ u.ofLp) 1 * conj ((A *ᵥ u.ofLp) 0)) = _
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      exact hopf_raw_snd x u
  change hopfCoords (Matrix.toEuclideanLin ((↑(√(2 * a)) : K)⁻¹ • A) u) = _
  rw [map_smul, LinearMap.smul_apply, hopfCoords_smul, norm_inv, RCLike.norm_ofReal, inv_pow,
    sq_abs, sq_sqrt (by positivity), hA, smul_add, inv_smul_smul₀ (by positivity), smul_smul]
  congr 2
  change _ = ‖u‖ ^ 2 + ⟪x,hopfCoords u⟫ / a
  field_simp

/-- After normalization of the transformed vector, its Hopf coordinates
are exactly the boosted sphere point. -/
theorem hopfCoords_normalize_spinFactor (x : E) {u : V} (hu : ‖u‖ = 1) :
    let v := (spinFactor x).toEuclideanLin u
    hopfCoords ((↑‖v‖ : K)⁻¹ • v) = sphereBoost x (hopfCoords u) := by
  intro v
  rw [hopfCoords_smul, norm_inv, RCLike.norm_ofReal, inv_pow, sq_abs]
  unfold v
  rw [norm_spinFactor_sq_of_unit x hu, hopfCoords_spinFactor, hu, one_pow, sphereBoost]

end EuclideanGeometry
