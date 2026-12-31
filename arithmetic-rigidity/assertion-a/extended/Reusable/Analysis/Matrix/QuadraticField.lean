module

public import Reusable.Analysis.QuarticBound
public import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Tactic.FieldSimp

/-!
# Determinants of matrix fields with affine-quadratic entries

Along a line the field divided by the square of the parameter has
a limit. A nonzero direction of constant quadratic evaluation forces
this leading matrix to be singular when the field is positive semidefinite.
-/

public section

open Function Matrix Filter RCLike Topology
open scoped ComplexOrder

namespace Matrix

variable {E K : Type*} [AddCommGroup E] [Module ℝ E] [RCLike K]
local notation "Mat" => Matrix (Fin 2) (Fin 2) K

private theorem exists_polynomial_eval_line {f : E → ℝ} (hf : f ∈ quadraticAffine E) (z w : E) :
    ∃ p : Polynomial ℝ, ∀ t : ℝ, p.eval t = f (z + t • w) := by
  obtain ⟨a, b, h⟩ := quadratic_on_line hf z w
  open Polynomial in
    refine ⟨C (f z) + C a * X + C b * X ^ 2, fun t => ?_⟩
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
    Polynomial.eval_pow, h]

/-- The real part of the determinant of a two-by-two matrix with real
affine-quadratic entries in both components is polynomial on each line. -/
theorem exists_polynomial_eval_re_det_fin_two {A : E → Mat}
    (hq : ∀ i j, (fun y => re (A y i j)) ∈ quadraticAffine E ∧
      (fun y => im (A y i j)) ∈ quadraticAffine E) (z w : E) :
    ∃ p : Polynomial ℝ, ∀ t : ℝ, p.eval t = re (A (z + t • w)).det := by
  choose f hf using fun i j => exists_polynomial_eval_line (hq i j).1 z w
  choose g hg using fun i j => exists_polynomial_eval_line (hq i j).2 z w
  refine ⟨(f 0 0 * f 1 1 - g 0 0 * g 1 1) - (f 0 1 * f 1 0 - g 0 1 * g 1 0), fun t => ?_⟩
  simp only [det_fin_two, map_sub, RCLike.mul_re, Polynomial.eval_sub, Polynomial.eval_mul, hf, hg]

private theorem exists_tendsto_quadratic_line {f : E → ℝ} (hf : f ∈ quadraticAffine E) (z w : E) :
    ∃ b : ℝ, Tendsto (fun t : ℝ => (t ^ 2)⁻¹ * f (z + t • w)) atTop (𝓝 b) := by
  obtain ⟨a, b, h⟩ := quadratic_on_line hf z w
  have ht : Tendsto (fun t : ℝ => t⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
  have hv : Tendsto (fun t : ℝ => f z * (t⁻¹) ^ 2 + a * t⁻¹ + b) atTop (𝓝 b) := by
    simpa only [zero_pow (by decide : 2 ≠ 0), mul_zero, zero_add] using
      (((tendsto_const_nhds (x := f z)).mul (ht.pow 2)).add
        ((tendsto_const_nhds (x := a)).mul ht)).add (tendsto_const_nhds (x := b))
  refine ⟨b, hv.congr' ?_⟩
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  rw [h]
  field_simp

variable {n : Type*} {A : E → Matrix n n K}

/-- The leading matrix on an affine line is the limit of the field
after rescaling by the inverse square of the parameter. -/
theorem exists_tendsto_smul_quadraticAffine
    (hq : ∀ i j, (fun y => re (A y i j)) ∈ quadraticAffine E ∧
      (fun y => im (A y i j)) ∈ quadraticAffine E) (z w : E) :
    ∃ L : Matrix n n K, Tendsto (fun t : ℝ => (↑((t ^ 2)⁻¹) : K) • A (z + t • w))
      atTop (𝓝 L) := by
  choose f hf using fun i j => exists_tendsto_quadratic_line (hq i j).1 z w
  choose g hg using fun i j => exists_tendsto_quadratic_line (hq i j).2 z w
  refine ⟨Matrix.of fun i j => (f i j : K) + (g i j : K) * I, ?_⟩
  apply tendsto_pi_nhds.mpr
  intro i
  apply tendsto_pi_nhds.mpr
  intro j
  have hr := (RCLike.continuous_ofReal (K := K)).continuousAt.tendsto.comp (hf i j)
  have hi := (RCLike.continuous_ofReal (K := K)).continuousAt.tendsto.comp (hg i j)
  refine (hr.add (hi.mul (tendsto_const_nhds (x := (I : K))))).congr ?_
  intro t
  simp only [Function.comp_apply, ofReal_mul, mul_assoc, ← mul_add, re_add_im]
  rfl

/-- For a semidefinite matrix field with affine-quadratic entries along
a line, a constant quadratic evaluation on a nonzero test vector forces
the coefficient of the maximal possible degree of the determinant to vanish.
The result is stated using the rescaled limit so degree bookkeeping does
not require a choice of matrix coordinates. -/
theorem tendsto_re_det_div_of_const_form [Fintype n] [DecidableEq n]
    (hq : ∀ i j, (fun y => re (A y i j)) ∈ quadraticAffine E ∧
      (fun y => im (A y i j)) ∈ quadraticAffine E) (z w : E)
    (hp : ∀ t : ℝ, (A (z + t • w)).PosSemidef) {u : n → K} (hu : u ≠ 0)
    (he : ∀ t : ℝ, re (star u ⬝ᵥ (A (z + t • w) *ᵥ u)) = re (star u ⬝ᵥ (A z *ᵥ u))) :
    Tendsto (fun t : ℝ => re (A (z + t • w)).det / t ^ (2 * Fintype.card n)) atTop (𝓝 0) := by
  obtain ⟨L, hL⟩ := exists_tendsto_smul_quadraticAffine hq z w
  have hl : L.PosSemidef := by
    apply isClosed_setOfPred_posSemidef.mem_of_tendsto hL
    exact Eventually.of_forall fun t =>
      (hp t).smul (RCLike.ofReal_nonneg.mpr (inv_nonneg.mpr (sq_nonneg t)))
  have huv : re (star u ⬝ᵥ (L *ᵥ u)) = 0 := by
    have hc : Continuous (fun M : Matrix n n K => re (star u ⬝ᵥ (M *ᵥ u))) :=
      RCLike.continuous_re.comp (continuous_const.dotProduct
        (continuous_id.matrix_mulVec continuous_const))
    have heval := (hc.tendsto L).comp hL
    simp only [Function.comp_def, smul_mulVec, dotProduct_smul, smul_eq_mul, re_ofReal_mul, he,
      ← inv_pow] at heval
    have ht : Tendsto (fun t : ℝ => t⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
    apply tendsto_nhds_unique heval
    simpa only [zero_pow (by decide : 2 ≠ 0), zero_mul] using
      (ht.pow 2).mul (tendsto_const_nhds (x := re (star u ⬝ᵥ (A z *ᵥ u))))
  have hs : L.det = 0 := by
    by_contra h
    exact ((hl.posDef_iff_det_ne_zero.mpr h).re_dotProduct_pos hu).ne' huv
  have hd : Continuous (fun M : Matrix n n K => re M.det) :=
    RCLike.continuous_re.comp continuous_id.matrix_det
  have hlim := (hd.tendsto L).comp hL
  simp only [Function.comp_def, det_smul, ← ofReal_pow, re_ofReal_mul, hs, map_zero,
    div_eq_mul_inv, pow_mul, inv_pow] at hlim ⊢
  simpa only [mul_comm] using hlim

end Matrix
