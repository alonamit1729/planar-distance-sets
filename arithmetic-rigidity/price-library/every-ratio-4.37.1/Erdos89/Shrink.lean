module

public import Mathlib

@[expose] public section

/-!
# Volume-preserving changes of coordinates

A rank one contraction decreases the logarithmic potential of an
overrepresented direction. Rescaling restores the determinant.
-/

noncomputable section
open Finset
open scoped Classical ComplexConjugate InnerProductSpace

namespace Erdos89.Beck

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [FiniteDimensional ℂ V]

theorem det_update (x : V) (f : V →ₗ[ℂ] ℂ) :
    LinearMap.det (LinearMap.id + f.smulRight x) = 1 + f x := by
  let b := Module.finBasis ℂ V
  let u := fun i => b.repr x i
  let v := fun i => f (b i)
  have he : LinearMap.toMatrix b b (f.smulRight x) =
      Matrix.replicateCol Unit u * Matrix.replicateRow Unit v := by
    ext i j
    simp [u,v,LinearMap.toMatrix_apply,Matrix.mul_apply,mul_comm]
  have h : v ⬝ᵥ u = f x := by
    have h' := congrArg f (b.sum_repr x)
    rw [map_sum] at h'
    simpa [v,u,dotProduct,mul_comm] using h'
  rw [← LinearMap.det_toMatrix b,map_add,LinearMap.toMatrix_id,he,
    Matrix.det_one_add_replicateCol_mul_replicateRow,h]

def shrink (x : V) : V →ₗ[ℂ] V := LinearMap.id +
  (innerₛₗ ℂ x).smulRight ((-1/2 : ℂ) • x)

theorem det_shrink {x : V} (hx : ‖x‖ = 1) :
    LinearMap.det (shrink x) = 1/2 := by
  rw [shrink,det_update,map_smul,smul_eq_mul]
  change 1 + -1 / 2 * inner ℂ x x = (1:ℂ) / 2
  rw [inner_self_eq_norm_sq_to_K,hx]
  norm_num

omit [FiniteDimensional ℂ V] in
theorem shrink_norm {x : V} (hx : ‖x‖ = 1) (y : V) :
    ‖shrink x y‖^2 = ‖y‖^2 - 3/4 * ‖inner ℂ x y‖^2 := by
  have he : shrink x y = y - (inner ℂ x y / 2) • x := by
    change y + inner ℂ x y • ((-1/2:ℂ) • x) = _
    rw [smul_smul,sub_eq_add_neg,← neg_smul,show inner ℂ x y * (-1/2) =
      -(inner ℂ x y/2) by ring]
  rw [he,norm_sub_sq (𝕜:=ℂ),inner_smul_right,← inner_conj_symm y x,norm_smul,hx,mul_one,
    div_mul_eq_mul_div,RCLike.mul_conj,norm_div]
  simp [← Complex.ofReal_pow]
  ring

def rescale (d : ℕ) : ℝ := 2 ^ ((d:ℝ)⁻¹)

theorem rescale_one (d : ℕ) : 1 ≤ rescale d :=
  Real.one_le_rpow (by norm_num) (by positivity)

def step (x : V) : V →ₗ[ℂ] V := (rescale (Module.finrank ℂ V) : ℂ) • shrink x

theorem step_det {x : V} (hx : ‖x‖ = 1) (hd : 0 < Module.finrank ℂ V) :
    LinearMap.det (step x) = 1 := by
  rw [step,LinearMap.det_smul,det_shrink hx,← Complex.ofReal_pow,rescale,
    Real.rpow_inv_natCast_pow (by norm_num) hd.ne']
  norm_num

def direction (y : V) := ((‖y‖:ℂ)⁻¹) • y

omit [FiniteDimensional ℂ V] in
theorem norm_direction {y : V} (hy : 1 ≤ ‖y‖) : ‖direction y‖ = 1 := by
  rw [direction,norm_smul,norm_inv,Complex.norm_real,Real.norm_of_nonneg (norm_nonneg _),
    inv_mul_cancel₀ (one_pos.trans_le hy).ne']

def cost (y : V) := Real.log (1 + ‖y‖^2)

omit [FiniteDimensional ℂ V] [InnerProductSpace ℂ V] in
theorem cost_nonneg (y : V) : 0 ≤ cost y :=
  Real.log_nonneg (le_add_of_nonneg_right (sq_nonneg _))

omit [FiniteDimensional ℂ V] in
theorem shrink_cost {x : V} (hx : ‖x‖ = 1) (y : V) :
    cost (shrink x y) - cost y ≤
      -(if 1 ≤ ‖y‖ then ‖inner ℂ x (direction y)‖^2 else 0)/4 := by
  unfold cost
  rw [← Real.log_div (by positivity) (by positivity)]
  apply (Real.log_le_sub_one_of_pos (by positivity)).trans
  rw [shrink_norm hx,sub_le_iff_le_add,div_le_iff₀ (by positivity)]
  split
  · rename_i hy
    have hy' := one_pos.trans_le hy
    rw [direction,inner_smul_right,norm_mul,norm_inv,Complex.norm_real,
      Real.norm_of_nonneg (norm_nonneg _)]
    field_simp
    nlinarith only [sq_nonneg ‖inner ℂ x y‖,
      mul_nonneg (show 0 ≤ ‖y‖^2-1 by nlinarith) (sq_nonneg ‖inner ℂ x y‖)]
  · linarith [sq_nonneg ‖inner ℂ x y‖]

omit [FiniteDimensional ℂ V] in
theorem step_cost {x : V} (hx : ‖x‖ = 1) (y : V) :
    cost (step x y) - cost y ≤ 2 / (Module.finrank ℂ V:ℝ) -
      (if 1 ≤ ‖y‖ then ‖inner ℂ x (direction y)‖^2 else 0)/4 := by
  let d := Module.finrank ℂ V
  have r := rescale_one d
  have hr := one_pos.trans_le r
  have hh : cost (step x y) ≤ 2/(d:ℝ) + cost (shrink x y) := by
    have h₁ : 1 + ‖step x y‖^2 ≤ (rescale d)^2 * (1 + ‖shrink x y‖^2) := by
      rw [step,LinearMap.smul_apply,norm_smul,Complex.norm_real,Real.norm_of_nonneg hr.le,
        mul_pow]
      nlinarith
    unfold cost
    apply (Real.log_le_log (by positivity) h₁).trans
    rw [Real.log_mul (by positivity) (by positivity),Real.log_pow,rescale,
      Real.log_rpow (by norm_num)]
    apply add_le_add _ le_rfl
    push_cast
    rw [div_eq_mul_inv]
    nlinarith [Real.log_two_lt_d9,inv_nonneg.mpr (Nat.cast_nonneg (α:=ℝ) d)]
  unfold d at hh
  linarith only [hh,shrink_cost hx y]

end Erdos89.Beck
