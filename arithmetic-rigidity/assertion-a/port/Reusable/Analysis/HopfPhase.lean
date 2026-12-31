module

public import Reusable.Analysis.HopfSphere
import Mathlib.Tactic.FinCases

/-!
# Fibers of the quadratic Hopf coordinates

On both real and complex unit columns of length two, the phase relating
two lifts of one direction is their inner product.
-/

public section

namespace EuclideanGeometry

variable {K : Type*} [RCLike K]
variable {w v : EuclideanSpace K (Fin 2)}

/-- Unit columns with the same Hopf coordinates differ by multiplication
by a scalar of norm one. -/
theorem exists_unit_smul_of_hopfCoords_eq (hw : ‖w‖ = 1) (hv : ‖v‖ = 1)
    (he : hopfCoords w = hopfCoords v) :
    ∃ c : K, ‖c‖ = 1 ∧ v = c • w := by
  have hz : w 0 * v 1 - w 1 * v 0 = 0 := by
    have hd := dist_hopfCoords_sq hw hv
    rw [he, dist_self, zero_pow (by decide : 2 ≠ 0), zero_div] at hd
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hd.symm)
  obtain ⟨i,hi⟩ : ∃ i, w i ≠ 0 := by
    by_contra! h
    have : w = 0 := PiLp.ext fun j => h j
    simp [this] at hw
  have e : v = (v i / w i) • w := by
    refine PiLp.ext fun j => ?_
    rw [PiLp.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff hi]
    have hh := (mul_comm (v 1) (w 0)).trans
      ((sub_eq_zero.mp hz).trans (mul_comm (w 1) (v 0)))
    fin_cases i <;> fin_cases j <;> first | rfl | exact hh | exact hh.symm
  refine ⟨_, ?_, e⟩
  simpa only [norm_smul, hw, mul_one, hv] using (congrArg norm e).symm

/-- The phase relating two unit lifts is computed by the Hermitian inner
product in this order, with conjugation on the first argument. -/
theorem inner_smul_of_hopfCoords_eq (hw : ‖w‖ = 1) (hv : ‖v‖ = 1)
    (he : hopfCoords w = hopfCoords v) :
    inner K w v • w = v := by
  obtain ⟨c, _, rfl⟩ := exists_unit_smul_of_hopfCoords_eq hw hv he
  rw [inner_smul_right, inner_self_eq_norm_sq_to_K, hw, RCLike.ofReal_one,
    one_pow, mul_one]

end EuclideanGeometry
