module

public import Application.RotationBlock
public import Application.ReciprocalRounding

/-!
# Scalar separation after the compact replacement

The rotation selected by the argument has exactly the radial error.
The same gap estimate as for reciprocal blocks now applies directly.
-/

public section

namespace PriceEntropy.PointBlock

local notation "V" => BlockCol ℝ
local notation "coord" => Complex.orthonormalBasisOneI.repr

private theorem norm_sub_phase (z : ℂ) :
    ‖z - Complex.exp ((z.arg : ℂ) * Complex.I)‖ = |‖z‖ - 1| := by
  let w := Complex.exp ((z.arg : ℂ) * Complex.I)
  have he : z - w = (‖z‖ - 1) • w := by
    rw [sub_smul, one_smul, Complex.real_smul, Complex.norm_mul_exp_arg_mul_I]
  rw [he, norm_smul, Real.norm_eq_abs, Complex.norm_exp_ofReal_mul_I, mul_one]

/-- The compact comparison block inherits the scalar separation even
for multipliers whose moduli have to be rounded to one. -/
theorem norm_comparisonMap_compact_rounded {Y γ : Type} {Q G H R : ℝ}
    (x : Y → V) (m : γ → ℂ) (hQ : 1 ≤ Q) (j l : γ)
    (hG : 2 * H ≤ G) (hR : 2 * (G + 3) ≤ R)
    (hj : |‖m j‖ - 1| ≤ Real.exp (-R / 2)) (hl : |‖m l‖ - 1| ≤ Real.exp (-R / 2))
    (hc : Real.exp (-G) ≤ ‖m j - m l‖) (hC : ‖m j - m l‖ ≤ 2 * Real.exp (-(2 * H)))
    (v : V) :
    Real.exp (-G) / 2 * ‖v‖ ≤
      ‖(compact x m hQ).comparisonMap j v - (compact x m hQ).comparisonMap l v‖ ∧
    ‖(compact x m hQ).comparisonMap j v - (compact x m hQ).comparisonMap l v‖ ≤
      3 * Real.exp (-(2 * H)) * ‖v‖ := by
  have hg := rounded_gap hG hR ((norm_sub_phase _).trans_le hj)
    ((norm_sub_phase _).trans_le hl) hc hC
  rw [← (coord).symm.norm_map (_ - _), map_sub, compact, comparisonMap_rotation,
    comparisonMap_rotation, ← sub_mul, norm_mul, (coord).symm.norm_map]
  exact ⟨mul_le_mul_of_nonneg_right hg.1 (norm_nonneg _),
    mul_le_mul_of_nonneg_right hg.2 (norm_nonneg _)⟩

end PriceEntropy.PointBlock
