module

public import Application.RotationBlock
public import Reusable.Analysis.QuarterSimilarity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Compact quotient coordinates in §§8.2–8.3

A witness on the quotient gives one metric change for the entire
real representation. The original scalars, before radial rounding,
parameterize the point block, so the same list can be used in §8.5.
-/

public section

open Real

namespace PriceEntropy

local notation "V" => BlockCol ℝ
local notation "coord" => Complex.orthonormalBasisOneI.repr

namespace PointBlock

variable {Y γ : Type} {Q : ℝ}

/-- The compact block acts isometrically even before imposing any
radial estimate on the multipliers. -/
theorem norm_comparisonMap_compact (p : Y → V) (m : γ → ℂ) (hQ : 1 ≤ Q) (j : γ)
    (v : V) : ‖(compact p m hQ).comparisonMap j v‖ = ‖v‖ := by
  rw [← (coord).symm.norm_map ((compact p m hQ).comparisonMap j v),
    compact, comparisonMap_rotation, norm_mul, Complex.norm_exp_ofReal_mul_I,
    one_mul, (coord).symm.norm_map]

/-- On a nonzero multiplier the rotation in the actual point block
is its radial normalization. -/
theorem comparisonMap_compact_div_norm (p : Y → V) (m : γ → ℂ) (hQ : 1 ≤ Q) (j : γ)
    (hj : m j ≠ 0) (v : V) :
    (coord).symm ((compact p m hQ).comparisonMap j v) =
      (m j / (‖m j‖ : ℂ)) * (coord).symm v := by
  have hd : (‖m j‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hj)
  rw [compact, comparisonMap_rotation]
  congr 1
  rw [eq_div_iff hd, mul_comm, Complex.norm_mul_exp_arg_mul_I]

end PointBlock

private theorem compact_expansion {W : ℝ} (hw : 10000 ≤ W) :
    exp (2 * W ^ 400) / exp (-(2 * W ^ 500)) ≤ exp (W ^ 510) := by
  have h : 1 ≤ W := by linarith only [hw]
  have h₁ : W ^ 400 ≤ W ^ 500 := pow_le_pow_right₀ h (by decide)
  have h₂ : 4 ≤ W ^ 10 := le_trans (by linarith only [hw]) (le_self_pow₀ h (by decide))
  have h₃ : 4 * W ^ 500 ≤ W ^ 510 := by
    rw [show 510 = 10 + 500 from rfl, pow_add]
    exact mul_le_mul_of_nonneg_right h₂ (by positivity)
  rw [← Real.exp_sub, Real.exp_le_exp]
  linarith only [h₁, h₃]

/-- Starting from a possibly ill-conditioned real identification with the
complex plane, a single nonreal witness yields a noncontracting change
bounded by the compact-case allowance. Every other scalar operator on the
quotient differs from its point-block action by at most the radial error,
uniformly in the choice of points, labels and vectors. -/
theorem exists_compact_quotient {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {W : ℝ} (hw : 10000 ≤ W) (e : E ≃ₗ[ℝ] ℂ)
    (N : E →L[ℝ] E) (w : ℂ)
    (hN : ‖N‖ ≤ exp (2 * W ^ 400)) (he : ∀ x, e (N x) = w * e x)
    (hi : exp (-(2 * W ^ 500)) ≤ |w.im|) :
    ∃ S : E ≃ₗ[ℝ] V, (∀ x, ‖x‖ ≤ ‖S x‖ ∧ ‖S x‖ ≤ exp (W ^ 510) * ‖x‖) ∧
      ∀ {Y γ : Type} {Q δ : ℝ} (p : Y → V) (m : γ → ℂ) (hQ : 1 ≤ Q) (j : γ)
        (M : E →L[ℝ] E), (∀ x, e (M x) = m j * e x) → m j ≠ 0 →
        |‖m j‖ - 1| ≤ δ → ∀ x,
        ‖S (M x) - (PointBlock.compact p m hQ).comparisonMap j (S x)‖ ≤ δ * ‖S x‖ := by
  have him := abs_pos.mp ((exp_pos _).trans_le hi)
  obtain ⟨T, hT, ha⟩ := e.exists_controlled_complex_coordinates N w he him
  have hb : ‖N‖ / |w.im| ≤ exp (W ^ 510) :=
    (div_le_div₀ (exp_pos _).le hN (exp_pos _) hi).trans (compact_expansion hw)
  refine ⟨T.toLinearEquiv.trans (coord).toLinearEquiv, fun x => ?_, ?_⟩
  · change ‖x‖ ≤ ‖coord (T x)‖ ∧ ‖coord (T x)‖ ≤ exp (W ^ 510) * ‖x‖
    rw [(coord).norm_map]
    exact ⟨(hT x).1, (hT x).2.trans (mul_le_mul_of_nonneg_right hb (norm_nonneg _))⟩
  · intro Y γ Q δ p m hQ j M hM _ hδ x
    change ‖coord (T (M x)) - (PointBlock.compact p m hQ).comparisonMap j (coord (T x))‖ ≤
      δ * ‖coord (T x)‖
    rw [ha M (m j) hM x, PointBlock.norm_mul_sub_comparisonMap_compact, (coord).norm_map]
    exact mul_le_mul_of_nonneg_right hδ (norm_nonneg _)

end PriceEntropy
