module

public import Reusable.Analysis.Matrix.GramFactorization
public import Reusable.Probability.IndependentLinearImages
public import Mathlib.Analysis.Matrix.MeasurableSpace
import Mathlib.Tactic.Positivity

/-!
# Dependence of linear images for a matrix density

Any finite law on real or complex two-by-two matrices with a density proportional to
a positive integral inverse power of the shifted Gram determinant has no independent
surjective linear images of complementary positive dimensions.
-/

public section

open Matrix MeasureTheory MeasureTheory.Measure Function Module
open scoped ENNReal

namespace ProbabilityTheory

variable {K E F : Type*} [RCLike K] [MeasurableSpace K] [BorelSpace K]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ E] [Nontrivial E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [MeasurableSpace F] [BorelSpace F]
  [FiniteDimensional ℝ F] [Nontrivial F]

local notation "M" => Matrix (Fin 2) (Fin 2) K

/-- No two surjective real-linear images of complementary positive dimensions are
independent under this law. The density is taken relative to any additive Haar measure. -/
theorem not_indepFun_of_det_one_add_mul_conjTranspose_density
    {μ P : Measure M} [μ.IsAddHaarMeasure] [IsFiniteMeasure P]
    {c : ℝ} (hc : 0 < c) {m : ℕ} (hm : m ≠ 0)
    (hd : P = μ.withDensity fun Z =>
      ENNReal.ofReal (c / RCLike.re (1 + Z * Zᴴ).det ^ m))
    {X : M →ₗ[ℝ] E} {Y : M →ₗ[ℝ] F} (hx : Surjective X) (hy : Surjective Y)
    (hdim : finrank ℝ M = finrank ℝ (E × F)) :
    ¬IndepFun X Y P := by
  intro hi
  let D : M → ℝ := fun Z => RCLike.re (1 + Z * Zᴴ).det
  have hpos (Z : M) : 0 < D Z := by
    simp only [D, det_one_add_mul_conjTranspose_fin_two, RCLike.ofReal_re]
    positivity
  have hcast (Z : M) : (D Z : K) = (1 + Z * Zᴴ).det := by
    simp only [D, det_one_add_mul_conjTranspose_fin_two, RCLike.ofReal_re]
  have hzero : D 0 = 1 := by simp [D]
  have hcont : Continuous D := RCLike.continuous_re.comp
    (continuous_const.add (continuous_id.matrix_mul continuous_id.matrix_conjTranspose)).matrix_det
  have hf : Continuous (fun Z => c / D Z ^ m) :=
    continuous_const.div (hcont.pow m) (fun Z => (pow_pos (hpos Z) m).ne')
  obtain ⟨T, hT, ht, _, hfac⟩ := hi.exists_projection_density_mul hf
    (fun Z => div_pos hc (pow_pos (hpos Z) m)) hd hx hy hdim
  apply (Matrix.eq_zero_or_eq_id_of_det_one_add_mul_conjTranspose T ?_).elim hT ht
  intro Z
  have h := hfac Z
  rw [hzero, one_pow, div_one, div_mul_eq_mul_div, div_mul_div_comm, ← mul_pow] at h
  have hp : D Z ^ m = (D (T Z) * D (Z - T Z)) ^ m := by
    have hcross := (div_eq_div_iff (pow_pos (hpos Z) m).ne'
      (pow_pos (mul_pos (hpos (T Z)) (hpos (Z - T Z))) m).ne').mp h
    exact (mul_left_cancel₀ (mul_ne_zero hc.ne' hc.ne') hcross).symm
  have hdZ := (pow_left_inj₀ (hpos Z).le
    (mul_pos (hpos (T Z)) (hpos (Z - T Z))).le hm).mp hp
  rw [← hcast Z, ← hcast (T Z), ← hcast (Z - T Z), hdZ, RCLike.ofReal_mul]

end ProbabilityTheory
