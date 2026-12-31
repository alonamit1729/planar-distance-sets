module

public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Replacing a row in a lower triangular complex operator

A functional agreeing with the pivot projection on the corresponding
coordinate subspace can replace the pivot row after composition. A positive
dilation changes the sum of logarithmic diagonal norms by its logarithm.
-/

public section
open Finset
namespace ContinuousLinearMap

variable {m : ℕ}
local notation "E" => (Fin m → ℂ)

/-- Replace row `j` by `C` times the composite with `f`. The two original
bounds imply the new supremum norm bound, and all diagonal entries except
the pivot are unchanged. -/
theorem exists_triangular_update (A : E →L[ℂ] E)
    (hA : ∀ i k, i < k → A (Pi.single k 1) i = 0)
    (hne : ∀ i, A (Pi.single i 1) i ≠ 0) (j : Fin m) (f : E →L[ℂ] ℂ)
    (hf : ∀ x : E, (∀ i, i < j → x i = 0) → f x = x j) {C : ℝ} (hC : 0 < C) :
    ∃ A' : E →L[ℂ] E,
      (∀ i k, i < k → A' (Pi.single k 1) i = 0) ∧
      (∀ i, A' (Pi.single i 1) i ≠ 0) ∧
      (∑ i, Real.log ‖A' (Pi.single i 1) i‖) =
        (∑ i, Real.log ‖A (Pi.single i 1) i‖) + Real.log C ∧
      ∀ x, ‖A x‖ ≤ 1 → C * ‖f (A x)‖ ≤ 1 → ‖A' x‖ ≤ 1 := by
  let row (i : Fin m) : E →L[ℂ] ℂ :=
    if i = j then (C : ℂ) • f.comp A else (proj i).comp A
  let A' : E →L[ℂ] E := pi row
  have hj (x : E) : A' x j = (C : ℂ) * f (A x) := by
    simp [A', row]
  have hother (x : E) (i : Fin m) (hi : i ≠ j) : A' x i = A x i := by
    simp [A', row, hi]
  have hcol (k) (hk : j ≤ k) :
      A' (Pi.single k 1) j = (C : ℂ) * A (Pi.single k 1) j := by
    rw [hj, hf _ (fun i hi => hA i k (hi.trans_le hk))]
  refine ⟨A', ?_, ?_, ?_, ?_⟩
  · intro i k hik
    by_cases hi : i = j
    · subst i
      rw [hcol k hik.le, hA j k hik, mul_zero]
    · rw [hother _ i hi, hA i k hik]
  · intro i
    by_cases hi : i = j
    · subst i
      rw [hcol j le_rfl]
      exact mul_ne_zero (Complex.ofReal_ne_zero.mpr hC.ne') (hne j)
    · rw [hother _ i hi]
      exact hne i
  · rw [← sum_erase_add _ _ (mem_univ j), ← sum_erase_add univ
      (fun i => Real.log ‖A (Pi.single i 1) i‖) (mem_univ j),
      hcol j le_rfl, norm_mul, Complex.norm_real, Real.norm_of_nonneg hC.le,
      Real.log_mul hC.ne' (norm_ne_zero_iff.mpr (hne j)), add_comm (Real.log C), ← add_assoc]
    refine congrArg (· + Real.log C) (congrArg (· + Real.log ‖A (Pi.single j 1) j‖)
      (sum_congr rfl ?_))
    intro i hi
    rw [hother _ i (mem_erase.mp hi).1]
  · intro x hx hfx
    refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i => ?_
    by_cases hi : i = j
    · rw [hi, hj, norm_mul, Complex.norm_real, Real.norm_of_nonneg hC.le]
      exact hfx
    · rw [hother _ i hi]
      exact (norm_le_pi_norm (A x) i).trans hx

/-- A lower triangular complex endomorphism with nonzero diagonal is a
continuous linear equivalence. The proof uses forward substitution. -/
theorem exists_equiv_of_lowerTriangular (A : E →L[ℂ] E)
    (hA : ∀ i k, i < k → A (Pi.single k 1) i = 0)
    (hne : ∀ i, A (Pi.single i 1) i ≠ 0) :
    ∃ T : E ≃L[ℂ] E, ∀ x, T x = A x := by
  have hinj : Function.Injective A.toLinearMap := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    change A x = 0 at hx
    have he : x = ∑ k, x k • (Pi.single k 1 : E) := by
      funext i
      simp [Finset.sum_apply, Pi.smul_apply, Pi.single_apply]
    funext i
    change x i = 0
    induction i using (wellFounded_lt (α := Fin m)).induction with
    | h i ih =>
      have hz : A x i = 0 := by rw [hx, Pi.zero_apply]
      rw [he, map_sum, Finset.sum_apply, sum_eq_single_of_mem i (mem_univ i)] at hz
      · rw [map_smul, Pi.smul_apply, smul_eq_mul] at hz
        exact (mul_eq_zero.mp hz).resolve_right (hne i)
      · intro k _ hki
        rw [map_smul, Pi.smul_apply, smul_eq_mul]
        rcases lt_or_gt_of_ne hki with h | h
        · rw [ih k h, zero_mul]
        · rw [hA i k h, mul_zero]
  exact ⟨(LinearEquiv.ofInjectiveEndo A.toLinearMap hinj).toContinuousLinearEquiv, fun _ => rfl⟩

end ContinuousLinearMap

/-- A composition of maps preserving the descending coordinate flag
also preserves that flag. -/
theorem ContinuousLinearEquiv.lowerTriangular_trans {ι 𝕜 : Type*}
    [Fintype ι] [LinearOrder ι] [NontriviallyNormedField 𝕜]
    (T A : (ι → 𝕜) ≃L[𝕜] (ι → 𝕜))
    (hT : ∀ i j, i < j → T (Pi.single j 1) i = 0)
    (hA : ∀ i j, i < j → A (Pi.single j 1) i = 0) :
    ∀ i j, i < j → (T.trans A) (Pi.single j 1) i = 0 := by
  intro i j hij
  let x := T (Pi.single j 1)
  have he : x = ∑ k, x k • (Pi.single k 1 : ι → 𝕜) := by
    funext k
    simp [Finset.sum_apply, Pi.smul_apply, Pi.single_apply]
  change A x i = 0
  rw [he,map_sum,Finset.sum_apply]
  refine Finset.sum_eq_zero fun k _ => ?_
  rw [map_smul,Pi.smul_apply,smul_eq_mul]
  rcases lt_or_ge i k with h | h
  · rw [hA i k h,mul_zero]
  · rw [show x k = 0 from hT k j (lt_of_le_of_lt h hij),zero_mul]

