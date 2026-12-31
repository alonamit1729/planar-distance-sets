module

public import Application.UniformSegments
public import Mathlib.Algebra.Algebra.Equiv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Lifting separated planar motions in the box argument

Each motion label comes from a comparison, so its slope and translation
are rational expressions in the point coordinates. At any embedding we
can bound the slope from above using the source segment alone. Applying
the same bound after the field automorphism bounds the reciprocal.
-/

public section

open Finset Real

namespace PriceEntropy

/-- A comparison set with separated segments induces field-valued motions
on the full sets of matches. The log-norm bound is simultaneous at all
embeddings, with no invariance assumption on the box radii. -/
theorem box_motions {K Y : Type*} [Field K] [Algebra ℚ K] [Fintype Y] [DecidableEq Y]
    (ι : K →ₐ[ℚ] ℂ) (τ : K ≃ₐ[ℚ] K) (hτ : ∀ a, ι (τ a) = star (ι a))
    (x : Y → ℂ) (z : Y → K) (hx : Function.Injective x) (he : ∀ i, x i = ι (z i))
    (ρ : (K →ₐ[ℚ] ℂ) → ℝ) (hρ : ∀ σ, 0 < ρ σ)
    (hpt : ∀ i, ∀ σ : K →ₐ[ℚ] ℂ, ‖σ (z i)‖ ≤ ρ σ)
    {q : ℝ} (hq : 4 ≤ q) (s : Finset ((Y × Y) × (Y × Y))) (hs : s ⊆ allComparisons x)
    (hsep : ∀ p ∈ s, ∀ σ : K →ₐ[ℚ] ℂ,
      exp (-(q ^ 3)) * ρ σ / 2 < ‖σ (z p.1.1) - σ (z p.2.1)‖ ∧
      exp (-(q ^ 3)) * ρ σ / 2 < ‖σ (z p.1.2) - σ (z p.2.2)‖) :
    ∃ a b : ↥(motionLabels x s) → K,
      (∀ j, a j ≠ 0 ∧ τ (a j) = (a j)⁻¹) ∧
      (∀ j, ∀ σ : K →ₐ[ℚ] ℂ, |log ‖σ (a j)‖| ≤ 2 * q ^ 3) ∧
      (∀ j, ∀ v ∈ allMatches x j, z v.2 = a j * z v.1 + b j) := by
  classical
  have hi : Function.Injective ι := ι.injective
  choose t ht htj using fun j : ↥(motionLabels x s) => mem_image.mp j.property
  let a (j : ↥(motionLabels x s)) :=
    (z (t j).2.2 - z (t j).1.2) / (z (t j).2.1 - z (t j).1.1)
  let b (j : ↥(motionLabels x s)) := z (t j).1.2 - a j * z (t j).1.1
  have hab (j) : (ι (a j), ι (b j)) = j.val := by
    rw [← htj j]
    simp only [directMotion, he, b, a, map_sub, map_div₀, map_mul]
  have hu (j) : ‖ι (a j)‖ = 1 := by
    have hu' := (directMotion_spec hx ((mem_allComparisons hx).mp (hs (ht j)))).1
    rw [htj j, ← hab j] at hu'
    exact hu'
  have hrot (j) : a j ≠ 0 ∧ τ (a j) = (a j)⁻¹ := by
    constructor
    · intro hz
      have heq := hu j
      rw [hz, map_zero, norm_zero] at heq
      exact zero_ne_one heq
    · apply hi
      rw [hτ, map_inv₀, Complex.star_def, Complex.inv_eq_conj (hu j)]
  refine ⟨a, b, hrot, ?_, ?_⟩
  · have heq : 4 ≤ exp (q ^ 3) := by
      linarith only [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 4) hq 3, add_one_le_exp (q ^ 3)]
    have upper (j) (σ : K →ₐ[ℚ] ℂ) : log ‖σ (a j)‖ ≤ 2 * q ^ 3 := by
      have hinj : Function.Injective σ := σ.injective
      have hn : σ (a j) ≠ 0 := (hinj.ne (hrot j).1).trans_eq (map_zero σ)
      apply (log_le_iff_le_exp (norm_pos_iff.mpr hn)).mpr
      have hr := hρ σ
      have hd := (hsep (t j) (ht j) σ).1
      rw [norm_sub_rev] at hd
      unfold a
      rw [map_div₀, map_sub, map_sub, norm_div]
      apply (div_le_iff₀ ((by positivity : 0 < exp (-(q ^ 3)) * ρ σ / 2).trans hd)).mpr
      calc
        _ ≤ ρ σ + ρ σ := (norm_sub_le _ _).trans (add_le_add (hpt _ σ) (hpt _ σ))
        _ ≤ exp (q ^ 3) * ρ σ / 2 := by
          linarith only [mul_le_mul_of_nonneg_right heq hr.le]
        _ = exp (2 * q ^ 3) * (exp (-(q ^ 3)) * ρ σ / 2) := by
          rw [← mul_div_assoc, ← mul_assoc, ← exp_add, show 2 * q ^ 3 + -(q ^ 3) = q ^ 3 by ring]
        _ ≤ _ := mul_le_mul_of_nonneg_left hd.le (exp_pos _).le
    intro j σ
    refine abs_le'.mpr ⟨upper j σ, ?_⟩
    have hl := upper j (σ.comp τ.toAlgHom)
    rw [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, (hrot j).2, map_inv₀, norm_inv, log_inv] at hl
    exact hl
  · intro j v hv
    have hm := mem_directMatches.mp hv
    apply hi
    rw [map_add, map_mul, ← he, ← he]
    rw [← hab j] at hm
    exact hm.symm

end PriceEntropy
