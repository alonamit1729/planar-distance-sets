module

public import Application.GraphFromIncidence
public import Application.SpatialInput
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# High multiplicity spatial incidences in Price §2.6

Use the height as the complex graph variable. This encoding is injective on
both points and lines, so no generic projection or perturbation is needed.
The complex incidence estimate absorbs its point term and mixed term once
every point is sufficiently rich.
-/

public section
open Finset Real
namespace PriceEntropy.ComplexGraphIncidence

/-- The complex graph bound applies to nonhorizontal lines in complex
position and real height, with no plane or regulus restrictions. -/
theorem spatial {B : ℝ} (h : ComplexGraphIncidence B)
    (P : Finset (ℂ × ℝ)) (L : Finset (ℂ × ℂ)) :
    (∑ p ∈ P, (through L p : ℝ)) ≤
      B * (((P.card : ℝ) * L.card) ^ (2 / 3 : ℝ) + P.card + L.card) := by
  let f : ℂ × ℝ → ℂ × ℂ := fun p => ((p.2 : ℂ), p.1)
  have hf : Function.Injective f := by
    intro p q he
    exact Prod.ext (congrArg Prod.snd he) (Complex.ofReal_injective (congrArg Prod.fst he))
  have hi := h (P.image f) (L.image Prod.swap)
  rw [card_image_of_injective _ hf, card_image_of_injective _ Prod.swap_injective,
    sum_image Prod.swap_injective.injOn] at hi
  refine le_trans (le_of_eq ?_) hi
  simp only [through, filter_image, card_image_of_injective _ hf, ← sum_boole]
  rw [sum_comm]
  refine sum_congr rfl fun l _ => sum_congr rfl fun p _ => ?_
  simp only [f, Prod.fst_swap, Prod.snd_swap, mul_comm l.2, add_comm l.1]

private theorem mixed_term {m M : ℝ} (hm : 0 ≤ m) (hM : 0 ≤ M) :
    (m * M) ^ (2 / 3 : ℝ) ≤ M + m * √M := by
  refine le_of_pow_le_pow_left₀ (n := 3) (by decide) (by positivity) ?_
  rw [← Real.rpow_mul_natCast (mul_nonneg hm hM), Nat.cast_ofNat,
    show (2 / 3 : ℝ) * 3 = 2 by norm_num, Real.rpow_two]
  calc
    _ = (m * √M)^2 * M := by rw [mul_pow m (√M), Real.sq_sqrt hM]; ring
    _ ≤ (M + m * √M)^2 * (M + m * √M) :=
      mul_le_mul (pow_le_pow_left₀ (by positivity) (le_add_of_nonneg_left hM) _)
        (le_add_of_nonneg_right (by positivity)) hM (by positivity)
    _ = _ := by ring

/-- At multiplicity at least `4B√M`, the total number of incidences is at
most `4BM`, where `M` is the number of distinct lines. Includes empty families. -/
theorem high {B : ℝ} (h : ComplexGraphIncidence B) (hb : 1 ≤ B)
    (P : Finset (ℂ × ℝ)) (L : Finset (ℂ × ℂ))
    (hr : ∀ p ∈ P, 4 * B * √(L.card : ℝ) ≤ (through L p : ℝ)) :
    (∑ p ∈ P, (through L p : ℝ)) ≤ 4 * B * (L.card : ℝ) := by
  rcases L.eq_empty_or_nonempty with rfl | hL
  · simp [through]
  have hM : 1 ≤ √(L.card : ℝ) := one_le_sqrt.mpr (by exact_mod_cast card_pos.mpr hL)
  have hl := sum_le_sum hr
  rw [sum_const, nsmul_eq_mul] at hl
  have hm := mixed_term (Nat.cast_nonneg P.card) (Nat.cast_nonneg L.card)
  have hp := le_mul_of_one_le_right (Nat.cast_nonneg P.card) hM
  have hb' := zero_le_one.trans hb
  linarith only [hl, h.spatial P L, mul_le_mul_of_nonneg_left hm hb',
    mul_le_mul_of_nonneg_left hp hb']

end PriceEntropy.ComplexGraphIncidence
