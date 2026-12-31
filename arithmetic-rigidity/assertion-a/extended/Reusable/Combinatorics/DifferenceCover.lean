module

public import Mathlib.Combinatorics.Additive.PluenneckeRuzsa
public import Mathlib.Combinatorics.Additive.RuzsaCovering
import Mathlib.Data.Rat.Cast.Order

/-!
# Translating iterated differences

A difference-doubling estimate controls the number of translates
needed to cover an iterated sum of the difference set.
-/

public section
open scoped Pointwise

namespace Finset

/-- The `m`-fold sum of `X - X` is contained in at most `K^(2*m+1)`
translates of `X - X` whenever `X` is nonempty with difference constant
at most `K`. Here `m • (X - X)` means repeated set addition. -/
theorem exists_cover_iterated_difference {G : Type*} [AddCommGroup G] [DecidableEq G]
    (X : Finset G) {K : ℝ} (hx : X.Nonempty)
    (hk : ((X - X).card : ℝ) ≤ K * (X.card : ℝ)) (m : ℕ) :
    ∃ F : Finset G, (F.card : ℝ) ≤ K ^ (2 * m + 1) ∧ m • (X - X) ⊆ F + (X - X) := by
  have hp : 0 < (X.card : ℝ) := Nat.cast_pos.mpr (card_pos.mpr hx)
  have h : ((m • (X - X) + X).card : ℝ) ≤ K ^ (2 * m + 1) * X.card := by
    rw [nsmul_sub,sub_add_eq_add_sub,← succ_nsmul]
    have hpr := NNRat.cast_mono (K := ℝ)
      (pluennecke_ruzsa_inequality_nsmul_sub_nsmul_sub hx X (m+1) m)
    have hpow (t : ℚ≥0) (n : ℕ) : ((t ^ n : ℚ≥0) : ℝ) = (t : ℝ) ^ n :=
      map_pow (NNRat.castHom ℝ) t n
    simp only [NNRat.cast_natCast, NNRat.cast_mul, hpow, NNRat.cast_div] at hpr
    refine hpr.trans ?_
    rw [show m + 1 + m = 2 * m + 1 by omega]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (div_nonneg (Nat.cast_nonneg _) hp.le)
      ((div_le_iff₀ hp).mpr hk) _) hp.le
  obtain ⟨F,_,hF,hcov⟩ := ruzsa_covering_add hx h
  exact ⟨F,hF,hcov⟩

end Finset

