module

public import Reusable.Analysis.FiniteCharacteristic
public import Reusable.Analysis.DirichletInterval
import Mathlib.Tactic.Positivity

/-!
# Fourier cancellation for the full array of choices in §8.6

The frequency test only needs one coordinate at one level. Sampling
the full array counts choices with their multiplicities, regardless
of coincidences after the linear transformations.
-/

@[expose] public section

open scoped BigOperators Real

namespace PriceEntropy

/-- Independent integer choices in a symmetric progression at each
level and in each of p copies. -/
abbrev ProgressionArray (κ : Type*) {ι : Type*} (n : ι → ℕ) (p : ℕ) :=
  κ → Fin p → ∀ i, Fin (2 * n i + 1)

variable {ι κ E : Type*} [Fintype ι] [Fintype κ] [AddCommGroup E] [Module ℝ E]

/-- The random sum in §8.6, with D indexed by the set of levels. -/
noncomputable def progressionImage (n : ι → ℕ) (β : ι → E) (D : κ → E →ₗ[ℝ] E) (p : ℕ)
    (a : ProgressionArray κ n p) : E :=
  ∑ j, D j (∑ l, ∑ i, (((a j l i).val : ℝ) - n i) • β i)

variable [DecidableEq ι] [DecidableEq κ]

/-- The unnormalized Fourier estimate for §8.6. Its single-coordinate
test is weaker than the thresholds 10 and 1/4 in the manuscript.
No conditioning bound or injectivity of the progression is needed. -/
theorem norm_progression_sum_le
    (n : ι → ℕ) (β : ι → E) (D : κ → E →ₗ[ℝ] E) (ξ : E →ₗ[ℝ] ℝ)
    (p : ℕ) (j : κ) (i : ι) (hN : 1 / 2 ≤ (n i : ℝ) * |ξ (D j (β i))|)
    (ht : |ξ (D j (β i))| ≤ 1 / 2) :
    ‖∑ a : ProgressionArray κ n p,
      Complex.exp (↑(2 * π * ξ (progressionImage n β D p a)) * Complex.I)‖ ≤
        (Fintype.card (ProgressionArray κ n p) : ℝ) / 2 ^ p := by
  let x (s : ι) (t : Fin (2 * n s + 1)) := ((t.val : ℝ) - n s) • β s
  have h := Complex.norm_expect_exp_sum_copies_le_pow
    (α := fun s => Fin (2 * n s + 1)) x D ξ (2 * π) p j i
  have hs : ‖𝔼 t, Complex.exp (↑(2 * π * ξ (D j (x i t))) * Complex.I)‖ ≤ 1 / 2 := by
    rw [Fintype.expect_eq_sum_div_card,Fintype.card_fin]
    simp only [x,map_smul,smul_eq_mul]
    exact (Complex.norm_average_exp_centered_lt_half hN ht).le
  have h' := h.trans (pow_le_pow_left₀ (norm_nonneg _) hs p)
  change ‖𝔼 a : ProgressionArray κ n p,
    Complex.exp (↑(2 * π * ξ (progressionImage n β D p a)) * Complex.I)‖ ≤ _ at h'
  rw [Fintype.expect_eq_sum_div_card,Complex.norm_div,Complex.norm_natCast,div_pow,one_pow] at h'
  have hc : 0 < (Fintype.card (ProgressionArray κ n p) : ℝ) :=
    Nat.cast_pos.mpr Fintype.card_pos
  rw [div_le_iff₀ hc,div_mul_eq_mul_div,one_mul] at h'
  exact h'

end PriceEntropy

