module

public import Application.PackedPrefix

/-!
# Real dimension of a mixed-field history

The two columns contribute at most eight real coordinates per block, uniformly
over the ordering of the real and complex fields.
-/

public section

open Finset

namespace PriceEntropy

set_option synthInstance.maxSize 4096 in
/-- Dimension bound for the Gaussian prediction cost, including the empty history. -/
theorem past_dimension_le (K : ℕ → Type) [∀ n, RCLike (K n)] (n : ℕ) :
    (Module.finrank ℝ (Past K n) : ℝ) ≤ 8 * n := by
  suffices h : Module.finrank ℝ (Past K n) ≤ 8 * n by exact_mod_cast h
  rw [(WithLp.linearEquiv 2 ℝ (∀ i : Fin n, WithLp 2 (BlockPair (K i.val)))).finrank_eq,
    Module.finrank_pi_fintype]
  calc
    _ ≤ ∑ _ : Fin n, 8 := by
      refine sum_le_sum fun i _ => ?_
      rw [(WithLp.linearEquiv 2 ℝ (BlockPair (K i.val))).finrank_eq, Module.finrank_prod,
        ← Module.finrank_mul_finrank ℝ (K i.val) (BlockCol (K i.val)),
        finrank_euclideanSpace_fin]
      have h := RCLike.finrank_le_two (K i.val)
      omega
    _ = _ := by rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_comm]

end PriceEntropy
