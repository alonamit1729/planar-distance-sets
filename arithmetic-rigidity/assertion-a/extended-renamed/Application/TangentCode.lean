module

public import Application.TangentFrame
public import Reusable.Analysis.ProjectionNetSum
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith

/-!
# A finite code for the comparison tangent planes

Round the tuple of block projectors in its sup norm. This avoids a
quadratic dependence on the number of blocks and any dependence on
the number of motions. The code is chosen without grid or scale data.
-/

public section
open Finset Module Real
namespace PriceEntropy

set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 120000
set_option maxHeartbeats 2000000

private theorem block_dimension_sq_sum_le (K : ℕ → Type) [∀ n, RCLike (K n)] (r : ℕ) :
    ∑ i : Fin r, (finrank ℝ (WithLp 2 (BlockPair (K i.val)))) ^ 2 ≤ 64 * r := by
  calc
    _ ≤ ∑ _ : Fin r, 8 ^ 2 := by
      refine sum_le_sum fun i _ => Nat.pow_le_pow_left ?_ _
      rw [(WithLp.linearEquiv 2 ℝ (BlockPair (K i.val))).finrank_eq, finrank_prod,
        ← finrank_mul_finrank ℝ (K i.val) (BlockCol (K i.val)), finrank_euclideanSpace_fin]
      have h := RCLike.finrank_le_two (K i.val)
      omega
    _ = _ := by rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_comm]; norm_num

private theorem tangent_code_log_bound {J : ℝ} (hJ : 1 ≤ J) {n r : ℕ}
    (hc : (n : ℝ) ≤ (1 + 4 / exp (-J)) ^ (64 * r)) :
    log (n : ℝ) ≤ 320 * r * J := by
  have hJ' : 0 ≤ J := zero_le_one.trans hJ
  by_cases hn : n = 0
  · rw [hn, Nat.cast_zero, log_zero]
    positivity
  have hbase : 1 + 4 / exp (-J) ≤ 5 * exp J := by
    rw [exp_neg, div_inv_eq_mul]
    linarith only [one_le_exp_iff.mpr hJ']
  have hl : log (5 * exp J) ≤ 5 * J := by
    rw [log_mul (by norm_num) (exp_pos _).ne', log_exp]
    linarith only [log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 5), hJ]
  calc
    _ ≤ log ((5 * exp J) ^ (64 * r)) :=
      log_le_log (by positivity) (hc.trans (pow_le_pow_left₀ (by positivity) hbase _))
    _ = ↑(64 * r : ℕ) * log (5 * exp J) := log_pow _ _
    _ ≤ ↑(64 * r : ℕ) * (5 * J) := mul_le_mul_of_nonneg_left hl (by positivity)
    _ = _ := by push_cast; ring

/-- The comparison planes admit a common motion label of entropy cost at
most `320 r J` nats at operator norm accuracy `exp (-J)`. Empty histories
and empty families are allowed. -/
theorem exists_tangent_code {K : ℕ → Type} [∀ n, RCLike (K n)] {Y γ : Type}
    [Fintype γ] [DecidableEq γ] {Q : ℝ} (p : ∀ n, PointBlock (K n) Y γ Q)
    (r : ℕ) {J : ℝ} (hJ : 1 ≤ J) :
    ∃ side : γ → γ, log ((univ.image side).card : ℝ) ≤ 320 * r * J ∧
      ∀ a b, side a = side b → ‖(comparisonFrame p r a).firstSubspace.starProjection -
        (comparisonFrame p r b).firstSubspace.starProjection‖ ≤ exp (-J) := by
  let E (i : Fin r) := WithLp 2 (BlockPair (K i.val))
  let U (a : γ) (i : Fin r) : Submodule ℝ (E i) :=
    (sliceSplit ((p i.val).unit a)).firstSubspace
  let P (a : γ) := (comparisonFrame p r a).firstSubspace
  have hP (a : γ) (x : Past K r) : x ∈ P a ↔ ∀ i : Fin r, x i ∈ U a i := by
    unfold P
    rw [mem_comparisonFrame_iff]
    refine forall_congr' fun i => ?_
    unfold U
    rw [LinearIsometryEquiv.mem_firstSubspace, sliceSplit_snd]
  obtain ⟨c,hc,hd⟩ := Submodule.exists_piLp_projection_code (E := E) P U hP (exp_pos (-J))
  exact ⟨c, tangent_code_log_bound hJ (hc.trans (pow_le_pow_right₀
    (le_add_of_nonneg_right (by positivity)) (block_dimension_sq_sum_le K r))), hd⟩

end PriceEntropy

