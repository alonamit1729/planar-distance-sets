module

public import Application.ColoredProgression
public import Reusable.Combinatorics.PopularProgression
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-!
# A box in the terminal grid without a covering progression theorem

Only doubling and the projection obstruction are needed. The generator
bound is calibrated to the shorter contraction scale.
-/

public section
open Finset Real WithLp
open scoped Pointwise RealInnerProductSpace

namespace PriceEntropy
variable {d : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin d)

private theorem color_budget {D Q b : ℝ} (hQ : 100 ≤ Q) (hd : D ≤ 40 * Q^2)
    (hd₀ : 1 ≤ D) (hb : 1 ≤ b) (hbc : b ≤ Q^320+1) :
    100000 * D^2 * b^3 * (Q^100 + log (2*D*b))^2 ≤ Q^4000 := by
  have hq : 1 ≤ Q := by linarith only [hQ]
  have hbp := zero_lt_one.trans_le hb
  have hdp := zero_lt_one.trans_le hd₀
  have h₁ : D ≤ Q^3 := hd.trans (by
    rw [pow_succ' Q 2]
    exact mul_le_mul_of_nonneg_right (by linarith only [hQ]) (sq_nonneg _))
  have h₂ : b ≤ Q^321 := by
    rw [pow_succ' Q 320]
    linarith only [hbc, one_le_pow₀ hq (n := 320),mul_le_mul_of_nonneg_right hQ
      (pow_nonneg (zero_le_one.trans hq) 320)]
  have h₃ : 0 ≤ log (2*D*b) := log_nonneg (one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (by norm_num) hd₀) hb)
  have h₄ : Q^100 + log (2*D*b) ≤ Q^325 := by
    have h : D * b ≤ Q^324 := by
      simpa only [← pow_add] using mul_le_mul h₁ h₂ hbp.le (by positivity)
    rw [pow_succ' Q 324]
    linarith only [h,show 0 ≤ Q^324 by positivity,log_le_self (by positivity : 0 ≤ 2*D*b),
      pow_le_pow_right₀ hq (by decide : 100 ≤ 324),
      mul_le_mul_of_nonneg_right hQ (by positivity : 0 ≤ Q^324)]
  have h₅ : 100000 ≤ Q^3 := (by norm_num : (100000 : ℝ) ≤ 100^3).trans
    (pow_le_pow_left₀ (by norm_num) hQ _)
  calc
    _ ≤ Q^3 * (Q^3)^2 * (Q^321)^3 * (Q^325)^2 := by
      gcongr
    _ = Q^1622 := by ring
    _ ≤ _ := pow_le_pow_right₀ hq (by decide)

private theorem power_length {Q : ℝ} (hQ : 100 ≤ Q) (hd : (d:ℝ) ≤ 40 * Q^2) :
    d ≤ ⌈exp (Q^315)⌉₊ ∧ ⌈exp (Q^315)⌉₊ < 2^⌈Q^320⌉₊ := by
  have hq : 1 ≤ Q := by linarith only [hQ]
  have hq' := zero_lt_one.trans_le hq
  constructor
  · apply Nat.cast_le (α := ℝ) |>.mp
    refine le_trans ?_ (Nat.le_ceil _)
    have h : 40 * Q^2 ≤ Q^3 := by
      rw [pow_succ' Q 2]
      exact mul_le_mul_of_nonneg_right (by linarith only [hQ]) (sq_nonneg _)
    linarith only [h,hd, add_one_le_exp (Q^315),pow_le_pow_right₀ hq (by decide : 3 ≤ 315)]
  let b := ⌈Q^320⌉₊
  have he : exp (1/2) ≤ 2 := by
    have hh := add_one_le_exp (-(1/2))
    rw [exp_neg] at hh
    exact (le_inv_comm₀ (by norm_num) (exp_pos _)).mp hh |>.trans (by norm_num)
  have hb : Q^315 + 1 ≤ (b:ℝ) * (1/2) := by
    have h : 100 * Q^315 ≤ Q^316 := by
      rw [pow_succ' Q 315]
      exact mul_le_mul_of_nonneg_right hQ (by positivity)
    linarith only [h, pow_le_pow_right₀ hq (by decide : 316 ≤ 320),
      show Q^320 ≤ (b:ℝ) from Nat.le_ceil _, one_le_pow₀ hq (n := 315)]
  apply Nat.cast_lt (α := ℝ) |>.mp
  rw [Nat.cast_pow,Nat.cast_ofNat]
  calc
    _ < exp (Q^315) + 1 := Nat.ceil_lt_add_one (exp_pos _).le
    _ ≤ exp (Q^315 + 1) := by
      rw [exp_add]
      linarith only [one_le_exp (by positivity : 0 ≤ Q^315),
        mul_le_mul_of_nonneg_left (add_one_le_exp 1) (exp_pos (Q^315)).le]
    _ ≤ exp ((b:ℝ) * (1/2)) := exp_le_exp.mpr hb
    _ ≤ (2:ℝ)^b := by rw [exp_nat_mul]; exact pow_le_pow_left₀ (exp_pos _).le he b

/-- Derive the terminal box from small differences and nonconcentration
of projections of the original points. This step uses neither a covering
progression nor an external additive theorem. -/
theorem exists_grid_box (Z : Finset V) (o : V) {Q T : ℝ}
    (hd₀ : 0 < d) (hd : (d:ℝ) ≤ 40 * Q^2) (hn : Z.Nonempty)
    (hQ : 100 ≤ Q) (h : d + Q^5100 ≤ T) (hT : 8 ≤ T)
    (hz : ∀ v ∈ Z, ‖v‖ ≤ exp (T/2))
    (hX : ∀ v : V, ‖v‖ = 1 → ∀ S : Finset ℝ, (S.card : ℝ) ≤ exp (Q ^ 4000) →
      ∃ x ∈ Z, ∀ t ∈ S, exp (-(Q ^ 5000))/2 < |⟪v, x⟫ - t|) :
    let X := Z.image (fun v : V => gridIndex o (exp (-T)) v)
    let C := thickGrid X T
    ((X-X).card : ℝ) ≤ exp (Q^100/100) * X.card →
    ∃ N : ℕ, exp (Q^315) ≤ (N:ℝ) ∧
    ∃ β : Fin d → V, LinearIndependent ℝ β ∧
      (∀ i, (N : ℝ) * ‖β i‖ ≤ exp T) ∧
      (∀ u : V, ‖u‖ ≠ 0 → ∃ i, exp (-(Q ^ 5100)) * ‖u‖ ≤ (N : ℝ) * |⟪u, β i⟫|) ∧
      (∀ e : Fin d → ℤ, (∀ i, |e i| ≤ (N : ℤ)) → ∑ i, (e i : ℝ) • β i ∈ C + C) := by
  intro X C hk
  have hq : 1 ≤ Q := by linarith only [hQ]
  let b := ⌈Q^320⌉₊
  have hb : 0 < b := Nat.ceil_pos.mpr (by positivity)
  have hk' := hk.trans (mul_le_mul_of_nonneg_right
    (exp_le_exp.mpr (by linarith only [show 0 ≤ Q^100 by positivity] : Q^100/100 ≤ Q^100))
      (Nat.cast_nonneg _))
  obtain ⟨c,hc,hs⟩ := X.exists_color_signed_sum_of_small_difference d b
    (hn.image _) (one_le_pow₀ hq) hd₀ hb hk'
  have hbudget : ((X.image c).card : ℝ) ≤ exp (Q^4000) :=
    hc.trans (exp_le_exp.mpr (color_budget hQ hd (by exact_mod_cast hd₀)
      (by exact_mod_cast hb) (Nat.ceil_lt_add_one (by positivity)).le))
  obtain ⟨hmin,hmax⟩ := power_length hQ hd
  exact ⟨_,Nat.le_ceil _,exists_colored_progression Z o c hQ h hT hmin hmax hz hX hbudget hs⟩

end PriceEntropy
