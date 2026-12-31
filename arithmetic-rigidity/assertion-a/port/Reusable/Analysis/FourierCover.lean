module

public import Reusable.Analysis.PhaseCover
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Covering entropy from a finite-band Fourier bound

Sample a Cartesian grid of frequencies with gaps equal to the inner
radius of the given band. The test only uses pair differences in this
band, so neither a limiting argument nor a high-frequency tail estimate
is needed. Each data cell controls the resulting phases by Cauchy--Schwarz.
-/

public section
open Finset Real WithLp
open scoped RealInnerProductSpace

namespace Finset
variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)

private theorem exists_frequency_grid {T H R : ℝ} (hd : 0 < d) (hT : 1 ≤ T)
    (hH : 0 ≤ H) (hR : 2 ≤ R) :
    ∃ (q : ℕ) (_ : 0 < q) (ξ : (Fin d → Fin q) → E),
      exp (T - H) / (d * (1 + 2 * π) * R) ≤ q ∧ (q : ℝ) ≤ exp T ∧
      (∀ i, ‖ξ i‖ ≤ exp T / ((1 + 2 * π) * R)) ∧
      (∀ i j, i ≠ j → exp H ≤ ‖ξ i - ξ j‖) := by
  have hd₁ : (1 : ℝ) ≤ d := Nat.one_le_cast.mpr hd
  have hr : 0 < R := by linarith only [hR]
  have hu : 1 ≤ 1 + 2 * π := by linarith only [pi_pos]
  let w := exp (T - H) / (d * (1 + 2 * π) * R)
  let q := ⌈w⌉₊
  have hw : 0 < w := by unfold w; positivity
  let ξ (i : Fin d → Fin q) : E := toLp 2 fun k => ((i k).val : ℝ) * exp H
  refine ⟨q,Nat.ceil_pos.mpr hw,ξ,Nat.le_ceil w,?_,?_,?_⟩
  · refine (Nat.ceil_lt_add_one hw.le).le.trans ?_
    have hden : 2 ≤ (d : ℝ) * (1 + 2 * π) * R :=
      hR.trans (le_mul_of_one_le_left hr.le (one_le_mul_of_one_le_of_one_le hd₁ hu))
    have hw' : w ≤ exp T / 2 := div_le_div₀
      (exp_pos _).le (exp_le_exp.mpr (sub_le_self _ hH)) (by norm_num) hden
    linarith only [hw',add_one_le_exp T,hT]
  · intro i
    have hsum : ∑ k, PiLp.single 2 (β := fun _ : Fin d => ℝ) k (ξ i k) = ξ i := by ext k; simp
    have hi (k : Fin d) : ‖PiLp.single 2 (β := fun _ : Fin d => ℝ) k (ξ i k)‖ ≤ w * exp H := by
      rw [PiLp.norm_single, Real.norm_eq_abs]
      change |((i k).val : ℝ) * exp H| ≤ _
      rw [abs_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_right (Nat.lt_ceil.mp (i k).isLt).le (exp_pos _).le
    have hs := norm_sum_le univ (fun k => PiLp.single 2 (β := fun _ : Fin d => ℝ) k (ξ i k))
    rw [hsum] at hs
    refine (hs.trans (sum_le_sum (fun k _ => hi k))).trans_eq ?_
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    unfold w
    rw [exp_sub]
    field_simp
  · intro i j hij
    obtain ⟨k,hk⟩ := Function.ne_iff.mp hij
    refine le_trans ?_ (PiLp.norm_apply_le (ξ i - ξ j) k)
    rw [PiLp.sub_apply, Real.norm_eq_abs]
    change _ ≤ |((i k).val : ℝ) * exp H - ((j k).val : ℝ) * exp H|
    rw [← sub_mul,abs_mul, abs_of_pos (exp_pos H)]
    apply le_mul_of_one_le_left (exp_pos _).le
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hk) with h|h
    · have h' : ((i k).val : ℝ) + 1 ≤ (j k).val := by exact_mod_cast h
      linarith only [h',neg_le_abs (((i k).val : ℝ) - (j k).val)]
    · have h' : ((j k).val : ℝ) + 1 ≤ (i k).val := by exact_mod_cast h
      linarith only [h',le_abs_self (((i k).val : ℝ) - (j k).val)]

/-- If the empirical Fourier transform of a finite sample has absolute
value at most `exp (-d*T)` between frequencies `exp H` and `exp (2*T)`,
any covering by balls of radius `R * exp (-T)` has the stated logarithmic
cardinality. Frequencies use the `2π` convention. Repetitions are allowed. -/
theorem log_card_ge_of_fourier_cover {α κ : Type*} [Fintype α] [Nonempty α]
    [DecidableEq κ] (v : α → E) (C : Finset κ) (label : α → κ) (w : κ → E)
    {T H R : ℝ} (hd : 0 < d) (hT : 1 ≤ T) (hH : 0 ≤ H) (hR : 2 ≤ R)
    (hf : ∀ u : E, exp H ≤ ‖u‖ → ‖u‖ ≤ exp (2 * T) →
      ‖∑ x, Complex.exp (↑(2 * π * ⟪u, v x⟫) * Complex.I)‖ ≤
        (Fintype.card α : ℝ) / exp (d * T))
    (hl : ∀ x, label x ∈ C) (hc : ∀ x, ‖v x - w (label x)‖ ≤ R * exp (-T)) :
    d * (T - H - log (d * (1 + 2 * π) * R)) - log 8 ≤ log (C.card : ℝ) := by
  obtain ⟨q,hq,ξ,hlo,hhi,hξ,hgap⟩ := exists_frequency_grid hd hT hH hR
  have : NeZero q := ⟨hq.ne'⟩
  have hr : 0 < R := by linarith only [hR]
  have hu : 1 ≤ (1 + 2 * π) * R :=
    one_le_mul_of_one_le_of_one_le (by linarith only [pi_pos]) (by linarith only [hR])
  have hx (i) : ‖ξ i‖ ≤ exp T := (hξ i).trans (div_le_self (exp_pos _).le hu)
  have hcq : (Fintype.card (Fin d → Fin q) : ℝ) ≤ exp (d * T) := by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, Nat.cast_pow, exp_nat_mul]
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) hhi _
  have hs : (Fintype.card (Fin d → Fin q) : ℝ) ≤ 8 * C.card := by
    apply card_le_eight_mul_of_phase_cover (fun i x => 2 * π * ⟪ξ i,v x⟫)
      C label (fun c i => 2 * π * ⟪ξ i,w c⟫) _ hl
    · intro x i
      rw [← mul_sub, ← inner_sub_right, abs_mul, abs_of_pos (by positivity : 0 < 2 * π)]
      refine (mul_le_mul_of_nonneg_left ((abs_real_inner_le_norm _ _).trans
        (mul_le_mul (hξ i) (hc x) (norm_nonneg _) (by positivity))) (by positivity)).trans ?_
      rw [exp_neg]
      field_simp
      linarith
    · intro i j hij
      have hdif : ‖ξ i - ξ j‖ ≤ exp (2 * T) := by
        refine (norm_sub_le _ _).trans ((add_le_add (hx i) (hx j)).trans ?_)
        rw [two_mul T,exp_add]
        nlinarith only [exp_pos T,hT,add_one_le_exp T]
      simp_rw [← mul_sub, ← inner_sub_left]
      exact (hf _ (hgap i j hij) hdif).trans
        (div_le_div_of_nonneg_left (Nat.cast_nonneg _) (Nat.cast_pos.mpr Fintype.card_pos) hcq)
  rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, Nat.cast_pow] at hs
  have hC : 0 < (C.card : ℝ) := Nat.cast_pos.mpr (card_pos.mpr
    ⟨_,hl (Classical.arbitrary α)⟩)
  have h₁ := log_le_log (by positivity) hs
  rw [log_pow,log_mul (by norm_num) hC.ne'] at h₁
  have h₂ := log_le_log (by positivity) hlo
  rw [log_div (exp_pos _).ne' (by positivity),log_exp] at h₂
  linarith only [h₁, mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg d)]

end Finset

