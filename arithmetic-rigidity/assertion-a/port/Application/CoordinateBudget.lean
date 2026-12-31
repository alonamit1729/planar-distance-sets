module

public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Simultaneous parameter choices for the coordinate normalization in §6.4 -/

public section
open Filter Real
namespace PriceEntropy

/-- A single loss allowance `m` covers both the initial point losses and
the square root of the exceptional pair budget. The same threshold in
`L` gives the outer radius and all the inner radius tests, uniformly
over the coordinate and the fine scale `H`. -/
theorem eventually_coordinate_budget {P c : ℝ} (hp : 0 ≤ P) (hc : 0 ≤ c) :
    ∀ᶠ L : ℝ in atTop, ∀ {n : ℝ}, 2 ≤ n → L = log (2*n) →
      let h := (log L)^3
      let m := n / L^(7/100:ℝ)
      1 ≤ h ∧ h ≤ L^(1/100:ℝ) ∧ 1 < m ∧ 8*m ≤ n ∧
      P/L^(3/20:ℝ)*n ≤ m ∧ P/L^(3/20:ℝ)*n^2 ≤ m^2 ∧
      512 * exp (1025*h) ≤ exp (1035*h) ∧ 2*m ≤ n/L^(3/50:ℝ) ∧
      ∀ H : ℝ, h ≤ H → H ≤ L^(1/100:ℝ) → L^c ≤ exp H ∧
        4000 * exp (-1035*H) ≤ exp (-1025*H) ∧
        log 36 + c*log L + H < L^(2/25:ℝ) - c*log L := by
  have ho := isLittleO_log_rpow_rpow_atTop ((3:ℕ):ℝ) (by norm_num : (0:ℝ) < 1/100)
  filter_upwards [eventually_ge_atTop (1:ℝ),
    tendsto_log_atTop.eventually (eventually_ge_atTop (4000+c)),
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/100)).eventually
      (eventually_ge_atTop (8+P)), ho.bound zero_lt_one] with L hL hw ht hs
  intro n hn he h m
  have hn₀ := zero_lt_two.trans_le hn
  have hl := zero_lt_one.trans_le hL
  have hw₁ : 1 ≤ log L := by linarith only [hw,hc]
  have hh : log L ≤ h := le_self_pow₀ hw₁ (by decide : 3 ≠ 0)
  have hh' : h ≤ L^(1/100:ℝ) := by
    rw [rpow_natCast, norm_of_nonneg (pow_nonneg (zero_le_one.trans hw₁) _),
      norm_of_nonneg (rpow_nonneg hl.le _), one_mul] at hs
    exact hs
  have h₈ : 8 ≤ L^(1/100:ℝ) := by linarith only [ht,hp]
  have hgap {a b k : ℝ} (hk : k ≤ L^(1/100:ℝ)) (hab : 1/100 + a ≤ b) :
      k * L^a ≤ L^b := by
    apply (mul_le_mul_of_nonneg_right hk (rpow_nonneg hl.le _)).trans
    rw [← rpow_add hl]
    exact rpow_le_rpow_of_exponent_le hL hab
  have h₂ : 2 ≤ L^(1/100:ℝ) := by linarith only [h₈]
  have hP : P ≤ L^(1/100:ℝ) := by linarith only [ht]
  have hcost (x d : ℝ) (hx : 0 ≤ x) (hd : 1/100 + d ≤ 3/20) :
      P/L^(3/20:ℝ)*x ≤ x/L^d := by
    rw [div_mul_eq_mul_div,div_le_div_iff₀ (by positivity) (by positivity),
      mul_comm P x,mul_assoc]
    exact mul_le_mul_of_nonneg_left (hgap hP hd) hx
  refine ⟨hw₁.trans hh, hh', ?_, ?_, hcost n _ hn₀.le (by norm_num), ?_, ?_, ?_, ?_⟩
  · have hsmall : 2 * L^(7/100:ℝ) ≤ L :=
      (hgap h₂ (show (1:ℝ)/100 + 7/100 ≤ 1 by norm_num)).trans_eq (rpow_one L)
    have hlarge : L + 1 ≤ 2*n := by
      rw [he]
      exact (add_one_le_exp _).trans_eq (exp_log (by positivity))
    apply (lt_div_iff₀ (by positivity)).mpr
    linarith only [hsmall,hlarge]
  · have hden : 8 ≤ L^(7/100:ℝ) :=
      h₈.trans (rpow_le_rpow_of_exponent_le hL (by norm_num))
    unfold m
    rw [← mul_div_assoc, div_le_iff₀ (by positivity),mul_comm 8]
    exact mul_le_mul_of_nonneg_left hden hn₀.le
  · unfold m
    rw [div_pow, ← rpow_mul_natCast hl.le]
    exact hcost _ _ (sq_nonneg _) (by norm_num)
  · rw [← exp_log (by norm_num : (0:ℝ) < 512), ← exp_add, exp_le_exp]
    linarith only [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 512), hw,hc,hh]
  · unfold m
    rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity),
      mul_comm 2 n,mul_assoc]
    exact mul_le_mul_of_nonneg_left (hgap h₂ (by norm_num)) hn₀.le
  intro H hH hH'
  have hcl : c * log L ≤ H := by
    calc
      _ ≤ log L * log L := mul_le_mul_of_nonneg_right (by linarith only [hw])
        (zero_le_one.trans hw₁)
      _ ≤ h := by rw [← sq]; exact pow_le_pow_right₀ hw₁ (by decide : 2 ≤ 3)
      _ ≤ H := hH
  refine ⟨?_,?_,?_⟩
  · rw [rpow_def_of_pos hl, exp_le_exp, mul_comm]
    exact hcl
  · rw [← exp_log (by norm_num : (0:ℝ) < 4000), ← exp_add, exp_le_exp]
    linarith only [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 4000), hw,hc,hh,hH]
  · have hbig : 8 * L^(1/100:ℝ) ≤ L^(2/25:ℝ) := hgap h₈ (by norm_num)
    linarith only [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 36), hcl,hH',h₈,hbig]

end PriceEntropy
