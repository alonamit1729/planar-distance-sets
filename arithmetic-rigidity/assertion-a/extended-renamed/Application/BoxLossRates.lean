module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The cost of the exclusions in §29.1

Under the scale restriction from §28, the two middle-range tails
and the sum of thin-cell exclusions over all embeddings leave a
comparison family at logarithmic cost. The bounds are uniform in
the population after the incidence constant has been fixed.
-/

public section
open Real Filter
namespace PriceEntropy

private theorem box_thin_coefficient {q C : ℝ}
    (hq : 120000010 ≤ q) (hC : 1800 * C ≤ q) :
    q * (1800*C) * exp ((-(q^3)+5*q^2)/2) * exp (60000000*log q) ≤ 1 := by
  have hp : 0 < q := by linarith
  have hq₂ : q ≤ q^2 := le_self_pow₀ (by linarith) (by decide)
  have hlog := log_le_sub_one_of_pos hp
  have hq₃ := mul_le_mul_of_nonneg_right hq (sq_nonneg q)
  have hexp : q * q = exp (log q + log q) := by rw [exp_add,exp_log hp]
  apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hC hp.le) (exp_pos _).le) (exp_pos _).le).trans
  rw [hexp, ← exp_add, ← exp_add, exp_le_one_iff]
  linarith only [hlog,hq₂,hq₃,hp]

private theorem box_middle_coefficient {q C L : ℝ}
    (hC : 36*C ≤ q) (hq : 0 < q) (hl : 0 < L) (hlog : 1 ≤ log q)
    (h : 100000000 * log q ≤ 1/1000 * log L) :
    36*C * L^(3/20:ℝ) * exp (60000000*log q) ≤ L := by
  apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC
    (rpow_nonneg hl.le (3/20:ℝ))) (exp_pos _).le).trans
  rw [← log_le_log_iff (by positivity) hl,log_mul (by positivity) (exp_pos _).ne',
    log_mul hq.ne' (by positivity),log_rpow hl,log_exp]
  linarith only [h,hlog]

set_option maxHeartbeats 1500000 in
/-- The threshold on the box parameter precedes the population size.
A loss of one extra power of the box parameter pays for both exclusions. -/
theorem eventually_box_loss_rates {C : ℝ} (hC : 0 ≤ C) :
    ∀ᶠ q : ℝ in atTop, ∀ n : ℝ,
      let L := log (2*n)
      let δ := exp ((-(q^3)+5*q^2)/2)
      2 ≤ n → q^(100000000:ℕ) ≤ L^(1/1000:ℝ) →
      4 ≤ q ∧ exp (q^3) ≤ n ∧ q^41 ≤ L^(2/25:ℝ) ∧ 1 ≤ L^(3/20:ℝ) ∧
      1 ≤ log q ∧
      12*C*L^(3/20:ℝ)*n^3 + q*(200*C*(1+2*log (n/2))*n^3*δ) +
        n^3*L / exp (60000001*log q) ≤ n^3*L / exp (60000000*log q) := by
  filter_upwards [eventually_ge_atTop (120000010:ℝ), eventually_ge_atTop (1800*C),
    tendsto_log_atTop.eventually (eventually_ge_atTop (1:ℝ))] with q hq hqC hlog
  intro n L δ hn hT
  have hn₀ : 0 < n := by linarith only [hn]
  have hq₁ : 1 ≤ q := by linarith only [hq]
  have hq₀ := zero_lt_one.trans_le hq₁
  have hl : 0 < L := log_pos (by linarith only [hn])
  have h := log_le_log (pow_pos hq₀ 100000000) hT
  rw [log_pow, Nat.cast_ofNat, log_rpow hl] at h
  clear hT
  have h₄ : q^4 ≤ L := by
    rw [← log_le_log_iff (by positivity) hl,log_pow,Nat.cast_ofNat]
    linarith only [h,hlog]
  have hL : 1 ≤ L := (one_le_pow₀ hq₁).trans h₄
  have hexp : exp (q^3) ≤ n := by
    have hh : q^4 ≤ log 2 + log n := h₄.trans_eq (log_mul (by norm_num) hn₀.ne')
    have h₂ := log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)
    rw [← le_log_iff_exp_le hn₀]
    have h₃ := mul_le_mul_of_nonneg_right (show 2 ≤ q by linarith only [hq])
      (pow_nonneg hq₀.le 3)
    linarith only [hh,h₂,h₃,one_le_pow₀ hq₁ (n := 3)]
  have h₄₁ : q^41 ≤ L^(2/25:ℝ) := by
    rw [← log_le_log_iff (by positivity) (by positivity), log_pow, Nat.cast_ofNat, log_rpow hl]
    linarith only [h,hlog]
  refine ⟨by linarith only [hq],hexp,h₄₁,one_le_rpow hL (by norm_num),hlog,?_⟩
  let E := exp (60000000*log q)
  have hE : 0 < E := exp_pos _
  have hd : 0 < δ := exp_pos _
  have h₁ := box_middle_coefficient (by linarith only [hC,hqC] : 36*C ≤ q) hq₀ hl hlog h
  have h₂ := box_thin_coefficient hq hqC
  have hs : 1 + 2*log (n/2) ≤ 3*L := by
    have h' : log (n/2) ≤ L := log_le_log (by positivity) (by linarith only [hn])
    linarith only [h',hL]
  have hA : 3 * (12*C*L^(3/20:ℝ)*n^3) * E ≤ n^3 * L := by
    calc
      _ = n^3 * (36*C * L^(3/20:ℝ) * E) := by ring
      _ ≤ n^3*L := mul_le_mul_of_nonneg_left h₁ (by positivity)
  have hB : 3 * (q*(200*C*(1+2*log (n/2))*n^3*δ)) * E ≤ n^3*L := by
    calc
      _ ≤ 3 * (q*(200*C*(3*L)*n^3*δ)) * E := by gcongr
      _ = n^3*L*(q*(1800*C)*δ*E) := by ring
      _ ≤ n^3*L := mul_le_of_le_one_right (by positivity) h₂
  have hlast : exp (60000001*log q) = E * q := by
    rw [show 60000001*log q = 60000000*log q + log q by ring, exp_add,exp_log hq₀]
  have hD : 3 * (n^3*L / exp (60000001*log q)) * E ≤ n^3*L := by
    rw [hlast,← mul_div_assoc,div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    calc
      _ = n^3*L*(E*3) := by ring
      _ ≤ _ := by gcongr; linarith only [hq]
  rw [le_div_iff₀ hE]
  linarith only [hA,hB,hD]

end PriceEntropy
