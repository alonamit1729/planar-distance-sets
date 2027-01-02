module

public import Erdos89.Separate

@[expose] public section

/-!
# From the simultaneous incidence obstruction to the degree bound

Throughout this reduction the middle multiplicities may be taken exponentially
large in the fourth root of L, at both ends of the range.
-/

noncomputable section
open Finset
open scoped Classical

namespace Erdos89.Motion

open Filter

def threshold (n : ℕ) := Real.exp (Real.exp (W n / 4))
def width (n : ℕ) := ⌊100 * W n ^ 2⌋₊ + 1

theorem sqrt_L_eq {n : ℕ} (hn : 1 ≤ n) :
    Real.sqrt (L n) = Real.exp (W n / 2) := by
  rw [Real.exp_half,W,Real.exp_log (L_pos hn)]

theorem eventual_width :
    ∀ᶠ n in atTop, 1048576 * (((width n:ℝ)^2)+1)^2 ≤ Real.sqrt (L n) := by
  filter_upwards [eventually_ge_atTop 1, tendsto_W.eventually (eventually_ge_atTop 1),
    ((tendsto_exp_mul_div_rpow_atTop (↑(8:ℕ)) (1/2) (by norm_num)).comp tendsto_W).eventually
      (eventually_ge_atTop 1000000000000000)] with n hn hw he
  have hp : 0 < W n := by linarith
  have hw' : 1 ≤ W n ^ 2 := one_le_pow₀ hw
  have hw'' : (width n : ℝ) ≤ 101 * W n ^ 2 := by
    unfold width
    push_cast
    linarith [Nat.floor_le (show (0:ℝ) ≤ 100 * W n ^ 2 by positivity)]
  have h₂ : (width n : ℝ)^2 + 1 ≤ 10202 * W n ^ 4 := by
    nlinarith [pow_le_pow_left₀ (by positivity) hw'' 2, one_le_pow₀ hw (n:=4)]
  change 1000000000000000 ≤ Real.exp (1/2 * W n) / W n ^ (↑(8:ℕ):ℝ) at he
  rw [Real.rpow_natCast, show 1/2 * W n = W n / 2 by ring] at he
  rw [sqrt_L_eq hn]
  apply le_trans _ ((le_div_iff₀ (by positivity)).mp he)
  have hw₈ := pow_nonneg hp.le 8
  nlinarith [pow_le_pow_left₀ (by positivity) h₂ 2]

theorem eventual_threshold (C : ℝ) :
    ∀ᶠ n in atTop, 2 ≤ threshold n ∧
      1024 * C * Real.log (threshold n) ≤ Real.sqrt (L n) := by
  have h := Real.tendsto_exp_atTop.comp (tendsto_W.atTop_div_const (show (0:ℝ)<4 by norm_num))
  filter_upwards [eventually_ge_atTop 1, h.eventually (eventually_ge_atTop (1024 * C)),
    (Real.tendsto_exp_atTop.comp h).eventually (eventually_ge_atTop 2)] with n hn he hh
  refine ⟨hh,?_⟩
  rw [sqrt_L_eq hn, show W n / 2 = W n / 4 + W n / 4 by ring, Real.exp_add,
    threshold,Real.log_exp]
  exact mul_le_mul_of_nonneg_right he (Real.exp_pos _).le

/-- The remaining high-dimensional obstruction in the degree argument. -/
def Obstruction : Prop :=
  ∀ᶠ n : ℕ in atTop, ∀ P : Finset ℂ, P.card = n → ratio P ≤ 1 →
    ∀ (K : Subfield ℂ) (S : Finset (K →+* ℂ)) (R : Finset Comparison),
      S.card = width n → ¬Separated P (threshold n) K S R

theorem degree_of_obstruction (h : Obstruction) : Degree := by
  obtain ⟨C,hc,hC⟩ := sparse_count
  filter_upwards [eventually_ge_atTop 4, eventual_width, eventual_threshold C,h]
    with n hn hw hh ho
  rintro P rfl hp
  by_contra hd
  unfold width at hw
  push_cast at hw
  obtain ⟨S,R,hs,hr⟩ := separated hn hp hC (by linarith) hh.1 hh.2 hd hw
  exact ho P rfl hp _ S R hs hr

end Erdos89.Motion
