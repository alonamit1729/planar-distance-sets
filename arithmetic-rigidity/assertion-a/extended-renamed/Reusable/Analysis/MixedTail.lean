module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Reusable.Combinatorics.InverseSquareTail
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# First moment bounds with two inverse powers in the tail

Choose a cutoff at least as large as both individual balance scales.
Above it, an inverse-cube term is bounded by an inverse-square term
with coefficient `C / t` at cutoff `t`. No lower bound on the observations is needed.
-/

public section

open Real
namespace Finset

/-- A finite family with tail bounded by `A/r² + C/r³` above a positive
threshold has a first moment controlled by the population bound times
the threshold and the two contributions from balancing the tail terms
against the population. Either coefficient or the population may vanish. -/
theorem sum_le_of_inv_sq_cube_tail {ι : Type*} (s : Finset ι) (x : ι → ℝ)
    {m A C t₀ : ℝ} (hm : (s.card : ℝ) ≤ m) (ha : 0 ≤ A) (hc : 0 ≤ C)
    (ht : 0 < t₀)
    (h : ∀ r : ℝ, t₀ < r → ((s.filter fun i => r ≤ x i).card : ℝ) ≤ A/r^2 + C/r^3) :
    (∑ i ∈ s, x i) ≤ 3*(m*t₀ + m^(1/2:ℝ)*A^(1/2:ℝ) + m^(2/3:ℝ)*C^(1/3:ℝ)) := by
  have hm₀ : 0 ≤ m := (Nat.cast_nonneg _).trans hm
  rcases s.eq_empty_or_nonempty with rfl | hs
  · rw [sum_empty]
    positivity
  have hm₁ : 0 < m := (Nat.cast_pos.mpr (card_pos.mpr hs)).trans_le hm
  let u := (A/m)^(1/2:ℝ)
  let v := (C/m)^(1/3:ℝ)
  have hu : 0 ≤ u := rpow_nonneg (div_nonneg ha hm₀) _
  have hv : 0 ≤ v := rpow_nonneg (div_nonneg hc hm₀) _
  let t := t₀ + u + v
  have ht₀ : t₀ ≤ t := by unfold t; linarith only [hu,hv]
  have ht₁ := ht.trans_le ht₀
  have htail (r : ℝ) (hr : t < r) :
      (∑ i ∈ s with r ≤ x i, (1 : ℝ)) ≤ (A + C/t)/r^2 := by
    rw [sum_const, nsmul_eq_mul, mul_one, add_div]
    refine (h r (ht₀.trans_lt hr)).trans (add_le_add le_rfl ?_)
    rw [pow_succ r 2, mul_comm (r^2), ← div_div]
    exact div_le_div_of_nonneg_right (div_le_div_of_nonneg_left hc ht₁ hr.le) (sq_nonneg _)
  have hex := sum_mul_sub_le_of_inv_sq_tail (s := s) (w := fun _ => (1 : ℝ)) (x := x)
    (fun _ _ => zero_le_one) (by positivity : 0 ≤ A + C/t) ht₁ htail
  simp only [one_mul, sum_sub_distrib, sum_const, nsmul_eq_mul] at hex
  have hu₂ : u^2 = A/m := by
    unfold u
    rw [← rpow_mul_natCast (div_nonneg ha hm₀), show (1/2:ℝ) * ↑(2:ℕ) = 1 by norm_num,
      rpow_one]
  have hv₃ : v^3 = C/m := by
    unfold v
    rw [← rpow_mul_natCast (div_nonneg hc hm₀), show (1/3:ℝ) * ↑(3:ℕ) = 1 by norm_num,
      rpow_one]
  have hA : A / t ≤ m*u := by
    apply (div_le_iff₀ ht₁).mpr
    calc
      A = m*u*u := by rw [mul_assoc, ← sq, hu₂, mul_div_cancel₀ _ hm₁.ne']
      _ ≤ m*u*t := mul_le_mul_of_nonneg_left (by unfold t; linarith only [ht,hv])
        (mul_nonneg hm₀ hu)
  have hC : C / t^2 ≤ m*v := by
    apply (div_le_iff₀ (sq_pos_of_pos ht₁)).mpr
    calc
      C = m*v*v^2 := by rw [mul_assoc, ← pow_succ', hv₃, mul_div_cancel₀ _ hm₁.ne']
      _ ≤ m*v*t^2 := mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ hv (by unfold t; linarith only [ht,hu]) 2) (mul_nonneg hm₀ hv)
  have hrest : (A + C/t)/t ≤ m*u + m*v := by
    rw [add_div, div_div, ← sq]
    exact add_le_add hA hC
  have hpop := mul_le_mul_of_nonneg_right hm ht₁.le
  have hsum : (∑ i ∈ s, x i) ≤ m*t + (m*u + m*v) := by
    linarith only [hex,hpop,hrest]
  have hscale {B p : ℝ} (hb : 0 ≤ B) (hp : 1 - p ≠ 0) :
      m * (B/m)^p = m^(1-p) * B^p := by
    rw [div_rpow hb hm₀, rpow_one_sub' hm₀ hp, ← mul_div_assoc, div_mul_eq_mul_div]
  have hua : m*u = m^(1/2:ℝ)*A^(1/2:ℝ) := by
    simpa only [show (1:ℝ) - 1/2 = 1/2 by norm_num] using
      hscale (p := 1/2) ha (by norm_num)
  have hvc : m*v = m^(2/3:ℝ)*C^(1/3:ℝ) := by
    simpa only [show (1:ℝ) - 1/3 = 2/3 by norm_num] using
      hscale (p := 1/3) hc (by norm_num)
  rw [← hua, ← hvc]
  unfold t at hsum
  linarith only [hsum, mul_nonneg hm₀ ht.le, mul_nonneg hm₀ hu, mul_nonneg hm₀ hv]

end Finset
