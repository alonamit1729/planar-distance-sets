module

public import Reusable.InformationTheory.LogComparison
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Summation and removal of the common floor in §4.3

The argument handles motions of probability zero without ever conditioning on
them. All information charges are for the finite input law.
-/

public section

open Finset MeasureTheory Real InformationTheory

namespace PriceEntropy

variable {Ω G : Type*} [MeasurableSpace Ω] [Fintype G]
  {μ : Measure Ω} {m r k : G → ℝ} {p t f : G → Ω → ℝ}
  {B : Ω → ℝ} {D U A C : ℝ}

omit [MeasurableSpace Ω] in
private theorem floor_correction (hU : 0 < U) (hB : ∀ x, 0 ≤ B x)
    (hs : ∀ x, 0 < ∑ g, m g * p g x → 0 < B x) (x : Ω) :
    let L := ∑ g, m g * p g x
    0 ≤ L →
    (∑ g, m g * (p g x * f g x)) ≤
      (∑ g, m g * (p g x * (f g x - (log (B x) - log L) / 2))) +
        (log U - 1) / 2 * L + U⁻¹ / 2 * B x := by
  intro L hL
  have h := mul_log_sub_log_le hL (hB x) hU (hs x)
  simp only [mul_sub, sum_sub_distrib, ← mul_assoc, ← sum_mul]
  unfold L at *
  linarith only [h]

/-- Aggregate the motion estimates, charging the floor once against the
unconditional output. Only the final, combined score must be integrable.
The input costs are the two simultaneous inequalities of (2.5). -/
theorem aggregate_scores (hm : ∀ g, 0 ≤ m g) (hm₁ : ∑ g, m g = 1)
    (hr : ∀ g, 0 ≤ r g)
    (h₁ : (∑ g, m g * log (m g / r g)) + (∑ g, m g * k g) ≤ A)
    (h₂ : (∑ g, m g * k g) ≤ A + C)
    (hD : 0 < D) (ht : ∀ g x, 0 ≤ t g x) (htD : (∑ g, r g * ∫ x, t g x ∂μ) ≤ D)
    (hU : 0 < U) (hB : ∀ x, 0 ≤ B x) (hiB : Integrable B μ) (hBU : (∫ x, B x ∂μ) ≤ U)
    (hc : ∀ g, 0 < m g →
      (∀ x, 0 ≤ p g x) ∧ (∫ x, p g x ∂μ) = 1 ∧ (∀ x, 0 < p g x → 0 < B x) ∧
      ∃ H : Ω → ℝ, Integrable H μ ∧
        (∀ x, m g * (p g x * (f g x - (log (B x) - log (∑ i, m i * p i x)) / 2)) ≤ H x) ∧
        (∫ x, H x ∂μ) ≤ m g * log (m g / r g) + 2 * (m g * k g) +
          m g * (log D - 1) + D⁻¹ * (r g * ∫ x, t g x ∂μ))
    (hi : Integrable (fun x => ∑ g, m g * (p g x * f g x)) μ) :
    (∫ x, ∑ g, m g * (p g x * f g x) ∂μ) ≤ 2 * A + C + log D + log U / 2 := by
  let L := fun x => ∑ g, m g * p g x
  have hh (g) : (∀ x, 0 ≤ m g * p g x) ∧ (∫ x, m g * p g x ∂μ) = m g ∧
      Integrable (fun x => m g * p g x) μ ∧ (∀ x, 0 < m g * p g x → 0 < B x) ∧
      ∃ H : Ω → ℝ, Integrable H μ ∧
        (∀ x, m g * (p g x * (f g x - (log (B x) - log (L x)) / 2)) ≤ H x) ∧
        (∫ x, H x ∂μ) ≤ m g * log (m g / r g) + 2 * (m g * k g) +
          m g * (log D - 1) + D⁻¹ * (r g * ∫ x, t g x ∂μ) := by
    rcases (hm g).eq_or_lt with h | h
    · simp only [← h, zero_mul, mul_zero, zero_add, integral_zero, le_refl,
        lt_self_iff_false, false_implies, implies_true, true_and]
      refine ⟨integrable_zero _ _ _, fun _ => 0, integrable_zero _ _ _, fun _ => le_rfl, ?_⟩
      rw [integral_zero]
      exact mul_nonneg (by positivity) (mul_nonneg (hr g) (integral_nonneg (ht g)))
    obtain ⟨hp,hp₁,hpB,hH⟩ := hc g h
    exact ⟨fun x => mul_nonneg h.le (hp x), by rw [integral_const_mul, hp₁, mul_one],
      (Integrable.of_integral_ne_zero (hp₁.trans_ne one_ne_zero)).const_mul _,
      fun x hx => hpB x (pos_of_mul_pos_right hx h.le), hH⟩
  have hLp (x) : 0 ≤ L x := sum_nonneg fun g _ => (hh g).1 x
  have hLs (x) (h : 0 < L x) : 0 < B x := by
    by_contra! he
    apply h.ne'
    exact sum_eq_zero fun g _ => (((hh g).1 x).eq_or_lt.resolve_right
      fun e => he.not_gt ((hh g).2.2.2.1 x e)).symm
  have hpli (g) (_ : g ∈ univ) := (hh g).2.2.1
  have hLi : Integrable L μ := integrable_finsetSum _ hpli
  have hL₁ : (∫ x, L x ∂μ) = 1 :=
    (integral_finsetSum univ hpli).trans ((sum_congr rfl fun g _ => (hh g).2.1).trans hm₁)
  choose H hHi hHp hH using fun g => (hh g).2.2.2.2
  have hiH (g) (_ : g ∈ univ) := hHi g
  have ha := integrable_finsetSum _ hiH
  have hb := hLi.const_mul ((log U - 1) / 2)
  have hd := hiB.const_mul (U⁻¹ / 2)
  refine le_trans (integral_mono hi ((ha.add hb).add hd) ?_) ?_
  · intro x
    exact (floor_correction (f := f) hU hB hLs x (hLp x)).trans
      (add_le_add (add_le_add (sum_le_sum fun g _ => hHp g x) le_rfl) le_rfl)
  · rw [integral_add' (ha.add hb) hd, integral_add' ha hb, integral_finsetSum univ hiH,
      integral_const_mul, integral_const_mul, hL₁]
    have hsum := sum_le_sum (s := univ) fun g _ => hH g
    simp only [sum_add_distrib, ← mul_sum, ← sum_mul, hm₁] at hsum
    have h₃ := mul_le_mul_of_nonneg_left htD (inv_nonneg.mpr hD.le)
    have h₄ := mul_le_mul_of_nonneg_left hBU (inv_nonneg.mpr hU.le)
    rw [inv_mul_cancel₀ hD.ne'] at h₃
    rw [inv_mul_cancel₀ hU.ne'] at h₄
    linarith only [hsum, h₁, h₂, h₃, h₄]

end PriceEntropy
