module

public import Application.MiddleIncidence
import Application.EventScale
import Reusable.Combinatorics.TruncatedMoment
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp

/-!
# Restricted second moment for weighted testing

The direct mixed count suffices for endpoint entropy. For testing an affine
graph one instead needs to square the number of matches in an arbitrary
event. Here the rich sets are selected by their restricted multiplicity.
-/

public section

open Finset Real

namespace PriceEntropy.MiddleGeometry

private theorem combine_scales {R C n L M : ℝ} {m : ℕ}
    (hr : 1 ≤ R) (hc : 1 ≤ C) (hn : 0 < n) (hl : 1 ≤ L) (hm : 0 ≤ M)
    (hu : 2 ^ m * R ≤ 2 * (n / R)) (hh : (m : ℝ) + 1 ≤ 3 * L) :
    2 * (((m : ℝ) + 1) * ((8 * C) ^ 2 * M ^ (3 / 2 : ℝ)) +
      2 * ((8 * C) ^ 3 * n ^ 3) / R + 2 * (8 * C * n ^ 2) * (2 ^ m * R)) +
      (80 * C ^ 2 * (n ^ 3 * L)) / R ^ 2 ≤
    100 * (8 * C) ^ 3 * (n ^ 3 * L) * ((M / n ^ 2) ^ (3 / 2 : ℝ) + 1 / R) := by
  have hp : 0 < R := zero_lt_one.trans_le hr
  have h₁ : 1 ≤ 8 * C := by linarith
  have h₂ : (8 * C) ^ 2 ≤ (8 * C) ^ 3 := pow_le_pow_right₀ h₁ (by decide)
  have h₃ : 8 * C ≤ (8 * C) ^ 3 := le_self_pow₀ h₁ (by decide)
  have h₄ : C ^ 2 ≤ (8 * C) ^ 3 := le_trans (by nlinarith) h₂
  let Z := (8 * C) ^ 3 * n ^ 3 * L / R
  have hz : 0 ≤ Z := by unfold Z; positivity
  have ha := mul_le_mul hh (mul_le_mul_of_nonneg_right h₂
    (rpow_nonneg hm (3 / 2 : ℝ))) (by positivity) (by positivity)
  have hb : (8 * C) ^ 3 * n ^ 3 / R ≤ Z :=
    div_le_div_of_nonneg_right (le_mul_of_one_le_right (by positivity) hl) hp.le
  have hd : 8 * C * n ^ 2 * (2 ^ m * R) ≤ 2 * Z := by
    refine (mul_le_mul (mul_le_mul_of_nonneg_right h₃ (sq_nonneg n)) hu
      (by positivity) (by positivity)).trans ?_
    convert mul_le_mul_of_nonneg_left hb (by norm_num : (0 : ℝ) ≤ 2) using 1
    ring
  have he : (80 * C ^ 2 * (n ^ 3 * L)) / R ^ 2 ≤ 80 * Z := by
    refine (div_le_div_of_nonneg_left (by positivity) hp (by nlinarith : R ≤ R ^ 2)).trans ?_
    have h := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left h₄ (by norm_num : (0 : ℝ) ≤ 80))
      (show 0 ≤ n ^ 3 * L by positivity)) hp.le
    unfold Z
    exact h.trans_eq (by ring)
  have hmain : 0 ≤ L * ((8 * C) ^ 3 * M ^ (3 / 2 : ℝ)) := by positivity
  have heq : n ^ 3 * (M / n ^ 2) ^ (3 / 2 : ℝ) = M ^ (3 / 2 : ℝ) := by
    rw [div_rpow hm (sq_nonneg _), ← rpow_natCast_mul hn.le]
    norm_num [Real.rpow_ofNat]
    field_simp
  unfold Z at *
  linear_combination 2 * ha + 4 * hb + 4 * hd + he + 8 * hz + 94 * hmain -
    100 * (8 * C) ^ 3 * L * heq

variable {G Y : Type*} [Fintype G] [DecidableEq G] [Fintype Y] [DecidableEq Y]
  {M : G → Finset Y} {T : Finset G} {n K C R : ℝ}

private theorem event_tail (h : MiddleGeometry M T n K C) (E : Finset Y)
    {t : ℝ} (ht : 8 * C ≤ t) :
    let j := fun g => ((M g ∩ E).card : ℝ)
    (∑ g ∈ univ.filter (fun g => t ≤ j g), j g) ≤
      (8 * C) ^ 2 * (E.card : ℝ) ^ (3 / 2 : ℝ) / t +
        (8 * C) ^ 3 * n ^ 3 / t ^ 2 + 8 * C * n ^ 2 := by
  intro j
  let S := univ.filter (fun g => t ≤ j g)
  have hme : (E.card : ℝ) ≤ n ^ 2 := by rw [← h.area]; exact_mod_cast card_le_univ _
  have hr : t * (S.card : ℝ) ≤ ∑ g ∈ S, j g := by
    rw [mul_comm, ← nsmul_eq_mul, ← sum_const]
    exact sum_le_sum fun g hg => (mem_filter.mp hg).2
  refine event_scale h.constant (by linarith [h.size]) ht (Nat.cast_nonneg _)
    (Nat.cast_nonneg _) hme hr ?_
  have h₂ : (∑ g ∈ S, if g ∈ T then ((M g).card : ℝ) else 0) ≤ n ^ 2 := by
    rw [← sum_filter, ← Nat.cast_sum, ← card_biUnion, ← h.area]
    · exact Nat.cast_le.mpr (card_le_univ _)
    · intro a ha b hb he
      exact h.translations (mem_filter.mp ha).2 (mem_filter.mp hb).2 he
  refine le_trans ?_ (add_le_add (h.pointLine S E) h₂)
  rw [← sum_add_distrib]
  refine sum_le_sum fun g _ => ?_
  by_cases hg : g ∈ T
  · simp only [hg, ↓reduceIte, zero_add]
    exact Nat.cast_le.mpr (card_le_card inter_subset_left)
  · simp [j, hg]

/-- An event estimate for (2.3). Take R equal to the square root of K.
Normalization here includes the log factor on both terms. No lower bound
on the density of the event is needed. -/
theorem event_second_moment (h : MiddleGeometry M T n K C)
    (hr : 8 * C ≤ R) (hrk : R ^ 2 ≤ K) (E : Finset Y) :
    ∑ g, ((M g ∩ E).card : ℝ) ^ 2 ≤
      100 * (8 * C) ^ 3 * (n ^ 3 * log (2 * n)) *
        (((E.card : ℝ) / n ^ 2) ^ (3 / 2 : ℝ) + 1 / R) := by
  have hc := h.constant
  have hn : 0 < n := by linarith [h.size]
  have hL := one_le_log_twice h.size
  have hR : 1 ≤ R := by linarith
  have hp : 0 < R := zero_lt_one.trans_le hR
  have hRK : R ≤ K := le_trans (by nlinarith) hrk
  rcases isEmpty_or_nonempty G with hem | hne
  · simp only [univ_eq_empty, sum_empty]
    positivity
  obtain ⟨g₀⟩ := hne
  have hbound : R ^ 2 ≤ n :=
    hrk.trans ((h.lower g₀).trans ((h.upper g₀).trans (div_le_self hn.le (hR.trans hRK))))
  obtain ⟨m, hm, hm', hl⟩ := exists_middle_scale hR hbound
  have hu : 2 ^ (m + 1) * R ≤ 2 * (n / R) := by
    rw [pow_succ', mul_assoc]
    exact mul_le_mul_of_nonneg_left hm (by norm_num)
  have hh : ((m + 1 : ℕ) : ℝ) + 1 ≤ 3 * log (2 * n) := by push_cast; linarith
  refine le_trans ?_ (combine_scales hR hc hn hL (Nat.cast_nonneg _) hu hh)
  refine le_trans ?_ (add_le_add_right
    (div_le_div_of_nonneg_right (h.sum_sq_le (S := M) fun _ => Subset.rfl) (sq_nonneg R)) _)
  apply sum_sq_le_of_dyadic_incidence hp (fun g => hrk.trans (h.lower g))
    (fun _ => Nat.cast_nonneg _) _ (by positivity) (by positivity)
  · exact fun t ht => h.event_tail E (hr.trans ht)
  · intro g
    refine le_trans ?_ ((h.upper g).trans ((div_le_div_of_nonneg_left hn.le hp hRK).trans hm'.le))
    exact Nat.cast_le.mpr (card_le_card inter_subset_left)

end PriceEntropy.MiddleGeometry
