module

public import Application.MiddleIncidence
import Application.RestrictedScale
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A local second moment using only the ambient plane cap -/
public section
open Real Finset
namespace PriceEntropy.MiddleGeometry

variable {G Y : Type*} [Fintype G] [DecidableEq G] [Fintype Y] [DecidableEq Y]
  {M : G → Finset Y} {T : Finset G} {n K C H : ℝ}

set_option maxHeartbeats 1500000

private theorem tail_scale (h : MiddleGeometry M T n K C) (E : Finset Y)
    (hH : 8*C ≤ H) (hK : H ≤ K) {t : ℝ} (ht : H ≤ t)
    (S : Finset G) (hs : ∀ g ∈ S, t ≤ ((M g ∩ E).card:ℝ)) :
    t * (∑ g ∈ S, ((M g ∩ E).card:ℝ)) ≤
      (8*C)^3 * ((E.card:ℝ) * √E.card + n * E.card / H) := by
  have hn : 0 < n := by linarith only [h.size]
  have hc := h.constant
  have hp : 0 < H := by linarith only [hH,hc]
  rcases S.eq_empty_or_nonempty with rfl|⟨g,hg⟩
  · rw [sum_empty,mul_zero]; positivity
  have ht' : t ≤ n/H := (hs g hg).trans ((Nat.cast_le.mpr (card_le_card inter_subset_left)).trans
    ((h.upper g).trans (div_le_div_of_nonneg_left hn.le hp hK)))
  apply restricted_scale hc hn (Nat.cast_nonneg _) (Nat.cast_nonneg S.card) hH ht ht'
  · rw [mul_comm,← nsmul_eq_mul,← sum_const]
    exact sum_le_sum hs
  have htrans : ∑ g ∈ S, (if g ∈ T then ((M g ∩ E).card:ℝ) else 0) ≤ E.card := by
    rw [← sum_filter,← Nat.cast_sum,← card_biUnion]
    · exact Nat.cast_le.mpr (card_le_card (biUnion_subset.mpr fun _ _ => inter_subset_right))
    · intro a ha b hb he
      exact (h.translations (mem_filter.mp ha).2 (mem_filter.mp hb).2 he).mono
        inter_subset_left inter_subset_left
  apply le_trans _ (add_le_add (h.pointLine S E) htrans)
  rw [← sum_add_distrib]
  exact sum_le_sum fun g _ => by split <;> simp

/-- The squared incidences above a lower cutoff, restricted to any collection
of lines. The error is linear in the number of lines. There is no dependence
on the number or sizes of the other parts in a partition. -/
theorem restricted_second_moment (h : MiddleGeometry M T n K C) (E : Finset Y)
    (hH : 8*C ≤ H) (hK : H ≤ K) (hk : K^2 ≤ n) :
    ∑ g, (if H ≤ ((M g ∩ E).card:ℝ) then ((M g ∩ E).card:ℝ)^2 else 0) ≤
      12 * log (2*n) * (8*C)^3 * ((E.card:ℝ) * √E.card + n * E.card / H) := by
  have hn : 0 < n := by linarith only [h.size]
  have hc := h.constant
  have hp : 1 ≤ H := by linarith only [hH,hc]
  have hp' := zero_lt_one.trans_le hp
  have hL := one_le_log_twice h.size
  have h₀ : H^2 ≤ n := (pow_le_pow_left₀ hp'.le hK 2).trans hk
  obtain ⟨m,_,hm,hl⟩ := exists_middle_scale hp h₀
  let a (g : G) := ((M g ∩ E).card : ℝ)
  let f (g : G) := if H ≤ a g then a g else 0
  let k (g : G) := max H (a g)
  have hf (g) : 0 ≤ f g := by unfold f a; split <;> positivity
  have hq (g) : k g ≤ 2^(m+1) * H := by
    refine max_le (le_mul_of_one_le_left hp'.le (one_le_pow₀ (by norm_num))) ?_
    exact le_trans (Nat.cast_le.mpr (card_le_card inter_subset_left))
      ((h.upper g).trans ((div_le_div_of_nonneg_left hn.le hp' hK).trans hm.le))
  have hfg : ∀ g, (if H ≤ a g then a g ^ 2 else 0) = k g * f g := by
    intro g
    by_cases hg : H ≤ a g
    · simp [f,k,hg,sq]
    · simp [f,hg]
  let D := (8*C)^3 * ((E.card:ℝ) * √E.card + n * E.card / H)
  have hd : 0 ≤ D := by unfold D; positivity
  refine le_trans (b:=∑ g, k g * f g) (sum_congr rfl (fun g _ => hfg g)).le ?_
  apply (sum_mul_le_dyadic hp' (fun g => le_max_left _ _) hq hf).trans
  refine le_trans (b:=2 * ∑ _ ∈ range (m+1+1), D) (mul_le_mul_of_nonneg_left
    (sum_le_sum fun i _ => ?_) (by norm_num)) ?_
  · let t := (2:ℝ)^i * H
    have ht : H ≤ t := le_mul_of_one_le_left hp'.le (one_le_pow₀ (by norm_num))
    let S := (univ.filter fun g => t ≤ k g).filter fun g => H ≤ a g
    change t * (∑ g ∈ univ.filter (fun g => t ≤ k g), if H ≤ a g then a g else 0) ≤ D
    rw [← sum_filter]
    apply tail_scale h E hH hK ht S
    intro g hg
    have hh := (mem_filter.mp (mem_filter.mp hg).1).2
    change t ≤ max H (a g) at hh
    rw [max_eq_right (mem_filter.mp hg).2] at hh
    exact hh
  · rw [sum_const,card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_add,Nat.cast_one,
      ← mul_assoc]
    exact le_trans (mul_le_mul_of_nonneg_right
      (show 2 * ((m:ℝ)+1+1) ≤ 12 * log (2*n) by linarith only [hl,hL]) hd)
      (by unfold D; rw [mul_assoc (12 * log (2*n))])

end PriceEntropy.MiddleGeometry
