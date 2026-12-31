module

public import Reusable.Analysis.MassRadius
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.Finset.Prod
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

/-!
# Radius selection and separated pairs for the planar normalization

A product bound between an inner ball and a far exterior is effective
at the least radius attaining the prescribed mass. Discarding that
exterior leaves a bounded set with few points in every quarter-radius
ball and many ordered pairs separated at the same scale.
-/

public section
open Finset
namespace PriceEntropy

/-- Select the centre and radius for the §6.4 normalization. The loss
is at most the mass threshold. Every quarter-radius ball misses enough
points to give the separated-pair count, including when the ball is
centred at one of the surviving points. -/
theorem exists_mass_normalization {Y : Type*} [DecidableEq Y] (S : Finset Y)
    (Z : Y → ℂ) (hZ : Function.Injective Z) {n m ε : ℝ} (hm : 1 < m) (hm' : 8*m ≤ n)
    (hs : 3*n ≤ 4*(S.card : ℝ))
    (hsep : ∀ (c : ℂ) (r : ℝ), 0 < r →
      ((S.filter fun x => 512*r ≤ ε * ‖Z x-c‖).card : ℝ) *
      ((S.filter fun y => ‖Z y-c‖ ≤ r).card : ℝ) ≤ m^2) :
    ∃ (c : ℂ) (r : ℝ) (P : Finset Y), 0 < r ∧ P ⊆ S ∧ (S.card : ℝ) - P.card ≤ m ∧
      (∀ x ∈ P, ε * ‖Z x-c‖ < 512*r) ∧
      (∀ b : ℂ, ((P.filter fun x => ‖Z x-b‖ ≤ r/4).card : ℝ) < m) ∧
      n^2 ≤ 8 * (((P ×ˢ P).filter fun p => r/4 ≤ ‖Z p.1-Z p.2‖).card : ℝ) := by
  obtain ⟨c,r,hr,hball,hsmall⟩ := exists_mass_radius S Z hZ hm (by linarith only [hm,hm',hs])
  simp only [dist_eq_norm] at hball hsmall
  let F := S.filter fun x => 512*r ≤ ε * ‖Z x-c‖
  let P := S \ F
  have hF : (F.card : ℝ) ≤ m := by
    apply (mul_le_mul_iff_left₀ (zero_lt_one.trans hm)).mp
    rw [← sq]
    exact (mul_le_mul_of_nonneg_left hball (Nat.cast_nonneg _)).trans (hsep c r hr)
  have hP : P ⊆ S := sdiff_subset
  have hloss : (S.card : ℝ) - P.card ≤ m := by
    have hsum : (P.card : ℝ) + F.card = S.card := by
      exact_mod_cast card_sdiff_add_card_eq_card (show F ⊆ S from filter_subset _ _)
    linarith only [hsum,hF]
  have hlight (b : ℂ) : ((P.filter fun x => ‖Z x-b‖ ≤ r/4).card : ℝ) < m :=
    lt_of_le_of_lt (Nat.cast_le.mpr (card_le_card (filter_subset_filter _ hP))) (hsmall b)
  refine ⟨c,r,P,hr,hP,hloss,?_,hlight,?_⟩
  · intro x hx
    obtain ⟨hx,hx'⟩ := mem_sdiff.mp hx
    exact lt_of_not_ge fun he => hx' (mem_filter.mpr ⟨hx,he⟩)
  have hfar (x : Y) :
      n/2 ≤ ((P.filter fun y => r/4 ≤ ‖Z x - Z y‖).card : ℝ) := by
    have hclose : ((P.filter fun y => ¬ r/4 ≤ ‖Z x - Z y‖).card : ℝ) < m := by
      refine lt_of_le_of_lt (Nat.cast_le.mpr (card_le_card ?_)) (hlight (Z x))
      intro y hy
      obtain ⟨hy,hy'⟩ := mem_filter.mp hy
      exact mem_filter.mpr ⟨hy,(norm_sub_rev _ _).trans_le (lt_of_not_ge hy').le⟩
    have hcount := congrArg (Nat.cast : ℕ → ℝ)
      (card_filter_add_card_filter_not (s := P) (fun y => r/4 ≤ ‖Z x - Z y‖))
    rw [Nat.cast_add] at hcount
    linarith only [hcount,hclose,hloss,hs,hm']
  have hmany : (P.card : ℝ) * (n/2) ≤
      (((P ×ˢ P).filter fun p => r/4 ≤ ‖Z p.1-Z p.2‖).card : ℝ) := by
    rw [card_filter, sum_product, Nat.cast_sum]
    refine le_trans (le_of_eq (show (P.card : ℝ) * (n/2) = ∑ _ ∈ P, n/2 by
      rw [sum_const,nsmul_eq_mul])) (sum_le_sum ?_)
    intro x _
    simpa only [card_filter] using hfar x
  have hn : 0 ≤ n/2 := by linarith only [hm,hm']
  have hkeep : n/2 ≤ (P.card : ℝ) := by linarith only [hm,hm',hs,hloss]
  linarith only [hmany,mul_le_mul_of_nonneg_right hkeep hn,sq_nonneg n]

end PriceEntropy
