module

public import Application.ExceptionalPairs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Normalized exceptional-pair budgets for §5.3

A raw comparison count permits a separate set of discarded segments.
The probability version allows arbitrary omitted comparison events.
Both bounds include the diagonal of the original ordered-pair sample.
-/

public section
open Finset Real InformationTheory
namespace PriceEntropy

section OrderedCases

variable {Y : Type*} [Fintype Y] [DecidableEq Y] {x : Y → ℂ}
local notation "Pairs" => ((Y × Y) × (Y × Y))
local notation "n" => (Fintype.card Y : ℝ)
local notation "L" => log (2 * n)

/-- The exceptional fraction in (5.6) from counts. The discarded
segments `D` need only be charged once, regardless of the number of
comparisons containing one of them. -/
theorem popular_pair_count (hx : Function.Injective x) (hn : 2 ≤ n)
    (hd : ((segmentLengths x).card : ℝ) ≤ n / (L^(9/20:ℝ)))
    {P : Finset Y} {B D : Finset (Y × Y)} (hb : B ⊆ P ×ˢ P)
    {U V : Finset Pairs} (hv : ∀ q ∈ V, IsComparison x q)
    (he : ∀ q ∈ allComparisons x, (q.1.1,q.2.1) ∈ B \ D → (q.1.2,q.2.2) ∈ B \ D → q ∈ U ∪ V)
    {a A C : ℝ} (hD : (D.card : ℝ) ≤ a * n^2) (hU : (U.card : ℝ) ≤ A * n^3)
    (hV : (V.card : ℝ) ≤ (8*C+1)*n^3) :
    (B.card : ℝ) ≤ (a + 1/n + √((A + (8*C+1)) / (L^(9/20:ℝ)))) * n^2 := by
  have hn' : 0 < n := by linarith
  have h := (exceptional_pairs_of_comparisons hx hn hd
    ((sdiff_subset (s := B) (t := D)).trans hb) hv he).1
  have hB : (B.card : ℝ) ≤ (B \ D).card + (D.card : ℝ) := by
    have hi : (B ∩ D).card ≤ D.card := card_le_card inter_subset_right
    exact_mod_cast (card_sdiff_add_card_inter B D).symm.trans_le (Nat.add_le_add_left hi _)
  have hp : (P.card : ℝ) ≤ n := Nat.cast_le.mpr (card_le_univ P)
  have hs : √(((U.card:ℝ) + V.card) * (segmentLengths x).card) ≤
      √((A + (8*C+1)) / (L^(9/20:ℝ))) * n^2 := by
    have hv' := add_le_add hU hV
    refine (sqrt_le_sqrt (mul_le_mul hv' hd (Nat.cast_nonneg _)
      ((show 0 ≤ (U.card:ℝ) + V.card by positivity).trans hv'))).trans_eq ?_
    rw [show (A*n^3 + (8*C+1)*n^3) * (n / (L^(9/20:ℝ))) =
      (n^2)^2 * ((A + (8*C+1)) / (L^(9/20:ℝ))) by ring,
      sqrt_mul (sq_nonneg _), sqrt_sq (sq_nonneg _), mul_comm]
  calc
    _ ≤ n + √((A + (8*C+1)) / (L^(9/20:ℝ))) * n^2 + a*n^2 :=
      hB.trans (add_le_add (h.trans (add_le_add hp hs)) hD)
    _ = _ := by field_simp; ring

/-- The exceptional fraction in (5.6) from the uniform segment law.
The event `U` is charged by probability. Only `V` requires a count. -/
theorem popular_pair_probability (hx : Function.Injective x) (hn : 2 ≤ n)
    (hd : ((segmentLengths x).card : ℝ) ≤ n / (L^(9/20:ℝ)))
    {P : Finset Y} {B : Finset (Y × Y)} (hb : B ⊆ P ×ˢ P)
    {U V : Finset Pairs} (hv : ∀ q ∈ V, IsComparison x q)
    (he : ∀ q ∈ allComparisons x, (q.1.1,q.2.1) ∈ B → (q.1.2,q.2.2) ∈ B → q ∈ U ∪ V)
    {p C : ℝ} (hU : (∑ q ∈ U, uniformSegmentWeight x q) ≤ p)
    (hV : (V.card : ℝ) ≤ (8*C+1)*n^3) :
    (B.card : ℝ) ≤ (1/n + √(p + 2 * √((8*C+1) / (L^(9/20:ℝ))))) * n^2 := by
  have hn' : 0 < n := by linarith
  have hp : (P.card : ℝ) ≤ n := Nat.cast_le.mpr (card_le_univ P)
  have hLog : 0 < L := Real.log_pos (by linarith only [hn])
  have hs : (V.card:ℝ) / (n^3 * (L^(9/20:ℝ))) ≤ (8*C+1) / (L^(9/20:ℝ)) := by
    refine (div_le_div_of_nonneg_right hV (by positivity)).trans_eq ?_
    rw [mul_comm _ (n^3), mul_div_mul_left _ _ (pow_pos hn' 3).ne']
  have ht : n * (n-1) ≤ n^2 := by
    rw [sq]
    exact mul_le_mul_of_nonneg_left (sub_le_self _ zero_le_one) hn'.le
  calc
    _ ≤ n + n^2 * √(p + 2 * √((8*C+1) / (L^(9/20:ℝ)))) :=
      (exceptional_pairs_of_comparisons hx hn hd hb hv he).2.trans
        (add_le_add hp (mul_le_mul ht (sqrt_le_sqrt (add_le_add hU
          (mul_le_mul_of_nonneg_left (sqrt_le_sqrt hs) (by norm_num))))
          (sqrt_nonneg _) (sq_nonneg _)))
    _ = _ := by field_simp

end OrderedCases

open Filter

private theorem eventually_diagonal_budget (M r : ℝ) (hr : 0 < r) (hr' : r ≤ 1) :
    ∀ᶠ L : ℝ in atTop, ∀ {n : ℝ}, 0 < n → L = log (2*n) →
      1 ≤ L ∧ 1/n ≤ 1/L^r ∧ M/L^r ≤ 1/32 := by
  filter_upwards [eventually_ge_atTop (1:ℝ), (tendsto_rpow_atTop hr).eventually
    (eventually_ge_atTop (32*M))] with L hL hm
  intro n hn he
  have hl := zero_lt_one.trans_le hL
  have ht : L ≤ n := by
    rw [he,log_le_iff_le_exp (by positivity)]
    calc
      _ ≤ (n/2+1)^2 := by linarith only [sq_nonneg (n/2-1)]
      _ ≤ (exp (n/2))^2 := pow_le_pow_left₀ (by positivity) (add_one_le_exp _) 2
      _ = exp n := by rw [sq, ← exp_add, add_halves]
  exact ⟨hL, div_le_div_of_nonneg_left zero_le_one (rpow_pos_of_pos hl r)
    ((rpow_le_self_of_one_le hL hr').trans ht), (div_le_iff₀
      (rpow_pos_of_pos hl r)).mpr (by linarith only [hm])⟩

/-- For the counting application with `F n²/L^0.15` omitted segments and
`F n³ L^0.15` omitted comparisons, the exceptional fraction is bounded by
an explicit multiple of `L^(-0.15)`, eventually small enough for extraction. -/
theorem eventually_popular_count_threshold {C F : ℝ} (hC : 0 ≤ C) (hF : 0 ≤ F) :
    ∀ᶠ L : ℝ in atTop, ∀ {n : ℝ}, 0 < n → L = log (2*n) →
      F / L^(3/20:ℝ) + 1/n + √((F * L^(3/20:ℝ) + (8*C+1)) / (L^(9/20:ℝ))) ≤
        (F + 1 + √(F + (8*C+1))) / L^(3/20:ℝ) ∧
      (F + 1 + √(F + (8*C+1))) / L^(3/20:ℝ) ≤ 1/32 := by
  filter_upwards [eventually_diagonal_budget (F + 1 + √(F + (8*C+1))) (3/20)
    (by norm_num) (by norm_num)] with L h
  intro n hn he
  obtain ⟨hL,hd,hb⟩ := h hn he
  have hl := zero_lt_one.trans_le hL
  have hh : L^(3/20:ℝ) * (L^(3/20:ℝ))^2 ≤ (L^(9/20:ℝ)) := by
    rw [← rpow_mul_natCast hl.le, ← rpow_add hl]
    exact rpow_le_rpow_of_exponent_le hL (by norm_num)
  refine ⟨?_, hb⟩
  conv_rhs => rw [add_div, add_div]
  refine add_le_add (add_le_add le_rfl hd) (sqrt_le_iff.mpr ⟨by positivity, ?_⟩)
  rw [div_pow, sq_sqrt (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]
  calc
    _ ≤ ((F + (8*C+1)) * L^(3/20:ℝ)) * (L^(3/20:ℝ))^2 := by
      conv_rhs => rw [add_mul]
      exact mul_le_mul_of_nonneg_right (add_le_add le_rfl (le_mul_of_one_le_right
        (by positivity) (one_le_rpow hL (by norm_num)))) (sq_nonneg _)
    _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hh (by positivity)

/-- For an omitted comparison event of probability at most `F/L^0.005`,
the ordered-pair loss is bounded by an explicit multiple of `L^(-0.0025)`.
This includes both the counting exceptions and the diagonal. -/
theorem eventually_popular_probability_threshold {C F : ℝ} (hC : 0 ≤ C) (hF : 0 ≤ F) :
    ∀ᶠ L : ℝ in atTop, ∀ {n : ℝ}, 0 < n → L = log (2*n) →
      1/n + √(F/L^(1/200:ℝ) + 2*√((8*C+1) / (L^(9/20:ℝ)))) ≤
        (1 + √(F + 2*√(8*C+1))) / L^(1/400:ℝ) ∧
      (1 + √(F + 2*√(8*C+1))) / L^(1/400:ℝ) ≤ 1/32 := by
  filter_upwards [eventually_diagonal_budget (1 + √(F + 2*√(8*C+1))) (1/400)
    (by norm_num) (by norm_num)] with L h
  intro n hn he
  obtain ⟨hL,hd,hb⟩ := h hn he
  have hl := zero_lt_one.trans_le hL
  have hh : L^(1/200:ℝ) ≤ √(L^(9/20:ℝ)) := by
    rw [sqrt_eq_rpow, ← rpow_mul hl.le]
    exact rpow_le_rpow_of_exponent_le hL (by norm_num)
  refine ⟨?_,hb⟩
  conv_rhs => rw [add_div]
  refine add_le_add hd (sqrt_le_iff.mpr ⟨by positivity, ?_⟩)
  rw [div_pow, sq_sqrt (by positivity), ← rpow_mul_natCast hl.le,
    show (1/400:ℝ) * ↑(2:ℕ) = 1/200 by norm_num, add_div F,
    sqrt_div (by positivity), mul_div_assoc]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_left (sqrt_nonneg _) (by positivity) hh) (by norm_num))

end PriceEntropy
