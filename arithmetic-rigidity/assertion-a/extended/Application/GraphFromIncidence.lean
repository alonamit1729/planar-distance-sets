module

public import Application.EmbeddingAgreement
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import all Application.EmbeddingAgreement
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# From complex point-line incidences to the rich graphs in §2.5

For small real thresholds the linear term in the incidence bound can
dominate the entire lower bound. Charge each graph to a determining
ordered pair of sample points in this range.
-/

public section

open Finset

namespace PriceEntropy

/-- The external complex Szemerédi–Trotter incidence inequality, restricted to
nonvertical lines. Points may have repeated first coordinates. Each graph line
is encoded uniquely by its slope and intercept. -/
@[expose] def ComplexGraphIncidence (B : ℝ) : Prop :=
  ∀ P L : Finset (ℂ × ℂ),
    (∑ a ∈ L, ((P.filter fun y => y.2 = a.1 * y.1 + a.2).card : ℝ)) ≤
      B * (((P.card : ℝ) * L.card) ^ (2 / 3 : ℝ) + P.card + L.card)

private theorem rich_graph_scale {B n m j : ℝ} (hb : 1 ≤ B)
    (hn : 0 ≤ n) (hm : 0 ≤ m) (hj : 2 ≤ j) (hpair : m ≤ n ^ 2)
    (hinc : j * m ≤ B * ((n * m) ^ (2 / 3 : ℝ) + n + m)) :
    m ≤ (4 * B) ^ 3 * n ^ 2 / j ^ 3 + (4 * B) ^ 3 * n / j := by
  have hj' := zero_lt_two.trans_le hj
  have hb' := zero_lt_one.trans_le hb
  by_cases hsmall : j ≤ 2 * B
  · refine le_add_of_le_of_nonneg ((le_div_iff₀ (by positivity)).mpr ?_) (by positivity)
    rw [mul_comm m]
    exact mul_le_mul (pow_le_pow_left₀ hj'.le (by linarith) _) hpair hm (by positivity)
  have hsplit : j * m ≤ 4 * B * n ∨ j * m ≤ 4 * B * (n * m) ^ (2 / 3 : ℝ) := by
    by_contra! h
    linarith only [hinc, h.1, h.2, mul_le_mul_of_nonneg_right (not_le.mp hsmall).le hm]
  rcases hsplit with h | h
  · refine le_add_of_nonneg_of_le (by positivity) ((le_div_iff₀ hj').mpr ?_)
    rw [mul_comm m]
    exact h.trans (mul_le_mul_of_nonneg_right (le_self_pow₀ (by linarith) (by decide)) hn)
  · by_cases hm0 : m = 0
    · rw [hm0]
      positivity
    have h3 := pow_le_pow_left₀ (mul_nonneg hj'.le hm) h 3
    rw [mul_pow, mul_pow, ← Real.rpow_mul_natCast (mul_nonneg hn hm), Nat.cast_ofNat,
      show (2 / 3 : ℝ) * 3 = 2 by norm_num, Real.rpow_two] at h3
    refine le_add_of_le_of_nonneg ((le_div_iff₀ (by positivity)).mpr ?_) (by positivity)
    apply le_of_mul_le_mul_right _ (sq_pos_of_ne_zero hm0)
    calc
      _ = j ^ 3 * m ^ 3 := by ring
      _ ≤ (4 * B) ^ 3 * (n * m) ^ 2 := h3
      _ = _ := by ring

universe u

/-- Convert an incidence bound for actual finite point and line sets into the
rich-line estimate used for an injectively indexed graph. Real thresholds
down to two and empty sets are included. -/
theorem ComplexGraphIncidence.rich {B : ℝ} (h : ComplexGraphIncidence B) (hb : 1 ≤ B) :
    ComplexGraphLineBound.{u} ((4 * B) ^ 3) := by
  intro Y _ z w hz L j hj hL
  classical
  let T (a : ℂ × ℂ) := univ.filter fun y => w y = a.1 * z y + a.2
  refine rich_graph_scale hb (by positivity) (by positivity) hj ?_ ?_
  · -- Every rich line occurs in the image of the ordered-pair interpolation map.
    let line (p : Y × Y) : ℂ × ℂ :=
      let u := (w p.1 - w p.2) / (z p.1 - z p.2)
      (u, w p.1 - u * z p.1)
    have hsub : L ⊆ univ.image line := by
      intro a ha
      have ht : 2 ≤ (T a).card := by exact_mod_cast hj.trans (hL a ha)
      obtain ⟨i, hi, k, hk, hne⟩ := one_lt_card.mp ht
      have hi' := (mem_filter.mp hi).2
      have hk' := (mem_filter.mp hk).2
      have hu : (w i - w k) / (z i - z k) = a.1 := by
        rw [div_eq_iff (sub_ne_zero.mpr (hz.ne hne)), hi', hk']
        ring
      refine mem_image.mpr ⟨(i, k), mem_univ _, ?_⟩
      dsimp only [line]
      rw [hu, hi', add_sub_cancel_left]
    have hc := (card_le_card hsub).trans card_image_le
    rw [card_univ, Fintype.card_prod, ← sq] at hc
    exact_mod_cast hc
  · -- Transfer each graph count to the exact incidence sum, without multiplicity.
    let f (y : Y) := (z y, w y)
    have hf : Function.Injective f := fun _ _ he => hz (congrArg Prod.fst he)
    have hinc := h (univ.image f) L
    rw [card_image_of_injective _ hf, card_univ] at hinc
    refine le_trans ?_ hinc
    calc
      j * L.card = ∑ _a ∈ L, j := by rw [sum_const, nsmul_eq_mul, mul_comm]
      _ ≤ _ := by
        refine sum_le_sum fun a ha => ?_
        rw [filter_image, card_image_of_injective _ hf]
        exact hL a ha

end PriceEntropy
