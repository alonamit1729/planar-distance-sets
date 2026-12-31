module

public import Reusable.Combinatorics.PopularExtraction
public import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The popular-sums extraction in §5.3

The hypotheses use raw populations and ordered-pair counts, clearing the
denominators in (5.6). Bad pairs may include the diagonal. The pruning is
by label, so (5.7) holds with the exact populations in the pruned sample.
-/

public section

open scoped Pointwise
open Finset
namespace PriceEntropy

/-- From the exceptional-pair bound to (5.7), with explicit constants. The
ambient population is `n`, the labeled subset is `P`, and `B` covers the bad
ordered pairs. For a sum `s`, the raw count `w s` equals `n^2` times its
normalized convolution mass. -/
theorem popular_extraction {α G : Type*} [DecidableEq α] [AddCommGroup G] [DecidableEq G]
    (P : Finset α) (f : α → G) (B : Finset (α × α)) {n ε T : ℝ}
    (hn : 0 < n) (hp : (P.card : ℝ) ≤ n) (hhalf : n ≤ 2 * P.card)
    (hε : ε ≤ 1/32) (hB : (B.card : ℝ) ≤ ε * n^2)
    (hgood :
      let m (i : G) : ℝ := (P.filter fun x => f x = i).card
      let w (s : G) : ℝ := ((P ×ˢ P).filter fun z => f z.1 + f z.2 = s).card
      ∀ x ∈ P, ∀ y ∈ P, (x,y) ∉ B → m (f x) ≤ T^2 * m (f y) ∧
        m (f y) ≤ T^2 * m (f x) ∧ m (f x) * n ≤ T^8 * w (f x + f y)) :
    ∃ E ⊆ P, (P.card : ℝ) - E.card ≤ 8 * ε * n ∧ P.card ≤ 2 * E.card ∧
      (∀ x ∈ P, f x ∈ E.image f → x ∈ E) ∧
      let X := E.image f
      let m (i : G) : ℝ := (E.filter fun x => f x = i).card
      ((X-X).card : ℝ) ≤ 4 * T^22 * X.card ∧
        ∀ i ∈ X, n ≤ 4 * T^4 * X.card * m i ∧ (X.card : ℝ) * m i ≤ T^4 * n := by
  have hP : P.Nonempty := card_pos.mp (Nat.cast_pos (α := ℝ) |>.mp (by linarith))
  have hs : 8 * B.card ≤ P.card^2 := by
    have hb := hB.trans (mul_le_mul_of_nonneg_right hε (sq_nonneg _))
    have hh := pow_le_pow_left₀ hn.le hhalf 2
    have hc : 8 * (B.card : ℝ) ≤ (P.card : ℝ)^2 := by linarith only [hb,hh]
    exact_mod_cast hc
  obtain ⟨E,he,hl,hh,hf,hx,havg⟩ := exists_small_sub_of_popular_sums P f B hP hs
    (sq_nonneg T) (show 0 ≤ T^8 by positivity) (by
      intro m w x hx y hy hxy
      obtain ⟨h1,h2,h3⟩ := hgood x hx y hy hxy
      exact ⟨h1,h2,(mul_le_mul_of_nonneg_left hp (show 0 ≤ m (f x) from Nat.cast_nonneg _)).trans h3⟩)
  refine ⟨E,he,?_,hh,hf,?_,?_⟩
  · have hle := card_le_card he
    have hl' : ((P.card : ℝ) - E.card) * P.card ≤ 4 * B.card := by
      rw [← Nat.cast_sub hle]
      exact_mod_cast hl
    have he' : 0 ≤ (P.card : ℝ) - E.card := sub_nonneg.mpr (Nat.cast_le.mpr hle)
    apply le_of_mul_le_mul_right _ hn
    linarith only [hl',mul_le_mul_of_nonneg_left hhalf he',hB]
  · rw [show 4 * T^22 = 4 * (T^2)^3 * (T^8)^2 by ring]
    exact hx
  · intro i hi
    have hsame : (E.filter fun x => f x = i) = (P.filter fun x => f x = i) := by
      ext x
      simp only [mem_filter]
      exact ⟨fun h => ⟨he h.1,h.2⟩,fun h => ⟨hf x h.1 (h.2.symm ▸ hi),h.2⟩⟩
    dsimp only
    rw [hsame, show T^4 = (T^2)^2 by ring]
    obtain ⟨hlo,hup⟩ := havg i hi
    exact ⟨by linarith only [hlo,hhalf],
      hup.trans (mul_le_mul_of_nonneg_left hp (sq_nonneg _))⟩

/-- The normalized statement (5.6) implies the extraction (5.7).
In the convolution, the mass function is zero off the occupied labels,
so summation over the first label's finite support suffices. -/
theorem popular_extraction_of_normalized {α G : Type*} [DecidableEq α] [AddCommGroup G]
    [DecidableEq G] (P : Finset α) (f : α → G) (B : Finset (α × α)) {n ε T : ℝ}
    (hn : 0 < n) (hp : (P.card : ℝ) ≤ n) (hhalf : n ≤ 2 * P.card)
    (hε : ε ≤ 1/32) (hB : (B.card : ℝ) ≤ ε * n^2) (hT : 0 < T)
    (hgood :
      let μ (i : G) : ℝ := (P.filter fun x => f x = i).card / n
      let ν (s : G) : ℝ := ∑ i ∈ P.image f, μ i * μ (s-i)
      ∀ x ∈ P, ∀ y ∈ P, (x,y) ∉ B →
        1 / T^2 ≤ μ (f x) / μ (f y) ∧ μ (f x) / μ (f y) ≤ T^2 ∧
        μ (f x) / T^8 ≤ ν (f x + f y)) :
    ∃ E ⊆ P, (P.card : ℝ) - E.card ≤ 8 * ε * n ∧ P.card ≤ 2 * E.card ∧
      (∀ x ∈ P, f x ∈ E.image f → x ∈ E) ∧
      let X := E.image f
      let m (i : G) : ℝ := (E.filter fun x => f x = i).card
      ((X-X).card : ℝ) ≤ 4 * T^22 * X.card ∧
        ∀ i ∈ X, n ≤ 4 * T^4 * X.card * m i ∧ (X.card : ℝ) * m i ≤ T^4 * n := by
  apply popular_extraction P f B hn hp hhalf hε hB
  intro m w
  let μ (i : G) := m i / n
  have hconv (s : G) : ∑ i ∈ P.image f, μ i * μ (s-i) = w s / n^2 := by
    unfold w
    rw [card_filter_sum_labels_eq_sum_mul, Nat.cast_sum, div_eq_mul_inv, sum_mul]
    refine sum_congr rfl fun i _ => ?_
    rw [Nat.cast_mul, sq, ← div_eq_mul_inv, ← div_mul_div_comm]
  intro x hx y hy hxy
  have hm : 0 < m (f y) := Nat.cast_pos.mpr
    (card_pos.mpr ⟨y, mem_filter.mpr ⟨hy,rfl⟩⟩)
  have hratio : 1 / T^2 ≤ μ (f x) / μ (f y) ∧ μ (f x) / μ (f y) ≤ T^2 ∧
      μ (f x) / T^8 ≤ ∑ i ∈ P.image f, μ i * μ (f x + f y-i) := hgood x hx y hy hxy
  rw [hconv] at hratio
  unfold μ at hratio
  rw [div_div_div_cancel_right₀ hn.ne'] at hratio
  obtain ⟨hlo,hup,hpop⟩ := hratio
  refine ⟨(div_le_iff₀ hm).mp hup, ?_, ?_⟩
  · rw [div_le_div_iff₀ (pow_pos hT 2) hm, one_mul, mul_comm] at hlo
    exact hlo
  · rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)] at hpop
    apply le_of_mul_le_mul_right _ hn
    linarith only [hpop]

end PriceEntropy
