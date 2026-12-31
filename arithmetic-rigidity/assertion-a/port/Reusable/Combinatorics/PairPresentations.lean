module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Finset.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Counting exceptions in two presentations of a relation

A record has two encodings by ordered pairs. The index of the ambient
fiber can depend on the encoding. A bad entry in either encoding is
charged via the size of its own fiber. The remaining records are charged
only in the first encoding.
-/

public section
open Finset Real
namespace Finset

variable {Ω α γ : Type*} [Fintype γ] [DecidableEq γ] [DecidableEq α]

/-- Charge records with one or more exceptional entries to exceptional
elements in the corresponding fibers. -/
theorem card_le_pairs_of_exceptional_entry
    (Q : Finset Ω) (a : Ω → γ) (p : Ω → α × α) (D : γ → Finset α)
    (r : γ → α → Prop) [∀ j, DecidablePred (r j)]
    (hinj : Function.Injective p) (hD : ∀ q ∈ Q, (p q).1 ∈ D (a q) ∧ (p q).2 ∈ D (a q))
    (hbad : ∀ q ∈ Q, ¬ (r (a q) (p q).1 ∧ r (a q) (p q).2)) :
    (Q.card : ℝ) ≤ 2 * ∑ j, ((D j).card : ℝ) * ((D j).filter fun z => ¬ r j z).card := by
  rw [card_eq_sum_card_fiberwise (f := a) (t := univ) (fun _ _ => mem_univ _),
      Nat.cast_sum, mul_sum]
  refine sum_le_sum fun j _ => ?_
  let E := (D j).filter fun z => ¬ r j z
  have h : (Q.filter fun q => a q = j).card ≤ ((D j ×ˢ E) ∪ (E ×ˢ D j)).card := by
    refine card_le_card_of_injOn p ?_ hinj.injOn
    intro q hmem
    obtain ⟨hq, rfl⟩ := mem_filter.mp hmem
    obtain ⟨hx, hy⟩ := hD q hq
    by_cases he : r (a q) (p q).1
    · exact mem_union_left _ (mem_product.mpr ⟨hx, mem_filter.mpr
        ⟨hy, fun h' => hbad q hq ⟨he,h'⟩⟩⟩)
    · exact mem_union_right _ (mem_product.mpr ⟨mem_filter.mpr ⟨hx,he⟩,hy⟩)
  have hh := h.trans (card_union_le _ _)
  rw [card_product, card_product] at hh
  refine (Nat.cast_le (α := ℝ) |>.mpr hh).trans ?_
  rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul]
  change _ ≤ 2 * ((D j).card * (E.card : ℝ))
  exact le_of_eq (by ring)

/-- A two-order comparison estimate with aggregate first and second
moments. In each fiber the exceptional element count costs at most
`u + v √E`, and the surviving exceptional pairs cost at most `w E`.
No independence or disjointness between the two presentations is needed. -/
theorem card_le_of_two_pair_presentations
    (Q : Finset Ω) (a a' : Ω → γ) (p p' : Ω → α × α) (D : γ → Finset α)
    (r : γ → α → Prop) [∀ j, DecidablePred (r j)]
    (k E : γ → ℝ) {u v w H₁ H₂ H₃ : ℝ}
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hw : 0 ≤ w)
    (hinj : Function.Injective p) (hinj' : Function.Injective p')
    (hD : ∀ q ∈ Q, (p q).1 ∈ D (a q) ∧ (p q).2 ∈ D (a q))
    (hD' : ∀ q ∈ Q, (p' q).1 ∈ D (a' q) ∧ (p' q).2 ∈ D (a' q))
    (hk : ∀ j, ((D j).card : ℝ) ≤ k j) (hE : ∀ j, 0 ≤ E j)
    (hbad : ∀ j, (((D j).filter fun z => ¬ r j z).card : ℝ) ≤ u + v * √(E j))
    (h₁ : ∑ j, k j ≤ H₁) (h₂ : ∑ j, k j ^ 2 ≤ H₂) (h₃ : ∑ j, E j ≤ H₃)
    (hs : ∀ j, ∀ B ⊆ Q, (∀ q ∈ B, a q = j ∧ r j (p q).1 ∧ r j (p q).2 ∧
         r (a' q) (p' q).1 ∧ r (a' q) (p' q).2) → (B.card : ℝ) ≤ w * E j) :
    (Q.card : ℝ) ≤ 4 * (u * H₁ + v * (√H₂ * √H₃)) + w * H₃ := by
  have hm : ∑ j, ((D j).card : ℝ) * ((D j).filter fun z => ¬ r j z).card ≤
      u * H₁ + v * (√H₂ * √H₃) := by
    have hcs : ∑ j, k j * √(E j) ≤ √H₂ * √H₃ := by
      refine (Real.sum_mul_le_sqrt_mul_sqrt univ k (fun j => √(E j))).trans ?_
      simp only [sq_sqrt (hE _)]
      exact mul_le_mul (sqrt_le_sqrt h₂) (sqrt_le_sqrt h₃) (sqrt_nonneg _) (sqrt_nonneg _)
    calc
      _ ≤ ∑ j, (u * k j + v * (k j * √(E j))) := by
        refine sum_le_sum fun j _ => ?_
        exact (mul_le_mul (hk j) (hbad j) (Nat.cast_nonneg _)
          ((Nat.cast_nonneg _).trans (hk j))).trans_eq (by ring)
      _ ≤ _ := by
        rw [sum_add_distrib, ← mul_sum, ← mul_sum]
        exact add_le_add (mul_le_mul_of_nonneg_left h₁ hu) (mul_le_mul_of_nonneg_left hcs hv)
  let A (q : Ω) := r (a q) (p q).1 ∧ r (a q) (p q).2
  let A' (q : Ω) := r (a' q) (p' q).1 ∧ r (a' q) (p' q).2
  let B := Q.filter A
  let C := B.filter A'
  have he := (card_le_pairs_of_exceptional_entry (Q.filter fun q => ¬ A q) a p D r hinj
    (fun q h => hD q (mem_filter.mp h).1) (fun _ h => (mem_filter.mp h).2)).trans
    (mul_le_mul_of_nonneg_left hm (by norm_num))
  have he' := (card_le_pairs_of_exceptional_entry (B.filter fun q => ¬ A' q) a' p' D r hinj'
    (fun q h => hD' q (mem_filter.mp (mem_filter.mp h).1).1) (fun _ h => (mem_filter.mp h).2)).trans
    (mul_le_mul_of_nonneg_left hm (by norm_num))
  have hc : (C.card : ℝ) ≤ w * H₃ := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left h₃ hw)
    rw [card_eq_sum_card_fiberwise (f := a) (t := univ) (fun _ _ => mem_univ _),
      Nat.cast_sum, mul_sum]
    refine sum_le_sum fun j _ => hs j _ (fun q h => (mem_filter.mp
      (mem_filter.mp (mem_filter.mp h).1).1).1) ?_
    intro q h
    obtain ⟨hcq, rfl⟩ := mem_filter.mp h
    obtain ⟨hbq, hr⟩ := mem_filter.mp hcq
    exact ⟨rfl, (mem_filter.mp hbq).2.1, (mem_filter.mp hbq).2.2, hr⟩
  have hq : (B.card : ℝ) + (Q.filter fun q => ¬ A q).card = Q.card := by
    exact_mod_cast card_filter_add_card_filter_not (s := Q) A
  have hb : (C.card : ℝ) + (B.filter fun q => ¬ A' q).card = B.card := by
    exact_mod_cast card_filter_add_card_filter_not (s := B) A'
  linarith only [hq, hb, hc, he, he']

end Finset
