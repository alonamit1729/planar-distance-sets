module

public import Application.MiddleIncidence
import Application.RichScale
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-!
# Rich motion tails directly from spatial incidences

Apply the incidence bound with the full set of lines. For translations
disjointness contributes at most the total number of lines. Above a fixed
cutoff the resulting inequality controls all the rich-motion tails we use.
-/

public section

open Finset

namespace PriceEntropy

variable {G Y : Type*} [Fintype G] [DecidableEq G] [Fintype Y] [DecidableEq Y]
  {M : G → Finset Y} {T : Finset G} {n K C : ℝ}

omit [Fintype G] in
/-- An incidence estimate applied to every line bounds the number of
motions with at least `r` matches. Pairwise disjoint translations account
for an extra term of at most the ambient area. -/
theorem all_lines_le (ha : (Fintype.card Y : ℝ) = n ^ 2)
    (ht : (T : Set G).PairwiseDisjoint M)
    (hs : ∀ (S : Finset G) (E : Finset Y),
      (∑ g ∈ S, if g ∈ T then (0 : ℝ) else ((M g ∩ E).card : ℝ)) ≤ C *
        ((S.card : ℝ) ^ (1 / 2 : ℝ) * (E.card : ℝ) ^ (3 / 4 : ℝ) +
          (S.card : ℝ) ^ (2 / 3 : ℝ) * (E.card : ℝ) ^ (1 / 3 : ℝ) * n ^ (1 / 3 : ℝ) +
          S.card + E.card))
    {r : ℝ} {S : Finset G} (hr : ∀ g ∈ S, r ≤ ((M g).card : ℝ)) :
    let m := (S.card : ℝ)
    r * m ≤ C * (m ^ (1 / 2 : ℝ) * (n ^ 2) ^ (3 / 4 : ℝ) +
      m ^ (2 / 3 : ℝ) * (n ^ 2) ^ (1 / 3 : ℝ) * n ^ (1 / 3 : ℝ) + m + n ^ 2) + n ^ 2 := by
  intro m
  have h₁ := hs S univ
  simp only [inter_univ, card_univ, ha] at h₁
  have h₂ : (∑ g ∈ S, if g ∈ T then ((M g).card : ℝ) else 0) ≤ n ^ 2 := by
    rw [← sum_filter, ← Nat.cast_sum, ← card_biUnion, ← ha]
    · exact Nat.cast_le.mpr (card_le_univ _)
    · intro a ha b hb he
      exact ht (mem_filter.mp ha).2 (mem_filter.mp hb).2 he
  refine le_trans ?_ (add_le_add h₁ h₂)
  unfold m
  rw [mul_comm, ← nsmul_eq_mul, ← sum_const, ← sum_add_distrib]
  refine sum_le_sum fun g hg => ?_
  by_cases h : g ∈ T <;> simpa [h] using hr g hg

/-- For a cutoff at least eight times the incidence constant, there is no
separate rich-motion hypothesis. The resulting common constant is `(8*C)²`. -/
theorem middleGeometry_of_incidence (hn : 2 ≤ n) (hK : 8 * C ≤ K) (hC : 1 ≤ C)
    (ha : (Fintype.card Y : ℝ) = n ^ 2)
    (hlo : ∀ g, K ≤ ((M g).card : ℝ)) (hhi : ∀ g, ((M g).card : ℝ) ≤ n / K)
    (ht : (T : Set G).PairwiseDisjoint M)
    (hs : ∀ (S : Finset G) (E : Finset Y),
      (∑ g ∈ S, if g ∈ T then (0 : ℝ) else ((M g ∩ E).card : ℝ)) ≤ C *
        ((S.card : ℝ) ^ (1 / 2 : ℝ) * (E.card : ℝ) ^ (3 / 4 : ℝ) +
          (S.card : ℝ) ^ (2 / 3 : ℝ) * (E.card : ℝ) ^ (1 / 3 : ℝ) * n ^ (1 / 3 : ℝ) +
          S.card + E.card))
    : MiddleGeometry M T n K ((8 * C) ^ 2) := by
  have hK' : 2 ≤ K := by linarith
  have hn' : 0 < n := by linarith
  have hc : C ≤ (8 * C) ^ 2 := by nlinarith
  refine ⟨hn, hK', hC.trans hc, ha, hlo, hhi, ht, ?_, ?_⟩
  · intro r hr
    let S := univ.filter fun g => r ≤ ((M g).card : ℝ)
    have hS : ∀ g ∈ S, r ≤ ((M g).card : ℝ) := fun _ hg => (mem_filter.mp hg).2
    rcases S.eq_empty_or_nonempty with he | ⟨g, hg⟩
    · change (S.card : ℝ) ≤ _
      rw [he, card_empty, Nat.cast_zero]
      positivity
    have hrn := (hS g hg).trans ((hhi g).trans (div_le_self hn'.le (by linarith)))
    exact rich_scale hC hn' (hK.trans hr) hrn (Nat.cast_nonneg _) (all_lines_le ha ht hs hS)
  · intro S E
    exact (hs S E).trans (mul_le_mul_of_nonneg_right hc (by positivity))

end PriceEntropy
