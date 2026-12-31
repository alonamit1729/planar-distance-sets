module

public import Reusable.Combinatorics.DyadicIncidence
public import Reusable.Combinatorics.IncidencePairs
public import Application.IncidenceScale
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Direct counting for the first match of a comparison

Price §2.1–2.2. Sum the point-line estimate on full rich-motion tails,
restricting the lines to the event of interest. This bounds the required mixed
moment directly without a Cauchy–Schwarz loss in the cutoff exponent.
-/

public section

open Finset Real

namespace PriceEntropy

variable {G Y Ω : Type*} [Fintype G] [DecidableEq G] [Fintype Y] [DecidableEq Y]
  {M : G → Finset Y} {T : Finset G} {n K C : ℝ}

/-- Incidence inputs with a common majorant for the two absolute constants.
The labels are middle motions, `M g` is the set of matches in an ambient square
of size `n²`, and `T` consists of translations. The two external inequalities are
the Guth–Katz rich-motion estimate and the point-line estimate of §2.1,
the latter with the number of nontranslation points relaxed to the total count. -/
structure MiddleGeometry (M : G → Finset Y) (T : Finset G) (n K C : ℝ) : Prop where
  size : 2 ≤ n
  cutoff : 2 ≤ K
  constant : 1 ≤ C
  area : (Fintype.card Y : ℝ) = n ^ 2
  lower : ∀ g, K ≤ ((M g).card : ℝ)
  upper : ∀ g, ((M g).card : ℝ) ≤ n / K
  translations : (T : Set G).PairwiseDisjoint M
  rich : ∀ t : ℝ, K ≤ t →
    ((univ.filter fun g => t ≤ ((M g).card : ℝ)).card : ℝ) ≤ C * n ^ 3 / t ^ 2
  pointLine : ∀ (S : Finset G) (E : Finset Y),
    (∑ g ∈ S, if g ∈ T then (0 : ℝ) else ((M g ∩ E).card : ℝ)) ≤ C *
      ((S.card : ℝ) ^ (1 / 2 : ℝ) * (E.card : ℝ) ^ (3 / 4 : ℝ) +
        (S.card : ℝ) ^ (2 / 3 : ℝ) * (E.card : ℝ) ^ (1 / 3 : ℝ) * n ^ (1 / 3 : ℝ) +
        S.card + E.card)

namespace MiddleGeometry

private theorem translations_le (h : MiddleGeometry M T n K C) (E : Finset Y) :
    ∑ g ∈ T, ((M g).card : ℝ) * ((M g ∩ E).card : ℝ) ≤ n ^ 3 / K := by
  have hn := h.size
  have hk := h.cutoff
  have ht : ∑ g ∈ T, ((M g).card : ℝ) ≤ n ^ 2 := by
    rw [← Nat.cast_sum, ← card_biUnion h.translations, ← h.area]
    exact_mod_cast card_le_univ _
  calc
    _ ≤ ∑ g ∈ T, n / K * ((M g).card : ℝ) := by
      refine sum_le_sum fun g _ => mul_le_mul (h.upper g) ?_ (by positivity) (by positivity)
      exact_mod_cast card_le_card (show M g ∩ E ⊆ M g from inter_subset_left)
    _ ≤ n / K * n ^ 2 := by rw [← mul_sum]; exact mul_le_mul_of_nonneg_left ht (by positivity)
    _ = _ := by ring

/-- A direct mixed incidence estimate. The cutoff error is `K^(-1/3)`,
compared with `K^(-1/8)` in the preimage argument after (2.5). -/
theorem mixed_moment_le (h : MiddleGeometry M T n K C) (E : Finset Y) :
    ∑ g, ((M g).card : ℝ) * ((M g ∩ E).card : ℝ) ≤
      40 * C ^ 2 * (n ^ 3 * log (2 * n)) *
        (((E.card : ℝ) / n ^ 2) ^ (3 / 4 : ℝ) + K ^ (-(1 / 3) : ℝ)) := by
  have hn : 0 < n := by linarith [h.size]
  have hk : 1 ≤ K := by linarith [h.cutoff]
  have hK : 0 < K := by linarith
  let α := (E.card : ℝ) / n ^ 2
  have ha : 0 ≤ α := by unfold α; positivity
  have ha' : α ≤ 1 := by
    apply (div_le_one (by positivity : 0 < n ^ 2)).mpr
    rw [← h.area]
    exact_mod_cast card_le_univ E
  have hL := one_le_log_twice h.size
  rcases isEmpty_or_nonempty G with hem | hne
  · simp only [univ_eq_empty, sum_empty]
    positivity
  obtain ⟨g₀⟩ := hne
  have hk2 : K ^ 2 ≤ n := by
    rw [sq]
    exact (le_div_iff₀ hK).mp ((h.lower g₀).trans (h.upper g₀))
  obtain ⟨m, hm, hm', hl⟩ := exists_middle_scale hk hk2
  let k (g : G) := ((M g).card : ℝ)
  let f (g : G) := if g ∈ T then (0 : ℝ) else ((M g ∩ E).card : ℝ)
  have hf (g) : 0 ≤ f g := by unfold f; split <;> positivity
  have hd : ∑ g, k g * f g ≤
      2 * (((↑(m + 1 : ℕ) : ℝ) + 1) * (C ^ 2 * n ^ 3 * α ^ (3 / 4 : ℝ)) +
      10 * (C ^ 2 * n ^ 3) / K ^ (1 / 3 : ℝ) + 2 * (C ^ 2 * n ^ 3) / K +
      2 * (C ^ 2 * n ^ 2) * (2 ^ (m + 1) * K)) := by
    apply sum_mul_le_of_dyadic_incidence hK h.lower
      (fun g => (h.upper g).trans hm'.le) hf (by positivity) (by positivity)
      (by positivity)
    intro i _
    have ht : K ≤ 2 ^ i * K := le_mul_of_one_le_left hK.le (one_le_pow₀ (by norm_num))
    exact incidence_scale h.constant hn (hK.trans_le ht) ha ha' (by positivity) (h.rich _ ht)
      (Nat.cast_nonneg E.card) (div_mul_cancel₀ _ (by positivity : n ^ 2 ≠ 0)).symm.le
      (h.pointLine _ E)
  have heq : ∑ g, k g * ((M g ∩ E).card : ℝ) = (∑ g, k g * f g) +
      ∑ g ∈ T, k g * ((M g ∩ E).card : ℝ) := by
    have heu : T = univ.filter fun g => g ∈ T := by ext; simp
    conv_rhs => rhs; lhs; rw [heu]
    rw [sum_filter, ← sum_add_distrib]
    apply sum_congr rfl
    intro g _
    by_cases hg : g ∈ T <;> simp [f, hg]
  exact heq.trans_le ((add_le_add hd (h.translations_le E)).trans
    (middle_rescale h.size hk h.constant ha hm hl))

/-- The direct mixed-moment bound controls preimages of every event under
projection onto the first match of an ordered comparison. -/
theorem first_match_preimage_le (h : MiddleGeometry M T n K C) {s : Finset Ω}
    {motion : Ω → G} {a b : Ω → Y}
    (hi : Set.InjOn (fun i => (motion i, a i, b i)) s)
    (hm : ∀ i ∈ s, a i ∈ M (motion i) ∧ b i ∈ M (motion i)) (E : Finset Y) :
    ((s.filter fun i => a i ∈ E).card : ℝ) ≤
      40 * C ^ 2 * (n ^ 3 * log (2 * n)) *
        (((E.card : ℝ) / n ^ 2) ^ (3 / 4 : ℝ) + K ^ (-(1 / 3) : ℝ)) := by
  refine le_trans ?_ (h.mixed_moment_le E)
  exact_mod_cast card_preimage_le_sum_incident_pairs hi hm E

/-- An arbitrary family of smaller match sets has a bounded sum of squares.
There is no lower bound required on their sizes. -/
theorem sum_sq_le (h : MiddleGeometry M T n K C)
    {S : G → Finset Y} (hs : ∀ g, S g ⊆ M g) :
    ∑ g, ((S g).card : ℝ) ^ 2 ≤ 80 * C ^ 2 * (n ^ 3 * log (2 * n)) := by
  have hn : 0 < n := by linarith [h.size]
  have hl : 0 < log (2 * n) := zero_lt_one.trans_le (one_le_log_twice h.size)
  have he := h.mixed_moment_le univ
  simp only [inter_univ, card_univ, h.area, div_self (by positivity : n ^ 2 ≠ 0), Real.one_rpow] at he
  have hK : K ^ (-(1 / 3) : ℝ) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by linarith [h.cutoff]) (by norm_num)
  refine le_trans ?_ (he.trans ?_)
  · refine sum_le_sum fun g _ => ?_
    rw [sq]
    have hle : ((S g).card : ℝ) ≤ (M g).card := by exact_mod_cast card_le_card (hs g)
    exact mul_self_le_mul_self (by positivity) hle
  · refine (mul_le_mul_of_nonneg_left (add_le_add_right hK 1) (by positivity)).trans_eq ?_
    ring

end MiddleGeometry
end PriceEntropy
