module

public import Application.PlanarIncidence
import Application.RichTail
import Application.RichScale
import Mathlib.Tactic.Positivity
public import Reusable.Combinatorics.InverseSquareTail
import Mathlib.Tactic.Linarith

/-!
# Rich-motion first moment for the singleton loss

For the singleton deletion in §5.2, the sum of match counts above the
richness threshold needs no logarithm. The finite weighted tail estimate
gives constant two, including equality at the threshold.
-/

public section

open Finset

namespace PriceEntropy

variable {γ : Type*} [Fintype γ] {C n K₀ : ℝ}

/-- The total number of matches in an arbitrary family of rich motions from
its inverse-square tail. No upper bound on individual counts is needed. -/
theorem sum_le_of_rich_tail {k : γ → ℝ} (hK : 0 < K₀) (hk : ∀ a, K₀ ≤ k a)
    (ht : ∀ r : ℝ, K₀ ≤ r →
      ((univ.filter fun a => r ≤ k a).card : ℝ) ≤ C * n^3 / r^2) :
    ∑ a, k a ≤ 2 * C * n^3 / K₀ := by
  have h := sum_mul_le_of_inv_sq_tail (s := univ) (w := fun _ : γ => (1 : ℝ))
    (C := C * n^3) (fun _ _ => zero_le_one) hK (fun a _ => hk a)
    (fun r hr => by simpa only [sum_const, nsmul_eq_mul, mul_one] using ht r hr)
  simpa only [one_mul, ← mul_assoc] using h

variable {Y : Type*} [Fintype Y] {z : Y → ℂ} {u t : γ → ℂ}

/-- Rich-motion tail for any finite list of distinct direct motions,
without the upper multiplicity cutoff of middle geometry. It includes
translations, the identity motion and thresholds above the population. -/
theorem directMatches_rich_tail
    (hz : Function.Injective z) (hu : ∀ a, ‖u a‖ = 1)
    (hinj : Function.Injective fun a => (u a,t a)) (hC : 1 ≤ C)
    (hSS : SpatialBound C) (r : ℝ) (hr : 8 * C ≤ r) :
    ((univ.filter fun a => r ≤ ((directMatches z (u a) (t a)).card : ℝ)).card : ℝ) ≤
      (8 * C)^2 * (Fintype.card Y : ℝ)^3 / r^2 := by
  classical
  let M := fun a => directMatches z (u a) (t a)
  let S := univ.filter fun a => r ≤ ((M a).card : ℝ)
  have hS : ∀ a ∈ S, r ≤ ((M a).card : ℝ) := fun _ ha => (mem_filter.mp ha).2
  rcases S.eq_empty_or_nonempty with he | ⟨a,ha⟩
  · change (S.card : ℝ) ≤ _
    rw [he, card_empty, Nat.cast_zero]
    positivity
  have hf : Set.InjOn Prod.fst (M a : Set (Y × Y)) := by
    intro p hp q hq he
    have h := mem_directMatches.mp hp
    rw [he] at h
    exact Prod.ext he (hz (h.symm.trans (mem_directMatches.mp hq)))
  have hcard : (M a).card ≤ Fintype.card Y := by
    rw [← card_image_of_injOn hf]
    exact card_le_univ _
  have hrn := (hS a ha).trans (Nat.cast_le.mpr hcard)
  have hn : 1 ≤ (Fintype.card Y : ℝ) := by linarith only [hC,hr,hrn]
  obtain ⟨hT,hI⟩ := planar_incidence hz hn hu hinj hSS
  have harea : (Fintype.card (Y × Y) : ℝ) = (Fintype.card Y : ℝ)^2 := by
    rw [Fintype.card_prod, Nat.cast_mul, sq]
  exact rich_scale hC (zero_lt_one.trans_le hn) hr hrn (Nat.cast_nonneg _)
    (all_lines_le harea hT hI hS)

/-- At every threshold at least eight times the spatial incidence
constant, the sum of all rich-motion match counts on the full point set
is bounded by a constant times the cube of the population divided by
the threshold. No thin-tail or upper cutoff assumption is required. -/
theorem sum_directMatches_of_rich_le
    (hz : Function.Injective z) (hu : ∀ a, ‖u a‖ = 1)
    (hinj : Function.Injective fun a => (u a,t a))
    (hK : 8 * C ≤ K₀) (hC : 1 ≤ C)
    (hlo : ∀ a, K₀ ≤ ((directMatches z (u a) (t a)).card : ℝ))
    (hSS : SpatialBound C) :
    (∑ a, ((directMatches z (u a) (t a)).card : ℝ)) ≤
      2 * (8 * C)^2 * (Fintype.card Y : ℝ)^3 / K₀ :=
  sum_le_of_rich_tail (by linarith only [hK,hC]) hlo
    (fun r hr => directMatches_rich_tail hz hu hinj hC hSS r (hK.trans hr))

end PriceEntropy
