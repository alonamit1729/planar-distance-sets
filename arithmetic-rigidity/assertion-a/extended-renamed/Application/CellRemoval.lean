module

public import Application.InternalCellEnergy
public import Application.SourceCells
import Reusable.Combinatorics.IncidencePairs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Cost of the source-cell tests on a restricted working set

A failed test is charged to the aggregate cell cost or to the ambient
comparison count. Only the first match must be in the working subset.
-/

public section

open Finset Real InformationTheory

namespace PriceEntropy

variable {Y : Type*} [Fintype Y] [DecidableEq Y] {x : Y → ℂ}
  {s : Finset ((Y × Y) × (Y × Y))} {K n : ℝ}

/-- The ambient squared match counts on the occurring motions, from the
internal energy estimate on the full point set. -/
theorem sum_sq_matches_le (hx : Function.Injective x) (hc : ∀ q ∈ s, IsComparison x q) :
    (∑ j : ↥(motionLabels x s), ((allMatches x j).card : ℝ)^2)
      ≤ 2 * ((sameFiberPairs (orderedSegments Y) (orderedSegments Y) (segmentLength x)).card : ℝ) := by
  have h := sum_offDiag_matches_le hx hc univ univ
  simp only [univ_product_univ, inter_univ] at h
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr h) (by norm_num : (0 : ℝ) ≤ 2))
  rw [Nat.cast_sum, mul_sum]
  refine sum_le_sum fun j _ => ?_
  have h₂ : 1 < (allMatches x j).card := by
    obtain ⟨q, hq, he⟩ := mem_image.mp j.property
    unfold allMatches
    rw [← he]
    have hs := (directMotion_spec hx (hc q hq)).2
    exact one_lt_card.mpr ⟨_, hs.1, _, hs.2, fun h => (hc q hq).1 (congrArg Prod.fst h)⟩
  have ha : 2 ≤ ((allMatches x j).card : ℝ) := by
    exact_mod_cast (show 2 ≤ (allMatches x j).card from h₂)
  rw [offDiag_card, Nat.cast_sub (Nat.le_mul_self _), Nat.cast_mul]
  nlinarith only [ha]

private theorem removal_cost {h k d A : ℝ} (hk : 0 ≤ k) (hd : d ≤ k) (ha : 0 ≤ A)
    (hf : exp h < A ∨ d < k * exp (-h)) :
    d * k ≤ exp (-h) * (k^2 * A + k^2) := by
  rcases hf with hf|hf
  · calc
      _ ≤ k^2 := by rw [sq]; exact mul_le_mul_of_nonneg_right hd hk
      _ = exp (-h) * (k^2 * exp h) := by rw [mul_left_comm, ← exp_add, neg_add_cancel, exp_zero, mul_one]
      _ ≤ _ := mul_le_mul_of_nonneg_left
        ((mul_le_mul_of_nonneg_left hf.le (sq_nonneg k)).trans (le_add_of_nonneg_right (sq_nonneg k)))
          (exp_pos _).le
  · calc
      _ ≤ k * exp (-h) * k := mul_le_mul_of_nonneg_right hf.le hk
      _ = exp (-h) * k^2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by positivity)) (exp_pos _).le

/-- Cost of deleting comparisons whose motion fails either the weighted
cell test or the match threshold. The first match must lie on `S`, but
the second match can be anywhere in the ambient set. -/
theorem card_failed_motion_tests_le (S : Finset Y) (h : ℝ)
    (A : ↥(motionLabels x s) → ℝ) (hx : Function.Injective x) (hc : ∀ q ∈ s, IsComparison x q)
    (ha : ∀ j, 0 ≤ A j)
    (he : ((sameFiberPairs (orderedSegments Y) (orderedSegments Y) (segmentLength x)).card : ℝ)
      ≤ K * n^3) :
    let k := fun j : ↥(motionLabels x s) => ((allMatches x j).card : ℝ)
    let D := fun j : ↥(motionLabels x s) => allMatches x j ∩ (S ×ˢ S)
    let bad := fun j => exp h < A j ∨ ((D j).card : ℝ) < k j * exp (-h)
    (∑ j, k j ^ 2 * A j) ≤ 2 * K * n^3 →
    ((univ.filter fun q : ↥s => q.val.1 ∈ S ×ˢ S ∧ bad (labelOf x q)).card : ℝ)
      ≤ 4 * K * n^3 * exp (-h) := by
  intro k D bad hw
  let T := univ.filter fun q : ↥s => q.val.1 ∈ S ×ˢ S ∧ bad (labelOf x q)
  let B := univ.filter bad
  have hmap : Set.MapsTo (labelOf x (s := s)) (T : Set ↥s) B :=
    fun _ hq => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hq).2.2⟩
  rw [card_eq_sum_card_fiberwise hmap, Nat.cast_sum]
  calc
    _ ≤ ∑ j ∈ B, exp (-h) * (k j ^ 2 * A j + k j ^ 2) := by
      refine sum_le_sum fun j hj => ?_
      have ht : (T.filter fun q => labelOf x q = j).card ≤ (D j).card * (allMatches x j).card := by
        refine card_filter_le_of_incident_pair (a := fun q : ↥s => q.val.1)
          (b := fun q => q.val.2) (fun a _ b _ e => Subtype.ext (congrArg Prod.snd e)) ?_
        intro q hq eq
        rw [← eq]
        have hm := (directMotion_spec hx (hc q q.property)).2
        exact ⟨mem_inter.mpr ⟨hm.1,(mem_filter.mp hq).2.1⟩,hm.2⟩
      refine (Nat.cast_le.mpr ht).trans ?_
      rw [Nat.cast_mul]
      exact removal_cost (Nat.cast_nonneg _) (Nat.cast_le.mpr (card_le_card inter_subset_left))
        (ha j) (mem_filter.mp hj).2
    _ ≤ ∑ j, exp (-h) * (k j ^ 2 * A j + k j ^ 2) :=
      sum_le_univ_sum_of_nonneg (fun j => by have := ha j; positivity)
    _ ≤ _ := by
      rw [← mul_sum, sum_add_distrib]
      have hsq := (sum_sq_matches_le hx hc).trans (mul_le_mul_of_nonneg_left he (by norm_num))
      refine (mul_le_mul_of_nonneg_left (add_le_add hw hsq) (exp_pos (-h)).le).trans_eq ?_
      ring

/-- The one-system conclusion after restriction. Among comparisons whose
first match lies on `S ⊆ E` and whose ambient multiplicity is at least the
number of occupied cells, all but at most `4 K n^3 exp(-h)` have motions
giving the claimed many source cells on `S`. No separate motion test is an
input. The internal energy hypothesis uses only the cells and the full set. -/
theorem card_few_source_cells_le {G : Type*} [DecidableEq G]
    (E S : Finset Y) (cell : Y → G) (h : ℝ)
    (hn : 0 < n) (hen : (E.card : ℝ) ≤ n) (hs : S ⊆ E) (hh : 1 ≤ h)
    (hK : 0 ≤ K) (hx : Function.Injective x) (hc : ∀ q ∈ s, IsComparison x q)
    (he : ((sameFiberPairs (orderedSegments Y) (orderedSegments Y) (segmentLength x)).card : ℝ)
      ≤ K * n^3) :
    let X := E.image cell
    let C := fun i => E.filter fun p => cell p = i
    let μ := fun i => ((C i).card : ℝ)/n
    let f := fun p : Y × Y => (cell p.1, cell p.2)
    let k := fun j : ↥(motionLabels x s) => ((allMatches x j).card : ℝ)
    let R := fun j : ↥(motionLabels x s) => allMatches x j ∩ (E ×ˢ E)
    let D := fun j : ↥(motionLabels x s) => allMatches x j ∩ (S ×ˢ S)
    let U := fun j => (R j).image f
    (∀ i ∈ X, ((sameFiberPairs (C i).offDiag (C i).offDiag (segmentLength x)).card : ℝ)
        ≤ K * (C i).card^3) →
    (∀ i ∈ X, μ i * X.card ≤ exp (h/100)) →
    (∀ j, (X.card : ℝ) ≤ k j → ∀ i ∈ X,
      (((U j).filter fun v => v.1 = i).card : ℝ) ≤ exp (h/100)) →
    ((univ.filter fun q : ↥s => let j := labelOf x q
      q.val.1 ∈ S ×ˢ S ∧ (X.card : ℝ) ≤ k j ∧
      exp (5*h) * ((D j).image fun v => cell v.1).card < (X.card : ℝ)).card : ℝ)
        ≤ 4 * K * n^3 * exp (-h) := by
  intro X C μ f k R D U hi hμ hb
  let l := fun j i => ((R j).filter fun p => f p = i).card
  let A := fun j => ∑ v ∈ U j with 2 ≤ l j v,
    (l j v : ℝ)^2 / (k j ^ 2 * √(μ v.1 * μ v.2))
  have ha (j) : 0 ≤ A j := sum_nonneg fun _ _ => by positivity
  have htest := card_failed_motion_tests_le S h A hx hc ha he
    (sum_weighted_cell_cost_le E cell hn hen hK hx hc hi)
  refine le_trans (Nat.cast_le.mpr (card_le_card ?_)) htest
  intro q hq
  obtain ⟨h₁,h₂,h₃⟩ := (mem_filter.mp hq).2
  refine mem_filter.mpr ⟨mem_univ _,h₁,?_⟩
  by_contra! hfail
  exact h₃.not_ge (many_source_cells n h (allMatches x (labelOf x q)) E (D (labelOf x q))
    cell hn hh (inter_subset_inter Subset.rfl (product_subset_product hs hs))
    h₂ hμ (hb _ h₂) hfail.1 hfail.2)

end PriceEntropy
