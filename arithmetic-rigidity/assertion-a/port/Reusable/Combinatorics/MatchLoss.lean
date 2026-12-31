module

public import Reusable.Combinatorics.MatchMass
import Reusable.Combinatorics.BoundedLabels
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exceptional observations in a finite correspondence

For a pair of weights `x, y` on an occupied cell write `V` for the total
product mass of the correspondence. On a repeated cell failing a ratio test
or the mass test, `t² √(x y)` is bounded by one of `x`, `y` and `x y / V`.
This allows all the tests on repeated cells to share one application of
Cauchy–Schwarz. The singletons are counted by the degree bound alone.
-/

public section
open Finset Real

namespace MatchMass

variable {α I J : Type*} [DecidableEq I] [DecidableEq J] {D : Finset α}
  {c : α → I × J} {μ : I → ℝ} {ν : J → ℝ} {X : Finset I} {Z : Finset J}
  {b R t : ℝ}

private theorem sqrt_ratio_le {x y : ℝ} (hx : 0 ≤ x) (h : y ≤ t^4 * x) :
    √(x*y) ≤ t^2*x := by
  refine sqrt_le_iff.mpr ⟨mul_nonneg (sq_nonneg _) hx, ?_⟩
  exact (mul_le_mul_of_nonneg_left h hx).trans_eq (by ring)

/-- On the repeated cells with comparable weights, switching the denominator
from the geometric mean to the first weight costs at most `t²`. -/
theorem good_cost_le (t : ℝ) (hpos : ∀ p ∈ D.image c, 0 < μ p.1 ∧ 0 < ν p.2) :
    (∑ p ∈ D.image c with Good D c μ ν (t^4) p, (mult D c p : ℝ)^2 / μ p.1) ≤
      t^2 * energy D c μ ν := by
  have hs : (D.image c).filter (Good D c μ ν (t^4)) ⊆
      (D.image c).filter (fun p => 2 ≤ mult D c p) := by
    intro p hp
    exact mem_filter.mpr ⟨(mem_filter.mp hp).1, (mem_filter.mp hp).2.1⟩
  unfold energy
  rw [mul_sum]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => by positivity))
  refine sum_le_sum fun p hp => ?_
  obtain ⟨hx,hy⟩ := hpos p (mem_filter.mp hp).1
  rw [← mul_div_assoc, div_le_div_iff₀ hx (sqrt_pos.mpr (mul_pos hx hy))]
  refine (mul_le_mul_of_nonneg_left
    (sqrt_ratio_le hx.le (mem_filter.mp hp).2.2.2) (sq_nonneg _)).trans_eq ?_
  ring

private theorem sqrt_unbalanced_le {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h : t^4*y ≤ x) : t^2 * √(x*y) ≤ x := by
  rw [← sq_le_sq₀ (by positivity) hx, mul_pow, sq_sqrt (mul_nonneg hx hy)]
  calc
    _ = x * (t^4*y) := by ring
    _ ≤ _ := by rw [sq]; exact mul_le_mul_of_nonneg_left h hx

private theorem sqrt_exceptional_le {x y V : ℝ} (ht : 0 < t)
    (hx : 0 < x) (hy : 0 < y) (hV : 0 < V)
    (he : x ≤ t^4*y → y ≤ t^4*x → (t^4)^2 * V < x) :
    t^2 * √(x*y) ≤ x + y + x*y/V := by
  rcases le_total (t^4*y) x with h|h
  · exact (sqrt_unbalanced_le hx.le hy.le h).trans
      ((le_add_of_nonneg_right hy.le).trans (le_add_of_nonneg_right (by positivity)))
  rcases le_total (t^4*x) y with h'|h'
  · rw [mul_comm x y]
    exact (sqrt_unbalanced_le hy.le hx.le h').trans
      ((le_add_of_nonneg_left hx.le).trans (le_add_of_nonneg_right (by positivity)))
  have hv : t^4 * V ≤ y := by
    apply (mul_le_mul_iff_right₀ (pow_pos ht 4)).mp
    rw [← mul_assoc, ← sq]
    exact (he h h').le.trans h
  refine le_trans ?_ (le_add_of_nonneg_left (add_nonneg hx.le hy.le))
  rw [le_div_iff₀ hV]
  calc
    _ ≤ t^2 * (t^2*x) * V := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (sqrt_ratio_le hx.le h') (sq_nonneg _)) hV.le
    _ = x * (t^4 * V) := by ring
    _ ≤ x*y := mul_le_mul_of_nonneg_left hv hx.le

private theorem sum_of_small_weight {β : Type*} {S : Finset β} {w : β → ℝ}
    (m : β → ℝ) {B E : ℝ} (ht : 0 < t) (hw : ∀ p ∈ S, 0 < w p)
    (hB : t^2 * (∑ p ∈ S, w p) ≤ B) (hE : ∑ p ∈ S, m p ^ 2 / w p ≤ E) :
    ∑ p ∈ S, m p ≤ √B * √E / t := by
  rcases S.eq_empty_or_nonempty with he|hn
  · rw [he, sum_empty]
    positivity
  have hW := sum_pos hw hn
  have hE₀ := (sum_nonneg fun p hp => div_nonneg (sq_nonneg _) (hw p hp).le).trans hE
  have hB₀ := (mul_nonneg (sq_nonneg _) hW.le).trans hB
  have hcs := (div_le_iff₀ hW).mp ((sq_sum_div_le_sum_sq_div S m hw).trans hE)
  rw [le_div_iff₀ ht, ← sqrt_mul hB₀]
  apply le_sqrt_of_sq_le
  rw [mul_pow]
  calc
    _ ≤ (E * ∑ p ∈ S, w p) * t^2 := mul_le_mul_of_nonneg_right hcs (sq_nonneg t)
    _ = (t^2 * ∑ p ∈ S, w p) * E := by ring
    _ ≤ B * E := mul_le_mul_of_nonneg_right hB hE₀

private theorem card_le_of_repeats {A : Finset α} (c : α → I × J) (h : A ⊆ D) :
    (A.card : ℝ) ≤ (D.image c).card +
      ∑ p ∈ A.image c with 2 ≤ mult D c p, (mult D c p : ℝ) := by
  have hm : Set.MapsTo c (A : Set α) (A.image c) := fun _ ha => mem_image_of_mem c ha
  refine le_trans ?_ (add_le_add_left (Nat.cast_le.mpr
    (card_le_card (image_subset_image (f := c) h))) _)
  rw [card_eq_sum_card_fiberwise hm, Nat.cast_sum, sum_filter,
    show ((A.image c).card : ℝ) = ∑ _ ∈ A.image c, (1 : ℝ) by simp, ← sum_add_distrib]
  refine sum_le_sum fun p _ => ?_
  have hl : ((A.filter fun a => c a = p).card : ℝ) ≤ mult D c p :=
    Nat.cast_le.mpr (card_le_card (filter_subset_filter _ h))
  refine hl.trans ?_
  split
  · exact le_add_of_nonneg_left zero_le_one
  · rename_i hn
    rw [add_zero, ← Nat.cast_one (R := ℝ)]
    exact Nat.cast_le.mpr (Nat.le_of_lt_succ (lt_of_not_ge hn))

private theorem sum_exceptional_le {U S : Finset (I × J)}
    (ht : 0 < t) (hb : 0 ≤ b) (hsub : U ⊆ X ×ˢ Z)
    (hpos : ∀ p ∈ U, 0 < μ p.1 ∧ 0 < ν p.2)
    (hμ : ∀ i, 0 ≤ μ i) (hν : ∀ j, 0 ≤ ν j)
    (hμ₁ : ∑ i ∈ X, μ i ≤ 1) (hν₁ : ∑ j ∈ Z, ν j ≤ 1)
    (hI : ∀ i, ((U.filter fun p => p.1 = i).card : ℝ) ≤ b)
    (hJ : ∀ j, ((U.filter fun p => p.2 = j).card : ℝ) ≤ b)
    (hs : S ⊆ U)
    (he : ∀ p ∈ S, μ p.1 ≤ t^4 * ν p.2 → ν p.2 ≤ t^4 * μ p.1 →
        (t^4)^2 * mass U μ ν < μ p.1) :
    t^2 * (∑ p ∈ S, √(μ p.1 * ν p.2)) ≤ 2*b + 1 := by
  have hx : Set.MapsTo Prod.fst (U : Set _) (X : Set I) :=
    fun _ hp => (mem_product.mp (hsub hp)).1
  have hz : Set.MapsTo Prod.snd (U : Set _) (Z : Set J) :=
    fun _ hp => (mem_product.mp (hsub hp)).2
  have h₁ : ∑ p ∈ U, μ p.1 ≤ b := by
    refine (sum_comp_le_mul_sum_of_card_filter_le hx (fun i _ => hI i) μ
      (fun i _ => hμ i)).trans ?_
    exact (mul_le_mul_of_nonneg_left hμ₁ hb).trans_eq (mul_one b)
  have h₂ : ∑ p ∈ U, ν p.2 ≤ b := by
    refine (sum_comp_le_mul_sum_of_card_filter_le hz (fun j _ => hJ j) ν
      (fun j _ => hν j)).trans ?_
    exact (mul_le_mul_of_nonneg_left hν₁ hb).trans_eq (mul_one b)
  let V := mass U μ ν
  have hV : 0 ≤ V := sum_nonneg fun p _ => mul_nonneg (hμ p.1) (hν p.2)
  rw [mul_sum]
  calc
    _ ≤ ∑ p ∈ S, (μ p.1 + ν p.2 + μ p.1*ν p.2/V) := by
      refine sum_le_sum fun p hp => ?_
      obtain ⟨h₃,h₄⟩ := hpos p (hs hp)
      have hv : 0 < V := sum_pos (fun q hq =>
        mul_pos (hpos q hq).1 (hpos q hq).2) ⟨p, hs hp⟩
      exact sqrt_exceptional_le ht h₃ h₄ hv (he p hp)
    _ ≤ ∑ p ∈ U, (μ p.1 + ν p.2 + μ p.1*ν p.2/V) :=
      sum_le_sum_of_subset_of_nonneg hs fun p _ _ => add_nonneg
        (add_nonneg (hμ p.1) (hν p.2)) (div_nonneg (mul_nonneg (hμ p.1) (hν p.2)) hV)
    _ ≤ 2*b + 1 := by
      rw [sum_add_distrib, sum_add_distrib, ← sum_div, two_mul]
      exact add_le_add (add_le_add h₁ h₂) (div_self_le_one V)

/-- For a sample with both coordinate degrees at most `b`, the observations
outside the regular cells are controlled by the number of first labels and
the weighted quadratic cost of repeated cells. The test uses the mass of the
entire occupied relation, including singleton cells. -/
theorem card_not_regular_le (ht : 0 < t) (hb : 0 ≤ b) (hR : (X.card : ℝ) ≤ R)
    (hsub : D.image c ⊆ X ×ˢ Z)
    (hpos : ∀ p ∈ D.image c, 0 < μ p.1 ∧ 0 < ν p.2)
    (hμ : ∀ i, 0 ≤ μ i) (hν : ∀ j, 0 ≤ ν j)
    (hμ₁ : ∑ i ∈ X, μ i ≤ 1) (hν₁ : ∑ j ∈ Z, ν j ≤ 1)
    (hI : ∀ i, (((D.image c).filter fun p => p.1 = i).card : ℝ) ≤ b)
    (hJ : ∀ j, (((D.image c).filter fun p => p.2 = j).card : ℝ) ≤ b) :
    ((D.filter fun a => ¬ Regular D c μ ν (t^4) a).card : ℝ) ≤
      b * R + √(2*b+1) * √(energy D c μ ν) / t := by
  let A := D.filter fun a => ¬ Regular D c μ ν (t^4) a
  have hA : A ⊆ D := filter_subset _ _
  have hx : Set.MapsTo Prod.fst (D.image c : Set _) (X : Set I) :=
    fun _ hp => (mem_product.mp (hsub hp)).1
  have hc : ((D.image c).card : ℝ) ≤ b * R := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hR hb)
    simpa using sum_comp_le_mul_sum_of_card_filter_le hx (fun i _ => hI i)
      (fun _ => (1 : ℝ)) (fun _ _ => zero_le_one)
  refine (card_le_of_repeats c hA).trans (add_le_add hc ?_)
  let S := (A.image c).filter fun p => 2 ≤ mult D c p
  have hs : S ⊆ D.image c := (filter_subset _ _).trans (image_subset_image hA)
  have hw : ∀ p ∈ S, 0 < √(μ p.1 * ν p.2) :=
    fun p hp => sqrt_pos.mpr (mul_pos (hpos p (hs hp)).1 (hpos p (hs hp)).2)
  refine sum_of_small_weight (fun p => (mult D c p : ℝ)) ht hw ?_ ?_
  · refine sum_exceptional_le ht hb hsub hpos hμ hν hμ₁ hν₁ hI hJ hs ?_
    intro p hp h₁ h₂
    obtain ⟨hp',hl⟩ := mem_filter.mp hp
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hp'
    exact lt_of_not_ge fun he => (mem_filter.mp ha).2 ⟨⟨hl,h₁,h₂⟩,he⟩
  · unfold energy
    exact sum_le_sum_of_subset_of_nonneg (filter_subset_filter _ (image_subset_image hA))
      (fun _ _ _ => by positivity)

end MatchMass
