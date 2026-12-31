module

public import Reusable.Combinatorics.FirstCrossing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Retaining whole fibers near the first crossing

A ratio test on ordered pairs implies concentration in a population band.
At the first crossing, a point outside the band fails the test against
at least a quarter of the population. We only need this test separately
at each level, with no union bound across levels.
-/

public section
namespace Finset

variable {α β K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- If many weights are small and many are large, every point outside
the interval `[w/T, v*T]` generates many ordered pairs with weight ratio
outside `[1/T,T]` and at least one weight at least `w`. Only those pairs
need to be covered by the exception set. -/
theorem card_outside_weight_band_le (P : Finset α) (m : α → K) (B : Finset (α × α))
    {v w T ε : K} (hn : 0 < (P.card : K)) (ht : 0 < T) (hw : w ≤ v*T)
    (hs : (P.card : K) ≤ 2 * ((P.filter fun x => m x < v).card : K))
    (hl : (P.card : K) ≤ 4 * ((P.filter fun x => w ≤ m x).card : K))
    (hB : (B.card : K) ≤ ε * (P.card : K)^2)
    (he : ∀ x ∈ P, ∀ y ∈ P, w ≤ max (m x) (m y) →
      T * m y < m x ∨ T * m x < m y → (x,y) ∈ B) :
    (P.card : K) - (P.filter fun x => w/T ≤ m x ∧ m x ≤ v*T).card ≤
      4 * ε * (P.card : K) := by
  classical
  let E := P.filter fun x => w/T ≤ m x ∧ m x ≤ v*T
  let D := P \ E
  have hmany (x) (hx : x ∈ D) : (P.card : K) ≤
      4 * ((B.filter fun p => p.1 = x).card : K) := by
    obtain ⟨hp,hnx⟩ := mem_sdiff.mp hx
    have hbad : ¬ (w/T ≤ m x ∧ m x ≤ v*T) :=
      fun h => hnx (mem_filter.mpr ⟨hp,h⟩)
    have hinj : Function.Injective (Prod.mk x : α → α × α) :=
      fun _ _ h => congrArg Prod.snd h
    rcases lt_or_ge (m x) (w/T) with hm|hm
    · refine hl.trans (mul_le_mul_of_nonneg_left
        (Nat.cast_le.mpr (card_le_card_of_injOn (Prod.mk x) ?_ hinj.injOn)) (by norm_num))
      intro y hy
      obtain ⟨hy',hmy⟩ := mem_filter.mp hy
      have hh := (lt_div_iff₀ ht).mp hm
      rw [mul_comm] at hh
      exact mem_filter.mpr ⟨he x hp y hy' (hmy.trans (le_max_right _ _))
        (Or.inr (hh.trans_le hmy)), rfl⟩
    · have hu : v*T < m x := lt_of_not_ge (fun h => hbad ⟨hm,h⟩)
      refine hs.trans (mul_le_mul (by norm_num)
        (Nat.cast_le.mpr (card_le_card_of_injOn (Prod.mk x) ?_ hinj.injOn))
        (Nat.cast_nonneg _) (by norm_num))
      intro y hy
      obtain ⟨hy',hmy⟩ := mem_filter.mp hy
      have hh := mul_lt_mul_of_pos_right hmy ht
      rw [mul_comm (m y)] at hh
      exact mem_filter.mpr ⟨he x hp y hy' (hw.trans (hu.le.trans (le_max_left _ _)))
        (Or.inl (hh.trans hu)), rfl⟩
  have hsum : (D.card : K) * P.card ≤ 4 * (B.card : K) := by
    have h := sum_le_sum hmany
    rw [sum_const,nsmul_eq_mul,← mul_sum,← Nat.cast_sum,sum_card_fiberwise_eq_card_filter B D Prod.fst] at h
    exact h.trans (mul_le_mul_of_nonneg_left
      (Nat.cast_le.mpr (card_filter_le _ _)) (by norm_num))
  have heq : (D.card : K) + E.card = P.card := by
    rw [← Nat.cast_add,card_sdiff_add_card_eq_card (show E ⊆ P from filter_subset _ _)]
  change (P.card : K) - E.card ≤ _
  rw [← eq_sub_iff_add_eq.mpr heq]
  apply le_of_mul_le_mul_right _ hn
  linarith only [hsum,hB]

variable [DecidableEq β]

/-- Simultaneous control of the population loss, support and both mass
bounds at the first crossing. The retained sample is a union of whole
fibers. A separate exceptional relation is allowed at every level. -/
theorem exists_first_crossing_band (P : Finset α) (f : ℕ → α → β)
    (B : ℕ → Finset (α × α)) {h : ℕ} {v w b T ε : K}
    (hn : 0 < (P.card : K)) (hv : 1 / (P.card : K) < v) (hv' : v ≤ 1)
    (hw : 0 < w) (hb : 2*b*w ≤ v) (ht : 0 < T) (hwt : w ≤ v*T)
    (h₀ : ∀ x ∈ P, ∀ y ∈ P, f 0 x = f 0 y)
    (hh : Set.InjOn (f h) (P : Set α))
    (hc : ∀ j < h, ∀ i ∈ P.image (f j),
      (((P.filter fun x => f j x = i).image (f (j+1))).card : K) ≤ b)
    (hB : ∀ j ≤ h, ((B j).card : K) ≤ ε * (P.card : K)^2)
    (he :
      let μ (j : ℕ) i := ((P.filter fun x => f j x = i).card : K) / P.card
      ∀ j ≤ h, ∀ x ∈ P, ∀ y ∈ P, w ≤ max (μ j (f j x)) (μ j (f j y)) →
        T * μ j (f j y) < μ j (f j x) ∨ T * μ j (f j x) < μ j (f j y) → (x,y) ∈ B j) :
    let μ (j : ℕ) i := ((P.filter fun x => f j x = i).card : K) / P.card
    ∃ J ≤ h, ∃ E ⊆ P, (P.card : K) - E.card ≤ 4 * ε * (P.card : K) ∧
      (∀ x ∈ P, f J x ∈ E.image (f J) → x ∈ E) ∧
      (∀ i ∈ E.image (f J), w/T ≤ μ J i ∧ μ J i ≤ v*T) ∧
      ((E.image (f J)).card : K) ≤ T/w := by
  intro μ
  obtain ⟨J,hJ,_,hs,hl⟩ := exists_first_crossing P f hn hv hv' hw.le hb h₀ hh hc
  let E := P.filter fun x => w/T ≤ μ J (f J x) ∧ μ J (f J x) ≤ v*T
  have hband (i) (hi : i ∈ E.image (f J)) : w/T ≤ μ J i ∧ μ J i ≤ v*T := by
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
    exact (mem_filter.mp hx).2
  refine ⟨J,hJ,E,filter_subset _ _,
    card_outside_weight_band_le P (fun x => μ J (f J x)) (B J) hn ht hwt hs hl
      (hB J hJ) (he J hJ), fun x hx hi => mem_filter.mpr ⟨hx,hband _ hi⟩,hband,?_⟩
  have hsum : ((E.image (f J)).card : K) * (w/T * P.card) ≤ P.card := by
    rw [← nsmul_eq_mul, ← sum_const]
    refine (sum_le_sum (g := fun i => ((P.filter fun x => f J x = i).card : K))
      fun i hi => (le_div_iff₀ hn).mp (hband i hi).1).trans ?_
    rw [← Nat.cast_sum, sum_card_fiberwise_eq_card_filter]
    exact Nat.cast_le.mpr (card_filter_le _ _)
  rw [← mul_assoc] at hsum
  have hu := le_of_mul_le_mul_right (hsum.trans_eq (one_mul (P.card : K)).symm) hn
  rw [← mul_div_assoc, div_le_iff₀ ht, one_mul] at hu
  exact (le_div_iff₀ hw).mpr hu

end Finset
