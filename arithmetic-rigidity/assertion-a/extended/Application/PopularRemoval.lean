module

public import Application.PopularPairCost
public import Application.PopularExtraction
public import Reusable.Combinatorics.PopularPairs
import Mathlib.Tactic.Linarith

/-!
# Whole-cell extraction from popular comparisons

The retained relation `Q` has a bound on the number of comparisons with
a bad source segment. The other comparisons can be paid for either by
count, with a separate allowance for discarded segments, or by probability.
These hypotheses are on actual comparisons of the planar point set.
-/

public section

open scoped Pointwise
open Finset Real InformationTheory Filter
namespace PriceEntropy

section Removal

variable {Y G : Type*} [Fintype Y] [DecidableEq Y] [AddCommGroup G] [DecidableEq G]
  {x : Y → ℂ}
local notation "Pairs" => ((Y × Y) × (Y × Y))
local notation "n" => (Fintype.card Y : ℝ)
local notation "L" => log (2 * n)

/-- From (5.6) on comparisons to (5.7) on points. In the counting case
one may omit a segment set `D` on either side. In the probability case
the event `U` can include all comparisons affected by endpoint deletions. -/
theorem popular_removal (P : Finset Y) (f : Y → G) (Q : Finset Pairs)
    {C ε T : ℝ} (hx : Function.Injective x) (hn : 2 ≤ n)
    (hd : ((segmentLengths x).card : ℝ) ≤ n / (L^(9/20:ℝ)))
    (hhalf : n ≤ 2 * P.card) (hT : 0 < T) (hε : ε ≤ 1/32)
    (hQ : Q ⊆ allComparisons x)
    (hbad :
      let μ (i : G) := ((P.filter fun y => f y = i).card : ℝ) / n
      ((Q.filter fun q => ¬ MatchMass.Popular (P.image f) μ T (f q.1.1) (f q.2.1)).card : ℝ) ≤
        (8*C+1)*n^3)
    (homit :
      (∃ (D : Finset (Y × Y)) (U : Finset Pairs) (a A : ℝ),
        (D.card : ℝ) ≤ a*n^2 ∧ (U.card : ℝ) ≤ A*n^3 ∧
        a + 1/n + √((A + (8*C+1)) / (L^(9/20:ℝ))) ≤ ε ∧
        ∀ q ∈ allComparisons x, (q.1.1,q.2.1) ∈ (P ×ˢ P) \ D →
          (q.1.2,q.2.2) ∈ (P ×ˢ P) \ D → q ∈ Q ∪ U) ∨
      (∃ (U : Finset Pairs) (p : ℝ),
        (∑ q ∈ U, uniformSegmentWeight x q) ≤ p ∧ 1/n + √(p + 2 * √((8*C+1) / (L^(9/20:ℝ)))) ≤ ε ∧
        ∀ q ∈ allComparisons x, (q.1.1,q.2.1) ∈ P ×ˢ P →
          (q.1.2,q.2.2) ∈ P ×ˢ P → q ∈ Q ∪ U)) :
    ∃ E ⊆ P, (P.card : ℝ) - E.card ≤ 8 * ε * n ∧ P.card ≤ 2 * E.card ∧
      (∀ y ∈ P, f y ∈ E.image f → y ∈ E) ∧
      let X := E.image f
      let m (i : G) : ℝ := (E.filter fun y => f y = i).card
      ((X-X).card : ℝ) ≤ 4 * T^22 * X.card ∧
        ∀ i ∈ X, n ≤ 4 * T^4 * X.card * m i ∧ (X.card : ℝ) * m i ≤ T^4 * n := by
  let μ (i : G) := ((P.filter fun y => f y = i).card : ℝ) / n
  let Good (a : Y × Y) := MatchMass.Popular (P.image f) μ T (f a.1) (f a.2)
  let B := (P ×ˢ P).filter fun a => ¬ Good a
  let V := Q.filter fun q => ¬ Good (q.1.1,q.2.1)
  have hb : B ⊆ P ×ˢ P := filter_subset _ _
  have hv (q) (hq : q ∈ V) : IsComparison x q :=
    (mem_allComparisons hx).mp (hQ (mem_filter.mp hq).1)
  have hV : (V.card : ℝ) ≤ (8*C+1)*n^3 := hbad
  have hcov {U : Finset Pairs} (q : Pairs) (hq : (q.1.1,q.2.1) ∈ B)
      (hu : q ∈ Q ∪ U) : q ∈ U ∪ V := by
    rcases mem_union.mp hu with h|h
    · exact mem_union_right _ (mem_filter.mpr ⟨h, (mem_filter.mp hq).2⟩)
    · exact mem_union_left _ h
  apply popular_extraction_of_normalized P f B (by linarith only [hn])
    (Nat.cast_le.mpr (card_le_univ P)) hhalf hε _ hT
  · intro _ _ y hy z hz h
    by_contra he
    exact h (mem_filter.mpr ⟨mem_product.mpr ⟨hy,hz⟩,he⟩)
  rcases homit with ⟨D,U,a,A,hD,hU,he,hcover⟩|⟨U,p,hU,he,hcover⟩
  · refine (popular_pair_count hx hn hd hb hv ?_ hD hU hV).trans
      (mul_le_mul_of_nonneg_right he (sq_nonneg _))
    intro q hq h₁ h₂
    exact hcov q (mem_sdiff.mp h₁).1 (hcover q hq (sdiff_le_sdiff_right hb h₁)
      (sdiff_le_sdiff_right hb h₂))
  · refine (popular_pair_probability hx hn hd hb hv ?_ hU hV).trans
      (mul_le_mul_of_nonneg_right he (sq_nonneg _))
    exact fun q hq h₁ h₂ => hcov q h₁ (hcover q hq (hb h₁) (hb h₂))

end Removal

/-- Whole-cell extraction at the counting scales of §§6–7. The constants
are uniform over the coordinate, grid and finite families of comparisons. -/
theorem eventually_popular_removal_of_count {C F : ℝ} (hC : 0 ≤ C) (hF : 0 ≤ F) :
    ∀ᶠ L : ℝ in atTop, ∀ {Y G : Type*} [Fintype Y] [DecidableEq Y]
      [AddCommGroup G] [DecidableEq G] (x : Y → ℂ) (P : Finset Y) (f : Y → G)
      (Q U : Finset ((Y × Y) × (Y × Y))) (D : Finset (Y × Y)) (T : ℝ),
      let n := (Fintype.card Y : ℝ)
      let μ (i : G) := ((P.filter fun y => f y = i).card : ℝ) / n
      L = log (2*n) → Function.Injective x → 2 ≤ n →
      ((segmentLengths x).card : ℝ) ≤ n / (L^(9/20:ℝ)) → n ≤ 2 * P.card → 0 < T →
      Q ⊆ allComparisons x →
      ((Q.filter fun q => ¬ MatchMass.Popular (P.image f) μ T (f q.1.1) (f q.2.1)).card : ℝ) ≤
        (8*C+1)*n^3 →
      (D.card : ℝ) ≤ (F/L^(3/20:ℝ))*n^2 → (U.card : ℝ) ≤ F*L^(3/20:ℝ)*n^3 →
      (∀ q ∈ allComparisons x, (q.1.1,q.2.1) ∈ (P ×ˢ P) \ D →
        (q.1.2,q.2.2) ∈ (P ×ˢ P) \ D → q ∈ Q ∪ U) →
      ∃ E ⊆ P, (P.card : ℝ) - E.card ≤ 8 * ((F + 1 + √(F + (8*C+1))) / L^(3/20:ℝ)) * n ∧
        P.card ≤ 2 * E.card ∧ (∀ y ∈ P, f y ∈ E.image f → y ∈ E) ∧
        let X := E.image f
        let m (i : G) : ℝ := (E.filter fun y => f y = i).card
        ((X-X).card : ℝ) ≤ 4 * T^22 * X.card ∧
          ∀ i ∈ X, n ≤ 4 * T^4 * X.card * m i ∧ (X.card : ℝ) * m i ≤ T^4 * n := by
  filter_upwards [eventually_popular_count_threshold hC hF] with L h
  intro Y G _ _ _ _ x P f Q U D T n μ hL hx hn hd hp ht hQ hv hD hU he
  obtain ⟨hs,hε⟩ := h (by linarith only [hn]) hL
  subst L
  exact popular_removal P f Q hx hn hd hp ht hε hQ hv
    (.inl ⟨D,U,_,_,hD,hU,hs,he⟩)

/-- Whole-cell extraction at the probability scale of §8. The retained
set and the exceptional fraction use the same original population. -/
theorem eventually_popular_removal_of_probability {C F : ℝ} (hC : 0 ≤ C) (hF : 0 ≤ F) :
    ∀ᶠ L : ℝ in atTop, ∀ {Y G : Type*} [Fintype Y] [DecidableEq Y]
      [AddCommGroup G] [DecidableEq G] (x : Y → ℂ) (P : Finset Y) (f : Y → G)
      (Q U : Finset ((Y × Y) × (Y × Y))) (T : ℝ),
      let n := (Fintype.card Y : ℝ)
      let μ (i : G) := ((P.filter fun y => f y = i).card : ℝ) / n
      L = log (2*n) → Function.Injective x → 2 ≤ n →
      ((segmentLengths x).card : ℝ) ≤ n / (L^(9/20:ℝ)) → n ≤ 2 * P.card → 0 < T →
      Q ⊆ allComparisons x →
      ((Q.filter fun q => ¬ MatchMass.Popular (P.image f) μ T (f q.1.1) (f q.2.1)).card : ℝ) ≤
        (8*C+1)*n^3 →
      (∑ q ∈ U, uniformSegmentWeight x q) ≤ F/L^(1/200:ℝ) →
      (∀ q ∈ allComparisons x, (q.1.1,q.2.1) ∈ P ×ˢ P →
        (q.1.2,q.2.2) ∈ P ×ˢ P → q ∈ Q ∪ U) →
      ∃ E ⊆ P, (P.card : ℝ) - E.card ≤ 8 * ((1 + √(F + 2*√(8*C+1))) / L^(1/400:ℝ)) * n ∧
        P.card ≤ 2 * E.card ∧ (∀ y ∈ P, f y ∈ E.image f → y ∈ E) ∧
        let X := E.image f
        let m (i : G) : ℝ := (E.filter fun y => f y = i).card
        ((X-X).card : ℝ) ≤ 4 * T^22 * X.card ∧
          ∀ i ∈ X, n ≤ 4 * T^4 * X.card * m i ∧ (X.card : ℝ) * m i ≤ T^4 * n := by
  filter_upwards [eventually_popular_probability_threshold hC hF] with L h
  intro Y G _ _ _ _ x P f Q U T n μ hL hx hn hd hp ht hQ hv hU he
  obtain ⟨hs,hε⟩ := h (by linarith only [hn]) hL
  subst L
  exact popular_removal P f Q hx hn hd hp ht hε hQ hv
    (.inr ⟨U,_,hU,hs,he⟩)

end PriceEntropy
