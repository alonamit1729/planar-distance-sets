module

public import Application.TwoRichQuadric
import Reusable.Algebra.SparseRootCount
import Mathlib.Tactic.Ring

/-!
# A curve for padding the spatial two-rich incidence problem

The ten monomials of the quadric restrict to distinct powers of a single
parameter. Thus at most fourteen new vertical lines selected on the curve
can be contained in a fixed proper quadric.
-/

public section
namespace PriceEntropy

/-- A proper quadric meets the curve `(t,t³,t⁷)` at most fourteen times.
In particular this holds for every affine plane. -/
theorem quadric_curve_card (q : Fin 10 → ℝ) (hq : ∃ x y s, quadricValue q x y s ≠ 0)
    (S : Finset ℝ) (hs : ∀ t ∈ S, quadricValue q t (t^3) (t^7) = 0) : S.card ≤ 14 := by
  let e : Fin 10 → ℕ := ![2,4,6,1,8,3,10,0,7,14]
  have he : ∀ i j, e i = e j → i = j := by unfold e; decide
  have hd : ∀ i, e i ≤ 14 := by unfold e; decide
  have ha : ∃ i ∈ Finset.univ, q i ≠ 0 := by
    obtain ⟨x,y,s,h⟩ := hq
    by_contra hn
    have hz (i) : q i = 0 := by
      by_contra hne
      exact hn ⟨i, Finset.mem_univ _, hne⟩
    exact h (by simp [quadricValue, hz])
  refine Polynomial.card_le_of_sum_mul_pow_eq_zero Finset.univ q e
    (fun i _ j _ => he i j) (fun i _ => hd i) ha S ?_
  intro t ht
  refine Eq.trans ?_ (hs t ht)
  simp [Fin.sum_univ_succ, e, quadricValue]
  ring

end PriceEntropy
