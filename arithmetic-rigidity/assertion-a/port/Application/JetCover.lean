module
public import Application.JetGlobal
public import Application.JetLabels
public import Application.JetStationary
import Application.TwoPivotFlat
import Mathlib.Tactic.Ring

/-! # Quadrics covering nonflat crossings and the spatial two-rich bound

First choose all the exceptional heights and the ambient quadric for each
line separately. Then use the two-sided jet argument at the intersections.
-/
@[expose] public noncomputable section
namespace PriceEntropy.Wall
open MvPolynomial MvPolynomial.Surface
local notation "A" => MvPolynomial (Fin 3) ℝ
local notation "Q" => Fin 10 → ℝ

open Finset

/-- All required first variations hold and a single projective direction
works uniformly wherever the local stationarity criterion is met. -/
theorem label_line {d : ℕ} (hd : 1 ≤ d) (G : A) (a : Fin 3) (l : ℂ × ℂ) :
    ∃ (T : Finset ℝ) (q : Q), T.card ≤ (liftCost 3 + 5 * liftCost 4) * d ∧
      (G.totalDegree ≤ d → cut l G = 0 →
        ∀ p : ℂ × ℝ, pt l p.2 = p → p.2 ∉ T →
          Lifts G a p l 3 ∧ Lifts G a p l 4 ∧
          (eval (coord p) (pderiv a G) ≠ 0 →
           (∃ b, b ≠ 0 ∧ Contact G a p 4 b) → Stationary G a p l →
           q ≠ 0 ∧ Contact G a p 4 q)) := by
  classical
  by_cases h : G.totalDegree ≤ d ∧ cut l G = 0
  · obtain ⟨E,he,h3⟩ := lift_along_line hd h.1 h.2 a (show 3 ≤ 4 by decide)
    obtain ⟨F,hf,h4⟩ := lift_along_line hd h.1 h.2 a (le_refl 4)
    obtain ⟨U,q,hu,hq⟩ := fixed_direction hd h.1 h.2 a
    refine ⟨E ∪ F ∪ U, q, ?_, ?_⟩
    · calc
        _ ≤ (E.card + F.card) + U.card :=
          (card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _)
        _ ≤ (liftCost 3*d + liftCost 4*d) + 4*liftCost 4*d :=
          Nat.add_le_add (Nat.add_le_add he hf) hu
        _ = _ := by ring
    intro _ _ p hl ht
    simp only [mem_union, not_or] at ht
    exact ⟨h3 p hl ht.1.1, h4 p hl ht.1.2, hq p hl ht.2⟩
  · exact ⟨∅,0,by simp, fun h1 h2 => (h ⟨h1,h2⟩).elim⟩

/-- The common quadric cover. The cost does not depend on the degrees,
the lines, the multiplicities or a transversality parameter. -/
theorem quadric_cover : QuadricCover (liftCost 3 + 5 * liftCost 4) := by
  intro d hd G a L hg
  choose T q ht hh using fun l => label_line hd (G l) (a l) l
  refine ⟨T,q,fun l _ => ht l,?_⟩
  intro p l hl k hk hne hpl hpk htl htk he he' ha hm
  have gl := (hg l hl).2
  have gk := (hg k hk).2
  obtain ⟨ul,vl,cl⟩ := hh l (hg l hl).1 gl p hpl htl
  obtain ⟨uk,vk,ck⟩ := hh k (hg k hk).1 gk p hpk htk
  rw [← he] at gk
  rw [← he,← he'] at uk vk ck
  obtain ⟨⟨b,hb,hbc,hspan⟩,sl⟩ := stationary_crossing hne hpl hpk gl gk ha hm ul uk vk
  have hm' : mixed (G l) p k l ≠ 0 := by rwa [mixed_comm]
  have sk := (stationary_crossing hne.symm hpk hpl gk gl ha hm' uk ul vl).2
  obtain ⟨nl,ql⟩ := cl ha ⟨b,hb,hbc⟩ sl
  obtain ⟨nk,qk⟩ := ck ha ⟨b,hb,hbc⟩ sk
  refine ⟨nl,nk,pure_cut hpl gl ha (ql [] (by simp)) (ql _ (by simp)) (ql _ (by simp)),
    pure_cut hpk gk ha (qk [] (by simp)) (qk _ (by simp)) (qk _ (by simp)),?_⟩
  obtain ⟨x,hx⟩ := hspan _ ql
  obtain ⟨y,hy⟩ := hspan _ qk
  have hx0 : x ≠ 0 := by intro h; exact nl (by rw [hx,h,zero_smul])
  have hy0 : y ≠ 0 := by intro h; exact nk (by rw [hy,h,zero_smul])
  exact ⟨x/y,div_ne_zero hx0 hy0,by rw [hx,hy,smul_smul,div_mul_cancel₀ _ hy0]⟩

/-- The equal-cap two-rich estimate for nonhorizontal spatial lines.
All geometric inputs to this estimate have been discharged. -/
theorem equal_cap_two_rich : ∃ K : ℝ, 0 ≤ K ∧ EqualCapTwoRich K :=
  quadric_cover.two_rich

end PriceEntropy.Wall
