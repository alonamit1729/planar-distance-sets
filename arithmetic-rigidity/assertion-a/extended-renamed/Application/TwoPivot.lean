module
public import Application.TwoPivotFlat
import all Application.TwoPivotFlat
import Reusable.Algebra.PolynomialDirection
import Mathlib.Tactic.Choose

/-! # A common smooth equation at surviving intersections

Fix a polynomial containing every line. The first nonzero cut in the
derivative chain gives each line a single predecessor polynomial and
pivot index independent of position. At any crossing outside the chosen
exceptional heights, these data agree for the two lines.
-/

public section
namespace PriceEntropy.Wall
open MvPolynomial Finset

private theorem select_cut {d N : ℕ} {c : ℝ}
    (G : ℕ → MvPolynomial (Fin 3) ℝ) (a : ℕ → Fin 3)
    (hs : ∀ i, i < N → G (i+1) = pderiv (a i) (G i))
    (hN : G N = C c) (hc : c ≠ 0)
    (hd : ∀ i, i ≤ N → (G i).totalDegree ≤ d)
    (hd' : ∀ i, i < N → ∀ b, (pderiv b (G i)).totalDegree ≤ d)
    (l : ℂ × ℂ) (hl : cut l (G 0) = 0) :
    ∃ (i : ℕ) (T : Finset ℝ) (w : Fin 3 → ℝ),
      ((G i).totalDegree ≤ d ∧ cut l (G i) = 0 ∧ T.card ≤ 3*d) ∧
      ∀ p : ℂ × ℝ, pt l p.2 = p → p.2 ∉ T →
        Pivot G p i ∧ eval (coord p) (pderiv (a i) (G i)) ≠ 0 ∧
        ((∀ b, (Polynomial.wronskian (cut l (pderiv (a i) (G i)))
          (cut l (pderiv b (G i)))).eval p.2 = 0) →
          ∀ b, eval (coord p) (pderiv b (G i)) =
            w b * eval (coord p) (pderiv (a i) (G i))) := by
  classical
  have hn : cut l (G N) ≠ 0 := by
    intro h
    have e := cut_eval l (G N) 0
    rw [h, Polynomial.eval_zero, hN, eval_C] at e
    exact hc e.symm
  have hex : ∃ k, cut l (G k) ≠ 0 := ⟨N,hn⟩
  have hr : Nat.find hex ≤ N := Nat.find_min' hex hn
  have hq := Nat.find_spec hex
  have hp : ∀ k < Nat.find hex, cut l (G k) = 0 := fun k hk => by
    by_contra h
    exact Nat.not_le.mpr hk (Nat.find_min' hex h)
  generalize Nat.find hex = r at hr hq hp
  cases r with
  | zero => exact False.elim (hq hl)
  | succ i =>
    have hi : i < N := hr
    rw [hs _ hi] at hq
    obtain ⟨T,w,hT,hw⟩ := Polynomial.exists_exceptional_set_of_wronskian _
      (fun b => cut l (pderiv b (G i))) hq ((cut_degree _ _).trans (hd' _ hi _))
      (fun b => (cut_degree _ _).trans (hd' _ hi b))
    refine ⟨i,T,w,⟨hd i hi.le, hp i (Nat.lt_succ_self _),hT⟩, ?_⟩
    intro p hpoint ht
    obtain ⟨hne,hcst⟩ := hw p.2 ht
    rw [cut_eval,hpoint] at hne
    refine ⟨⟨?_,by rw [hs _ hi]; exact hne⟩,hne,?_⟩
    · intro k hk
      have e := cut_eval l (G k) p.2
      rw [hp k (Nat.lt_succ_of_le hk), Polynomial.eval_zero, hpoint] at e
      exact e.symm
    · intro he b
      have hv := congrArg (Polynomial.eval p.2) (hcst he b)
      simpa only [cut_eval, hpoint, Polynomial.eval_mul, Polynomial.eval_C] using hv

/-- For lines on a common zero set, except at most `3*d` heights per line,
each crossing shares a smooth equation from a fixed derivative chain.
Either the fixed plane labels agree and contain the lines, or the mixed
second derivative is nonzero. This includes singular original surfaces. -/
theorem pivot_pair {d : ℕ} {F : MvPolynomial (Fin 3) ℝ}
    (hf : F ≠ 0) (hd : F.totalDegree ≤ d) (L : Finset (ℂ × ℂ))
    (hl : ∀ l ∈ L, cut l F = 0) :
    ∃ (G : ℂ × ℂ → MvPolynomial (Fin 3) ℝ) (a : ℂ × ℂ → Fin 3)
      (T : ℂ × ℂ → Finset ℝ) (w : ℂ × ℂ → Fin 3 → ℝ),
      (∀ l ∈ L, (G l).totalDegree ≤ d ∧ cut l (G l) = 0 ∧ (T l).card ≤ 3*d) ∧
      ∀ (p : ℂ × ℝ) (l) (_ : l ∈ L) (k) (_ : k ∈ L), l ≠ k →
        pt l p.2 = p → pt k p.2 = p → p.2 ∉ T l → p.2 ∉ T k →
        G l = G k ∧ a l = a k ∧ eval (coord p) (pderiv (a l) (G l)) ≠ 0 ∧
        ((Valid w l ∧ Valid w k ∧ label w l = label w k) ∨ mixed (G l) p l k ≠ 0) := by
  obtain ⟨G,a,N,c,hg,hs,hN,hc,hgdeg,hgdeg'⟩ := exists_chain F hf
  choose! i T w h using fun l (hL : l ∈ L) =>
    select_cut G a hs hN hc (fun j hj => (hgdeg j hj).trans hd)
      (fun j hj b => (hgdeg' j hj b).trans hd) l (by rw [hg, hl _ hL])
  refine ⟨fun l => G (i l),fun l => a (i l),T,w,fun l hL => (h l hL).1,?_⟩
  intro p l hL k hK hne hp hp' ht ht'
  obtain ⟨hi,ha,hn⟩ := (h l hL).2 p hp ht
  obtain ⟨hi',_,hn'⟩ := (h k hK).2 p hp' ht'
  have he := hi.unique hi'
  refine ⟨congrArg G he,congrArg a he,ha,?_⟩
  by_cases hm : mixed (G (i l)) p l k = 0
  · left
    have cl := (h l hL).1.2.1
    have ck := (h k hK).1.2.1
    rw [← he] at ck hn'
    have ul := hn (pair_wronskian hne hp hp' cl ck ha hm)
    have uk := hn' (pair_wronskian hne.symm hp' hp ck cl ha
      ((mixed_comm _ _ _ _).trans hm))
    have hw : w l = w k := funext fun b => mul_right_cancel₀ ha ((ul b).symm.trans (uk b))
    obtain ⟨vl,el⟩ := pair_normal (w := w) hp cl ha ul
    obtain ⟨vk,ek⟩ := pair_normal (w := w) hp' ck ha uk
    exact ⟨vl,vk,by rw [el,ek,hw]⟩
  exact Or.inr hm

end PriceEntropy.Wall
