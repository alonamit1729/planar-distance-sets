module

public import Application.ChainWall
import Reusable.Algebra.PolynomialDirection

/-! # First nonzero restrictions on spatial lines

Away from the roots of the first nonzero restriction, the point and line
select the same index. One further polynomial detects nonconstant normals.
-/

public section
namespace PriceEntropy.Wall
open MvPolynomial

/-- The index precedes the first nonvanishing entry at the point. -/
@[expose] def Pivot (G : ℕ → MvPolynomial (Fin 3) ℝ) (p : ℂ × ℝ) (i : ℕ) : Prop :=
  (∀ k ≤ i, eval (coord p) (G k) = 0) ∧ eval (coord p) (G (i+1)) ≠ 0

/-- Any two lines surviving the root deletions at a common point use
the same polynomial in the derivative sequence. -/
theorem Pivot.unique {G : ℕ → MvPolynomial (Fin 3) ℝ} {p : ℂ × ℝ} {i j : ℕ}
    (hi : Pivot G p i) (hj : Pivot G p j) : i = j := by
  exact le_antisymm (le_of_not_gt fun h => hj.2 (hi.1 _ h))
    (le_of_not_gt fun h => hi.2 (hj.1 _ h))

/-- The condition for a fixed normal candidate at a surviving point. -/
@[expose] def Regular (G : ℕ → MvPolynomial (Fin 3) ℝ) (a : ℕ → Fin 3)
    (l : ℂ × ℂ) (w : Fin 3 → ℝ) (p : ℂ × ℝ) : Prop :=
  ∃ i, Pivot G p i ∧ cut l (G i) = 0 ∧ G (i+1) = pderiv (a i) (G i) ∧
    ((∀ b, (Polynomial.wronskian (cut l (pderiv (a i) (G i)))
      (cut l (pderiv b (G i)))).eval p.2 = 0) →
    ∀ b, eval (coord p) (pderiv b (G i)) = w b * eval (coord p) (G (i+1)))

/-- Choose the exceptional heights and potential normalized normal on a
line independently of the points and the other lines to be counted. -/
theorem line_pivot (G : ℕ → MvPolynomial (Fin 3) ℝ) (a : ℕ → Fin 3)
    {N d : ℕ} {c : ℝ} (hs : ∀ i, i < N → G (i+1) = pderiv (a i) (G i))
    (hN : G N = C c) (hc : c ≠ 0)
    (hd : ∀ i, i ≤ N → (G i).totalDegree ≤ d)
    (hd' : ∀ i, i < N → ∀ b, (pderiv b (G i)).totalDegree ≤ d)
    (l : ℂ × ℂ) :
    ∃ (T : Finset ℝ) (w : Fin 3 → ℝ), T.card ≤ 3*d ∧
      ∀ p : ℂ × ℝ, pt l p.2 = p → p.2 ∉ T → eval (coord p) (G 0) = 0 →
        Regular G a l w p := by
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
  have hqdeg := (cut_degree l (G (Nat.find hex))).trans (hd _ hr)
  generalize Nat.find hex = r at hr hq hp hqdeg
  rcases r with _ | i
  · refine ⟨(cut l (G 0)).roots.toFinset, 0, ?_, ?_⟩
    · exact ((cut l (G 0)).roots.toFinset_card_le).trans ((Polynomial.card_roots' (cut l (G 0))).trans (by omega))
    · intro p hl ht h
      apply False.elim
      apply ht
      apply Multiset.mem_toFinset.mpr
      apply (Polynomial.mem_roots hq).mpr
      change (cut l (G 0)).eval p.2 = 0
      rw [cut_eval, hl, h]
  · have hh : i < N := hr
    obtain ⟨T,w,hT,hw⟩ := Polynomial.exists_exceptional_set_of_wronskian (cut l (G (i+1)))
      (fun b => cut l (pderiv b (G i))) hq hqdeg
      (fun b => (cut_degree _ _).trans (hd' i hh b))
    refine ⟨T,w,hT,?_⟩
    intro p hl ht _
    obtain ⟨hne,hcst⟩ := hw p.2 ht
    rw [cut_eval, hl] at hne
    refine ⟨i, ⟨?_,hne⟩, hp i (Nat.lt_succ_self i), hs i hh, ?_⟩
    · intro k hk
      have he := cut_eval l (G k) p.2
      rw [hp k (Nat.lt_succ_of_le hk), Polynomial.eval_zero, hl] at he
      exact he.symm
    · intro he b
      have hv := congrArg (Polynomial.eval p.2)
        (hcst (by rw [hs i hh]; exact he) b)
      simpa only [cut_eval, hl, Polynomial.eval_mul, Polynomial.eval_C] using hv

end PriceEntropy.Wall
