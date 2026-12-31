module
public import Reusable.LinearAlgebra.InterpolatedBlocks
public import Reusable.LinearAlgebra.LineRestriction
public import Reusable.Combinatorics.LinearHypergraph
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! # Interpolation obstruction to simultaneous high degrees in the complex plane -/

public section
namespace Complex
open Finset Polynomial Module

private theorem line_unique {x y z w : ℂ} {l k : ℂ × ℂ}
    (hne : (x,y) ≠ (z,w)) (hx : y = l.1 * x + l.2) (hx' : y = k.1 * x + k.2)
    (hz : w = l.1 * z + l.2) (hz' : w = k.1 * z + k.2) : l = k := by
  have e : (l.1 - k.1)*(x-z) = 0 := by linear_combination -hx + hx' + hz - hz'
  rcases mul_eq_zero.mp e with e | e
  · have eq := sub_eq_zero.mp e
    rw [eq] at hx
    exact Prod.ext eq (add_left_cancel (hx.symm.trans hx'))
  · have ex := sub_eq_zero.mp e
    rw [ex] at hx
    exact (hne (Prod.ext ex (hx.trans hz.symm))).elim

/-- If each point is on at least r graph lines, with r greater than one,
and every line contains at least 4t of the points, there must be at least
t times r squared divided by 32 lines. First coordinates can repeat. -/
theorem graph_incidence_core {ι : Type*} [Fintype ι] (z w : ι → ℂ)
    (L : Finset (ℂ × ℂ)) {r : ℝ} {t : ℕ}
    (hi : Function.Injective fun i => (z i,w i)) (hL : L.Nonempty)
    (hr : 1 < r) (ht : 0 < t)
    (h₁ : ∀ i, r ≤ ((L.filter fun l => w i = l.1 * z i + l.2).card : ℝ))
    (h₂ : ∀ l ∈ L, 4*t ≤ (univ.filter fun i => w i = l.1 * z i + l.2).card) :
    (t : ℝ)*r^2 ≤ 32*L.card := by
  classical
  let S := fun l : ℂ × ℂ => univ.filter fun i => w i = l.1 * z i + l.2
  have mem (i l) : i ∈ S l ↔ w i = l.1 * z i + l.2 := by simp [S]
  have inj (l) (_ : l ∈ L) : Set.InjOn z (S l) := by
    intro i hi' j hj' h
    exact hi (Prod.ext h (by change w i = w j; rw [(mem i l).mp hi',(mem j l).mp hj',h]))
  have cover (i) : r ≤ ((L.filter (fun l => i ∈ S l)).card : ℝ) := by
    simpa only [mem] using (show r ≤ ((L.filter (fun l => w i = l.1*z i+l.2)).card : ℝ) from h₁ i)
  have pair : ∀ i j, i ≠ j → ∀ l ∈ L.filter (fun t => i ∈ S t),
      ∀ k ∈ L.filter (fun t => i ∈ S t), j ∈ S l → j ∈ S k → l = k := by
    intro i j hn l hl k hk h h'
    exact line_unique (hi.ne hn) ((mem i l).mp (mem_filter.mp hl).2)
      ((mem i k).mp (mem_filter.mp hk).2) ((mem j l).mp h) ((mem j k).mp h')
  have nc (i) : 1 < (L.filter (fun l => i ∈ S l)).card := by
    exact_mod_cast hr.trans_le (cover i)
  have size (l) (hl : l ∈ L) : 4*t ≤ (S l).card := h₂ l hl
  obtain ⟨l,hl⟩ := hL
  have cnt : t ≤ L.card := by
    have := card_lt_card_of_linear_cover L S pair nc hl
    have := size l hl
    omega
  let W := lineRestriction z w L (2*t-1)
  have low : (t:ℝ)^2 ≤ (finrank ℂ W : ℝ) := by
    exact_mod_cast sq_le_finrank_lineRestriction z w L t hi cnt
      (fun a ha => (show 2*t ≤ 4*t by omega).trans (h₂ a ha))
  have up := W.finrank_le_of_interpolated_blocks L S z (show 0 < 2*t by omega)
    (zero_lt_one.trans hr) (fun a ha => by have := size a ha; omega)
    inj cover pair (by
      intro a ha f hf
      obtain ⟨p,hp,he⟩ := hf a ha
      exact ⟨p, by omega, fun j hj => he j ((mem j a).mp hj)⟩)
  have res := (le_div_iff₀ (sq_pos_of_pos (zero_lt_one.trans hr))).mp (low.trans up)
  push_cast at res
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < t by exact_mod_cast ht)
  linarith only [res]

end Complex
