/-
The point-line theorem of Section 2.1 of Price's manuscript (Hexagon 2612.03581v1), for the
motions of a finite set of complex numbers, as a theorem of this library.

"Put `M = αn²`. For the `M` lines from `E`, the number of points on at least `j` of them is
`O(M^{3/2}/j² + nM/j³ + M/j)` for `j` larger than an absolute constant. This follows by bounding
the incidences with `m` such points below by `jm` and above by
`O(m^{1/2}M^{3/4} + m^{2/3}M^{1/3} min(n, M)^{1/3} + m + M)`, by the Guth–Katz incidence bound as
stated by Sharir and Solomon [11, Theorem 1]." (Section 2.1; the lines are those of the
Elekes–Sharir parametrization, one for each match `(x, x′)`, and a motion is a point on the line
of each of its matches.)

THE PROOF OF THE BOUND IS NOT OURS. It is in the Lean package `priceEntropy24`, written by
ChatGPT (GPT-6.3 Astra) and published in this repository in
`arithmetic-rigidity/assertion-a/extended` (see `arithmetic-rigidity/assertion-a/README.md`).
The package proves Price's Assertion A, and on the way this incidence bound:
`PriceEntropy.exists_spatial_bound` (points and nonhorizontal lines of `ℂ × ℝ`, at most `n` of
the lines in any plane, with an absolute constant and no hypothesis) and
`PriceEntropy.planar_incidence` (the matches of the motions of a finite set of the plane as such
lines, the motions as points). The package is a dependency of this library since 31 December
2026.

THIS FILE (Claude) composes the two declarations and changes vocabulary: the package indexes the
points and the motions by finite types, the statement `PointLineBound` takes a finite set of
complex numbers, a finite set of motions `(u, t)` and a finite set of pairs of points. It adds
no mathematics.

* `PointLineBound C`: for a finite set `Q` of complex numbers, a finite set `S` of direct motions
  `z ↦ u z + t` with `|u| = 1` and `u ≠ 1` (no translations) and a finite set `E` of pairs of
  points of `Q`, the incidences `∑_{g ∈ S} |{m ∈ E : g(m₁) = m₂}|` are at most
  `C (|S|^{1/2} |E|^{3/4} + |S|^{2/3} |E|^{1/3} |Q|^{1/3} + |S| + |E|)`. This is the bound of the
  manuscript with `|Q|` in place of `min(|Q|, |E|)`, so it is weaker; it is the form that the
  proof of (2.7) uses.
* `PointLineBridge.point_line`, `pointLineBound`: one constant `C ≥ 1` serves every `Q`.
-/
import Application.PlanarIncidence
import Application.PriceObstruction

open Finset

namespace ArithmeticRigidity.AssertionB

/-- **The point-line bound of Section 2.1 with the constant `C`**, for the motions of a finite
set `Q` of complex numbers: for a finite set `S` of direct motions `z ↦ u z + t`, given as pairs
`(u, t)` with `|u| = 1` and `u ≠ 1`, and a finite set `E` of pairs of points of `Q`, the number of
pairs `(g, m)` with `g ∈ S`, `m ∈ E` and `u m₁ + t = m₂` is at most
`C (|S|^{1/2} |E|^{3/4} + |S|^{2/3} |E|^{1/3} |Q|^{1/3} + |S| + |E|)`. -/
def PointLineBound (C : ℝ) : Prop :=
  ∀ (Q : Finset ℂ) (S E : Finset (ℂ × ℂ)), (∀ g ∈ S, ‖g.1‖ = 1 ∧ g.1 ≠ 1) → E ⊆ Q ×ˢ Q →
    (∑ g ∈ S, (#(E.filter fun m => g.1 * m.1 + g.2 = m.2) : ℝ)) ≤
      C * ((#S : ℝ) ^ (1 / 2 : ℝ) * (#E : ℝ) ^ (3 / 4 : ℝ) +
        (#S : ℝ) ^ (2 / 3 : ℝ) * (#E : ℝ) ^ (1 / 3 : ℝ) * (#Q : ℝ) ^ (1 / 3 : ℝ) + #S + #E)

end ArithmeticRigidity.AssertionB

namespace PointLineBridge

open PriceEntropy

/-- The incidence bound of the package for the motions of a finite set of complex numbers, in
the vocabulary of `PointLineBound`: points of the plane as complex numbers, matches as pairs of
them, motions as pairs `(u, t)`. -/
theorem point_line : ∃ C : ℝ, 1 ≤ C ∧ ArithmeticRigidity.AssertionB.PointLineBound C := by
  obtain ⟨C, hC, hSS⟩ := exists_spatial_bound
  refine ⟨C, hC, fun Q S E hS hE => ?_⟩
  rcases Q.eq_empty_or_nonempty with hQ | hQ
  · subst hQ
    have hE0 : E = ∅ := by simpa using hE
    subst hE0
    simp only [filter_empty, card_empty, Nat.cast_zero, sum_const_zero]
    positivity
  let z : ↥Q → ℂ := Subtype.val
  have hz : Function.Injective z := Subtype.val_injective
  have hn : (1 : ℝ) ≤ Fintype.card ↥Q := by
    rw [Fintype.card_coe]; exact_mod_cast hQ.card_pos
  let u : ↥S → ℂ := fun g => g.1.1
  let t : ↥S → ℂ := fun g => g.1.2
  have hu : ∀ g, ‖u g‖ = 1 := fun g => (hS g.1 g.2).1
  have hi : Function.Injective fun g => (u g, t g) := fun g h hgh => Subtype.ext hgh
  obtain ⟨-, hs⟩ := planar_incidence (z := z) (u := u) (t := t) hz hn hu hi hSS
  let E' : Finset (↥Q × ↥Q) := univ.filter fun a => ((a.1 : ℂ), (a.2 : ℂ)) ∈ E
  have h := hs univ E'
  have hE' : #E' = #E := by
    refine card_bij (fun a _ => ((a.1 : ℂ), (a.2 : ℂ))) (fun a ha => (mem_filter.1 ha).2) ?_ ?_
    · intro a _ b _ hab
      simp only [Prod.mk.injEq] at hab
      exact Prod.ext (Subtype.ext hab.1) (Subtype.ext hab.2)
    · intro m hm
      obtain ⟨h1, h2⟩ := mem_product.1 (hE hm)
      exact ⟨(⟨m.1, h1⟩, ⟨m.2, h2⟩), mem_filter.2 ⟨mem_univ _, hm⟩, rfl⟩
  have hterm : ∀ g : ↥S, (if g ∈ univ.filter (fun g => u g = 1) then (0 : ℝ) else
      ((directMatches z (u g) (t g) ∩ E').card : ℝ)) =
      (#(E.filter fun m => g.1.1 * m.1 + g.1.2 = m.2) : ℝ) := by
    intro g
    have hg : g ∉ univ.filter (fun g => u g = 1) := by
      simp only [mem_filter, mem_univ, true_and]
      exact (hS g.1 g.2).2
    rw [ite_eq_right hg]
    congr 1
    refine card_bij (fun a _ => ((a.1 : ℂ), (a.2 : ℂ))) ?_ ?_ ?_
    · intro a ha
      obtain ⟨ha1, ha2⟩ := mem_inter.1 ha
      exact mem_filter.2 ⟨(mem_filter.1 ha2).2, mem_directMatches.1 ha1⟩
    · intro a _ b _ hab
      simp only [Prod.mk.injEq] at hab
      exact Prod.ext (Subtype.ext hab.1) (Subtype.ext hab.2)
    · intro m hm
      obtain ⟨hmE, hmg⟩ := mem_filter.1 hm
      obtain ⟨h1, h2⟩ := mem_product.1 (hE hmE)
      exact ⟨(⟨m.1, h1⟩, ⟨m.2, h2⟩), mem_inter.2 ⟨mem_directMatches.2 hmg,
        mem_filter.2 ⟨mem_univ _, hmE⟩⟩, rfl⟩
  simp only [hterm] at h
  rw [sum_coe_sort S (fun g => (#(E.filter fun m => g.1 * m.1 + g.2 = m.2) : ℝ)), hE',
    card_univ, Fintype.card_coe, Fintype.card_coe] at h
  exact h

end PointLineBridge

namespace ArithmeticRigidity.AssertionB

/-- **The point-line theorem of Section 2.1**: one constant `C ≥ 1` serves every finite set of
complex numbers. -/
theorem pointLineBound : ∃ C : ℝ, 1 ≤ C ∧ PointLineBound C := PointLineBridge.point_line

end ArithmeticRigidity.AssertionB
