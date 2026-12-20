/-
Part IV, Section `nc:sub:twoset` ("Two sets at one infinite place: the sharp constants"):
Theorem `nc:lem:twoset` and Proposition `nc:prop:geomean`, in full, with no `sorry` and no axioms
beyond `propext`, `Classical.choice`, `Quot.sound`.

## Statements (`|·|` is Lebesgue measure; `W, W'` compact)

* `thm_twoset` — **Theorem `nc:lem:twoset`**:
  (a) `W, W' ⊆ ℂ`:  `Leb {|w - w'|²} ≥ (4/π) min(|W|, |W'|)`            (`thm_twoset_a`);
  (b) `W, W' ⊆ ℝ²`: `Leb {(x - x')(y - y')} ≥ min(|W|, |W'|)`            (`thm_twoset_b`);
  (c) `W, W' ⊆ ℂ²`: `area {(z₁ - z₁')(z₂ - z₂')} ≥ (6/π) min(|W|, |W'|)` (`thm_twoset_c`);
  and the constants are best possible: equality for the unit disc (`sharp_a`), the diamond
  `{|x| + |y| ≤ 1}` (`sharp_b`, with `volume_diamond : |D| = 2`) and the set `{|z₁| + |z₂| ≤ 1}`
  (`sharp_c`, with `volume_cxDiamond : |S| = π²/6`).
* `prop_geomean` — **Proposition `nc:prop:geomean`**: the same three inequalities with
  `√(|W| |W'|)` in place of the minimum (`prop_geomean_a`, `prop_geomean_b`, `prop_geomean_c`).

Here `ℝ²` is `ℝ × ℝ` and `ℂ²` is `ℂ × ℂ`, with the product (Lebesgue) measures; the image sets
are `PartII.NormKneser.distSq`, `lorImage`, `cxImage`.

## Files

* `TwoSetBasic.lean`: sections and the layer-cake formula (Lemma `nc:lem:sections`), Lemma
  `nc:lem:line` (i), (ii), the logarithmic mean.
* `TwoSetLorentz.lean`: part (b).
* `TwoSetPL.lean`: the Prékopa–Leindler inequality on the line (not in Mathlib).
* `TwoSetRadial.lean`: the one-dimensional statement behind part (c).
* `TwoSetComplex.lean`: part (c).
* `TwoSetSharp.lean`: the equality cases.

## ISSUES (differences from the paper; nothing in Section `nc:sub:twoset` was found to be false)

1. The hypothesis "nonempty" of Theorem `nc:lem:twoset` and Proposition `nc:prop:geomean` is not
   needed (for an empty set both sides are `0`); the statements here do not assume it.
2. Lemma `nc:lem:sections` is used only through the layer-cake formula. Upper semicontinuity of
   `x ↦ |W_x|`, the maximum `h_a` and the compactness of the sets `A_t` are avoided: in (b) the
   supremum of `|W_x|` is used (for `t < sup` the set `A_t` is nonempty, which is all that Step 2
   needs), and in (c) Brunn–Minkowski is applied to compact subsets of the measurable sets `A_t`,
   `B_u` (inner regularity). The paper's argument is correct; this is only shorter to formalize.
3. Part (b) is proved in the geometric-mean form directly (the paper's proof of `nc:prop:geomean`
   (b)), with the normalization `s = t/h_a`, `1 - s = u/h_b`; then no case `h_a ≤ h_b` is needed and
   Step 3 reads `|W|/h_a + |W'|/h_b ≤ 2M ∫₀¹ ds/(h_a s + h_b (1-s)) ≤ 2M/√(h_a h_b)`
   (logarithmic mean ≥ geometric mean, i.e. `x ≤ sinh x`).
4. Part (c): Steps 1 and 2 are the paper's. Steps 3–6 (pairing `q' = κq`, the integral `I(κ)`,
   the second inequality of Lemma `nc:lem:hyp`) are REPLACED by a shorter argument, which gives the
   geometric-mean form at once (`TwoSetRadial.lean`): with the paper's hyperbolic coordinates, let
   `ρ_a(ϑ)` be the hyperbolic radial function of the star-shaped set `G_a` (so
   `|W| = ∫ ρ_a(ϑ)⁴ dϑ`). Inequality `nc:eq:cx3` and `q² + q'² ≥ 2qq'` give
   `ρ_a(ϑ) ρ_b(ϑ') ≤ c / (4 cosh²((ϑ - ϑ')/4))`, so by the Prékopa–Leindler inequality on the line
   (applied to `ρ_a(ϑ)⁴`, `ρ_b(-ϑ)⁴`)
   `√(|W| |W'|) ≤ ∫ c² / (16 cosh⁴(m/2)) dm = c²/6`.
   The star-shapedness of `G_a` and the monotonicity of `α` are not used (only an upper bound for
   the part of `G_a` on each ray). The paper's Steps 3–6 were not formalized; the closed form of
   `I(κ)` and the bounds `I(κ)/(1 + κ⁻⁴) ≤ 1/6`, `κ² I(κ)/2 ≤ 1/6` were checked numerically only.
5. The sharpness examples need the values `|D| = 2` and `|S| = π²/6`. Here only the lower bounds
   are computed by integration; the upper bounds are the theorem itself.
-/
import ArithmeticRigidity.PartIV.TwoSetSharp

namespace ArithmeticRigidity

namespace PartIV

namespace TwoSet

open MeasureTheory Set

open PartII.NormKneser (distSq)

/-- **Proposition `nc:prop:geomean` (a)**: for compact `W, W' ⊆ ℂ`,
`Leb {|w - w'|² : w ∈ W, w' ∈ W'} ≥ (4/π) √(|W| |W'|)`. -/
theorem prop_geomean_a {W W' : Set ℂ} (hW : IsCompact W) (hW' : IsCompact W') :
    4 / Real.pi * Real.sqrt ((volume W).toReal * (volume W').toReal)
      ≤ (volume (distSq W W')).toReal := by
  have hpi := Real.pi_pos
  rcases W.eq_empty_or_nonempty with rfl | hne
  · simp
  rcases W'.eq_empty_or_nonempty with rfl | hne'
  · simp
  refine le_trans ?_ (PartII.BM.lem_Linf_proved hW hW' hne hne')
  rw [Real.sqrt_mul ENNReal.toReal_nonneg]
  have h : 4 * (Real.sqrt (volume W).toReal * Real.sqrt (volume W').toReal)
      ≤ (Real.sqrt (volume W).toReal + Real.sqrt (volume W').toReal) ^ 2 := by
    nlinarith [sq_nonneg (Real.sqrt (volume W).toReal - Real.sqrt (volume W').toReal)]
  calc 4 / Real.pi * (Real.sqrt (volume W).toReal * Real.sqrt (volume W').toReal)
      = 1 / Real.pi * (4 * (Real.sqrt (volume W).toReal * Real.sqrt (volume W').toReal)) := by
        ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h (by positivity)

/-- **Theorem `nc:lem:twoset` (a)** (Euclidean; Lemma `ds:lem:Linf`): for compact `W, W' ⊆ ℂ`,
`Leb {|w - w'|² : w ∈ W, w' ∈ W'} ≥ (4/π) min(|W|, |W'|)`. -/
theorem thm_twoset_a {W W' : Set ℂ} (hW : IsCompact W) (hW' : IsCompact W') :
    4 / Real.pi * min (volume W).toReal (volume W').toReal ≤ (volume (distSq W W')).toReal :=
  (mul_le_mul_of_nonneg_left (min_le_sqrt_mul ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
    (by positivity)).trans (prop_geomean_a hW hW')

/-- **Theorem `nc:lem:twoset`** (Two sets), all parts, with the equality cases. -/
theorem thm_twoset :
    (∀ W W' : Set ℂ, IsCompact W → IsCompact W' →
      4 / Real.pi * min (volume W).toReal (volume W').toReal ≤ (volume (distSq W W')).toReal) ∧
    (∀ W W' : Set (ℝ × ℝ), IsCompact W → IsCompact W' →
      min (volume W).toReal (volume W').toReal ≤ (volume (lorImage W W')).toReal) ∧
    (∀ W W' : Set (ℂ × ℂ), IsCompact W → IsCompact W' →
      6 / Real.pi * min (volume W).toReal (volume W').toReal
        ≤ (volume (cxImage W W')).toReal) ∧
    (volume (distSq (Metric.closedBall (0 : ℂ) 1) (Metric.closedBall (0 : ℂ) 1))).toReal
      = 4 / Real.pi * (volume (Metric.closedBall (0 : ℂ) 1)).toReal ∧
    (volume (lorImage diamond diamond)).toReal = (volume diamond).toReal ∧
    (volume (cxImage cxDiamond cxDiamond)).toReal = 6 / Real.pi * (volume cxDiamond).toReal :=
  ⟨fun _ _ => thm_twoset_a, fun _ _ => thm_twoset_b, fun _ _ => thm_twoset_c, sharp_a,
    by simpa using sharp_b, by simpa using sharp_c⟩

/-- **Proposition `nc:prop:geomean`** (Geometric mean form), all parts. -/
theorem prop_geomean :
    (∀ W W' : Set ℂ, IsCompact W → IsCompact W' →
      4 / Real.pi * Real.sqrt ((volume W).toReal * (volume W').toReal)
        ≤ (volume (distSq W W')).toReal) ∧
    (∀ W W' : Set (ℝ × ℝ), IsCompact W → IsCompact W' →
      Real.sqrt ((volume W).toReal * (volume W').toReal) ≤ (volume (lorImage W W')).toReal) ∧
    (∀ W W' : Set (ℂ × ℂ), IsCompact W → IsCompact W' →
      6 / Real.pi * Real.sqrt ((volume W).toReal * (volume W').toReal)
        ≤ (volume (cxImage W W')).toReal) :=
  ⟨fun _ _ => prop_geomean_a, fun _ _ => prop_geomean_b, fun _ _ => prop_geomean_c⟩

end TwoSet

end PartIV

end ArithmeticRigidity
