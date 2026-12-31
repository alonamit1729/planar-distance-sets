module

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.Ring

/-!
# Translations in a projective coordinate

For independent vectors `u, v`, the ratio of the two determinants is the
affine coordinate on the projective line away from `u`. Each translation of
this coordinate is induced by a single determinant-one matrix.
-/

public section

namespace Matrix

variable {K : Type*} [Field K]

/-- In the basis `u, v`, the transvection fixing `u` and sending `v` to
`v + c • u` translates the ratio of the first coordinate to the second by `c`. -/
theorem exists_det_one_translate_det_ratio {u v : Fin 2 → K} (h : det ![u, v] ≠ 0)
    (c : K) : ∃ L : Matrix (Fin 2) (Fin 2) K, L.det = 1 ∧ ∀ w : Fin 2 → K,
      det ![u, w] ≠ 0 → det ![L *ᵥ w, v] / det ![u, L *ᵥ w] = det ![w, v] / det ![u, w] + c := by
  let r := c / det ![u, v]
  let L := !![1 - r * u 0 * u 1, r * u 0 * u 0; -r * u 1 * u 1, 1 + r * u 1 * u 0]
  refine ⟨L, ?_, fun w hw => ?_⟩
  · unfold L
    rw [det_fin_two_of]
    ring
  · have hd (a b : Fin 2 → K) : det ![a,b] = a 0 * b 1 - a 1 * b 0 := det_fin_two ![a,b]
    have h₁ : det ![L *ᵥ w, v] = det ![w, v] + (r * det ![u, v]) * det ![u, w] := by
      simp [L, hd, dotProduct, Fin.sum_univ_two]
      ring
    have h₂ : det ![u, L *ᵥ w] = det ![u, w] := by
      simp [L, hd, dotProduct, Fin.sum_univ_two]
      ring
    rw [h₁, h₂, add_div, mul_div_cancel_right₀ _ hw, div_mul_cancel₀ _ h]

end Matrix
