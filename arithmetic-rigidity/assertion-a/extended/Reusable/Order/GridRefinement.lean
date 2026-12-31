module

public import Reusable.Order.GridOverlap
import Mathlib.Tactic.Ring

/-!
# Refinement of translated half-open grids by an integer factor
-/

public section

namespace Real

/-- Subdivide every coordinate of a grid with the same positive integer
factor. The refinement is encoded by its coarse index and a local digit.
The inequalities also fix the convention at every face, including those
with negative indices. -/
theorem gridIndex_refinement {I : Type*} (a : I → ℝ) {δ w : ℝ} (hδ : 0 < δ)
    {n : ℕ} (hn : 0 < n) (hw : w = δ * n) :
    ∃ digit : (I → ℝ) → I → Fin n,
      (∀ v i, let b := a i + gridIndex a w v i * w
              b + (digit v i).val * δ ≤ v i ∧ v i < b + ((digit v i).val + 1 : ℝ) * δ) ∧
      ∀ v u, gridIndex a w v = gridIndex a w u ∧ digit v = digit u ↔
        gridIndex a δ v = gridIndex a δ u := by
  have hn' : (0 : ℤ) < n := by exact_mod_cast hn
  let r (z : ℤ) : Fin n := ⟨(z % n).toNat,(Int.toNat_lt (Int.emod_nonneg _ hn'.ne')).mpr
    (Int.emod_lt_of_pos _ hn')⟩
  let d v i := r (gridIndex a δ v i)
  have hc (v : I → ℝ) (i : I) : gridIndex a w v i = gridIndex a δ v i / (n : ℤ) := by
    simp only [gridIndex,hw,← div_div,Int.floor_div_natCast]
  have hid v i : gridIndex a δ v i =
      ((d v i).val : ℤ) + (n : ℤ) * gridIndex a w v i := by
    rw [hc]
    simp only [d,r,Int.toNat_of_nonneg (Int.emod_nonneg _ hn'.ne')]
    exact (Int.emod_add_mul_ediv _ _).symm
  refine ⟨d, ?_, ?_⟩
  · intro v i b
    have h := (gridIndex_eq_iff (a := a) (v := v) hδ).mp rfl i
    rw [hid] at h
    push_cast at h
    have hb : b = a i + gridIndex a w v i * (δ * n) := by unfold b; rw [hw]
    rw [hb]
    constructor
    · exact le_of_eq_of_le (by ring) h.1
    · exact lt_of_lt_of_eq h.2 (by ring)
  · intro v u
    constructor
    · rintro ⟨h₁,h₂⟩
      funext i
      rw [hid v,hid u,h₁,h₂]
    · intro h
      exact ⟨funext fun i => by rw [hc,hc,h],funext fun i => congrArg r (congrFun h i)⟩

end Real

