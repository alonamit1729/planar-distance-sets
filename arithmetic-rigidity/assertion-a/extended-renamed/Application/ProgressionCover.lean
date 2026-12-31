module

public import Application.ProgressionBand
public import Reusable.Algebra.IteratedCover
public import Reusable.Combinatorics.ProgressionCover
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Abel

/-!
# The progression sample cover in §8.6 from two one-step coverings
-/

@[expose] public section
open Finset Module Real WithLp Filter
open scoped RealInnerProductSpace Pointwise
namespace PriceEntropy
variable {d : ℕ} {ι : Type}
local notation "V" => EuclideanSpace ℝ (Fin d)

/-- The thickened set of scaled grid differences in §8.5. -/
noncomputable def thickGrid (X : Finset (Fin d → ℤ)) (T : ℝ) : Set V :=
  {v | ∃ b ∈ X - X, ‖v - toLp 2 (fun k => (b k : ℝ) * exp (-T))‖ ≤ 10 * √d * exp (-T)}

/-- Construct the translates for the full sample law. Two one-step
covers suffice, even if the progression has collisions. -/
theorem progression_sample_cover [Fintype ι]
    (X : Finset (Fin d → ℤ)) (T : ℝ) (D : V →ₗ[ℝ] V)
    (N : ι → ℕ) (β : ι → V) (p q : ℕ) (A B : Finset V)
    (hX : X.Nonempty)
    (ha : ∀ x ∈ thickGrid X T + thickGrid X T, ∃ a ∈ A, x - a ∈ thickGrid X T)
    (hb : ∀ x ∈ thickGrid X T, ∃ b ∈ B, D x - b ∈ thickGrid X T)
    (hg : ∀ e : ι → ℤ, (∀ i, |e i| ≤ N i) →
      ∑ i, (e i : ℝ) • β i ∈ thickGrid X T + thickGrid X T) :
    ∃ F : Finset V,
      F.card ≤ ((2 * p + 1) ^ Fintype.card ι) ^ (q + 1) * (A.card ^ 2 * B.card) ^ (q + 1) ∧
      ∀ a : ProgressionArray (Fin (q + 1)) N p, ∃ f ∈ F, ∃ b ∈ X - X,
        ‖progressionImage N β (fun j => D ^ j.val) p a -
          (f + toLp 2 fun k => (b k : ℝ) * exp (-T))‖ ≤ 10 * √d * exp (-T) := by
  classical
  let C := thickGrid X T
  let L := fun j : Fin (q + 1) => D ^ j.val
  have hz : 0 ∈ C := by
    obtain ⟨x,hx⟩ := hX
    refine ⟨0,mem_sub.mpr ⟨x,hx,x,hx,sub_self _⟩,?_⟩
    have h : (toLp 2 fun k => ((0 : Fin d → ℤ) k : ℝ) * exp (-T) : V) = 0 := by
      ext i; simp
    rw [h,sub_zero,norm_zero]
    positivity
  obtain ⟨G,hG,hg'⟩ := exists_progression_sum_cover N β L p
  obtain ⟨U,hU,hu⟩ := D.exists_cover_sum_pow C A B hz ha hb (q + 1)
  rw [Fintype.card_fin] at hG
  refine ⟨G + U,card_add_le.trans (Nat.mul_le_mul hG hU),?_⟩
  intro a
  obtain ⟨c,hc,hc'⟩ := progressionImage_coeffs N β L p a
  obtain ⟨g,hg₀,e,he,hge⟩ := hg' c hc
  obtain ⟨u,hu₀,b,hb₀,h⟩ := hu (fun j => ∑ i, (e j i : ℝ) • β i) (fun j => hg _ (he j))
  refine ⟨g + u,mem_add.mpr ⟨g,hg₀,u,hu₀,rfl⟩,b,hb₀,?_⟩
  change ‖progressionImage N β L p a - _‖ ≤ _
  rw [hc',hge]
  convert h using 2
  unfold L
  abel

end PriceEntropy
