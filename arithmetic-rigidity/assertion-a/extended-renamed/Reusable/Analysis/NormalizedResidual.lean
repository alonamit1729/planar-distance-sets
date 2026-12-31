module

public import Reusable.Analysis.TrimmedAffineApprox
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Normalizing an error of best affine approximation

With noninterpolation on every admissible subsample the least radius is
positive. Its normalized residual is bounded on one admissible subsample
and cannot be uniformly approximated to error below one on any of them.
-/
public section
namespace Finset

/-- Normalize a trimmed affine residual in a way that certifies both
attainment and optimality, including against fresh choices of subsample. -/
theorem exists_normalized_affine_residual {Y E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] (P : Finset Y) (v : Y → E) (z : Y → ℂ)
    (k : ℝ) (hk : k ≤ P.card)
    (hno : ∀ S ⊆ P, k ≤ S.card → ∀ (f : E →L[ℂ] ℂ) (c : ℂ),
      ¬ ∀ x ∈ S, z x = f (v x) + c) :
    ∃ (s : ℝ) (f : E →L[ℂ] ℂ) (c : ℂ) (S : Finset Y),
      let w := fun x => (z x - (f (v x)+c))/(s:ℂ)
      0 < s ∧ S ⊆ P ∧ k ≤ S.card ∧ (∀ x ∈ S, ‖w x‖ ≤ 1) ∧
      ∀ T ⊆ P, k ≤ T.card → ∀ (g : E →L[ℂ] ℂ) (b : ℂ) (r : ℝ), 0 ≤ r →
        (∀ x ∈ T, ‖w x - (g (v x)+b)‖ ≤ r) → 1 ≤ r := by
  obtain ⟨s,f,c,S,hs,hS,hsize,hbound,hmin⟩ := exists_trimmed_affine_min P v z k hk
  have hp : 0 < s := hs.lt_of_ne fun he => hno S hS hsize f c fun x hx =>
    sub_eq_zero.mp (norm_le_zero_iff.mp ((hbound x hx).trans_eq he.symm))
  let w x := (z x - (f (v x)+c))/(s:ℂ)
  have hn : ‖(s:ℂ)‖ = s := by rw [Complex.norm_real,Real.norm_of_nonneg hp.le]
  refine ⟨s,f,c,S,hp,hS,hsize,?_,?_⟩
  · intro x hx
    change ‖w x‖ ≤ 1
    unfold w
    rw [norm_div,hn,div_le_one hp]
    exact hbound x hx
  intro T hT ht g b r hr h
  apply le_of_mul_le_mul_left _ hp
  rw [mul_one]
  apply hmin T hT ht (f + (s:ℂ) • g) (c + (s:ℂ)*b) _ (mul_nonneg hp.le hr)
  intro x hx
  have he : z x - ((f + (s:ℂ) • g) (v x) + (c + (s:ℂ)*b)) =
      (s:ℂ) * (w x - (g (v x)+b)) := by
    unfold w
    rw [mul_sub, mul_div_cancel₀ _ (by exact_mod_cast hp.ne' : (s:ℂ) ≠ 0),
      add_apply,smul_apply,smul_eq_mul]
    ring
  rw [he,norm_mul,hn]
  exact mul_le_mul_of_nonneg_left (h x hx) hp.le

end Finset
