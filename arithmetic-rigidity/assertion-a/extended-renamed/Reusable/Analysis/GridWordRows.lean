module

public import Reusable.Analysis.RealWordRows
public import Reusable.Analysis.EuclideanRechart
public import Reusable.Order.GridOverlap
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Four-point errors in a real grid after diagonalization
-/

public section
open Finset Real
open scoped ComplexConjugate

namespace EuclideanSpace

variable {ι κ γ Y : Type*} [Fintype ι] [Fintype κ] [Fintype γ]
local notation "E" => EuclideanSpace ℝ κ

/-- Equal differences of translated grid labels bound the difference
of the corresponding displacements. -/
theorem norm_sub_sub_le_of_grid_sub_eq (x s y t : E)
    {o : κ → ℝ} {δ : ℝ} (hd : 0 < δ)
    (he : gridIndex o δ x - gridIndex o δ s = gridIndex o δ y - gridIndex o δ t) :
    ‖(x-s)-(y-t)‖ ≤ √(Fintype.card κ) * (2 * δ) := by
  apply norm_le_sqrt_card_mul_of_coord_le _ (by positivity)
  intro i
  have h (v : E) := (gridIndex_eq_iff (a := o) (v := v) hd).mp rfl i
  have hi := congrArg (fun n : ℤ => (n : ℝ)) (congrFun he i)
  simp only [Pi.sub_apply, Int.cast_sub] at hi
  simp only [PiLp.sub_apply, Real.norm_eq_abs]
  apply abs_le.mpr
  constructor <;> linarith only [h x,h s,h y,h t,congrArg (fun r => r*δ) hi]

/-- For real grid points admitting conjugate diagonal coordinates,
a scaled row has a fixed complex representative whose word errors
on equal grid differences involve no diagonalization constants.
The sample in the diagonal coordinates may itself have been translated
and rescaled separately in each coordinate. -/
theorem exists_grid_word_row
    (v : Y → E) (Z : Y → ι → ℂ) (A : E →ₗ[ℝ] (ι → ℂ)) (hi : Function.Injective A)
    (hc : ∀ i, ∃ j, ∀ x, A x j = conj (A x i))
    (d b : ι → ℂ) (hv : ∀ x, A (v x) = d * Z x + b)
    (M : γ → E →L[ℝ] E) (u : γ → ι → ℂ)
    (ha : ∀ j x, A (M j x) = u j * A x)
    {B : ℝ} (hM : ∀ j, ‖M j‖ ≤ B) (hB : 1 ≤ B)
    (o : κ → ℝ) {δ : ℝ} (hd : 0 < δ) (f : E →L[ℝ] ℝ) (hf : ‖f‖ = 1)
    {r : ℝ} (hr : 0 ≤ r) :
    ∃ (a : ι → ℂ) (c : ℂ), (∀ x, a ⬝ᵥ Z x = (r:ℂ) * (f (v x):ℂ) + c) ∧
      ∀ k, ∀ w ∈ diagonalWords u k,
        let g := fun x => (a*w) ⬝ᵥ Z x
        ∀ x y s t, gridIndex o δ (v x) - gridIndex o δ (v s) =
          gridIndex o δ (v y) - gridIndex o δ (v t) →
          ‖(g x-g s)-(g y-g t)‖ ≤ r * (B^k * (√(Fintype.card κ) * (2 * δ))) := by
  obtain ⟨a,he,hw⟩ := (r • f).exists_real_diagonalWords_row A hi hc M u ha hM hB
  have h (w : ι → ℂ) (x : Y) :
      (a*d*w) ⬝ᵥ Z x = (a*w) ⬝ᵥ A (v x) - (a*w) ⬝ᵥ b := by
    rw [hv,dotProduct_add,add_sub_cancel_right]
    simp only [dotProduct, Pi.mul_apply]
    exact sum_congr rfl fun i _ => by ring
  refine ⟨a*d, -(a ⬝ᵥ b), ?_, ?_⟩
  · intro x
    have hh := h 1 x
    rw [mul_one,mul_one,he,smul_apply,smul_eq_mul,Complex.ofReal_mul] at hh
    exact hh
  intro k w hm g x y s t hgrid
  have eq : (g x-g s)-(g y-g t) = (a*w) ⬝ᵥ A ((v x-v s)-(v y-v t)) := by
    simp only [g,h,sub_sub_sub_cancel_right,map_sub,dotProduct_sub]
  rw [eq]
  refine (hw k w hm _).trans ?_
  rw [norm_smul,hf,Real.norm_of_nonneg hr,mul_one]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (norm_sub_sub_le_of_grid_sub_eq _ _ _ _ hd hgrid)
    (pow_nonneg (zero_le_one.trans hB) k)) hr

end EuclideanSpace

