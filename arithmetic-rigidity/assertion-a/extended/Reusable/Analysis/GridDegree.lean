module

public import Reusable.Combinatorics.GridMatch
public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Out-degree of a Lipschitz graph on coordinate grids
-/

public section

open Real
namespace Finset

/-- With both grids of side δ, the image of one source cell meets at most
`(2 L d + 2)^k` target cells, where d and k are the source and target dimensions.
The Lipschitz estimate is required only between sampled pairs. -/
theorem card_gridIndex_fst_le_of_lipschitz {X I J : Type*}
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (D : Finset X) (x : X → EuclideanSpace ℝ I) (y : X → EuclideanSpace ℝ J)
    (a : I → ℝ) (b : J → ℝ) {δ L : ℝ} (hδ : 0 < δ) (hL : 0 ≤ L)
    (h : ∀ p ∈ D, ∀ q ∈ D, ‖y p - y q‖ ≤ L * ‖x p - x q‖) (i : I → ℤ) :
    (((D.image fun p => (gridIndex a δ (x p), gridIndex b δ (y p))).filter
      fun v => v.1 = i).card : ℝ) ≤ (2 * (L * Fintype.card I) + 2)^Fintype.card J := by
  let A := D.filter fun p => gridIndex a δ (x p) = i
  have hd (p) (hp : p ∈ A) (q) (hq : q ∈ A) : ‖x p - x q‖ ≤ Fintype.card I * δ := by
    have hi (k : I) : |x p k - x q k| ≤ δ := by
      have h₁ := (gridIndex_eq_iff hδ).mp (mem_filter.mp hp).2 k
      have h₂ := (gridIndex_eq_iff hδ).mp (mem_filter.mp hq).2 k
      apply abs_le.mpr
      constructor <;> linarith only [h₁,h₂]
    have hsum : ∑ k, PiLp.single 2 (β := fun _ : I => ℝ) k ((x p - x q) k) = x p - x q :=
      by ext; simp
    have hn := norm_sum_le univ (fun k => PiLp.single 2 (β := fun _ : I => ℝ) k ((x p - x q) k))
    rw [hsum] at hn
    simp only [PiLp.norm_single, PiLp.sub_apply, Real.norm_eq_abs] at hn
    refine (hn.trans (sum_le_sum (fun k _ => hi k))).trans_eq ?_
    rw [sum_const, card_univ, nsmul_eq_mul]
  have hy (p) (hp : p ∈ A) (q) (hq : q ∈ A) (j : J) :
      |y p j - y q j| ≤ L * Fintype.card I * δ := by
    rw [mul_assoc, ← Real.norm_eq_abs, ← PiLp.sub_apply]
    exact (PiLp.norm_apply_le _ j).trans ((h p (mem_filter.mp hp).1 q (mem_filter.mp hq).1).trans
      (mul_le_mul_of_nonneg_left (hd p hp q hq) hL))
  refine le_trans (Nat.cast_le.mpr ?_)
    (card_image_gridIndex_le_of_diam A (fun p => (y p).ofLp) b hδ (by positivity) hy)
  refine card_le_card_of_injOn Prod.snd ?_ ?_
  · intro v hv
    obtain ⟨hvi,he⟩ := mem_filter.mp hv
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hvi
    exact mem_image.mpr ⟨p,mem_filter.mpr ⟨hp,he⟩,rfl⟩
  · intro v hv w hw he
    exact Prod.ext ((mem_filter.mp hv).2.trans (mem_filter.mp hw).2.symm) he

end Finset
